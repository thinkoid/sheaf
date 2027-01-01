#include "xf/front/template.hh"

#include <algorithm>
#include <cassert>
#include <cstring>
#include <string>
#include <unordered_map>
#include <unordered_set>

#include "xf/front/builtins.hh"
#include "xf/front/constexpr.hh"
#include "xf/front/parser.hh"
#include "xf/front/sema.hh"
#include "xf/support/hash.hh"
#include "xf/support/small_vec.hh"

namespace xf {

namespace {

u64 hash_single_arg(const template_arg_t& a) noexcept {
    u64 h = hash_u64(static_cast<u64>(a.kind) + 1u);
    switch (a.kind) {
    case tmpl_arg_kind_t::type_arg:
        h ^= hash_u64(reinterpret_cast<u64>(a.type));
        break;
    case tmpl_arg_kind_t::value_arg:
        h ^= hash_u64(static_cast<u64>(a.ival)) ^ hash_u64(reinterpret_cast<u64>(a.type) + 17u)
           ^ hash_u64(reinterpret_cast<u64>(a.ref_decl) + 53u);
        break;
    case tmpl_arg_kind_t::template_arg: {
        const template_decl_t* ct = a.tmpl;
        while (ct != nullptr && ct->alias_target != nullptr)
            ct = ct->alias_target;
        h ^= hash_u64(reinterpret_cast<u64>(ct) + 31u);
        break;
    }
    case tmpl_arg_kind_t::pack_arg:
        h ^= hash_u64(a.pack_count + 97u);
        for (u32 i = 0; i < a.pack_count; ++i)
            h = hash_u64(h ^ hash_single_arg(a.pack_items[i]));
        break;
    case tmpl_arg_kind_t::default_arg:
        break;
    }
    return h;
}

// Re-link bracket jump distances (ival) on a synthesized token buffer so skip_balanced() works in O(1).
void relink_brackets(std::vector<token_t>& toks) {
    std::vector<std::size_t> stk;
    for (std::size_t i = 0; i < toks.size(); ++i) {
        tok_kind_t k = toks[i].kind;
        if (is_open_bracket(k)) {
            toks[i].ival = 0;
            stk.push_back(i);
        } else if (is_close_bracket(k)) {
            toks[i].ival = 0;
            if (!stk.empty() && matching_close(toks[stk.back()].kind) == k) {
                std::size_t open_i = stk.back();
                stk.pop_back();
                i64 delta         = static_cast<i64>(i - open_i);
                toks[open_i].ival = delta;
                toks[i].ival      = -delta;
            }
        }
    }
}

bool is_fold_binop(tok_kind_t k) noexcept {
    switch (k) {
    case tok_kind_t::plus:
    case tok_kind_t::minus:
    case tok_kind_t::star:
    case tok_kind_t::slash:
    case tok_kind_t::percent:
    case tok_kind_t::caret:
    case tok_kind_t::amp:
    case tok_kind_t::pipe:
    case tok_kind_t::eq:
    case tok_kind_t::less:
    case tok_kind_t::greater:
    case tok_kind_t::plus_eq:
    case tok_kind_t::minus_eq:
    case tok_kind_t::star_eq:
    case tok_kind_t::slash_eq:
    case tok_kind_t::percent_eq:
    case tok_kind_t::caret_eq:
    case tok_kind_t::amp_eq:
    case tok_kind_t::pipe_eq:
    case tok_kind_t::less_less:
    case tok_kind_t::greater_greater:
    case tok_kind_t::less_less_eq:
    case tok_kind_t::greater_greater_eq:
    case tok_kind_t::eq_eq:
    case tok_kind_t::bang_eq:
    case tok_kind_t::less_eq:
    case tok_kind_t::greater_eq:
    case tok_kind_t::amp_amp:
    case tok_kind_t::pipe_pipe:
    case tok_kind_t::comma:
        return true;
    default:
        return false;
    }
}

std::size_t find_matching_close(std::span<const token_t> toks, std::size_t open_idx) noexcept {
    tok_kind_t open  = toks[open_idx].kind;
    tok_kind_t close = matching_close(open);
    i64        delta = toks[open_idx].ival;
    if (delta > 0 && open_idx + static_cast<std::size_t>(delta) < toks.size()
        && toks[open_idx + static_cast<std::size_t>(delta)].kind == close) {
        return open_idx + static_cast<std::size_t>(delta);
    }

    u32 depth = 1u;
    for (std::size_t i = open_idx + 1u; i < toks.size(); ++i) {
        if (toks[i].kind == open)
            ++depth;
        else if (toks[i].kind == close) {
            if (--depth == 0u)
                return i;
        }
    }
    return toks.size();
}

token_t make_ident_tok(sym_id_t sym, u32 off) noexcept {
    return token_t{tok_kind_t::ident, tf_space, 1u, off, sym, 0u, 0};
}

token_t make_punct_tok(tok_kind_t k, u32 off) noexcept {
    return token_t{k, tf_none, 1u, off, sym_invalid, 0u, 0};
}

token_t make_num_tok(u64 v, interner_t& in, u32 off) {
    std::string s   = std::to_string(v);
    sym_id_t    sym = in.intern(s);
    return token_t{tok_kind_t::pp_number, tf_none, static_cast<u16>(s.size()), off, sym, 0u, 0};
}

} // namespace

u64 hash_template_args(const template_decl_t* tmpl, std::span<const template_arg_t> args) noexcept {
    u64 h = hash_u64(reinterpret_cast<u64>(tmpl)) ^ hash_u64(args.size() + 13u);
    for (const template_arg_t& a : args)
        h = hash_u64(h ^ hash_single_arg(a));
    return h == 0u ? 1u : h;
}

bool type_mentions_rebound_record(const type_t* t) noexcept {
    while (t != nullptr) {
        if (t->is_record() && t->record != nullptr)
            return t->record->frozen_orig != nullptr || (t->record->is_frozen && !t->record->is_complete);
        if (t->is_enum() && t->enm != nullptr)
            return t->enm->frozen_orig != nullptr || (t->enm->is_frozen && !t->enm->is_complete);
        if (t->is_pointer() || t->is_reference())
            t = t->pointee;
        else if (t->is_array())
            t = t->arr.elem;
        else if (t->is_member_ptr())
            return (t->mptr.cls != nullptr && (t->mptr.cls->frozen_orig != nullptr || (t->mptr.cls->is_frozen && !t->mptr.cls->is_complete)))
                || type_mentions_rebound_record(t->mptr.member);
        else if (t->is_func()) {
            if (type_mentions_rebound_record(t->fn.ret))
                return true;
            for (u32 i = 0u; i < t->fn.param_count; ++i) {
                if (type_mentions_rebound_record(t->fn.params[i]))
                    return true;
            }
            return false;
        } else {
            return false;
        }
    }
    return false;
}

bool args_mention_rebound_record(const type_system_t& ts, std::span<const template_arg_t> args) noexcept {
    if (!ts.has_frozen_rec_defs())
        return false;
    for (const template_arg_t& a : args) {
        if (a.kind == tmpl_arg_kind_t::type_arg && type_mentions_rebound_record(a.type))
            return true;
        if (a.kind == tmpl_arg_kind_t::pack_arg
            && args_mention_rebound_record(ts, std::span<const template_arg_t>(a.pack_items, a.pack_count))) {
            return true;
        }
    }
    return false;
}

bool same_template_arg(const type_system_t& ts, const template_arg_t& a, const template_arg_t& b) noexcept {
    if (a.kind != b.kind)
        return false;
    switch (a.kind) {
    case tmpl_arg_kind_t::type_arg:
        return ts.same_type(a.type, b.type, false);
    case tmpl_arg_kind_t::value_arg:
        return a.ival == b.ival && a.ref_decl == b.ref_decl
            && (a.type == nullptr || b.type == nullptr
                || (a.type->is_integer() && b.type->is_integer())
                || ts.same_type(a.type, b.type, true));
    case tmpl_arg_kind_t::template_arg: {
        const template_decl_t* at = a.tmpl;
        const template_decl_t* bt = b.tmpl;
        while (at != nullptr && at->alias_target != nullptr)
            at = at->alias_target;
        while (bt != nullptr && bt->alias_target != nullptr)
            bt = bt->alias_target;
        return at == bt;
    }
    case tmpl_arg_kind_t::pack_arg:
        if (a.pack_count != b.pack_count)
            return false;
        for (u32 i = 0; i < a.pack_count; ++i) {
            if (!same_template_arg(ts, a.pack_items[i], b.pack_items[i]))
                return false;
        }
        return true;
    case tmpl_arg_kind_t::default_arg:
        return true;
    }
    return false;
}

bool same_template_args(const type_system_t& ts,
                        std::span<const template_arg_t> a,
                        std::span<const template_arg_t> b) noexcept {
    // Fast path when sizes match and neither contains a pack_arg mismatch.
    bool has_pack = false;
    for (const template_arg_t& x : a) {
        if (x.kind == tmpl_arg_kind_t::pack_arg) {
            has_pack = true;
            break;
        }
    }
    if (!has_pack) {
        for (const template_arg_t& x : b) {
            if (x.kind == tmpl_arg_kind_t::pack_arg) {
                has_pack = true;
                break;
            }
        }
    }
    if (a.size() == b.size()) {
        bool eq = true;
        for (std::size_t i = 0; i < a.size(); ++i) {
            if (!same_template_arg(ts, a[i], b[i])) {
                eq = false;
                break;
            }
        }
        if (eq)
            return true;
    }
    if (!has_pack)
        return false;
    // Flatten pack_args so explicit specializations like `tuple<>` (0 args) match `pack_arg(0)`.
    std::vector<template_arg_t> fa;
    std::vector<template_arg_t> fb;
    for (const template_arg_t& x : a) {
        if (x.kind == tmpl_arg_kind_t::pack_arg) {
            for (u32 k = 0; k < x.pack_count; ++k)
                fa.push_back(x.pack_items[k]);
        } else {
            fa.push_back(x);
        }
    }
    for (const template_arg_t& x : b) {
        if (x.kind == tmpl_arg_kind_t::pack_arg) {
            for (u32 k = 0; k < x.pack_count; ++k)
                fb.push_back(x.pack_items[k]);
        } else {
            fb.push_back(x);
        }
    }
    if (fa.size() != fb.size())
        return false;
    for (std::size_t i = 0; i < fa.size(); ++i) {
        if (!same_template_arg(ts, fa[i], fb[i]))
            return false;
    }
    return true;
}

// ============================================================================
// Pack Expander (sizeof..., fold expressions, parameter/arg/base/template packs)
// ============================================================================

std::vector<token_t> expand_template_packs(std::span<const token_t>                          src,
                                           std::span<const template_param_t>                 params,
                                           std::span<const template_arg_t>                   args,
                                           sema_t&                                           sema,
                                           std::vector<std::pair<sym_id_t, template_arg_t>>& out_synth_binds) {
    struct pack_info_t {
        sym_id_t              name = sym_invalid;
        std::vector<sym_id_t> elem_syms;
    };

    std::unordered_map<sym_id_t, pack_info_t> packs;
    interner_t&                               in         = sema.interner();
    thread_local u64                          s_pack_uid = 1u;

    for (std::size_t i = 0; i < params.size() && i < args.size(); ++i) {
        if (!params[i].is_pack || params[i].name == sym_invalid)
            continue;
        pack_info_t pi;
        pi.name = params[i].name;
        if (args[i].kind == tmpl_arg_kind_t::pack_arg) {
            pi.elem_syms.reserve(args[i].pack_count);
            for (u32 k = 0; k < args[i].pack_count; ++k) {
                sym_id_t esym = in.intern("__xf_pk_" + std::to_string(s_pack_uid++));
                pi.elem_syms.push_back(esym);
                out_synth_binds.emplace_back(esym, args[i].pack_items[k]);
            }
        } else {
            sym_id_t esym = in.intern("__xf_pk_" + std::to_string(s_pack_uid++));
            pi.elem_syms.push_back(esym);
            out_synth_binds.emplace_back(esym, args[i]);
        }
        packs[pi.name] = std::move(pi);
    }

    if (packs.empty())
        return std::vector<token_t>(src.begin(), src.end());

    // Value parameter pack names discovered in function parameter lists: e.g. `Ts... args` -> `args` maps to `__xf_vp_*`.
    std::unordered_map<sym_id_t, std::vector<sym_id_t>> val_packs;

    // Collect parameter pack names declared in nested `template <...>` headers inside `src`
    // (e.g. `template <class... _Types> using _Apply = __all_overloads<__overload<_Types, _Idx>...>;`).
    // A pattern mentioning both an outer pack (`_Idx`) and an inner pack (`_Types`) must NOT be expanded
    // until the inner template is instantiated with both packs in scope!
    std::unordered_set<sym_id_t> inner_packs;
    for (std::size_t si = 0; si + 2u < src.size(); ++si) {
        if (src[si].kind == tok_kind_t::ident && src[si].sym == sym_kw_template
            && src[si + 1u].kind == tok_kind_t::less) {
            u32 adep = 1u;
            for (std::size_t sj = si + 2u; sj < src.size() && adep > 0u; ++sj) {
                tok_kind_t sk = src[sj].kind;
                if (sk == tok_kind_t::less) ++adep;
                else if (sk == tok_kind_t::greater) --adep;
                else if (sk == tok_kind_t::greater_greater) adep = adep >= 2u ? adep - 2u : 0u;
                else if (adep == 1u && sk == tok_kind_t::ellipsis
                         && sj + 1u < src.size() && src[sj + 1u].kind == tok_kind_t::ident) {
                    if (!packs.contains(src[sj + 1u].sym))
                        inner_packs.insert(src[sj + 1u].sym);
                }
            }
        }
    }

    auto pack_size_of = [&](sym_id_t s) -> i64 {
        auto it = packs.find(s);
        if (it != packs.end())
            return static_cast<i64>(it->second.elem_syms.size());
        auto vit = val_packs.find(s);
        if (vit != val_packs.end())
            return static_cast<i64>(vit->second.size());
        return -1;
    };

    auto substitute_elem = [&](std::span<const token_t> pat, std::size_t idx, std::vector<token_t>& dst) {
        for (std::size_t ti = 0u; ti < pat.size(); ++ti) {
            const token_t& t = pat[ti];
            // Do NOT substitute a pack identifier that is immediately followed by `...` (an inner pack expansion!).
            bool is_inner_exp = (ti + 1u < pat.size() && pat[ti + 1u].kind == tok_kind_t::ellipsis);
            if (!is_inner_exp && t.kind == tok_kind_t::ident) {
                auto pit = packs.find(t.sym);
                if (pit != packs.end() && idx < pit->second.elem_syms.size()) {
                    token_t nt = t;
                    nt.sym     = pit->second.elem_syms[idx];
                    dst.push_back(nt);
                    continue;
                }
                auto vit = val_packs.find(t.sym);
                if (vit != val_packs.end() && idx < vit->second.size()) {
                    token_t nt = t;
                    nt.sym     = vit->second[idx];
                    dst.push_back(nt);
                    continue;
                }
            }
            dst.push_back(t);
        }
    };

    auto find_pack_len_in = [&](std::span<const token_t> pat) -> i64 {
        for (std::size_t ti = 0u; ti < pat.size(); ++ti) {
            const token_t& t = pat[ti];
            if (ti + 1u < pat.size() && pat[ti + 1u].kind == tok_kind_t::ellipsis)
                continue;
            if (t.kind == tok_kind_t::ident) {
                i64 n = pack_size_of(t.sym);
                if (n >= 0)
                    return n;
            }
        }
        return -1;
    };

    // Pass 1: expand `sizeof...(Pack)` and fold expressions `( ... op pack )`, `( pack op ... )`, etc.
    // Pass 2: expand general `pattern...` in comma-separated lists & parameter lists.
    std::vector<token_t> out;
    out.reserve(src.size() + 32u);

    // Scope stack for `val_packs`: nested `{ ... }` (e.g. local `struct Result { Result(Fs... fs) ... };`
    // inside `makeVisitor(Fs... fs)`) must not clobber the enclosing function's parameter pack `fs`!
    std::vector<std::unordered_map<sym_id_t, std::vector<sym_id_t>>> val_pack_stack;

    auto expand_seq = [&](auto&& self, std::span<const token_t> seq, std::vector<token_t>& dst) -> void {
        for (std::size_t i = 0; i < seq.size(); ++i) {
            const token_t& t = seq[i];

            if (t.kind == tok_kind_t::l_brace) {
                val_pack_stack.push_back(val_packs);
                dst.push_back(t);
                continue;
            }
            if (t.kind == tok_kind_t::r_brace) {
                if (!val_pack_stack.empty()) {
                    val_packs = std::move(val_pack_stack.back());
                    val_pack_stack.pop_back();
                }
                dst.push_back(t);
                continue;
            }

            // 1. `sizeof ... ( Pack )`
            if (t.kind == tok_kind_t::ident && t.sym == sym_kw_sizeof
                && i + 4u < seq.size()
                && seq[i + 1u].kind == tok_kind_t::ellipsis
                && seq[i + 2u].kind == tok_kind_t::l_paren
                && seq[i + 3u].kind == tok_kind_t::ident
                && seq[i + 4u].kind == tok_kind_t::r_paren) {
                i64 n = pack_size_of(seq[i + 3u].sym);
                if (n >= 0) {
                    dst.push_back(make_num_tok(static_cast<u64>(n), in, t.offset));
                    i += 4u;
                    continue;
                }
            }

            // 2. Fold expression inside `(...)`:
            //    `(... op pack)`, `(pack op ...)`, `(init op ... op pack)`, `(pack op ... op init)`
            //    Never match a function parameter list or call `f(T*...)` (preceded by a non-keyword identifier)!
            if (t.kind == tok_kind_t::l_paren) {
                bool preceded_by_nonkw_ident = false;
                if (i > 0u && seq[i - 1u].kind == tok_kind_t::ident) {
                    sym_id_t ps = seq[i - 1u].sym;
                    if (ps != sym_kw_return && ps != sym_kw_requires && ps != sym_kw_noexcept
                        && ps != sym_kw_static_assert && ps != sym_kw_sizeof && ps != sym_kw_decltype
                        && ps != sym_kw_throw && ps != sym_kw_case && ps != sym_kw_delete
                        && ps != sym_kw_co_return && ps != sym_kw_co_yield && ps != sym_kw_co_await) {
                        preceded_by_nonkw_ident = true;
                    }
                }
                std::size_t close = preceded_by_nonkw_ident ? seq.size() : find_matching_close(seq, i);
                if (close < seq.size() && close > i + 2u) {
                    // Find top-level `...` inside this `(...)`, ignoring `...` nested inside `<...>` template args
                    // (e.g. `static_assert(__all<!is_array_v<Ts>...>::value)` must NOT match `(lhs > ... > rhs)`!).
                    std::size_t ell_pos = close;
                    u32         dep     = 0u;
                    u32         adep    = 0u;
                    for (std::size_t k = i + 1u; k < close; ++k) {
                        tok_kind_t tk = seq[k].kind;
                        if (is_open_bracket(tk)) ++dep;
                        else if (is_close_bracket(tk) && dep > 0u) --dep;
                        else if (dep == 0u && tk == tok_kind_t::less) ++adep;
                        else if (dep == 0u && tk == tok_kind_t::greater && adep > 0u) --adep;
                        else if (dep == 0u && tk == tok_kind_t::greater_greater && adep > 0u) {
                            adep = adep >= 2u ? adep - 2u : 0u;
                        } else if (dep == 0u && adep == 0u && tk == tok_kind_t::ellipsis) {
                            ell_pos = k;
                            break;
                        }
                    }

                    if (ell_pos < close) {
                        // Case A: Unary left fold: `( ... op expr )`
                        if (ell_pos == i + 1u && ell_pos + 2u < close && is_fold_binop(seq[ell_pos + 1u].kind)) {
                            tok_kind_t               op   = seq[ell_pos + 1u].kind;
                            std::span<const token_t> expr = seq.subspan(ell_pos + 2u, close - (ell_pos + 2u));
                            i64                      n    = find_pack_len_in(expr);
                            if (n >= 0) {
                                dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                if (n == 0) {
                                    if (op == tok_kind_t::amp_amp)
                                        dst.push_back(make_ident_tok(sym_kw_true, t.offset));
                                    else if (op == tok_kind_t::pipe_pipe)
                                        dst.push_back(make_ident_tok(sym_kw_false, t.offset));
                                    else
                                        dst.push_back(make_num_tok(0u, in, t.offset));
                                } else {
                                    // Unary left fold: `(((e0) op (e1)) op ...)`
                                    for (i64 k = 0; k < n; ++k) {
                                        if (k > 0)
                                            dst.push_back(make_punct_tok(op, t.offset));
                                        dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                        std::vector<token_t> elem_toks;
                                        substitute_elem(expr, static_cast<std::size_t>(k), elem_toks);
                                        self(self, elem_toks, dst);
                                        dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                    }
                                }
                                dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                i = close;
                                continue;
                            }
                        }

                        // Case B: Unary right fold: `( expr op ... )`
                        // Reject parameter packs like `(const T&...)` where `&` is a reference declarator on a type pack!
                        if (ell_pos == close - 1u && ell_pos >= i + 3u && is_fold_binop(seq[ell_pos - 1u].kind)) {
                            tok_kind_t               op   = seq[ell_pos - 1u].kind;
                            std::span<const token_t> expr = seq.subspan(i + 1u, ell_pos - 1u - (i + 1u));
                            bool is_param_pack_ref = (op == tok_kind_t::amp || op == tok_kind_t::amp_amp)
                                && !expr.empty()
                                && ((expr[0].kind == tok_kind_t::ident
                                     && (expr[0].sym == sym_kw_const || expr[0].sym == sym_kw_volatile
                                         || expr[0].sym == sym_kw_typename || expr[0].sym == sym_kw_struct
                                         || expr[0].sym == sym_kw_class))
                                    || (expr.back().kind == tok_kind_t::ident && packs.contains(expr.back().sym)));
                            i64                      n    = is_param_pack_ref ? -1 : find_pack_len_in(expr);
                            if (n >= 0) {
                                dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                if (n == 0) {
                                    if (op == tok_kind_t::amp_amp)
                                        dst.push_back(make_ident_tok(sym_kw_true, t.offset));
                                    else if (op == tok_kind_t::pipe_pipe)
                                        dst.push_back(make_ident_tok(sym_kw_false, t.offset));
                                    else
                                        dst.push_back(make_num_tok(0u, in, t.offset));
                                } else {
                                    // Unary right fold: `(e0 op (e1 op (... op e_{n-1})))`
                                    for (i64 k = 0; k < n; ++k) {
                                        if (k > 0) {
                                            dst.push_back(make_punct_tok(op, t.offset));
                                            dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                        }
                                        dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                        std::vector<token_t> elem_toks;
                                        substitute_elem(expr, static_cast<std::size_t>(k), elem_toks);
                                        self(self, elem_toks, dst);
                                        dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                    }
                                    for (i64 k = 1; k < n; ++k)
                                        dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                }
                                dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                i = close;
                                continue;
                            }
                        }

                        // Case C: Binary fold: `( lhs op ... op rhs )`
                        if (ell_pos > i + 2u && ell_pos + 2u < close
                            && is_fold_binop(seq[ell_pos - 1u].kind)
                            && seq[ell_pos + 1u].kind == seq[ell_pos - 1u].kind) {
                            tok_kind_t               op  = seq[ell_pos - 1u].kind;
                            std::span<const token_t> lhs = seq.subspan(i + 1u, ell_pos - 1u - (i + 1u));
                            std::span<const token_t> rhs = seq.subspan(ell_pos + 2u, close - (ell_pos + 2u));
                            i64                      nl  = find_pack_len_in(lhs);
                            i64                      nr  = find_pack_len_in(rhs);

                            if (nr >= 0 && nl < 0) {
                                // Binary left fold: `(((init op e0) op e1) ...)`
                                dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                self(self, lhs, dst);
                                for (i64 k = 0; k < nr; ++k) {
                                    dst.push_back(make_punct_tok(op, t.offset));
                                    dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                    std::vector<token_t> elem_toks;
                                    substitute_elem(rhs, static_cast<std::size_t>(k), elem_toks);
                                    self(self, elem_toks, dst);
                                    dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                }
                                dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                i = close;
                                continue;
                            }
                            if (nl >= 0 && nr < 0) {
                                // Binary right fold: `(e0 op (e1 op (... op init)))`
                                dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                for (i64 k = 0; k < nl; ++k) {
                                    dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                    std::vector<token_t> elem_toks;
                                    substitute_elem(lhs, static_cast<std::size_t>(k), elem_toks);
                                    self(self, elem_toks, dst);
                                    dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                    dst.push_back(make_punct_tok(op, t.offset));
                                    dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                }
                                self(self, rhs, dst);
                                for (i64 k = 0; k < nl; ++k)
                                    dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                i = close;
                                continue;
                            }
                        }
                    }
                }
            }

            // 3. Pattern pack expansion `...`: walk back in `dst` to start of current list item!
            if (t.kind == tok_kind_t::ellipsis) {
                // Check if this is a function parameter pack: `Ts... pname` (ellipsis followed by ident before `,`/`)`).
                sym_id_t param_pack_name = sym_invalid;
                if (i + 1u < seq.size() && seq[i + 1u].kind == tok_kind_t::ident
                    && (i + 2u == seq.size()
                        || seq[i + 2u].kind == tok_kind_t::comma
                        || seq[i + 2u].kind == tok_kind_t::r_paren)) {
                    param_pack_name = seq[i + 1u].sym;
                }

                // Walk backward in `dst` to the opening delimiter `(`, `<`, `{`, `:`, `,`, or `;` at depth 0.
                std::size_t pat_start = dst.size();
                u32         dep       = 0u;
                while (pat_start > 0u) {
                    tok_kind_t pk = dst[pat_start - 1u].kind;
                    if (is_close_bracket(pk) || pk == tok_kind_t::greater) {
                        ++dep;
                    } else if (pk == tok_kind_t::greater_greater) {
                        dep += 2u;
                    } else if (is_open_bracket(pk)) {
                        if (dep == 0u)
                            break;
                        --dep;
                    } else if (pk == tok_kind_t::less) {
                        if (dep == 0u)
                            break;
                        --dep;
                    } else if (dep == 0u && (pk == tok_kind_t::comma || pk == tok_kind_t::semi
                                             || pk == tok_kind_t::colon)) {
                        break;
                    } else if (dep == 0u && pk == tok_kind_t::ident && dst[pat_start - 1u].sym == sym_kw_using) {
                        // C++17 pack expansion in using-declarations (`void f() {} using Base::operator()...;`):
                        // include `using` and stop so we don't walk back into a preceding `}` body!
                        --pat_start;
                        break;
                    }
                    --pat_start;
                }

                std::vector<token_t> pat(dst.begin() + static_cast<std::ptrdiff_t>(pat_start), dst.end());
                bool                 has_inner_pack = false;
                if (!inner_packs.empty()) {
                    for (const token_t& pt : pat) {
                        if (pt.kind == tok_kind_t::ident && inner_packs.contains(pt.sym)) {
                            has_inner_pack = true;
                            break;
                        }
                    }
                }
                i64                  n = has_inner_pack ? -1 : find_pack_len_in(pat);
                if (n >= 0) {
                    dst.resize(pat_start);
                    if (param_pack_name != sym_invalid) {
                        std::vector<sym_id_t> vnames;
                        vnames.reserve(static_cast<std::size_t>(n));
                        for (i64 k = 0; k < n; ++k) {
                            if (k > 0)
                                dst.push_back(make_punct_tok(tok_kind_t::comma, t.offset));
                            substitute_elem(pat, static_cast<std::size_t>(k), dst);
                            sym_id_t vn = in.intern("__xf_vp_" + std::to_string(s_pack_uid++));
                            vnames.push_back(vn);
                            dst.push_back(make_ident_tok(vn, seq[i + 1u].offset));
                        }
                        val_packs[param_pack_name] = std::move(vnames);
                        ++i; // consume param_pack_name
                    } else {
                        // C++17 pack expansion in using-declarations (`using _Bases::operator()...;`) separates with `;`!
                        tok_kind_t sep_k = (!pat.empty() && pat[0].kind == tok_kind_t::ident
                                            && pat[0].sym == sym_kw_using)
                                               ? tok_kind_t::semi
                                               : tok_kind_t::comma;
                        for (i64 k = 0; k < n; ++k) {
                            if (k > 0)
                                dst.push_back(make_punct_tok(sep_k, t.offset));
                            substitute_elem(pat, static_cast<std::size_t>(k), dst);
                        }
                    }

                    // If pack expanded to 0 items, clean up dangling comma before or after!
                    if (n == 0) {
                        if (!dst.empty() && dst.back().kind == tok_kind_t::comma) {
                            dst.pop_back();
                        } else if (i + 1u < seq.size() && seq[i + 1u].kind == tok_kind_t::comma) {
                            ++i;
                        }
                    }
                    continue;
                }
            }

            dst.push_back(t);
        }
    };

    expand_seq(expand_seq, src, out);
    relink_brackets(out);

    return out;
}

// ============================================================================
// Constraint Normalization & Subsumption (C++20 [temp.constr.order])
// ============================================================================

namespace {

u64 hash_tok_slice(std::span<const token_t> toks) noexcept {
    u64 h = 0xcbf29ce484222325ull;
    for (const token_t& t : toks) {
        h ^= static_cast<u64>(t.kind) | (static_cast<u64>(t.sym) << 16);
        h *= 0x100000001b3ull;
    }
    return h;
}

std::span<const token_t> trim_outer_parens(std::span<const token_t> toks) noexcept {
    while (toks.size() >= 2u && toks.front().kind == tok_kind_t::l_paren
           && find_matching_close(toks, 0u) == toks.size() - 1u) {
        toks = toks.subspan(1u, toks.size() - 2u);
    }
    return toks;
}

} // namespace

constraint_dnf_t normalize_constraint(std::span<const token_t> toks,
                                      const sema_t&            sema,
                                      u32                      depth,
                                      ns_decl_t*               lookup_ns) {
    constraint_dnf_t res;
    if (toks.empty() || depth > 16u)
        return res;

    toks = trim_outer_parens(toks);
    if (toks.empty())
        return res;

    // Split on top-level `||` first (lowest precedence).
    {
        u32 paren = 0u, angle = 0u;
        for (std::size_t i = 0; i < toks.size(); ++i) {
            tok_kind_t k = toks[i].kind;
            if (is_open_bracket(k)) ++paren;
            else if (is_close_bracket(k) && paren > 0u) --paren;
            else if (paren == 0u && k == tok_kind_t::less) ++angle;
            else if (paren == 0u && k == tok_kind_t::greater && angle > 0u) --angle;
            else if (paren == 0u && angle == 0u && k == tok_kind_t::pipe_pipe) {
                constraint_dnf_t lhs = normalize_constraint(toks.subspan(0u, i), sema, depth + 1u, lookup_ns);
                constraint_dnf_t rhs = normalize_constraint(toks.subspan(i + 1u), sema, depth + 1u, lookup_ns);
                res.clauses          = std::move(lhs.clauses);
                for (auto& c : rhs.clauses)
                    res.clauses.push_back(std::move(c));
                return res;
            }
        }
    }

    // Split on top-level `&&` next.
    {
        u32 paren = 0u, angle = 0u;
        for (std::size_t i = 0; i < toks.size(); ++i) {
            tok_kind_t k = toks[i].kind;
            if (is_open_bracket(k)) ++paren;
            else if (is_close_bracket(k) && paren > 0u) --paren;
            else if (paren == 0u && k == tok_kind_t::less) ++angle;
            else if (paren == 0u && k == tok_kind_t::greater && angle > 0u) --angle;
            else if (paren == 0u && angle == 0u && k == tok_kind_t::amp_amp) {
                constraint_dnf_t lhs = normalize_constraint(toks.subspan(0u, i), sema, depth + 1u, lookup_ns);
                constraint_dnf_t rhs = normalize_constraint(toks.subspan(i + 1u), sema, depth + 1u, lookup_ns);
                // Distribute conjunction over DNF clauses.
                for (const auto& lc : lhs.clauses) {
                    for (const auto& rc : rhs.clauses) {
                        constraint_conj_t comb = lc;
                        comb.atoms.insert(comb.atoms.end(), rc.atoms.begin(), rc.atoms.end());
                        res.clauses.push_back(std::move(comb));
                    }
                }
                return res;
            }
        }
    }

    // Check if this atomic expression is a named concept `[ns::...]Concept<Args...>` — if so, expand recursively!
    {
        std::size_t ci      = 0u;
        ns_decl_t*  base_ns = lookup_ns != nullptr ? lookup_ns : sema.current_ns();
        ns_decl_t*  qns     = nullptr;
        bool        is_qual = false;
        if (ci < toks.size() && toks[ci].kind == tok_kind_t::colon_colon) {
            ns_decl_t* g = base_ns;
            while (g != nullptr && g->parent != nullptr)
                g = g->parent;
            qns     = g;
            is_qual = true;
            ++ci;
        }
        while (ci + 1u < toks.size() && toks[ci].kind == tok_kind_t::ident
               && toks[ci + 1u].kind == tok_kind_t::colon_colon) {
            sym_id_t   seg = toks[ci].sym;
            ns_decl_t* nxt = nullptr;
            if (is_qual) {
                nxt = qns != nullptr ? sema.lookup_sub_namespace(qns, seg) : nullptr;
            } else {
                for (ns_decl_t* ns = base_ns; ns != nullptr && nxt == nullptr; ns = ns->parent)
                    nxt = sema.lookup_sub_namespace(ns, seg);
            }
            if (nxt == nullptr)
                break;
            qns     = nxt;
            is_qual = true;
            ci += 2u;
        }
        if (ci < toks.size() && toks[ci].kind == tok_kind_t::ident) {
            template_decl_t* cd = nullptr;
            if (is_qual && qns != nullptr) {
                cd = sema.lookup_template_in_namespace(qns, toks[ci].sym, true);
            } else if (!is_qual) {
                for (ns_decl_t* ns = base_ns; ns != nullptr && cd == nullptr; ns = ns->parent)
                    cd = sema.lookup_template_in_namespace(ns, toks[ci].sym, true);
                if (cd == nullptr)
                    cd = sema.lookup_template(toks[ci].sym);
            }
            if (cd != nullptr && cd->kind == tmpl_kind_t::concept_decl
                && cd->tok_base != nullptr && cd->decl_tok_end > cd->decl_tok_start) {
                std::span<const token_t> body(cd->tok_base + cd->decl_tok_start,
                                              cd->decl_tok_end - cd->decl_tok_start);
                constraint_dnf_t sub = normalize_constraint(body, sema, depth + 1u, cd->parent_ns);
                if (!sub.clauses.empty()) {
                    // Attach the concept's own pointer identity to every clause so identical concepts match directly!
                    constraint_atom_t self_atom;
                    self_atom.tok_base = toks.data();
                    self_atom.identity = hash_u64(reinterpret_cast<u64>(cd));
                    for (auto& cl : sub.clauses)
                        cl.atoms.push_back(self_atom);
                    return sub;
                }
            }
        }
    }

    constraint_atom_t atom;
    atom.tok_base  = toks.data();
    atom.tok_start = 0u;
    atom.tok_end   = static_cast<u32>(toks.size());
    atom.identity  = hash_tok_slice(toks);

    constraint_conj_t conj;
    conj.atoms.push_back(atom);
    res.clauses.push_back(std::move(conj));

    return res;
}

bool constraint_subsumes(const constraint_dnf_t& a, const constraint_dnf_t& b) noexcept {
    if (b.clauses.empty())
        return true;  // everything subsumes unconstrained
    if (a.clauses.empty())
        return false; // unconstrained never subsumes constrained

    // A subsumes B iff for every clause Ci in A, there exists a clause Dj in B such that Dj ⊆ Ci.
    for (const auto& ci : a.clauses) {
        bool covered = false;
        for (const auto& dj : b.clauses) {
            bool all_in_ci = true;
            for (const auto& ba : dj.atoms) {
                bool found = false;
                for (const auto& aa : ci.atoms) {
                    if (aa.identity == ba.identity) {
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    all_in_ci = false;
                    break;
                }
            }
            if (all_in_ci) {
                covered = true;
                break;
            }
        }
        if (!covered)
            return false;
    }

    return true;
}

// ============================================================================
// Parser Template Parsing & Token-Replay Instantiation Engine
// ============================================================================

bool parser_t::match_template_gt() noexcept {
    if (m_pending_gt > 0u) {
        --m_pending_gt;
        return true;
    }
    if (kind() == tok_kind_t::greater) {
        advance();
        return true;
    }
    if (kind() == tok_kind_t::greater_greater) {
        advance();
        ++m_pending_gt;
        return true;
    }
    return false;
}

bool parser_t::expect_template_gt(std::string_view what) {
    if (match_template_gt())
        return true;
    m_sema.error(span_t{cur().offset, cur().offset + cur().len}, "expected " + std::string(what));
    return false;
}

void parser_t::skip_template_angle_bracket() noexcept {
    if (kind() != tok_kind_t::less)
        return;
    advance();
    u32 angle = 1u;
    while (!at_eof() && angle > 0u) {
        if (is_open_bracket(kind())) {
            skip_balanced();
            continue;
        }
        if (kind() == tok_kind_t::less) {
            ++angle;
            advance();
        } else if (kind() == tok_kind_t::greater) {
            --angle;
            advance();
        } else if (kind() == tok_kind_t::greater_greater) {
            if (angle <= 2u) {
                u32 rem = 2u - angle;
                angle   = 0u;
                advance();
                m_pending_gt += rem;
            } else {
                angle -= 2u;
                advance();
            }
        } else {
            advance();
        }
    }
}

bool parser_t::parse_template_param_list(std::vector<template_param_t>& out_params) {
    if (!expect(tok_kind_t::less, "'<'"))
        return false;

    u32 idx = 0u;
    while (!at_eof() && !match_template_gt()) {
        template_param_t tp;
        tp.index = idx++;

        // 1. Nested template-template parameter: `template <...> class/typename [...] Name [= Default]`
        if (at_sym(sym_kw_template)) {
            tp.kind           = tmpl_param_kind_t::template_param;
            tp.type_tok_start = static_cast<u32>(m_pos);
            advance();
            if (kind() == tok_kind_t::less)
                skip_template_angle_bracket();
            if (at_sym(sym_kw_class) || at_sym(sym_kw_typename))
                advance();
            tp.type_tok_end = static_cast<u32>(m_pos);
            if (match(tok_kind_t::ellipsis))
                tp.is_pack = true;
            if (kind() == tok_kind_t::ident) {
                tp.name = cur().sym;
                advance();
            }
        }
        // 2. Unconstrained type parameter: `typename/class [...] Name [= Default]`
        //    Note: `typename _Cp::__storage_type = 0` is a NON-TYPE template parameter with a dependent type!
        else if (at_sym(sym_kw_class)
                 || (at_sym(sym_kw_typename)
                     && !(peek().kind == tok_kind_t::colon_colon
                          || (peek().kind == tok_kind_t::ident
                              && (peek(2u).kind == tok_kind_t::colon_colon || peek(2u).kind == tok_kind_t::less))))) {
            tp.kind = tmpl_param_kind_t::type_param;
            advance();
            if (match(tok_kind_t::ellipsis))
                tp.is_pack = true;
            if (kind() == tok_kind_t::ident) {
                tp.name = cur().sym;
                advance();
            }
        }
        // 3. Constrained type parameter (`Concept [...] Name` or `Concept<Args> [...] Name`) OR non-type parameter (`int N`, `auto V`, `T... Vs`).
        else {
            bool        is_constrained_tp = false;
            std::size_t saved             = m_pos;
            if (kind() == tok_kind_t::ident || kind() == tok_kind_t::colon_colon) {
                // Pure non-instantiating namespace-only lookup for concept name.
                ns_decl_t* cur_ns = match(tok_kind_t::colon_colon) ? m_sema.tu().global_ns : nullptr;
                while (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon) {
                    sym_id_t seg = cur().sym;
                    ns_decl_t* next = nullptr;
                    if (cur_ns != nullptr) {
                        next = m_sema.lookup_sub_namespace(cur_ns, seg);
                    } else {
                        for (ns_decl_t* ns = m_sema.current_ns(); ns != nullptr && next == nullptr; ns = ns->parent)
                            next = m_sema.lookup_sub_namespace(ns, seg);
                    }
                    if (next == nullptr)
                        break;
                    cur_ns = next;
                    advance();
                    advance();
                }
                if (kind() == tok_kind_t::ident) {
                    template_decl_t* cd = cur_ns != nullptr
                                              ? m_sema.lookup_template_in_namespace(cur_ns, cur().sym, true)
                                              : m_sema.lookup_template(cur().sym);
                    if (cd != nullptr && cd->kind == tmpl_kind_t::concept_decl)
                        is_constrained_tp = true;
                }
                m_pos = saved;
            }

            if (is_constrained_tp) {
                tp.kind                 = tmpl_param_kind_t::type_param;
                tp.has_constraint       = true;
                tp.constraint_tok_start = static_cast<u32>(m_pos);
                qual_scope_t qs;
                try_parse_qualified_scope(qs);
                advance(); // concept name
                if (kind() == tok_kind_t::less)
                    skip_template_angle_bracket();
                tp.constraint_tok_end = static_cast<u32>(m_pos);

                if (match(tok_kind_t::ellipsis))
                    tp.is_pack = true;
                if (kind() == tok_kind_t::ident) {
                    tp.name = cur().sym;
                    advance();
                }
            } else {
                // Non-type template parameter (`int N`, `size_t... Ns`, `auto V`, `const T* P`).
                tp.kind           = tmpl_param_kind_t::nontype_param;
                tp.type_tok_start = static_cast<u32>(m_pos);

                // Scan until `,`, `>`, `>>`, or `=` at depth 0, remembering last identifier as param name!
                u32         angle = 0u;
                std::size_t end_p = m_pos;
                while (!at_eof()) {
                    tok_kind_t k = kind();
                    if (is_open_bracket(k)) {
                        skip_balanced();
                        end_p = m_pos;
                        continue;
                    }
                    if (k == tok_kind_t::less) {
                        bool is_rel_lt = (m_pos > tp.type_tok_start
                                          && (m_toks[m_pos - 1u].kind == tok_kind_t::pp_number
                                              || m_toks[m_pos - 1u].kind == tok_kind_t::char_lit
                                              || m_toks[m_pos - 1u].kind == tok_kind_t::r_paren
                                              || m_toks[m_pos - 1u].kind == tok_kind_t::r_bracket
                                              || (m_toks[m_pos - 1u].kind == tok_kind_t::ident
                                                  && (m_toks[m_pos - 1u].sym == sym_kw_true
                                                      || m_toks[m_pos - 1u].sym == sym_kw_false))));
                        if (!is_rel_lt)
                            ++angle;
                        advance();
                        end_p = m_pos;
                        continue;
                    }
                    if (angle > 0u && k == tok_kind_t::greater) {
                        --angle;
                        advance();
                        end_p = m_pos;
                        continue;
                    }
                    if (angle > 0u && k == tok_kind_t::greater_greater) {
                        if (angle >= 2u) {
                            angle -= 2u;
                            advance();
                            end_p = m_pos;
                            continue;
                        }
                        break;
                    }
                    if (angle == 0u && (k == tok_kind_t::comma || k == tok_kind_t::greater
                                        || k == tok_kind_t::greater_greater || k == tok_kind_t::eq)) {
                        break;
                    }
                    advance();
                    end_p = m_pos;
                }

                // Extract parameter name and optional `...` from tail of `[type_tok_start, end_p)`.
                // Do NOT strip a qualified nested type name (`typename _Cp::__storage_type = 0`) as a param name!
                std::size_t ty_end = end_p;
                if (ty_end > tp.type_tok_start && m_toks[ty_end - 1u].kind == tok_kind_t::ident
                    && !(ty_end >= tp.type_tok_start + 2u && m_toks[ty_end - 2u].kind == tok_kind_t::colon_colon)) {
                    sym_id_t cand = m_toks[ty_end - 1u].sym;
                    if (known_name_class(cand) == nc_ident && !m_sema.is_type_name(cand)) {
                        tp.name = cand;
                        --ty_end;
                    }
                }
                if (ty_end > tp.type_tok_start && m_toks[ty_end - 1u].kind == tok_kind_t::ellipsis) {
                    tp.is_pack = true;
                    --ty_end;
                }
                // Function-pointer / member-pointer NTTP declarator: `bool (*IsExp)(TokenKind)`.
                if (tp.name == sym_invalid && ty_end > tp.type_tok_start
                    && m_toks[ty_end - 1u].kind == tok_kind_t::r_paren) {
                    std::size_t rp_params = ty_end - 1u;
                    std::size_t lp_params = rp_params;
                    u32         pd        = 1u;
                    while (lp_params > tp.type_tok_start && pd > 0u) {
                        --lp_params;
                        if (m_toks[lp_params].kind == tok_kind_t::r_paren) ++pd;
                        else if (m_toks[lp_params].kind == tok_kind_t::l_paren) --pd;
                    }
                    if (lp_params > tp.type_tok_start && m_toks[lp_params - 1u].kind == tok_kind_t::r_paren) {
                        std::size_t rp_ptr = lp_params - 1u;
                        std::size_t lp_ptr = rp_ptr;
                        u32         qd     = 1u;
                        while (lp_ptr > tp.type_tok_start && qd > 0u) {
                            --lp_ptr;
                            if (m_toks[lp_ptr].kind == tok_kind_t::r_paren) ++qd;
                            else if (m_toks[lp_ptr].kind == tok_kind_t::l_paren) --qd;
                        }
                        if (rp_ptr >= lp_ptr + 3u && m_toks[rp_ptr - 1u].kind == tok_kind_t::ident
                            && m_toks[rp_ptr - 2u].kind == tok_kind_t::star) {
                            tp.name = m_toks[rp_ptr - 1u].sym;
                        }
                    } else if (lp_params > tp.type_tok_start
                               && m_toks[lp_params - 1u].kind == tok_kind_t::ident) {
                        // Function-type NTTP without `(*)` (e.g. `template<double Func(double, double)>`).
                        tp.name = m_toks[lp_params - 1u].sym;
                    }
                }
                tp.type_tok_end = static_cast<u32>(ty_end);
            }
        }

        // Optional default template argument `= ...`
        bool closed_by_gg = false;
        if (match(tok_kind_t::eq)) {
            tp.has_default       = true;
            tp.default_tok_start = static_cast<u32>(m_pos);
            u32 angle            = 0u;
            while (!at_eof()) {
                tok_kind_t k = kind();
                if (is_open_bracket(k)) {
                    skip_balanced();
                    continue;
                }
                if (k == tok_kind_t::less) {
                    bool is_rel_lt = (m_pos > tp.default_tok_start
                                      && (m_toks[m_pos - 1u].kind == tok_kind_t::pp_number
                                          || m_toks[m_pos - 1u].kind == tok_kind_t::char_lit
                                          || m_toks[m_pos - 1u].kind == tok_kind_t::r_paren
                                          || m_toks[m_pos - 1u].kind == tok_kind_t::r_bracket
                                          || (m_toks[m_pos - 1u].kind == tok_kind_t::ident
                                              && (m_toks[m_pos - 1u].sym == sym_kw_true
                                                  || m_toks[m_pos - 1u].sym == sym_kw_false))));
                    if (!is_rel_lt)
                        ++angle;
                    advance();
                    continue;
                }
                if (angle > 0u && k == tok_kind_t::greater) {
                    --angle;
                    advance();
                    continue;
                }
                if (angle > 0u && k == tok_kind_t::greater_greater) {
                    if (angle >= 2u) {
                        angle -= 2u;
                        advance();
                        continue;
                    }
                    // angle == 1: consumes one `>` for inner `<`, and the second `>` closes outer template param list!
                    closed_by_gg = true;
                    break;
                }
                if (angle == 0u && (k == tok_kind_t::comma || k == tok_kind_t::greater
                                    || k == tok_kind_t::greater_greater)) {
                    break;
                }
                advance();
            }
            tp.default_tok_end = static_cast<u32>(m_pos);
        }

        out_params.push_back(tp);

        if (closed_by_gg) {
            advance(); // consume both `>`s of `>>` cleanly (inner arg list + outer param list)!
            break;
        }
        if (match(tok_kind_t::comma))
            continue;
        if (match_template_gt())
            break;
        break;
    }

    return true;
}

bool parser_t::parse_template_arg_list(std::vector<template_arg_t>& out_args) {
    if (!match(tok_kind_t::less))
        return false;

    bool prev_stop = m_stop_at_gt;
    m_stop_at_gt   = true;

    while (!at_eof() && !match_template_gt()) {
        // Fast path for simple type arguments (`T`, `const T`, `T*`, `T&`, `T&&`, `const T&`, `const T*`)
        // followed immediately by `,` / `>` / `>>`, bypassing lookahead scans, parse_tx_t, and parse_decl_specs!
        if (m_pending_gt == 0u && kind() == tok_kind_t::ident) {
            bool        is_const = false;
            std::size_t idx      = m_pos;
            if (cur().sym == sym_kw_const && idx + 1u < m_toks.size()
                && m_toks[idx + 1u].kind == tok_kind_t::ident) {
                is_const = true;
                ++idx;
            }
            tok_kind_t  nk      = (idx + 1u < m_toks.size()) ? m_toks[idx + 1u].kind : tok_kind_t::eof;
            u8          ptr_op  = 0u; // 1 = '*', 2 = '&', 3 = '&&'
            std::size_t end_idx = idx + 1u;
            if (nk == tok_kind_t::star || nk == tok_kind_t::amp || nk == tok_kind_t::amp_amp) {
                tok_kind_t nk2 = (idx + 2u < m_toks.size()) ? m_toks[idx + 2u].kind : tok_kind_t::eof;
                if (nk2 == tok_kind_t::comma || nk2 == tok_kind_t::greater || nk2 == tok_kind_t::greater_greater) {
                    ptr_op  = (nk == tok_kind_t::star) ? 1u : (nk == tok_kind_t::amp ? 2u : 3u);
                    end_idx = idx + 2u;
                    nk      = nk2;
                }
            }
            if (nk == tok_kind_t::comma || nk == tok_kind_t::greater || nk == tok_kind_t::greater_greater) {
                sym_id_t s       = m_toks[idx].sym;
                type_t*  fast_ty = nullptr;
                switch (s) {
                case sym_kw_void:     fast_ty = m_sema.types().void_ty(); break;
                case sym_kw_bool:     fast_ty = m_sema.types().bool_ty(); break;
                case sym_kw_char:     fast_ty = m_sema.types().char_ty(); break;
                case sym_kw_wchar_t:  fast_ty = m_sema.types().wchar_ty(); break;
                case sym_kw_char8_t:  fast_ty = m_sema.types().char8_ty(); break;
                case sym_kw_char16_t: fast_ty = m_sema.types().char16_ty(); break;
                case sym_kw_char32_t: fast_ty = m_sema.types().char32_ty(); break;
                case sym_kw_short:    fast_ty = m_sema.types().short_ty(); break;
                case sym_kw_int:      fast_ty = m_sema.types().int_ty(); break;
                case sym_kw_long:     fast_ty = m_sema.types().long_ty(); break;
                case sym_kw_signed:   fast_ty = m_sema.types().int_ty(); break;
                case sym_kw_unsigned: fast_ty = m_sema.types().uint_ty(); break;
                case sym_kw_float:    fast_ty = m_sema.types().float_ty(); break;
                case sym_kw_double:   fast_ty = m_sema.types().double_ty(); break;
                default:
                    if (m_sema.kw_flags(s) == 0u
                        && (is_const || ptr_op != 0u || !m_sema.maybe_template_name(s))
                        && !m_sema.is_local_value_name(s)) {
                        if (decl_t* td = m_sema.lookup_type(s);
                            td != nullptr && td->type != nullptr && !td->type->is_error()) {
                            fast_ty = td->type;
                        }
                    }
                    break;
                }
                if (fast_ty != nullptr) {
                    if ((is_const && (fast_ty->is_array() || fast_ty->is_func()))
                        || (ptr_op >= 2u && fast_ty->non_ref()->is_void())
                        || (ptr_op == 1u && fast_ty->is_reference())) {
                        fast_ty = nullptr;
                    }
                }
                if (fast_ty != nullptr) {
                    if (is_const && !fast_ty->is_reference())
                        fast_ty = m_sema.types().qual_of(fast_ty, qual_const);
                    if (ptr_op == 1u)
                        fast_ty = m_sema.types().ptr_of(fast_ty);
                    else if (ptr_op == 2u)
                        fast_ty = m_sema.types().lref_of(fast_ty);
                    else if (ptr_op == 3u)
                        fast_ty = m_sema.types().rref_of(fast_ty);
                    m_pos = end_idx;
                    template_arg_t a;
                    a.kind = tmpl_arg_kind_t::type_arg;
                    a.type = fast_ty;
                    out_args.push_back(a);
                    if (m_pending_gt == 0u && match(tok_kind_t::comma))
                        continue;
                    expect_template_gt("'>'");
                    break;
                }
            }
        }

        // Check if this argument is a template-template argument (plain `[::][ns::]*name` followed by `,` or `>`).
        // Zero-instantiation lookahead first so nested template-ids aren't parsed & instantiated twice (O(2^d) -> O(d))!
        bool could_be_tt_arg = false;
        {
            std::size_t sc = m_pos;
            if (sc < m_toks.size() && m_toks[sc].kind == tok_kind_t::colon_colon)
                ++sc;
            while (sc + 1u < m_toks.size() && m_toks[sc].kind == tok_kind_t::ident
                   && m_toks[sc + 1u].kind == tok_kind_t::colon_colon) {
                sc += 2u;
            }
            if (sc < m_toks.size() && m_toks[sc].kind == tok_kind_t::ident
                && m_sema.maybe_template_name(m_toks[sc].sym)) {
                tok_kind_t nk = (sc + 1u < m_toks.size()) ? m_toks[sc + 1u].kind : tok_kind_t::eof;
                could_be_tt_arg = (nk == tok_kind_t::comma || nk == tok_kind_t::greater
                                   || nk == tok_kind_t::greater_greater);
            }
        }
        if (could_be_tt_arg) {
            parse_tx_t tx(*this);
            qual_scope_t qs;
            bool         has_q = try_parse_qualified_scope(qs);
            if (kind() == tok_kind_t::ident) {
                // Inside a class/local scope, an injected-class-name (`tuple` inside `class tuple<Ts...>`)
                // or a local/member type alias (`basic_string::iterator` shadowing `std::iterator`)
                // refers to a TYPE argument, NOT a template-template argument!
                bool shadowed_by_type = false;
                if (!has_q) {
                    for (record_decl_t* cc = m_sema.current_class(); cc != nullptr; cc = cc->parent_rec) {
                        if (cc->name == cur().sym) {
                            shadowed_by_type = true;
                            break;
                        }
                    }
                    if (!shadowed_by_type) {
                        if (decl_t* td_tag = m_sema.lookup_tag(cur().sym);
                            td_tag != nullptr && td_tag->kind == decl_kind_t::record_decl) {
                            shadowed_by_type = true;
                        } else if (decl_t* d = m_sema.lookup_unqualified(cur().sym)) {
                            if (d->kind == decl_kind_t::typedef_decl || d->kind == decl_kind_t::record_decl
                                || d->kind == decl_kind_t::enum_decl) {
                                shadowed_by_type = true;
                            }
                        }
                    }
                }
                template_decl_t* td = shadowed_by_type
                                          ? nullptr
                                          : (has_q
                                                 ? (qs.rec ? m_sema.lookup_template_in_record(qs.rec, cur().sym)
                                                           : m_sema.lookup_template_in_namespace(qs.ns, cur().sym, true))
                                                 : m_sema.lookup_template(cur().sym));
                if (td != nullptr && (td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)
                    && (peek().kind == tok_kind_t::comma || peek().kind == tok_kind_t::greater
                        || peek().kind == tok_kind_t::greater_greater)) {
                    advance();
                    tx.commit();
                    while (td->alias_target != nullptr)
                        td = td->alias_target;
                    template_arg_t a;
                    a.kind = tmpl_arg_kind_t::template_arg;
                    a.tmpl = td;
                    out_args.push_back(a);
                    if (m_pending_gt == 0u && match(tok_kind_t::comma))
                        continue;
                    expect_template_gt("'>'");
                    break;
                }
            }
        }

        // Try parsing as a type-id first (C++ disambiguation rule: if it can be a type-id, it IS a type-id!).
        // Zero-instantiation lookahead: skip speculative type-id parse when the argument clearly ends in
        // `::value` or contains a top-level expression operator (`+`, `-`, `==`, `&&`, `||`, `?`, etc.)!
        bool looks_like_expr = false;
        {
            u32         pdep = 0u;
            u32         adep = 0u;
            std::size_t k    = m_pos;
            for (; k < m_toks.size(); ++k) {
                tok_kind_t tk = m_toks[k].kind;
                if (tk == tok_kind_t::eof)
                    break;
                if (is_open_bracket(tk)) { ++pdep; continue; }
                if (is_close_bracket(tk)) { if (pdep == 0u) break; --pdep; continue; }
                if (pdep == 0u) {
                    if (tk == tok_kind_t::less) { ++adep; continue; }
                    if (tk == tok_kind_t::greater) { if (adep == 0u) break; --adep; continue; }
                    if (tk == tok_kind_t::greater_greater) { if (adep < 2u) break; adep -= 2u; continue; }
                    if (adep == 0u && tk == tok_kind_t::comma)
                        break;
                    if (adep == 0u
                        && (tk == tok_kind_t::plus || tk == tok_kind_t::minus || tk == tok_kind_t::slash
                            || tk == tok_kind_t::percent || tk == tok_kind_t::eq_eq || tk == tok_kind_t::bang_eq
                            || tk == tok_kind_t::less_eq || tk == tok_kind_t::greater_eq || tk == tok_kind_t::bang
                            || tk == tok_kind_t::tilde || tk == tok_kind_t::question || tk == tok_kind_t::pipe
                            || tk == tok_kind_t::pipe_pipe || tk == tok_kind_t::caret || tk == tok_kind_t::less_less)) {
                        looks_like_expr = true;
                        break;
                    }
                }
            }
            if (!looks_like_expr && adep == 0u && k >= m_pos + 2u && m_toks[k - 2u].kind == tok_kind_t::colon_colon
                && m_toks[k - 1u].kind == tok_kind_t::ident) {
                sym_id_t tsym = m_toks[k - 1u].sym;
                if (tsym == m_syms.s_value || m_sema.interner().view(tsym) == "npos")
                    looks_like_expr = true;
            }
            // C++20 concept-id template argument (e.g. `__iterator<__simple_view<_View>>`): always a bool expression!
            if (!looks_like_expr && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less
                && m_sema.is_concept_name(cur().sym)) {
                looks_like_expr = true;
            }
        }

        bool parsed_type = false;
        if (!looks_like_expr) {
            parse_tx_t tx(*this);
            bool       is_explicit_typename = at_sym(sym_kw_typename);
            bool prev_spec = m_sema.speculating();
            bool prev_serr = m_sema.spec_had_error();
            m_sema.set_speculating(true);
            m_sema.clear_spec_error();

            type_t* ty = nullptr;
            bool    starts_type = is_type_spec_start() || kind() == tok_kind_t::colon_colon
                               || at_sym(sym_kw_const) || at_sym(sym_kw_volatile) || is_explicit_typename
                               || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)
                               || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less
                                   && m_sema.is_template_name(cur().sym)
                                   && !m_sema.is_concept_name(cur().sym))
                               || (kind() == tok_kind_t::ident
                                   && m_sema.builtin_type_xform(cur().sym) != builtin_type_xform_t::none);
            if (starts_type)
                ty = parse_type_name();

            bool at_delim = (m_pending_gt > 0u || kind() == tok_kind_t::comma
                             || kind() == tok_kind_t::greater || kind() == tok_kind_t::greater_greater);
            bool had_ty_err = (ty != nullptr && ty->is_error()) || m_sema.spec_had_error();
            m_sema.set_speculating(prev_spec);

            if (ty != nullptr && !had_ty_err && at_delim) {
                if (!prev_serr)
                    m_sema.clear_spec_error();
                tx.commit();
                template_arg_t a;
                a.kind = tmpl_arg_kind_t::type_arg;
                a.type = ty;
                out_args.push_back(a);
                parsed_type = true;
            } else if ((ty != nullptr && ty->is_error() && at_delim) || (is_explicit_typename && had_ty_err)) {
                // Failed type argument (e.g. `__void_t<typename Hash::is_avalanching>`):
                // preserve `spec_had_error` for SFINAE and do NOT re-parse as an expression!
                tx.commit();
                template_arg_t a;
                a.kind = tmpl_arg_kind_t::type_arg;
                a.type = m_sema.types().error_ty();
                out_args.push_back(a);
                parsed_type = true;
            } else if (!prev_serr) {
                m_sema.clear_spec_error();
            }
        }

        if (!parsed_type) {
            expr_t* e        = parse_assignment_expr();
            decl_t* ref_decl = nullptr;
            if (e != nullptr) {
                if (e->kind == expr_kind_t::decl_ref && e->ref.decl != nullptr
                    && (e->ref.decl->kind == decl_kind_t::func_decl || e->ref.decl->kind == decl_kind_t::var_decl)) {
                    ref_decl = e->ref.decl;
                } else if (e->kind == expr_kind_t::unary && static_cast<unary_op_t>(e->op) == unary_op_t::addr_of
                           && e->unary.operand != nullptr && e->unary.operand->kind == expr_kind_t::decl_ref
                           && e->unary.operand->ref.decl != nullptr) {
                    ref_decl = e->unary.operand->ref.decl;
                }
            }
            const_val_t cv = (ref_decl != nullptr && ref_decl->kind == decl_kind_t::func_decl)
                                 ? const_val_t{}
                                 : m_sema.eval_const_int(e);
            if (m_sema.speculating() && !cv.valid && ref_decl == nullptr)
                m_sema.error(e != nullptr ? e->span : span_t{}, "non-constant template argument");
            template_arg_t a;
            a.kind        = tmpl_arg_kind_t::value_arg;
            a.type        = e != nullptr ? e->type->unq : m_sema.types().int_ty();
            a.ival        = cv.valid ? cv.val : 0;
            a.is_unsigned = cv.is_unsigned;
            if (!cv.valid && ref_decl != nullptr)
                a.ref_decl = ref_decl;
            out_args.push_back(a);
        }

        if (m_pending_gt == 0u && match(tok_kind_t::comma))
            continue;
        expect_template_gt("'>'");
        break;
    }

    m_stop_at_gt = prev_stop;

    return true;
}

void parser_t::parse_template_decl(std::vector<decl_t*>&          out,
                                   record_decl_t*                 member_of,
                                   access_t                       member_acc,
                                   std::vector<template_decl_t*>* out_member_tmpls,
                                   bool                           is_extern_tmpl) {
    u32 start_off = cur().offset;
    advance(); // 'template'

    // Explicit instantiation definition (`template ...;`) or declaration (`extern template ...;`).
    if (kind() != tok_kind_t::less) {
        if (is_extern_tmpl) {
            skip_attributes();
            if (at_sym(sym_kw_struct) || at_sym(sym_kw_class) || at_sym(sym_kw_union)) {
                advance();
                skip_attributes();
                if (!m_sema.speculating() && !m_sema.in_unevaluated()) {
                    parse_tx_t   tx(*this);
                    qual_scope_t qs;
                    bool         has_q = try_parse_qualified_scope(qs);
                    if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less) {
                        sym_id_t         tnm = cur().sym;
                        span_t           tsp{cur().offset, cur().offset + cur().len};
                        template_decl_t* td  = has_q
                                                   ? (qs.rec ? m_sema.lookup_template_in_record(qs.rec, tnm)
                                                             : m_sema.lookup_template_in_namespace(qs.ns, tnm, true))
                                                   : m_sema.lookup_template(tnm);
                        if (td != nullptr && td->kind == tmpl_kind_t::class_tmpl) {
                            advance();
                            std::vector<template_arg_t> targs;
                            parse_template_arg_list(targs);
                            type_t* ty = instantiate_class_or_alias(td, targs, tsp, true);
                            if (ty != nullptr && ty->is_record() && ty->record != nullptr) {
                                m_sema.tu().mark_extern_tmpl_record(m_sema.types().resolve_record(ty->record));
                                tx.commit();
                            }
                        }
                    }
                }
                while (!at_eof() && kind() != tok_kind_t::semi) {
                    if (is_open_bracket(kind()))
                        skip_balanced();
                    else
                        advance();
                }
                match(tok_kind_t::semi);
                return;
            }
            // Non-class `extern template ...;` (member or free function explicit instantiation declaration).
            // Record token slice lazily without completing unused specializations (e.g. `basic_string<wchar_t>`).
            u32 decl_start = static_cast<u32>(m_pos);
            while (!at_eof() && kind() != tok_kind_t::semi) {
                if (is_open_bracket(kind()))
                    skip_balanced();
                else
                    advance();
            }
            u32 decl_end = static_cast<u32>(m_pos);
            match(tok_kind_t::semi);
            if (!m_sema.speculating() && !m_sema.in_unevaluated() && decl_end > decl_start) {
                m_sema.tu().extern_tmpl_decls.push_back(tu_t::extern_tmpl_decl_t{
                    m_toks.data(),
                    static_cast<u32>(m_toks.size()),
                    decl_start,
                    decl_end,
                    m_sema.current_ns(),
                });
            }
            return;
        }
        if (!at_sym(sym_kw_struct) && !at_sym(sym_kw_class) && !at_sym(sym_kw_union)
            && !m_sema.speculating() && !m_sema.in_unevaluated()) {
            parse_tx_t tx(*this);
            bool prev_spec = m_sema.speculating();
            bool prev_serr = m_sema.spec_had_error();
            m_sema.set_speculating(true);
            m_sema.clear_spec_error();
            decl_spec_t      ds = parse_decl_specs();
            declarator_res_t dr = (!m_sema.spec_had_error() && ds.base_type != nullptr && !ds.base_type->is_error())
                                      ? parse_declarator(ds.base_type, false, false, true)
                                      : declarator_res_t{};
            bool ok_ei = !m_sema.spec_had_error() && dr.type != nullptr && dr.type->is_func()
                      && dr.name != sym_invalid && match(tok_kind_t::semi);
            m_sema.set_speculating(prev_spec);
            if (!prev_serr)
                m_sema.clear_spec_error();
            if (ok_ei) {
                template_decl_t* ft = nullptr;
                record_decl_t*   qr = dr.qual_scope.found ? dr.qual_scope.rec : nullptr;
                if (qr != nullptr)
                    ft = m_sema.lookup_template_in_record(qr, dr.name);
                else if (dr.qual_scope.found && dr.qual_scope.ns != nullptr)
                    ft = m_sema.lookup_template_in_namespace(dr.qual_scope.ns, dr.name, true);
                else
                    ft = m_sema.lookup_template(dr.name);
                if (ft != nullptr && ft->kind == tmpl_kind_t::func_tmpl) {
                    tx.commit();
                    std::vector<expr_t*> dummy_args;
                    dummy_args.reserve(dr.type->fn.param_count);
                    for (u32 pi = 0u; pi < dr.type->fn.param_count; ++pi) {
                        type_t* pt = dr.type->fn.params[pi];
                        expr_t* de = m_sema.make_expr(expr_kind_t::int_lit, dr.name_span,
                                                      pt->is_reference() ? pt->pointee : pt->unq);
                        if (pt->is_lvalue_ref())      de->flags |= ef_lvalue;
                        else if (pt->is_rvalue_ref()) de->flags |= ef_xvalue;
                        dummy_args.push_back(de);
                    }
                    decl_t* inst = resolve_func_template_call(
                        ft, {}, dummy_args, qr, qr ? qr->self_type : nullptr, false, dr.name_span);
                    if (inst != nullptr) {
                        m_sema.tu().add_fn_cxx_flags(inst, df_explicit_inst);
                        m_sema.tu().decls.push_back(inst);
                    }
                    return;
                }
            }
        }
        if (at_sym(sym_kw_struct) || at_sym(sym_kw_class) || at_sym(sym_kw_union))
            advance();
        while (!at_eof() && kind() != tok_kind_t::semi) {
            if (is_open_bracket(kind()))
                skip_balanced();
            else
                advance();
        }
        match(tok_kind_t::semi);
        return;
    }

    std::vector<template_param_t> params;
    parse_template_param_list(params);

    // Optional `requires` clause right after `template <...>`.
    u32 req_start = 0u;
    u32 req_end   = 0u;
    if (at_sym(sym_kw_requires)) {
        advance();
        req_start = static_cast<u32>(m_pos);
        // Scan constraint expression until declaration keyword (`struct`, `class`, `union`, `using`, `concept`,
        // `inline`, `static`, `constexpr`, `consteval`, `virtual`, `explicit`, `friend`, `auto`, `void`, etc.)
        // or type-name/ident starting the declaration.
        // Fast structural scan: read primary/conjunction/disjunction constraint atoms!
        auto skip_constraint_atom = [&]() {
            if (kind() == tok_kind_t::bang)
                advance();
            if (kind() == tok_kind_t::l_paren) {
                skip_balanced();
                return;
            }
            if (at_sym(sym_kw_requires)) {
                advance();
                if (kind() == tok_kind_t::l_paren)
                    skip_balanced();
                if (kind() == tok_kind_t::l_brace)
                    skip_balanced();
                return;
            }
            // Identifier / qualified concept / builtin trait / constant expression before `&&`/`||` or decl start.
            if (kind() == tok_kind_t::colon_colon)
                advance();
            while (kind() == tok_kind_t::ident) {
                advance();
                if (kind() == tok_kind_t::less)
                    skip_template_angle_bracket();
                if (kind() == tok_kind_t::l_paren)
                    skip_balanced();
                if (kind() == tok_kind_t::colon_colon) {
                    advance();
                    continue;
                }
                break;
            }
            if (kind() == tok_kind_t::pp_number)
                advance();
            // Handle comparison inside simple requires clause e.g. `requires (N > 0)` already handled via `(`,
            // or `requires sizeof(T) >= 4` / `requires N > 0`:
            while (kind() == tok_kind_t::eq_eq || kind() == tok_kind_t::bang_eq
                   || kind() == tok_kind_t::less || kind() == tok_kind_t::less_eq
                   || kind() == tok_kind_t::greater || kind() == tok_kind_t::greater_eq) {
                advance();
                if (kind() == tok_kind_t::l_paren) skip_balanced();
                else if (kind() == tok_kind_t::pp_number || kind() == tok_kind_t::ident) {
                    advance();
                    if (kind() == tok_kind_t::l_paren) skip_balanced();
                }
            }
        };

        skip_constraint_atom();
        while (kind() == tok_kind_t::amp_amp || kind() == tok_kind_t::pipe_pipe) {
            advance();
            skip_constraint_atom();
        }
        req_end = static_cast<u32>(m_pos);
    }

    skip_attributes();

    // Optional second `template <...>` header for out-of-line member function/class template definitions
    // (e.g. `template <class _Tp, class _Alloc> template <class... _Args> ... vector<_Tp, _Alloc>::emplace_back(...)`
    // or `template <input_range _View, size_t _Np> template <bool _Const> class elements_view<_View, _Np>::__iterator`).
    std::vector<template_param_t> outer_params;
    bool                          has_outer_params = false;
    u32                           inner_req_start  = 0u;
    u32                           inner_req_end    = 0u;
    if (member_of == nullptr && at_sym(sym_kw_template) && peek().kind == tok_kind_t::less) {
        outer_params     = std::move(params);
        has_outer_params = true;
        params.clear();
        advance(); // 'template'
        parse_template_param_list(params);
        if (at_sym(sym_kw_requires)) {
            advance();
            inner_req_start = static_cast<u32>(m_pos);
            while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi) {
                if (is_open_bracket(kind()))
                    skip_balanced();
                else if (at_sym(sym_kw_struct) || at_sym(sym_kw_class) || at_sym(sym_kw_union)
                         || at_sym(sym_kw_inline) || at_sym(sym_kw_constexpr) || at_sym(sym_kw_static)
                         || at_sym(sym_kw_void) || at_sym(sym_kw_auto) || at_sym(sym_kw_typename))
                    break;
                else
                    advance();
            }
            inner_req_end = static_cast<u32>(m_pos);
        }
        skip_attributes();
    }

    // 1. Concept declaration: `template <...> concept Name = constraint-expr;`
    if (at_sym(sym_kw_concept)) {
        advance(); // 'concept'
        sym_id_t cname = kind() == tok_kind_t::ident ? cur().sym : sym_invalid;
        span_t   csp{start_off, cur().offset + cur().len};
        if (cname != sym_invalid)
            advance();
        expect(tok_kind_t::eq, "'='");

        u32 expr_start = static_cast<u32>(m_pos);
        while (!at_eof() && kind() != tok_kind_t::semi) {
            if (is_open_bracket(kind()))
                skip_balanced();
            else
                advance();
        }
        u32 expr_end = static_cast<u32>(m_pos);
        expect(tok_kind_t::semi, "';'");

        auto* cd           = m_sema.tu().sema_arena.make<template_decl_t>();
        cd->kind           = tmpl_kind_t::concept_decl;
        cd->name           = cname;
        cd->decl_seq       = m_sema.current_decl_seq();
        cd->span           = csp;
        cd->parent_ns      = m_sema.current_ns();
        cd->parent_rec     = member_of;
        cd->decl_tok_start = expr_start;
        cd->decl_tok_end   = expr_end;
        cd->tok_base       = m_toks.data();
        cd->tok_len        = static_cast<u32>(m_toks.size());
        if (!params.empty()) {
            cd->param_count = static_cast<u32>(params.size());
            cd->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
            std::memcpy(cd->params, params.data(), params.size() * sizeof(template_param_t));
        }

        m_sema.declare_template(cd);
        return;
    }

    // 2. Alias template: `template <...> using Alias [attrs] = Type;`
    if (at_sym(sym_kw_using)) {
        u32 decl_start = static_cast<u32>(m_pos);
        advance(); // 'using'
        sym_id_t aname = kind() == tok_kind_t::ident ? cur().sym : sym_invalid;
        span_t   asp{start_off, cur().offset + cur().len};
        if (aname != sym_invalid)
            advance();
        skip_attributes();
        expect(tok_kind_t::eq, "'='");

        u32 ty_start = static_cast<u32>(m_pos);
        while (!at_eof() && kind() != tok_kind_t::semi) {
            if (is_open_bracket(kind()))
                skip_balanced();
            else
                advance();
        }
        u32 ty_end = static_cast<u32>(m_pos);
        expect(tok_kind_t::semi, "';'");

        auto* td           = m_sema.tu().sema_arena.make<template_decl_t>();
        td->kind           = tmpl_kind_t::alias_tmpl;
        td->name           = aname;
        td->decl_seq       = m_sema.current_decl_seq();
        td->span           = asp;
        td->parent_ns      = m_sema.current_ns();
        td->parent_rec     = member_of;
        td->access         = member_acc;
        td->is_member      = (member_of != nullptr);
        td->requires_start = req_start;
        td->requires_end   = req_end;
        td->decl_tok_start = ty_start;
        td->decl_tok_end   = ty_end;
        td->tok_base       = m_toks.data();
        td->tok_len        = static_cast<u32>(m_toks.size());
        (void)decl_start;
        if (!params.empty()) {
            td->param_count = static_cast<u32>(params.size());
            td->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
            std::memcpy(td->params, params.data(), params.size() * sizeof(template_param_t));
        }

        if (out_member_tmpls != nullptr)
            out_member_tmpls->push_back(td);
        else
            m_sema.declare_template(td);
        return;
    }

    // 3. Class / Struct / Union template (primary, partial specialization, or explicit specialization).
    if (at_sym(sym_kw_struct) || at_sym(sym_kw_class) || at_sym(sym_kw_union)) {
        // Distinguish `struct Foo { ... };` vs function returning `struct Foo f(...)`!
        std::size_t save_pos = m_pos;
        advance(); // struct/class/union
        skip_attributes();
        while (at_sym(sym_kw_alignas) || at_sym(m_syms.s_Alignas)) {
            advance();
            if (kind() == tok_kind_t::l_paren)
                skip_balanced();
            skip_attributes();
        }
        // Optional namespace qualifier for qualified partial/explicit specializations
        // (`template<...> struct std::iterator_traits<Iter> { ... };`).
        ns_decl_t* qual_ns        = nullptr;
        u32        qual_tok_start = 0u;
        u32        qual_tok_end   = 0u;
        if (kind() == tok_kind_t::colon_colon
            || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
            std::size_t qsave  = m_pos;
            ns_decl_t*  cur_ns = match(tok_kind_t::colon_colon) ? m_sema.tu().global_ns : nullptr;
            while (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon) {
                sym_id_t   ns_sym  = cur().sym;
                ns_decl_t* next_ns = nullptr;
                if (cur_ns != nullptr) {
                    next_ns = m_sema.lookup_sub_namespace(cur_ns, ns_sym);
                } else {
                    for (ns_decl_t* c = m_sema.current_ns(); c != nullptr && next_ns == nullptr; c = c->parent)
                        next_ns = m_sema.lookup_sub_namespace(c, ns_sym);
                    if (next_ns == nullptr)
                        next_ns = m_sema.lookup_sub_namespace(m_sema.tu().global_ns, ns_sym);
                }
                if (next_ns == nullptr)
                    break;
                cur_ns = next_ns;
                advance();
                advance();
            }
            if (cur_ns != nullptr) {
                qual_ns        = cur_ns;
                qual_tok_start = static_cast<u32>(qsave);
                qual_tok_end   = static_cast<u32>(m_pos);
            } else {
                m_pos = qsave;
            }
        }
        sym_id_t tag_name = sym_invalid;
        if (kind() == tok_kind_t::ident && !at_sym(m_syms.s_final)) {
            tag_name = cur().sym;
            advance();
        }
        bool is_spec         = false;
        u32  spec_args_start = 0u;
        u32  spec_args_end   = 0u;
        if (kind() == tok_kind_t::less) {
            is_spec         = true;
            spec_args_start = static_cast<u32>(m_pos);
            skip_template_angle_bracket();
            spec_args_end   = static_cast<u32>(m_pos);
        }
        // Out-of-line nested class definition of a class template:
        // `template <class _CharT, class _Traits> class basic_ostream<_CharT, _Traits>::sentry { ... };`
        if (is_spec && tag_name != sym_invalid && match(tok_kind_t::colon_colon) && kind() == tok_kind_t::ident) {
            sym_id_t    nested_name = cur().sym;
            span_t      nsp{cur().offset, cur().offset + cur().len};
            std::size_t nested_pos  = m_pos;
            advance();
            if (at_sym(m_syms.s_final))
                advance();
            if (kind() == tok_kind_t::l_brace || kind() == tok_kind_t::colon) {
                while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi) {
                    if (is_open_bracket(kind()))
                        skip_balanced();
                    else
                        advance();
                }
                if (kind() == tok_kind_t::l_brace) {
                    skip_balanced();
                    std::size_t nested_end = m_pos;
                    expect(tok_kind_t::semi, "';'");
                    if (template_decl_t* primary = m_sema.lookup_template(tag_name)) {
                        while (primary->alias_target != nullptr)
                            primary = primary->alias_target;
                        // Synthesize `[class/struct/union, Nested, ...body...]` for replay inside `pre_rec`,
                        // appending and rebasing template parameter type/constraint/default token slices!
                        std::vector<token_t> ntoks;
                        ntoks.reserve(1u + (nested_end - nested_pos));
                        ntoks.push_back(m_toks[save_pos]);
                        ntoks.insert(ntoks.end(),
                                     m_toks.begin() + static_cast<std::ptrdiff_t>(nested_pos),
                                     m_toks.begin() + static_cast<std::ptrdiff_t>(nested_end));
                        u32 ool_decl_end = static_cast<u32>(ntoks.size());
                        auto rebase_tparams = [&](std::vector<template_param_t>& tps) {
                            for (auto& tp : tps) {
                                if (tp.type_tok_end > tp.type_tok_start && tp.type_tok_end <= m_toks.size()) {
                                    u32 new_lo = static_cast<u32>(ntoks.size());
                                    for (u32 ci = tp.type_tok_start; ci < tp.type_tok_end; ++ci)
                                        ntoks.push_back(m_toks[ci]);
                                    tp.type_tok_start = new_lo;
                                    tp.type_tok_end   = static_cast<u32>(ntoks.size());
                                }
                                if (tp.has_constraint && tp.constraint_tok_end > tp.constraint_tok_start
                                    && tp.constraint_tok_end <= m_toks.size()) {
                                    u32 new_lo = static_cast<u32>(ntoks.size());
                                    for (u32 ci = tp.constraint_tok_start; ci < tp.constraint_tok_end; ++ci)
                                        ntoks.push_back(m_toks[ci]);
                                    tp.constraint_tok_start = new_lo;
                                    tp.constraint_tok_end   = static_cast<u32>(ntoks.size());
                                }
                                if (tp.has_default && tp.default_tok_end > tp.default_tok_start
                                    && tp.default_tok_end <= m_toks.size()) {
                                    u32 new_lo = static_cast<u32>(ntoks.size());
                                    for (u32 ci = tp.default_tok_start; ci < tp.default_tok_end; ++ci)
                                        ntoks.push_back(m_toks[ci]);
                                    tp.default_tok_start = new_lo;
                                    tp.default_tok_end   = static_cast<u32>(ntoks.size());
                                }
                            }
                        };
                        rebase_tparams(params);
                        if (has_outer_params)
                            rebase_tparams(outer_params);
                        u32 ool_req_lo = 0u;
                        u32 ool_req_hi = 0u;
                        if (has_outer_params && inner_req_end > inner_req_start && inner_req_end <= m_toks.size()) {
                            ool_req_lo = static_cast<u32>(ntoks.size());
                            for (u32 ci = inner_req_start; ci < inner_req_end; ++ci)
                                ntoks.push_back(m_toks[ci]);
                            ool_req_hi = static_cast<u32>(ntoks.size());
                        }
                        token_t* arena_ntoks = m_sema.tu().sema_arena.alloc_array<token_t>(ntoks.size());
                        std::memcpy(arena_ntoks, ntoks.data(), ntoks.size() * sizeof(token_t));

                        auto* ool           = m_sema.tu().sema_arena.make<template_decl_t>();
                        ool->kind           = tmpl_kind_t::class_tmpl;
                        ool->name           = nested_name;
                        ool->decl_seq       = m_sema.current_decl_seq();
                        ool->span           = nsp;
                        ool->parent_ns      = m_sema.current_ns();
                        ool->is_member      = has_outer_params;
                        ool->decl_tok_start = 0u;
                        ool->decl_tok_end   = ool_decl_end;
                        ool->requires_start = ool_req_lo;
                        ool->requires_end   = ool_req_hi;
                        ool->tok_base       = arena_ntoks;
                        ool->tok_len        = static_cast<u32>(ntoks.size());
                        if (!params.empty()) {
                            ool->param_count = static_cast<u32>(params.size());
                            ool->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                            std::memcpy(ool->params, params.data(), params.size() * sizeof(template_param_t));
                        }
                        if (has_outer_params && !outer_params.empty()) {
                            ool->enclosing_pc     = static_cast<u32>(outer_params.size());
                            ool->enclosing_params = m_sema.tu().sema_arena.alloc_array<template_param_t>(outer_params.size());
                            std::memcpy(ool->enclosing_params, outer_params.data(),
                                        outer_params.size() * sizeof(template_param_t));
                        }
                        m_sema.prepend_tmpl_ool_nested(primary, ool);
                    }
                    return;
                }
            }
        }
        if (at_sym(m_syms.s_final))
            advance();
        bool is_class_tmpl_decl = (kind() == tok_kind_t::l_brace || kind() == tok_kind_t::colon
                                   || kind() == tok_kind_t::semi);
        if (is_class_tmpl_decl && tag_name != sym_invalid) {
            // Skip base-clause to the class body `{` or `;`, skipping any `requires { ... }` expressions in base args.
            while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi) {
                if (at_sym(sym_kw_requires)) {
                    advance();
                    if (kind() == tok_kind_t::l_paren)
                        skip_balanced();
                    if (kind() == tok_kind_t::l_brace)
                        skip_balanced();
                } else if (is_open_bracket(kind())) {
                    skip_balanced();
                } else {
                    advance();
                }
            }
            bool has_body = false;
            if (kind() == tok_kind_t::l_brace) {
                has_body = true;
                skip_balanced();
            }
            u32 decl_end = static_cast<u32>(m_pos);
            expect(tok_kind_t::semi, "';'");

            if (is_spec) {
                // Attach partial or explicit specialization to existing primary class template!
                template_decl_t* primary = (qual_ns != nullptr)
                                               ? m_sema.lookup_template_in_namespace(qual_ns, tag_name, true)
                                               : m_sema.lookup_template(tag_name);
                if (primary == nullptr && member_of != nullptr)
                    primary = m_sema.lookup_template_in_record(member_of, tag_name);
                if (primary != nullptr && has_body) {
                    auto* sp            = m_sema.tu().sema_arena.make<template_spec_t>();
                    sp->is_explicit     = params.empty();
                    sp->spec_args_start = spec_args_start;
                    sp->spec_args_end   = spec_args_end;
                    sp->qual_tok_start  = qual_tok_start;
                    sp->qual_tok_end    = qual_tok_end;
                    sp->requires_start  = req_start;
                    sp->requires_end    = req_end;
                    sp->decl_tok_start  = static_cast<u32>(save_pos);
                    sp->decl_tok_end    = decl_end;
                    sp->decl_seq        = m_sema.current_decl_seq();
                    sp->tok_base        = m_toks.data();
                    sp->tok_len         = static_cast<u32>(m_toks.size());
                    if (!params.empty()) {
                        sp->param_count = static_cast<u32>(params.size());
                        sp->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                        std::memcpy(sp->params, params.data(), params.size() * sizeof(template_param_t));
                    } else {
                        // Parse explicit specialization args right now!
                        std::size_t after = m_pos;
                        m_pos             = spec_args_start;
                        std::vector<template_arg_t> eargs;
                        parse_template_arg_list(eargs);
                        m_pos = after;
                        if (!eargs.empty()) {
                            sp->explicit_argc = static_cast<u32>(eargs.size());
                            sp->explicit_args = m_sema.tu().sema_arena.alloc_array<template_arg_t>(eargs.size());
                            std::memcpy(sp->explicit_args, eargs.data(), eargs.size() * sizeof(template_arg_t));
                        }
                    }
                    m_sema.prepend_tmpl_spec(primary, sp);
                }
                return;
            }

            // Primary class template (may be forward-declared first, then defined later!).
            template_decl_t* existing = m_sema.lookup_template(tag_name);
            if (existing != nullptr && existing->kind == tmpl_kind_t::class_tmpl
                && m_sema.resolve_mutable_ns(existing->parent_ns) == m_sema.current_ns()
                && existing->parent_rec == member_of) {
                if (has_body) {
                    if (existing->is_frozen) {
                        bool need_rebase = false;
                        for (std::size_t pi = 0; pi < params.size() && pi < existing->param_count; ++pi) {
                            if (!params[pi].has_default && existing->params[pi].has_default) {
                                need_rebase = true;
                                break;
                            }
                        }
                        template_decl_t patch = *existing;
                        if (need_rebase) {
                            std::vector<token_t> mtoks;
                            mtoks.reserve((decl_end - static_cast<u32>(save_pos)) + 64u);
                            for (u32 ti = static_cast<u32>(save_pos); ti < decl_end; ++ti)
                                mtoks.push_back(m_toks[ti]);
                            patch.decl_tok_start = 0u;
                            patch.decl_tok_end   = static_cast<u32>(mtoks.size());
                            patch.requires_start = 0u;
                            patch.requires_end   = 0u;
                            if (req_end > req_start && req_end <= m_toks.size()) {
                                patch.requires_start = static_cast<u32>(mtoks.size());
                                for (u32 ri = req_start; ri < req_end; ++ri)
                                    mtoks.push_back(m_toks[ri]);
                                patch.requires_end = static_cast<u32>(mtoks.size());
                            }
                            for (std::size_t pi = 0; pi < params.size(); ++pi) {
                                auto& tp = params[pi];
                                if (tp.type_tok_end > tp.type_tok_start && tp.type_tok_end <= m_toks.size()) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = tp.type_tok_start; ci < tp.type_tok_end; ++ci)
                                        mtoks.push_back(m_toks[ci]);
                                    tp.type_tok_start = nl;
                                    tp.type_tok_end   = static_cast<u32>(mtoks.size());
                                }
                                if (tp.has_constraint && tp.constraint_tok_end > tp.constraint_tok_start
                                    && tp.constraint_tok_end <= m_toks.size()) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = tp.constraint_tok_start; ci < tp.constraint_tok_end; ++ci)
                                        mtoks.push_back(m_toks[ci]);
                                    tp.constraint_tok_start = nl;
                                    tp.constraint_tok_end   = static_cast<u32>(mtoks.size());
                                }
                                if (tp.has_default && tp.default_tok_end > tp.default_tok_start
                                    && tp.default_tok_end <= m_toks.size()) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = tp.default_tok_start; ci < tp.default_tok_end; ++ci)
                                        mtoks.push_back(m_toks[ci]);
                                    tp.default_tok_start = nl;
                                    tp.default_tok_end   = static_cast<u32>(mtoks.size());
                                } else if (!tp.has_default && pi < existing->param_count
                                           && existing->params[pi].has_default && existing->tok_base != nullptr
                                           && existing->params[pi].default_tok_end <= existing->tok_len) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = existing->params[pi].default_tok_start;
                                         ci < existing->params[pi].default_tok_end; ++ci) {
                                        mtoks.push_back(existing->tok_base[ci]);
                                    }
                                    tp.has_default       = true;
                                    tp.default_tok_start = nl;
                                    tp.default_tok_end   = static_cast<u32>(mtoks.size());
                                }
                            }
                            relink_brackets(mtoks);
                            token_t* arena_mt = m_sema.tu().sema_arena.alloc_array<token_t>(mtoks.size());
                            std::memcpy(arena_mt, mtoks.data(), mtoks.size() * sizeof(token_t));
                            patch.tok_base = arena_mt;
                            patch.tok_len  = static_cast<u32>(mtoks.size());
                        } else {
                            patch.decl_tok_start = static_cast<u32>(save_pos);
                            patch.decl_tok_end   = decl_end;
                            patch.tok_base       = m_toks.data();
                            patch.tok_len        = static_cast<u32>(m_toks.size());
                            if (req_end > req_start) {
                                patch.requires_start = req_start;
                                patch.requires_end   = req_end;
                            }
                        }
                        patch.decl_seq = m_sema.current_decl_seq();
                        if (!params.empty()) {
                            patch.param_count = static_cast<u32>(params.size());
                            patch.params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                            std::memcpy(patch.params, params.data(), params.size() * sizeof(template_param_t));
                        }
                        m_sema.set_frozen_tmpl_def(existing, patch);
                    } else {
                        existing->decl_tok_start = static_cast<u32>(save_pos);
                        existing->decl_tok_end   = decl_end;
                        m_sema.bump_tmpl_def_epoch();
                        existing->tok_base       = m_toks.data();
                        existing->tok_len        = static_cast<u32>(m_toks.size());
                        existing->decl_seq       = m_sema.current_decl_seq();
                        if (!params.empty()) {
                            // Merge default arguments from forward decl if new definition omitted them!
                            for (std::size_t pi = 0; pi < params.size() && pi < existing->param_count; ++pi) {
                                if (!params[pi].has_default && existing->params[pi].has_default) {
                                    params[pi].has_default       = true;
                                    params[pi].default_tok_start = existing->params[pi].default_tok_start;
                                    params[pi].default_tok_end   = existing->params[pi].default_tok_end;
                                }
                            }
                            existing->param_count = static_cast<u32>(params.size());
                            existing->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                            std::memcpy(existing->params, params.data(), params.size() * sizeof(template_param_t));
                        }
                        if (req_end > req_start) {
                            existing->requires_start = req_start;
                            existing->requires_end   = req_end;
                        }
                    }
                }
                return;
            }

            auto* td           = m_sema.tu().sema_arena.make<template_decl_t>();
            td->kind           = tmpl_kind_t::class_tmpl;
            td->name           = tag_name;
            td->decl_seq       = m_sema.current_decl_seq();
            td->span           = span_t{start_off, m_toks[save_pos].offset + m_toks[save_pos].len};
            td->parent_ns      = m_sema.current_ns();
            td->parent_rec     = member_of;
            td->access         = member_acc;
            td->is_member      = (member_of != nullptr);
            td->requires_start = req_start;
            td->requires_end   = req_end;
            td->decl_tok_start = has_body ? static_cast<u32>(save_pos) : 0u;
            td->decl_tok_end   = has_body ? decl_end : 0u;
            td->tok_base       = m_toks.data();
            td->tok_len        = static_cast<u32>(m_toks.size());
            if (!params.empty()) {
                td->param_count = static_cast<u32>(params.size());
                td->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                std::memcpy(td->params, params.data(), params.size() * sizeof(template_param_t));
            }

            if (out_member_tmpls != nullptr)
                out_member_tmpls->push_back(td);
            else
                m_sema.declare_template(td);
            return;
        }
        m_pos = save_pos;
    }

    // 4. Explicit CTAD deduction guide: `template <...> [explicit] ClsName(Params...) -> ClsName<Args...>;`
    if (member_of == nullptr) {
        std::size_t save_pos = m_pos;
        if (at_sym(sym_kw_explicit))
            advance();
        if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::l_paren) {
            template_decl_t* target_cls = m_sema.lookup_template(cur().sym);
            if (target_cls != nullptr && target_cls->kind == tmpl_kind_t::class_tmpl) {
                advance(); // ClsName
                skip_balanced(); // (Params...)
                if (kind() == tok_kind_t::arrow) {
                    advance(); // ->
                    while (!at_eof() && kind() != tok_kind_t::semi) {
                        if (is_open_bracket(kind()))
                            skip_balanced();
                        else
                            advance();
                    }
                    u32 guide_end = static_cast<u32>(m_pos);
                    expect(tok_kind_t::semi, "';'");

                    auto* gd           = m_sema.tu().sema_arena.make<template_decl_t>();
                    gd->kind           = tmpl_kind_t::deduction_guide;
                    gd->name           = target_cls->name;
                    gd->decl_seq       = m_sema.current_decl_seq();
                    gd->parent_ns      = m_sema.current_ns();
                    gd->requires_start = req_start;
                    gd->requires_end   = req_end;
                    gd->decl_tok_start = static_cast<u32>(save_pos);
                    gd->decl_tok_end   = guide_end;
                    gd->tok_base       = m_toks.data();
                    gd->tok_len        = static_cast<u32>(m_toks.size());
                    if (!params.empty()) {
                        gd->param_count = static_cast<u32>(params.size());
                        gd->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                        std::memcpy(gd->params, params.data(), params.size() * sizeof(template_param_t));
                    }
                    m_sema.prepend_tmpl_guide(target_cls, gd);
                    return;
                }
            }
        }
        m_pos = save_pos;
    }

    // 5. Function template OR Variable template (including member function templates & out-of-line defs).
    u32 decl_start = static_cast<u32>(m_pos);

    // Scan ahead to find declaration name, whether it's a function (has `(` before `=`/`;`),
    // and where the declaration ends (`;` or `{ ... }`).
    bool     is_var_tmpl     = false;
    bool     is_var_spec     = false;
    u32      var_spec_start  = 0u;
    u32      var_spec_end    = 0u;
    bool        is_static_mem  = false;
    bool        is_friend_tmpl = false;
    bool        is_ctor_tmpl   = false;
    bool        is_ool_member  = false;
    bool        ool_is_dtor    = false;
    u32         ool_lparen     = 0u;
    u32         ool_eq_pos     = 0u;
    std::size_t ool_name_pos   = 0u;
    cxx_op_t    op_kind        = cxx_op_t::none;
    sym_id_t    decl_name      = sym_invalid;

    // Detect `friend template ...` or static member flag.
    std::size_t scan = m_pos;
    while (scan < m_toks.size() && m_toks[scan].kind != tok_kind_t::eof) {
        tok_kind_t k = m_toks[scan].kind;
        if (k == tok_kind_t::ident && m_toks[scan].sym == sym_kw_static)
            is_static_mem = true;
        if (k == tok_kind_t::ident && m_toks[scan].sym == sym_kw_friend)
            is_friend_tmpl = true;

        // Skip attributes `[[...]]` or `__attribute__((...))`
        if (k == tok_kind_t::l_bracket && scan + 1u < m_toks.size()
            && m_toks[scan + 1u].kind == tok_kind_t::l_bracket) {
            std::size_t save = m_pos;
            m_pos            = scan;
            skip_balanced();
            scan  = m_pos;
            m_pos = save;
            continue;
        }
        if (k == tok_kind_t::ident && (m_toks[scan].sym == m_syms.s___attribute || m_toks[scan].sym == m_syms.s___attribute__)) {
            std::size_t save = m_pos;
            m_pos            = scan + 1u;
            if (kind() == tok_kind_t::l_paren)
                skip_balanced();
            scan  = m_pos;
            m_pos = save;
            continue;
        }

        // `operator ... (`
        if (k == tok_kind_t::ident && m_toks[scan].sym == sym_kw_operator) {
            if (member_of == nullptr && scan > m_pos && m_toks[scan - 1u].kind == tok_kind_t::colon_colon) {
                is_ool_member = true;
                ool_name_pos  = scan;
            }
            tok_kind_t nk = (scan + 1u < m_toks.size()) ? m_toks[scan + 1u].kind : tok_kind_t::eof;
            bool is_conv_tmpl = (nk == tok_kind_t::colon_colon)
                             || (nk == tok_kind_t::ident
                                 && m_toks[scan + 1u].sym != sym_kw_new
                                 && m_toks[scan + 1u].sym != sym_kw_delete
                                 && m_toks[scan + 1u].sym != sym_kw_co_await);
            if (is_conv_tmpl) {
                op_kind   = cxx_op_t::conv;
                decl_name = m_syms.s_operator_conv;
                std::size_t lp = scan + 1u;
                while (lp < m_toks.size() && m_toks[lp].kind != tok_kind_t::l_paren && m_toks[lp].kind != tok_kind_t::semi)
                    ++lp;
                if (lp < m_toks.size() && m_toks[lp].kind == tok_kind_t::l_paren)
                    ool_lparen = static_cast<u32>(lp);
                break;
            }
            std::size_t save = m_pos;
            m_pos            = scan;
            type_t* cty      = nullptr;
            decl_name        = parse_operator_name(op_kind, cty);
            scan             = m_pos;
            m_pos            = save;
            if (scan < m_toks.size() && m_toks[scan].kind == tok_kind_t::l_paren)
                ool_lparen = static_cast<u32>(scan);
            break;
        }

        // Function parameter list `(`: the preceding ident is the function name!
        if (k == tok_kind_t::l_paren && scan > m_pos) {
            // Skip `decltype(...)`, `alignas(...)`, `noexcept(...)`, `requires(...)`, builtin trait `(...)`!
            sym_id_t prev_s = m_toks[scan - 1u].kind == tok_kind_t::ident ? m_toks[scan - 1u].sym : sym_invalid;
            if (prev_s == sym_invalid
                && (m_toks[scan - 1u].kind == tok_kind_t::less
                    || m_toks[scan - 1u].kind == tok_kind_t::l_paren
                    || m_toks[scan - 1u].kind == tok_kind_t::comma
                    || m_toks[scan - 1u].kind == tok_kind_t::bang)) {
                std::size_t save = m_pos;
                m_pos            = scan;
                skip_balanced();
                scan  = m_pos;
                m_pos = save;
                continue;
            }
            if (prev_s == sym_kw_decltype || prev_s == sym_kw_alignas || prev_s == sym_kw_noexcept
                || prev_s == sym_kw_requires || prev_s == sym_kw_explicit
                || prev_s == sym_kw_sizeof || prev_s == sym_kw_alignof
                || (prev_s != sym_invalid && classify_builtin_type_xform(m_sema.interner().view(prev_s)) != builtin_type_xform_t::none)) {
                std::size_t save = m_pos;
                m_pos            = scan;
                skip_balanced();
                scan  = m_pos;
                m_pos = save;
                continue;
            }
            if (prev_s != sym_invalid) {
                decl_name = prev_s;
                if (member_of != nullptr && decl_name == member_of->name)
                    is_ctor_tmpl = true;
                if (member_of == nullptr && scan >= m_pos + 2u
                    && (m_toks[scan - 2u].kind == tok_kind_t::colon_colon
                        || (m_toks[scan - 2u].kind == tok_kind_t::tilde && scan >= m_pos + 3u
                            && m_toks[scan - 3u].kind == tok_kind_t::colon_colon))) {
                    is_ool_member = true;
                    ool_lparen    = static_cast<u32>(scan);
                    if (m_toks[scan - 2u].kind == tok_kind_t::tilde) {
                        ool_is_dtor  = true;
                        ool_name_pos = scan - 2u;
                    } else {
                        ool_name_pos = scan - 1u;
                    }
                }
            }
            break;
        }

        // Variable template `... name [= expr] ;` or `... name{...};` or specialization `... name<args> = expr;`
        // or out-of-line static data member of a class template `... Cls<T>::mem = expr;`.
        if (k == tok_kind_t::eq || k == tok_kind_t::semi || k == tok_kind_t::l_brace) {
            is_var_tmpl = true;
            if (scan > m_pos && m_toks[scan - 1u].kind == tok_kind_t::ident) {
                decl_name = m_toks[scan - 1u].sym;
                if (member_of == nullptr && scan >= m_pos + 2u
                    && m_toks[scan - 2u].kind == tok_kind_t::colon_colon) {
                    is_ool_member = true;
                    ool_name_pos  = scan - 1u;
                    if (k == tok_kind_t::eq)
                        ool_eq_pos = static_cast<u32>(scan);
                }
            } else if (scan > m_pos && (m_toks[scan - 1u].kind == tok_kind_t::greater
                                        || m_toks[scan - 1u].kind == tok_kind_t::greater_greater)) {
                // Walk back to matching `<` for variable template specialization, respecting `(...)`/`[...]` nesting!
                u32 dep  = 0u;
                u32 pdep = 0u;
                for (std::size_t b = scan; b > m_pos; --b) {
                    tok_kind_t bk = m_toks[b - 1u].kind;
                    if (bk == tok_kind_t::r_paren || bk == tok_kind_t::r_bracket || bk == tok_kind_t::r_brace) {
                        ++pdep;
                    } else if (bk == tok_kind_t::l_paren || bk == tok_kind_t::l_bracket || bk == tok_kind_t::l_brace) {
                        if (pdep > 0u) --pdep;
                    } else if (pdep == 0u) {
                        if (bk == tok_kind_t::greater) ++dep;
                        else if (bk == tok_kind_t::greater_greater) dep += 2u;
                        else if (bk == tok_kind_t::less) {
                            if (dep <= 1u) {
                                if (b >= 2u && m_toks[b - 2u].kind == tok_kind_t::ident) {
                                    decl_name      = m_toks[b - 2u].sym;
                                    is_var_spec    = true;
                                    var_spec_start = static_cast<u32>(b - 1u);
                                    var_spec_end   = static_cast<u32>(scan);
                                }
                                break;
                            }
                            --dep;
                        }
                    }
                }
            }
            break;
        }

        if (k == tok_kind_t::less) {
            std::size_t save = m_pos;
            m_pos            = scan;
            skip_template_angle_bracket();
            scan  = m_pos;
            m_pos = save;
            continue;
        }

        ++scan;
    }

    // Advance `m_pos` to end of template declaration (`;` or closing `}` of function body).
    // Track whether we've passed the parameter list `)` so `: mem{0}` ctor-initializers aren't mistaken for body `{`!
    bool has_fn_body    = false;
    bool seen_fn_params = false;
    while (!at_eof()) {
        if (kind() == tok_kind_t::semi) {
            break;
        }
        if (!is_var_tmpl && at_sym(sym_kw_requires)) {
            // Skip trailing `requires` clause (including `requires requires(...) { ... }`) without mistaking it for body `{`!
            advance();
            while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi) {
                if (at_sym(sym_kw_requires)) {
                    advance();
                    if (kind() == tok_kind_t::l_paren)
                        skip_balanced();
                    if (kind() == tok_kind_t::l_brace)
                        skip_balanced();
                } else if (is_open_bracket(kind())) {
                    skip_balanced();
                } else {
                    advance();
                }
            }
            continue;
        }
        if (!is_var_tmpl && seen_fn_params && kind() == tok_kind_t::colon) {
            // Skip constructor member-initializer list `: a(1), b{2}, c(3)...` until the body `{`!
            advance();
            while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi) {
                while (!at_eof() && kind() != tok_kind_t::l_paren && kind() != tok_kind_t::l_brace
                       && kind() != tok_kind_t::comma && kind() != tok_kind_t::semi) {
                    if (kind() == tok_kind_t::less)
                        skip_template_angle_bracket();
                    else
                        advance();
                }
                if (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)
                    skip_balanced();
                if (kind() == tok_kind_t::ellipsis)
                    advance();
                if (!match(tok_kind_t::comma))
                    break;
            }
            continue;
        }
        if (kind() == tok_kind_t::l_brace && !is_var_tmpl) {
            has_fn_body = true;
            skip_balanced();
            break;
        }
        if (kind() == tok_kind_t::l_paren) {
            sym_id_t ps = (m_pos > decl_start && m_toks[m_pos - 1u].kind == tok_kind_t::ident)
                              ? m_toks[m_pos - 1u].sym
                              : sym_invalid;
            skip_balanced();
            if (ps != m_syms.s___attribute && ps != m_syms.s___attribute__
                && ps != sym_kw_decltype && ps != sym_kw_alignas && ps != sym_kw_noexcept
                && ps != sym_kw_requires && ps != sym_kw_explicit && ps != sym_kw_operator) {
                seen_fn_params = true;
            }
            continue;
        }
        if (is_open_bracket(kind()))
            skip_balanced();
        else
            advance();
    }
    u32 decl_end = static_cast<u32>(m_pos);
    if (!has_fn_body)
        expect(tok_kind_t::semi, "';'");
    else
        match(tok_kind_t::semi);

    // Variable template specialization!
    if (is_var_tmpl && is_var_spec && decl_name != sym_invalid) {
        if (template_decl_t* primary = m_sema.lookup_template(decl_name)) {
            auto* sp            = m_sema.tu().sema_arena.make<template_spec_t>();
            sp->is_explicit     = params.empty();
            sp->spec_args_start = var_spec_start;
            sp->spec_args_end   = var_spec_end;
            sp->requires_start  = req_start;
            sp->requires_end    = req_end;
            sp->decl_tok_start  = decl_start;
            sp->decl_tok_end    = decl_end;
            sp->decl_seq        = m_sema.current_decl_seq();
            sp->tok_base        = m_toks.data();
            sp->tok_len         = static_cast<u32>(m_toks.size());
            if (!params.empty()) {
                sp->param_count = static_cast<u32>(params.size());
                sp->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                std::memcpy(sp->params, params.data(), params.size() * sizeof(template_param_t));
            } else {
                std::size_t after = m_pos;
                m_pos             = var_spec_start;
                std::vector<template_arg_t> eargs;
                parse_template_arg_list(eargs);
                m_pos = after;
                if (!eargs.empty()) {
                    sp->explicit_argc = static_cast<u32>(eargs.size());
                    sp->explicit_args = m_sema.tu().sema_arena.alloc_array<template_arg_t>(eargs.size());
                    std::memcpy(sp->explicit_args, eargs.data(), eargs.size() * sizeof(template_arg_t));
                }
            }
            m_sema.prepend_tmpl_spec(primary, sp);
        }
        return;
    }

    // Explicit specialization of a function template (`template <> int foo<int>(int x) { ... }`):
    if (!is_var_tmpl && params.empty() && has_fn_body && member_of == nullptr) {
        // Parse as a concrete function definition directly!
        std::size_t after = m_pos;
        m_pos             = decl_start;
        parse_top_level_decl(out);
        m_pos = after;
        return;
    }

    // Out-of-line static data member definition of a class template (`template <...> const T Cls<Args>::mem = expr;`):
    // attach onto the primary `class_tmpl`'s `ool_statics` list for on-demand instantiation!
    if (is_var_tmpl && is_ool_member && member_of == nullptr && ool_name_pos > decl_start) {
        std::size_t b = ool_name_pos;
        if (b > decl_start && m_toks[b - 1u].kind == tok_kind_t::colon_colon) {
            --b;
            sym_id_t nested_rec = sym_invalid;
            if (b >= decl_start + 2u && m_toks[b - 1u].kind == tok_kind_t::ident
                && m_toks[b - 2u].kind == tok_kind_t::colon_colon) {
                nested_rec = m_toks[b - 1u].sym;
                b -= 2u;
            }
            if (b > decl_start && (m_toks[b - 1u].kind == tok_kind_t::greater
                                   || m_toks[b - 1u].kind == tok_kind_t::greater_greater)) {
                u32      dep        = 0u;
                u32      pdep       = 0u;
                sym_id_t owner_sym  = sym_invalid;
                u32      spec_start = 0u;
                u32      spec_end   = static_cast<u32>(b);
                for (std::size_t k = b; k > decl_start; --k) {
                    tok_kind_t bk = m_toks[k - 1u].kind;
                    if (bk == tok_kind_t::r_paren || bk == tok_kind_t::r_bracket || bk == tok_kind_t::r_brace) {
                        ++pdep;
                    } else if (bk == tok_kind_t::l_paren || bk == tok_kind_t::l_bracket || bk == tok_kind_t::l_brace) {
                        if (pdep > 0u) --pdep;
                    } else if (pdep == 0u) {
                        if (bk == tok_kind_t::greater) ++dep;
                        else if (bk == tok_kind_t::greater_greater) dep += 2u;
                        else if (bk == tok_kind_t::less) {
                            if (dep <= 1u) {
                                spec_start = static_cast<u32>(k - 1u);
                                if (k >= 2u && m_toks[k - 2u].kind == tok_kind_t::ident)
                                    owner_sym = m_toks[k - 2u].sym;
                                break;
                            }
                            --dep;
                        }
                    }
                }
                template_decl_t* primary = nullptr;
                if (owner_sym != sym_invalid) {
                    primary = m_sema.lookup_template_in_namespace(m_sema.current_ns(), owner_sym, false);
                    if (primary == nullptr)
                        primary = m_sema.lookup_template(owner_sym);
                }
                if (primary != nullptr && primary->kind == tmpl_kind_t::class_tmpl) {
                    auto* ool           = m_sema.tu().sema_arena.make<template_decl_t>();
                    ool->kind           = tmpl_kind_t::var_tmpl;
                    ool->name           = decl_name;
                    ool->ool_nested_rec = nested_rec;
                    ool->ool_eq_pos     = ool_eq_pos;
                    ool->ool_spec_start = spec_start;
                    ool->ool_spec_end   = spec_end;
                    ool->decl_seq       = m_sema.current_decl_seq();
                    ool->span           = span_t{start_off, m_toks[decl_end - 1u].offset};
                    ool->parent_ns      = m_sema.current_ns();
                    ool->decl_tok_start = decl_start;
                    ool->decl_tok_end   = decl_end;
                    ool->tok_base       = m_toks.data();
                    ool->tok_len        = static_cast<u32>(m_toks.size());
                    if (!params.empty()) {
                        ool->param_count = static_cast<u32>(params.size());
                        ool->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                        std::memcpy(ool->params, params.data(), params.size() * sizeof(template_param_t));
                    }
                    m_sema.prepend_tmpl_ool_static(primary, ool);
                    return;
                }
            }
        }
    }

    // Out-of-line member definition of a class template (`template <...> Cls<T>::Cls(...) {}`,
    // `template <...> void Cls<T>::method(...) {}`, `template <...> Cls<T>::Nested::method(...) {}`,
    // or `template <...> template <...> void Cls<T>::tmpl_method(...) {}`):
    // attach onto the primary `class_tmpl`'s `ool_methods` list for on-demand instantiation!
    if (!is_var_tmpl && is_ool_member && member_of == nullptr) {
        if (has_fn_body && ool_lparen > decl_start && ool_lparen < decl_end && ool_name_pos > decl_start) {
            std::size_t b = ool_name_pos;
            if (b > decl_start && m_toks[b - 1u].kind == tok_kind_t::colon_colon) {
                --b; // now at `::` before method/ctor/dtor name
                sym_id_t nested_rec = sym_invalid;
                if (b >= decl_start + 2u && m_toks[b - 1u].kind == tok_kind_t::ident
                    && m_toks[b - 2u].kind == tok_kind_t::colon_colon) {
                    nested_rec = m_toks[b - 1u].sym;
                    b -= 2u; // now at `::` before nested class name
                }
                if (b > decl_start && (m_toks[b - 1u].kind == tok_kind_t::greater
                                       || m_toks[b - 1u].kind == tok_kind_t::greater_greater)) {
                    u32         dep        = 0u;
                    u32         pdep       = 0u;
                    sym_id_t    owner_sym  = sym_invalid;
                    u32         spec_start = 0u;
                    u32         spec_end   = static_cast<u32>(b);
                    for (std::size_t k = b; k > decl_start; --k) {
                        tok_kind_t bk = m_toks[k - 1u].kind;
                        if (bk == tok_kind_t::r_paren || bk == tok_kind_t::r_bracket || bk == tok_kind_t::r_brace) {
                            ++pdep;
                        } else if (bk == tok_kind_t::l_paren || bk == tok_kind_t::l_bracket || bk == tok_kind_t::l_brace) {
                            if (pdep > 0u) --pdep;
                        } else if (pdep == 0u) {
                            if (bk == tok_kind_t::greater) ++dep;
                            else if (bk == tok_kind_t::greater_greater) dep += 2u;
                            else if (bk == tok_kind_t::less) {
                                if (dep <= 1u) {
                                    spec_start = static_cast<u32>(k - 1u);
                                    if (k >= 2u && m_toks[k - 2u].kind == tok_kind_t::ident)
                                        owner_sym = m_toks[k - 2u].sym;
                                    break;
                                }
                                --dep;
                            }
                        }
                    }
                    template_decl_t* primary = nullptr;
                    if (owner_sym != sym_invalid) {
                        primary = m_sema.lookup_template_in_namespace(m_sema.current_ns(), owner_sym, false);
                        if (primary == nullptr)
                            primary = m_sema.lookup_template(owner_sym);
                    }
                    if (primary != nullptr && primary->kind == tmpl_kind_t::class_tmpl) {
                        auto* ool           = m_sema.tu().sema_arena.make<template_decl_t>();
                        ool->kind           = tmpl_kind_t::func_tmpl;
                        ool->name           = decl_name;
                        ool->op_kind        = op_kind;
                        ool->is_ctor        = !ool_is_dtor && op_kind == cxx_op_t::none
                                           && decl_name == (nested_rec != sym_invalid ? nested_rec : owner_sym);
                        ool->ool_is_dtor    = ool_is_dtor;
                        ool->ool_nested_rec = nested_rec;
                        ool->ool_lparen     = ool_lparen;
                        ool->ool_spec_start = spec_start;
                        ool->ool_spec_end   = spec_end;
                        ool->decl_seq       = m_sema.current_decl_seq();
                        ool->span           = span_t{start_off, m_toks[decl_end - 1u].offset};
                        ool->parent_ns      = m_sema.current_ns();
                        ool->decl_tok_start = decl_start;
                        ool->decl_tok_end   = decl_end;
                        ool->tok_base       = m_toks.data();
                        ool->tok_len        = static_cast<u32>(m_toks.size());
                        if (has_outer_params && !outer_params.empty()) {
                            ool->enclosing_pc     = static_cast<u32>(outer_params.size());
                            ool->enclosing_params = m_sema.tu().sema_arena.alloc_array<template_param_t>(outer_params.size());
                            std::memcpy(ool->enclosing_params, outer_params.data(),
                                        outer_params.size() * sizeof(template_param_t));
                        }
                        if (!params.empty()) {
                            ool->param_count = static_cast<u32>(params.size());
                            ool->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                            std::memcpy(ool->params, params.data(), params.size() * sizeof(template_param_t));
                        }
                        m_sema.prepend_tmpl_ool_method(primary, ool);
                    }
                } else if (b > decl_start && m_toks[b - 1u].kind == tok_kind_t::ident) {
                    // Out-of-line member function template definition of a NON-TEMPLATE class:
                    // `template<typename TVisitor, typename... Args> decltype(auto) Statement::visit(...) const { ... }`
                    // Resolve the enclosing class (including optional `ns::` or `Outer::` prefix) and
                    // attach the synthesized definition tokens (with `Cls::` stripped) onto the in-class `template_decl_t`!
                    std::size_t q_lo = b - 1u;
                    while (q_lo >= decl_start + 2u && m_toks[q_lo - 1u].kind == tok_kind_t::colon_colon
                           && m_toks[q_lo - 2u].kind == tok_kind_t::ident) {
                        q_lo -= 2u;
                    }
                    if (q_lo > decl_start && m_toks[q_lo - 1u].kind == tok_kind_t::colon_colon)
                        --q_lo;
                    record_decl_t* owner_rec = nullptr;
                    {
                        std::size_t save_p = m_pos;
                        m_pos              = q_lo;
                        qual_scope_t oqs;
                        if (try_parse_qualified_scope(oqs))
                            owner_rec = oqs.rec;
                        m_pos = save_p;
                    }
                    if (owner_rec != nullptr) {
                        template_decl_t* existing = m_sema.lookup_template_in_record(owner_rec, decl_name);
                        template_decl_t* target   = nullptr;
                        for (template_decl_t* e = existing; e != nullptr; e = e->next_overload) {
                            if (e->kind == tmpl_kind_t::func_tmpl && e->param_count == params.size()
                                && e->op_kind == op_kind) {
                                bool has_b = (e->tok_base != nullptr && e->decl_tok_end > e->decl_tok_start
                                              && e->tok_base[e->decl_tok_end - 1u].kind == tok_kind_t::r_brace);
                                if (!has_b) {
                                    target = e;
                                    break;
                                }
                            }
                        }
                        if (target != nullptr) {
                            std::vector<token_t> mtoks;
                            mtoks.reserve(decl_end - decl_start + 32u);
                            for (std::size_t ti = decl_start; ti < q_lo; ++ti)
                                mtoks.push_back(m_toks[ti]);
                            std::size_t m_name_pos = mtoks.size();
                            for (std::size_t ti = ool_name_pos; ti < decl_end; ++ti)
                                mtoks.push_back(m_toks[ti]);

                            // ISO C++ [dcl.fct.default]/4: preserve default function arguments from the in-class
                            // declaration when omitted in the out-of-line member template definition (e.g. `CommandLine::addEnum`).
                            if (target->tok_base != nullptr && target->decl_tok_end > target->decl_tok_start) {
                                auto find_lparen = [](std::span<const token_t> s, std::size_t from) -> std::size_t {
                                    for (std::size_t k = from; k < s.size(); ++k) {
                                        if (s[k].kind == tok_kind_t::l_paren)
                                            return k;
                                        if (s[k].kind == tok_kind_t::l_brace || s[k].kind == tok_kind_t::semi)
                                            break;
                                    }
                                    return s.size();
                                };
                                auto split_params = [](std::span<const token_t> s, std::size_t lp,
                                                       std::vector<std::pair<std::size_t, std::size_t>>& out_p) {
                                    std::size_t rp = find_matching_close(s, lp);
                                    if (rp >= s.size() || rp <= lp + 1u)
                                        return;
                                    std::size_t ps = lp + 1u;
                                    u32 bdep = 0u, adep = 0u;
                                    for (std::size_t k = lp + 1u; k < rp; ++k) {
                                        tok_kind_t tk = s[k].kind;
                                        if (is_open_bracket(tk)) ++bdep;
                                        else if (is_close_bracket(tk) && bdep > 0u) --bdep;
                                        else if (bdep == 0u && tk == tok_kind_t::less) ++adep;
                                        else if (bdep == 0u && tk == tok_kind_t::greater && adep > 0u) --adep;
                                        else if (bdep == 0u && tk == tok_kind_t::greater_greater && adep > 0u)
                                            adep = adep >= 2u ? adep - 2u : 0u;
                                        else if (bdep == 0u && adep == 0u && tk == tok_kind_t::comma) {
                                            out_p.push_back({ps, k});
                                            ps = k + 1u;
                                        }
                                    }
                                    if (ps < rp)
                                        out_p.push_back({ps, rp});
                                };
                                auto find_top_eq = [](std::span<const token_t> s, std::size_t a, std::size_t b_end) -> std::size_t {
                                    u32 bdep = 0u, adep = 0u;
                                    for (std::size_t k = a; k < b_end; ++k) {
                                        tok_kind_t tk = s[k].kind;
                                        if (is_open_bracket(tk)) ++bdep;
                                        else if (is_close_bracket(tk) && bdep > 0u) --bdep;
                                        else if (bdep == 0u && tk == tok_kind_t::less) ++adep;
                                        else if (bdep == 0u && tk == tok_kind_t::greater && adep > 0u) --adep;
                                        else if (bdep == 0u && tk == tok_kind_t::greater_greater && adep > 0u)
                                            adep = adep >= 2u ? adep - 2u : 0u;
                                        else if (bdep == 0u && adep == 0u && tk == tok_kind_t::eq)
                                            return k;
                                    }
                                    return b_end;
                                };
                                std::span<const token_t> in_span(target->tok_base + target->decl_tok_start,
                                                                 target->decl_tok_end - target->decl_tok_start);
                                std::size_t in_lp  = find_lparen(in_span, 0u);
                                std::size_t ool_lp = find_lparen(mtoks, m_name_pos);
                                if (in_lp < in_span.size() && ool_lp < mtoks.size()) {
                                    std::vector<std::pair<std::size_t, std::size_t>> in_ps, ool_ps;
                                    split_params(in_span, in_lp, in_ps);
                                    split_params(mtoks, ool_lp, ool_ps);
                                    if (in_ps.size() == ool_ps.size() && !in_ps.empty()) {
                                        bool any_splice = false;
                                        for (std::size_t pi = 0u; pi < in_ps.size(); ++pi) {
                                            if (find_top_eq(in_span, in_ps[pi].first, in_ps[pi].second) < in_ps[pi].second
                                                && find_top_eq(mtoks, ool_ps[pi].first, ool_ps[pi].second) == ool_ps[pi].second) {
                                                any_splice = true;
                                                break;
                                            }
                                        }
                                        if (any_splice) {
                                            std::vector<token_t> merged;
                                            merged.reserve(mtoks.size() + 32u);
                                            std::size_t cursor = 0u;
                                            for (std::size_t pi = 0u; pi < ool_ps.size(); ++pi) {
                                                std::size_t pe = ool_ps[pi].second;
                                                merged.insert(merged.end(),
                                                              mtoks.begin() + static_cast<std::ptrdiff_t>(cursor),
                                                              mtoks.begin() + static_cast<std::ptrdiff_t>(pe));
                                                std::size_t in_eq = find_top_eq(in_span, in_ps[pi].first, in_ps[pi].second);
                                                if (in_eq < in_ps[pi].second
                                                    && find_top_eq(mtoks, ool_ps[pi].first, pe) == pe) {
                                                    merged.insert(merged.end(),
                                                                  in_span.begin() + static_cast<std::ptrdiff_t>(in_eq),
                                                                  in_span.begin() + static_cast<std::ptrdiff_t>(in_ps[pi].second));
                                                }
                                                cursor = pe;
                                            }
                                            merged.insert(merged.end(),
                                                          mtoks.begin() + static_cast<std::ptrdiff_t>(cursor),
                                                          mtoks.end());
                                            mtoks = std::move(merged);
                                        }
                                    }
                                }
                            }

                            u32 new_decl_end = static_cast<u32>(mtoks.size());
                            u32 new_req_lo   = 0u;
                            u32 new_req_hi   = 0u;
                            if (req_end > req_start && req_end <= m_toks.size()) {
                                new_req_lo = static_cast<u32>(mtoks.size());
                                for (u32 ri = req_start; ri < req_end; ++ri)
                                    mtoks.push_back(m_toks[ri]);
                                new_req_hi = static_cast<u32>(mtoks.size());
                            }
                            for (auto& tp : params) {
                                if (tp.type_tok_end > tp.type_tok_start && tp.type_tok_end <= m_toks.size()) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = tp.type_tok_start; ci < tp.type_tok_end; ++ci)
                                        mtoks.push_back(m_toks[ci]);
                                    tp.type_tok_start = nl;
                                    tp.type_tok_end   = static_cast<u32>(mtoks.size());
                                }
                                if (tp.has_constraint && tp.constraint_tok_end > tp.constraint_tok_start
                                    && tp.constraint_tok_end <= m_toks.size()) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = tp.constraint_tok_start; ci < tp.constraint_tok_end; ++ci)
                                        mtoks.push_back(m_toks[ci]);
                                    tp.constraint_tok_start = nl;
                                    tp.constraint_tok_end   = static_cast<u32>(mtoks.size());
                                }
                                if (tp.has_default && tp.default_tok_end > tp.default_tok_start
                                    && tp.default_tok_end <= m_toks.size()) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = tp.default_tok_start; ci < tp.default_tok_end; ++ci)
                                        mtoks.push_back(m_toks[ci]);
                                    tp.default_tok_start = nl;
                                    tp.default_tok_end   = static_cast<u32>(mtoks.size());
                                }
                            }
                            // Preserve default template arguments from in-class declaration if omitted out-of-line.
                            for (u32 pi = 0u; pi < params.size() && pi < target->param_count; ++pi) {
                                if (!params[pi].has_default && target->params[pi].has_default
                                    && target->tok_base != nullptr
                                    && target->params[pi].default_tok_end <= target->tok_len) {
                                    u32 nl = static_cast<u32>(mtoks.size());
                                    for (u32 ci = target->params[pi].default_tok_start;
                                         ci < target->params[pi].default_tok_end; ++ci) {
                                        mtoks.push_back(target->tok_base[ci]);
                                    }
                                    params[pi].has_default       = true;
                                    params[pi].default_tok_start = nl;
                                    params[pi].default_tok_end   = static_cast<u32>(mtoks.size());
                                }
                            }
                            relink_brackets(mtoks);
                            token_t* arena_mt = m_sema.tu().sema_arena.alloc_array<token_t>(mtoks.size());
                            std::memcpy(arena_mt, mtoks.data(), mtoks.size() * sizeof(token_t));
                            if (target->is_frozen) {
                                template_decl_t patch = *target;
                                patch.decl_tok_start  = 0u;
                                patch.decl_tok_end    = new_decl_end;
                                patch.requires_start  = new_req_lo;
                                patch.requires_end    = new_req_hi;
                                patch.tok_base        = arena_mt;
                                patch.tok_len         = static_cast<u32>(mtoks.size());
                                patch.decl_seq        = m_sema.current_decl_seq();
                                if (!params.empty()) {
                                    patch.param_count = static_cast<u32>(params.size());
                                    patch.params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                                    std::memcpy(patch.params, params.data(), params.size() * sizeof(template_param_t));
                                }
                                m_sema.set_frozen_tmpl_def(target, patch);
                            } else {
                                target->decl_tok_start = 0u;
                                target->decl_tok_end   = new_decl_end;
                                m_sema.bump_tmpl_def_epoch();
                                target->requires_start = new_req_lo;
                                target->requires_end   = new_req_hi;
                                target->tok_base       = arena_mt;
                                target->tok_len        = static_cast<u32>(mtoks.size());
                                target->decl_seq       = m_sema.current_decl_seq();
                                if (!params.empty()) {
                                    target->params = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                                    std::memcpy(target->params, params.data(), params.size() * sizeof(template_param_t));
                                }
                            }
                        }
                    }
                }
            }
        }
        return;
    }

    // Merge a function template definition onto a matching prior forward declaration in the same scope,
    // preserving default template arguments from the forward declaration (e.g. libc++ `std::visit`!).
    if (!is_var_tmpl && has_fn_body && member_of == nullptr && decl_name != sym_invalid) {
        template_decl_t* existing = m_sema.lookup_template_in_namespace(m_sema.current_ns(), decl_name, false);
        for (template_decl_t* e = existing; e != nullptr; e = e->next_overload) {
            if (e->kind != tmpl_kind_t::func_tmpl || e->param_count != params.size()
                || m_sema.resolve_mutable_ns(e->parent_ns) != m_sema.current_ns()
                || e->parent_rec != nullptr) {
                continue;
            }
            const frozen_tmpl_ext_t* efdef = m_sema.lookup_frozen_tmpl_def(e);
            const token_t* e_tb = efdef ? efdef->tok_base : e->tok_base;
            u32            e_lo = efdef ? efdef->decl_tok_start : e->decl_tok_start;
            u32            e_hi = efdef ? efdef->decl_tok_end : e->decl_tok_end;
            bool e_has_body = (e_tb != nullptr && e_hi > e_lo
                               && e_tb[e_hi - 1u].kind == tok_kind_t::r_brace);
            if (e_has_body)
                continue;
            bool params_compat = true;
            for (u32 pi = 0; pi < params.size(); ++pi) {
                if (e->params[pi].kind != params[pi].kind || e->params[pi].is_pack != params[pi].is_pack) {
                    params_compat = false;
                    break;
                }
                if (params[pi].kind == tmpl_param_kind_t::nontype_param && e->tok_base != nullptr) {
                    u32 len_e = e->params[pi].type_tok_end - e->params[pi].type_tok_start;
                    u32 len_p = params[pi].type_tok_end - params[pi].type_tok_start;
                    if (len_e != len_p) {
                        params_compat = false;
                        break;
                    }
                    for (u32 ti = 0; ti < len_e; ++ti) {
                        const token_t& te = e->tok_base[e->params[pi].type_tok_start + ti];
                        const token_t& tp = m_toks[params[pi].type_tok_start + ti];
                        if (te.kind != tp.kind || (te.kind == tok_kind_t::ident && te.sym != tp.sym)) {
                            params_compat = false;
                            break;
                        }
                    }
                    if (!params_compat)
                        break;
                }
            }
            if (params_compat) {
                if (e->is_frozen) {
                    bool need_rebase = false;
                    for (u32 pi = 0; pi < params.size(); ++pi) {
                        if (!params[pi].has_default && e->params[pi].has_default) {
                            need_rebase = true;
                            break;
                        }
                    }
                    template_decl_t patch = *e;
                    if (need_rebase) {
                        std::vector<token_t> mtoks;
                        mtoks.reserve((decl_end - decl_start) + 64u);
                        for (u32 ti = decl_start; ti < decl_end; ++ti)
                            mtoks.push_back(m_toks[ti]);
                        patch.decl_tok_start = 0u;
                        patch.decl_tok_end   = static_cast<u32>(mtoks.size());
                        patch.requires_start = 0u;
                        patch.requires_end   = 0u;
                        if (req_end > req_start && req_end <= m_toks.size()) {
                            patch.requires_start = static_cast<u32>(mtoks.size());
                            for (u32 ri = req_start; ri < req_end; ++ri)
                                mtoks.push_back(m_toks[ri]);
                            patch.requires_end = static_cast<u32>(mtoks.size());
                        }
                        for (u32 pi = 0; pi < params.size(); ++pi) {
                            auto& tp = params[pi];
                            if (tp.type_tok_end > tp.type_tok_start && tp.type_tok_end <= m_toks.size()) {
                                u32 nl = static_cast<u32>(mtoks.size());
                                for (u32 ci = tp.type_tok_start; ci < tp.type_tok_end; ++ci)
                                    mtoks.push_back(m_toks[ci]);
                                tp.type_tok_start = nl;
                                tp.type_tok_end   = static_cast<u32>(mtoks.size());
                            }
                            if (tp.has_constraint && tp.constraint_tok_end > tp.constraint_tok_start
                                && tp.constraint_tok_end <= m_toks.size()) {
                                u32 nl = static_cast<u32>(mtoks.size());
                                for (u32 ci = tp.constraint_tok_start; ci < tp.constraint_tok_end; ++ci)
                                    mtoks.push_back(m_toks[ci]);
                                tp.constraint_tok_start = nl;
                                tp.constraint_tok_end   = static_cast<u32>(mtoks.size());
                            }
                            if (tp.has_default && tp.default_tok_end > tp.default_tok_start
                                && tp.default_tok_end <= m_toks.size()) {
                                u32 nl = static_cast<u32>(mtoks.size());
                                for (u32 ci = tp.default_tok_start; ci < tp.default_tok_end; ++ci)
                                    mtoks.push_back(m_toks[ci]);
                                tp.default_tok_start = nl;
                                tp.default_tok_end   = static_cast<u32>(mtoks.size());
                            } else if (!tp.has_default && e->params[pi].has_default && e->tok_base != nullptr
                                       && e->params[pi].default_tok_end <= e->tok_len) {
                                u32 nl = static_cast<u32>(mtoks.size());
                                for (u32 ci = e->params[pi].default_tok_start; ci < e->params[pi].default_tok_end; ++ci)
                                    mtoks.push_back(e->tok_base[ci]);
                                tp.has_default       = true;
                                tp.default_tok_start = nl;
                                tp.default_tok_end   = static_cast<u32>(mtoks.size());
                            }
                        }
                        relink_brackets(mtoks);
                        token_t* arena_mt = m_sema.tu().sema_arena.alloc_array<token_t>(mtoks.size());
                        std::memcpy(arena_mt, mtoks.data(), mtoks.size() * sizeof(token_t));
                        patch.tok_base = arena_mt;
                        patch.tok_len  = static_cast<u32>(mtoks.size());
                    } else {
                        patch.requires_start = req_start;
                        patch.requires_end   = req_end;
                        patch.decl_tok_start = decl_start;
                        patch.decl_tok_end   = decl_end;
                        patch.tok_base       = m_toks.data();
                        patch.tok_len        = static_cast<u32>(m_toks.size());
                    }
                    patch.decl_seq = m_sema.current_decl_seq();
                    if (!params.empty()) {
                        patch.param_count = static_cast<u32>(params.size());
                        patch.params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
                        std::memcpy(patch.params, params.data(), params.size() * sizeof(template_param_t));
                    }
                    m_sema.set_frozen_tmpl_def(e, patch);
                    return;
                }
                // Keep default template arguments from the forward declaration where the definition omitted them,
                // while adopting the definition's parameter names & body!
                for (u32 pi = 0; pi < params.size(); ++pi) {
                    if (!params[pi].has_default && e->params[pi].has_default) {
                        params[pi].has_default       = true;
                        params[pi].default_tok_start = e->params[pi].default_tok_start;
                        params[pi].default_tok_end   = e->params[pi].default_tok_end;
                    }
                }
                if (e->tok_base == m_toks.data()) {
                    std::memcpy(e->params, params.data(), params.size() * sizeof(template_param_t));
                    e->requires_start = req_start;
                    e->requires_end   = req_end;
                    e->decl_tok_start = decl_start;
                    e->decl_tok_end   = decl_end;
                    e->decl_seq       = m_sema.current_decl_seq();
                    m_sema.bump_tmpl_def_epoch();
                    return;
                }
                break;
            }
        }
    }

    auto* td             = m_sema.tu().sema_arena.make<template_decl_t>();
    td->kind             = is_var_tmpl ? tmpl_kind_t::var_tmpl : tmpl_kind_t::func_tmpl;
    td->name             = decl_name;
    td->decl_seq         = m_sema.current_decl_seq();
    td->span             = span_t{start_off, m_toks[decl_start].offset + m_toks[decl_start].len};
    td->parent_ns        = m_sema.current_ns();
    td->parent_rec       = is_friend_tmpl ? nullptr : member_of;
    td->friend_of_rec    = is_friend_tmpl ? member_of : nullptr;
    td->access           = member_acc;
    td->is_member        = (!is_friend_tmpl && member_of != nullptr);
    td->is_friend        = is_friend_tmpl;
    td->is_static_member = is_static_mem;
    td->is_ctor          = is_ctor_tmpl;
    td->op_kind          = op_kind;
    td->requires_start   = req_start;
    td->requires_end     = req_end;
    td->decl_tok_start   = decl_start;
    td->decl_tok_end     = decl_end;
    td->tok_base         = m_toks.data();
    td->tok_len          = static_cast<u32>(m_toks.size());
    if (!params.empty()) {
        td->param_count = static_cast<u32>(params.size());
        td->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(params.size());
        std::memcpy(td->params, params.data(), params.size() * sizeof(template_param_t));
    }

    if (is_friend_tmpl && member_of != nullptr) {
        if (m_cur_lazy_env != nullptr && m_cur_lazy_env->param_count > 0u) {
            td->enclosing_pc     = m_cur_lazy_env->param_count;
            td->enclosing_params = const_cast<template_param_t*>(m_cur_lazy_env->params);
            td->enclosing_argc   = m_cur_lazy_env->arg_count;
            td->enclosing_args   = const_cast<template_arg_t*>(m_cur_lazy_env->args);
        }
        if (decl_name != sym_invalid) {
            m_sema.mark_template_name(decl_name);
            m_sema.add_ns_template(m_sema.current_ns(), decl_name, td);
            m_sema.add_friend_tmpl_func(member_of, decl_name, m_sema.current_ns());
        }
    } else if (out_member_tmpls != nullptr) {
        out_member_tmpls->push_back(td);
    } else if (decl_name != sym_invalid) {
        m_sema.declare_template(td);
    }
}

// ============================================================================
// Helper: Bind template parameters into scope for replay
// ============================================================================

namespace {

void bind_single_param(sema_t& sema, sym_id_t name, const template_arg_t& arg) {
    if (name == sym_invalid)
        return;
    sema.set_in_tmpl_bind_scope(true);
    if (arg.kind == tmpl_arg_kind_t::type_arg && arg.type != nullptr) {
        decl_t* td  = sema.make_transient_decl(decl_kind_t::typedef_decl, name, span_t{}, arg.type);
        td->storage = sc_typedef;
        td->flags  |= decl_flag_tmpl_dep;
        sema.declare_ordinary(td);
    } else if (arg.kind == tmpl_arg_kind_t::value_arg) {
        if (arg.ref_decl != nullptr) {
            sema.add_using_decl(arg.ref_decl, name);
        } else {
            type_t* vt     = arg.type != nullptr ? arg.type : sema.types().int_ty();
            decl_t* vd     = sema.make_decl(decl_kind_t::enum_const_decl, name, span_t{}, vt);
            vd->enum_value = arg.ival;
            vd->cxx_flags  = df_constexpr;
            vd->flags     |= decl_flag_tmpl_dep;
            sema.declare_ordinary(vd);
        }
    } else if (arg.kind == tmpl_arg_kind_t::template_arg && arg.tmpl != nullptr) {
        auto* alias            = sema.tu().sema_arena.make<template_decl_t>(*arg.tmpl);
        alias->name            = name;
        alias->is_tmpl_param   = true;
        alias->next_overload   = nullptr;
        alias->insts           = nullptr;
        alias->inst_hash_slots = nullptr;
        alias->inst_hash_cap   = 0u;
        alias->inst_count      = 0u;
        alias->alias_target    = arg.tmpl->alias_target != nullptr ? arg.tmpl->alias_target : arg.tmpl;
        sema.declare_template(alias);
    }
    sema.set_in_tmpl_bind_scope(false);
}

void bind_template_params(sema_t&                                               sema,
                          std::span<const template_param_t>                     params,
                          std::span<const template_arg_t>                       args,
                          const std::vector<std::pair<sym_id_t, template_arg_t>>& synth_binds,
                          bool                                                  skip_existing = false) {
    for (std::size_t i = 0; i < params.size() && i < args.size(); ++i) {
        if (!params[i].is_pack && params[i].name != sym_invalid) {
            if (skip_existing && sema.lookup_ordinary_current(params[i].name) != nullptr)
                continue;
            bind_single_param(sema, params[i].name, args[i]);
        }
    }
    for (const auto& [sym, arg] : synth_binds) {
        if (skip_existing && sema.lookup_ordinary_current(sym) != nullptr)
            continue;
        bind_single_param(sema, sym, arg);
    }
}

bool has_any_pack(std::span<const template_param_t> p1,
                  std::span<const template_param_t> p2 = {}) noexcept {
    for (const template_param_t& p : p1) {
        if (p.is_pack)
            return true;
    }
    for (const template_param_t& p : p2) {
        if (p.is_pack)
            return true;
    }
    return false;
}

// Normalize supplied args against template parameter list (filling defaults & bundling trailing packs).
bool normalize_template_args(parser_t&                       parser,
                             sema_t&                         sema,
                             const template_decl_t*          tmpl,
                             std::span<const template_arg_t> supplied,
                             std::vector<template_arg_t>&    out_args) {
    out_args.clear();
    if (tmpl == nullptr)
        return false;

    template_decl_t eff_buf;
    if (const frozen_tmpl_ext_t* fdef = sema.lookup_frozen_tmpl_def(tmpl)) {
        eff_buf                = *tmpl;
        eff_buf.tok_base       = fdef->tok_base;
        eff_buf.tok_len        = fdef->tok_len;
        eff_buf.decl_tok_start = fdef->decl_tok_start;
        eff_buf.decl_tok_end   = fdef->decl_tok_end;
        eff_buf.requires_start = fdef->requires_start;
        eff_buf.requires_end   = fdef->requires_end;
        eff_buf.decl_seq       = fdef->decl_seq;
        eff_buf.params         = fdef->params;
        eff_buf.param_count    = fdef->param_count;
        tmpl                   = &eff_buf;
    }

    // Fast path: exact arity, no packs, no defaults, and no dependent non-type parameter types.
    // Avoids scope push/pop, class-stack swap, and per-parameter decl allocations on 80%+ of calls
    // (including almost all InstCache hits!).
    if (supplied.size() == tmpl->param_count) {
        bool fast_ok = true;
        for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
            const template_param_t& p = tmpl->params[pi];
            const template_arg_t&   a = supplied[pi];
            if (p.is_pack || a.kind == tmpl_arg_kind_t::default_arg) {
                fast_ok = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::type_param) {
                if (a.kind != tmpl_arg_kind_t::type_arg || a.type == nullptr || a.type->is_error()) {
                    fast_ok = false;
                    break;
                }
            } else if (p.kind == tmpl_param_kind_t::template_param) {
                if (a.kind != tmpl_arg_kind_t::template_arg || a.tmpl == nullptr) {
                    fast_ok = false;
                    break;
                }
            } else if (p.kind == tmpl_param_kind_t::nontype_param) {
                if (a.kind != tmpl_arg_kind_t::value_arg) {
                    fast_ok = false;
                    break;
                }
                if (tmpl->tok_base != nullptr && p.type_tok_end > p.type_tok_start) {
                    if (p.type_tok_end != p.type_tok_start + 1u
                        || tmpl->tok_base[p.type_tok_start].kind != tok_kind_t::ident) {
                        fast_ok = false;
                        break;
                    }
                    sym_id_t ts = tmpl->tok_base[p.type_tok_start].sym;
                    if (ts != sym_kw_bool && ts != sym_kw_int && ts != sym_kw_long
                        && ts != sym_kw_short && ts != sym_kw_char && ts != sym_kw_unsigned) {
                        fast_ok = false;
                        break;
                    }
                }
            }
        }
        if (fast_ok) {
            out_args.reserve(tmpl->param_count);
            for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
                const template_param_t& p = tmpl->params[pi];
                template_arg_t          a = supplied[pi];
                if (p.kind == tmpl_param_kind_t::nontype_param && tmpl->tok_base != nullptr
                    && p.type_tok_end == p.type_tok_start + 1u) {
                    sym_id_t ts = tmpl->tok_base[p.type_tok_start].sym;
                    if (ts == sym_kw_bool) {
                        a.ival        = (a.ival != 0 ? 1 : 0);
                        a.type        = sema.types().bool_ty();
                        a.is_unsigned = false;
                    } else if (ts == sym_kw_int) {
                        a.type        = sema.types().int_ty();
                        a.is_unsigned = false;
                    } else if (ts == sym_kw_long) {
                        a.type        = sema.types().long_ty();
                        a.is_unsigned = false;
                    } else if (ts == sym_kw_short) {
                        a.type        = sema.types().short_ty();
                        a.is_unsigned = false;
                    } else if (ts == sym_kw_char) {
                        a.type        = sema.types().char_ty();
                        a.is_unsigned = !sema.types().char_is_signed();
                    } else if (ts == sym_kw_unsigned) {
                        a.type        = sema.types().uint_ty();
                        a.is_unsigned = true;
                    }
                }
                out_args.push_back(a);
            }
            return true;
        }
    }

    std::size_t si = 0u;
    ns_decl_t* saved_ns = sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        sema.set_current_ns(tmpl->parent_ns);
    auto saved_cls = sema.swap_class_stack(tmpl->parent_rec);
    sema.push_scope();
    if (tmpl->parent_rec != nullptr && tmpl->parent_rec->name != sym_invalid) {
        bool prev_tbs = sema.in_tmpl_bind_scope();
        sema.set_in_tmpl_bind_scope(true);
        decl_t* icn_tag = sema.make_transient_decl(decl_kind_t::record_decl, tmpl->parent_rec->name,
                                                   tmpl->parent_rec->span, tmpl->parent_rec->self_type);
        icn_tag->record = tmpl->parent_rec;
        sema.declare_tag(icn_tag);
        sema.set_in_tmpl_bind_scope(prev_tbs);
    }
    if (tmpl->enclosing_pc > 0u) {
        bind_template_params(sema,
                             std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc),
                             std::span<const template_arg_t>(tmpl->enclosing_args, tmpl->enclosing_argc),
                             {}, true);
        sema.push_scope();
    }
    auto leave_norm = [&]() {
        if (tmpl->enclosing_pc > 0u)
            sema.pop_scope();
        sema.pop_scope();
        sema.restore_class_stack(std::move(saved_cls));
        sema.set_current_ns(saved_ns);
    };

    std::vector<template_param_t> norm_params;
    std::vector<template_arg_t>   norm_args;
    bool                          has_norm_pack = false;
    if (tmpl->enclosing_pc > 0u) {
        for (u32 ei = 0u; ei < tmpl->enclosing_pc && ei < tmpl->enclosing_argc; ++ei) {
            if (tmpl->enclosing_params[ei].is_pack)
                has_norm_pack = true;
            norm_params.push_back(tmpl->enclosing_params[ei]);
            norm_args.push_back(tmpl->enclosing_args[ei]);
        }
    }

    for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
        const template_param_t& p = tmpl->params[pi];

        if (p.is_pack) {
            // Fast path: reuse already-bundled pack_arg directly without re-allocating in sema_arena
            // when no NTTP canonicalization is needed!
            if (si < supplied.size() && supplied[si].kind == tmpl_arg_kind_t::pack_arg
                && p.kind != tmpl_param_kind_t::nontype_param) {
                bool ok = true;
                for (u32 k = 0; k < supplied[si].pack_count; ++k) {
                    const template_arg_t& pe = supplied[si].pack_items[k];
                    if (pe.kind == tmpl_arg_kind_t::type_arg && pe.type != nullptr && pe.type->is_error()) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) {
                    leave_norm();
                    return false;
                }
                template_arg_t pk = supplied[si++];
                out_args.push_back(pk);
                norm_params.push_back(p);
                norm_args.push_back(pk);
                has_norm_pack = true;
                continue;
            }
            // If `supplied[si]` is already a pre-bundled `pack_arg` (e.g. from function template deduction with
            // multiple packs or trailing defaulted SFINAE params), consume ONLY that pack_arg and continue!
            std::vector<template_arg_t> elems;
            if (si < supplied.size() && supplied[si].kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 k = 0; k < supplied[si].pack_count; ++k) {
                    const template_arg_t& pe = supplied[si].pack_items[k];
                    if (pe.kind == tmpl_arg_kind_t::type_arg && pe.type != nullptr && pe.type->is_error()) {
                        leave_norm();
                        return false;
                    }
                    elems.push_back(pe);
                }
                ++si;
            } else {
                while (si < supplied.size()) {
                    if (supplied[si].kind == tmpl_arg_kind_t::pack_arg) {
                        for (u32 k = 0; k < supplied[si].pack_count; ++k) {
                            const template_arg_t& pe = supplied[si].pack_items[k];
                            if (pe.kind == tmpl_arg_kind_t::type_arg && pe.type != nullptr && pe.type->is_error()) {
                                leave_norm();
                                return false;
                            }
                            elems.push_back(pe);
                        }
                    } else {
                        if (supplied[si].kind == tmpl_arg_kind_t::type_arg && supplied[si].type != nullptr
                            && supplied[si].type->is_error()) {
                            leave_norm();
                            return false;
                        }
                        elems.push_back(supplied[si]);
                    }
                    ++si;
                }
            }
            // Canonicalize integral/enum NTTP pack elements to the parameter's element type
            // so `std::index_sequence<0, 1>` matches `std::make_index_sequence<2>` (`integer_sequence<size_t, 0UL, 1UL>`)!
            if (p.kind == tmpl_param_kind_t::nontype_param && tmpl->tok_base != nullptr
                && p.type_tok_end > p.type_tok_start && !elems.empty()) {
                type_t* pk_nt_ty = nullptr;
                if (p.type_tok_end == p.type_tok_start + 1u
                    && tmpl->tok_base[p.type_tok_start].kind == tok_kind_t::ident) {
                    sym_id_t ts = tmpl->tok_base[p.type_tok_start].sym;
                    if (ts == sym_kw_bool)          pk_nt_ty = sema.types().bool_ty();
                    else if (ts == sym_kw_int)      pk_nt_ty = sema.types().int_ty();
                    else if (ts == sym_kw_long)     pk_nt_ty = sema.types().long_ty();
                    else if (ts == sym_kw_unsigned) pk_nt_ty = sema.types().uint_ty();
                    else if (decl_t* td = sema.lookup_type(ts); td != nullptr && td->type != nullptr)
                        pk_nt_ty = td->type->unq;
                }
                if (pk_nt_ty != nullptr && (pk_nt_ty->is_integer() || pk_nt_ty->is_enum())) {
                    bool is_b = pk_nt_ty->is_bool();
                    bool is_u = pk_nt_ty->is_integer() ? !pk_nt_ty->is_signed() : false;
                    for (template_arg_t& el : elems) {
                        if (el.kind == tmpl_arg_kind_t::value_arg) {
                            el.type        = pk_nt_ty;
                            el.is_unsigned = is_u;
                            if (is_b)
                                el.ival = (el.ival != 0 ? 1 : 0);
                        }
                    }
                }
            }
            template_arg_t pk;
            pk.kind       = tmpl_arg_kind_t::pack_arg;
            pk.pack_count = static_cast<u32>(elems.size());
            if (!elems.empty()) {
                auto* arr = sema.tu().sema_arena.alloc_array<template_arg_t>(elems.size());
                std::memcpy(arr, elems.data(), elems.size() * sizeof(template_arg_t));
                pk.pack_items = arr;
            }
            out_args.push_back(pk);
            norm_params.push_back(p);
            norm_args.push_back(pk);
            has_norm_pack = true;
            continue;
        }

        // For non-type template parameters whose type may be dependent/SFINAE (e.g. `__enable_if_t<COND, int> = 0`),
        // evaluate the non-type parameter's type in the bound scope!
        bool    is_bool_nt = false;
        type_t* nt_ty      = nullptr;
        if (p.kind == tmpl_param_kind_t::nontype_param && tmpl->tok_base != nullptr
            && p.type_tok_end > p.type_tok_start) {
            if (p.type_tok_end == p.type_tok_start + 1u
                && tmpl->tok_base[p.type_tok_start].kind == tok_kind_t::ident) {
                sym_id_t ts = tmpl->tok_base[p.type_tok_start].sym;
                if (ts == sym_kw_bool) {
                    is_bool_nt = true;
                    nt_ty      = sema.types().bool_ty();
                } else if (ts == sym_kw_int) {
                    nt_ty = sema.types().int_ty();
                } else if (ts == sym_kw_long) {
                    nt_ty = sema.types().long_ty();
                } else if (ts == sym_kw_short) {
                    nt_ty = sema.types().short_ty();
                } else if (ts == sym_kw_char) {
                    nt_ty = sema.types().char_ty();
                } else if (ts == sym_kw_unsigned) {
                    nt_ty = sema.types().uint_ty();
                } else if (decl_t* td = sema.lookup_type(ts); td != nullptr && td->type != nullptr) {
                    nt_ty      = td->type->unq;
                    is_bool_nt = nt_ty->is_bool();
                }
            } else {
                std::vector<token_t>                             ty_toks;
                std::vector<std::pair<sym_id_t, template_arg_t>> pk_synth;
                std::span<const token_t>                         ty_view(tmpl->tok_base + p.type_tok_start,
                                                                         p.type_tok_end - p.type_tok_start);
                if (has_norm_pack) {
                    ty_toks = expand_template_packs(ty_view, norm_params, norm_args, sema, pk_synth);
                    if (!pk_synth.empty())
                        bind_template_params(sema, {}, {}, pk_synth, true);
                    relink_brackets(ty_toks);
                    ty_view = ty_toks;
                }
                // Strip embedded declarator name from function/member-pointer NTTP (`bool (*IsExp)(TK)` -> `bool (*)(TK)`).
                if (p.name != sym_invalid) {
                    bool has_name = false;
                    for (const token_t& tk : ty_view) {
                        if (tk.kind == tok_kind_t::ident && tk.sym == p.name) {
                            has_name = true;
                            break;
                        }
                    }
                    if (has_name) {
                        std::vector<token_t> stripped;
                        stripped.reserve(ty_view.size());
                        for (const token_t& tk : ty_view) {
                            if (tk.kind == tok_kind_t::ident && tk.sym == p.name)
                                continue;
                            stripped.push_back(tk);
                        }
                        relink_brackets(stripped);
                        ty_toks = std::move(stripped);
                        ty_view = ty_toks;
                    }
                }
                parser_t tsub(ty_view, sema);
                sema.set_active_parser(&tsub);
                bool prev_serr = sema.spec_had_error();
                if (sema.speculating())
                    sema.clear_spec_error();
                nt_ty = tsub.parse_type_name();
                bool failed = (nt_ty == nullptr || nt_ty->is_error() || (sema.speculating() && sema.spec_had_error()));
                sema.set_active_parser(&parser);
                if (failed) {
                    leave_norm();
                    return false;
                }
                if (!prev_serr && sema.speculating())
                    sema.clear_spec_error();
                if (nt_ty->unq->is_bool())
                    is_bool_nt = true;
            }
        }

        bool has_sup = (si < supplied.size() && supplied[si].kind != tmpl_arg_kind_t::default_arg);
        if (si < supplied.size() && supplied[si].kind == tmpl_arg_kind_t::default_arg)
            ++si;
        if (has_sup) {
            template_arg_t a = supplied[si++];
            if (a.kind == tmpl_arg_kind_t::type_arg && a.type != nullptr && a.type->is_error()) {
                leave_norm();
                return false;
            }
            if (a.kind == tmpl_arg_kind_t::value_arg) {
                if (is_bool_nt) {
                    a.ival        = (a.ival != 0 ? 1 : 0);
                    a.type        = sema.types().bool_ty();
                    a.is_unsigned = false;
                } else if (nt_ty != nullptr && (nt_ty->unq->is_integer() || nt_ty->unq->is_enum())) {
                    // ISO C++ [temp.arg.nontype]/2: convert integral/enum NTTP argument to parameter type
                    // so `in_place_index_t<0>` and `in_place_index_t<0UL>` canonicalize to the same specialization!
                    a.type        = nt_ty->unq;
                    a.is_unsigned = nt_ty->unq->is_integer() ? !nt_ty->unq->is_signed() : false;
                } else if (nt_ty != nullptr && a.ref_decl != nullptr
                           && a.ref_decl->kind == decl_kind_t::func_decl
                           && a.ref_decl->next_overload != nullptr) {
                    // ISO C++ [over.over]/1: select the overload matching the NTTP function type
                    // (e.g. `template<double Func(double, double)>` instantiated with `std::atan2`).
                    type_t* tgt = nt_ty->non_ref();
                    if (tgt->is_pointer() && tgt->pointee != nullptr)
                        tgt = tgt->pointee->unq;
                    if (tgt->is_func()) {
                        for (decl_t* cand = a.ref_decl; cand != nullptr; cand = cand->next_overload) {
                            if (cand->kind == decl_kind_t::func_decl && cand->type != nullptr
                                && sema.types().same_type(cand->type, tgt, true)) {
                                a.ref_decl = cand;
                                a.type     = cand->type;
                                break;
                            }
                        }
                    }
                }
            }
            out_args.push_back(a);
            norm_params.push_back(p);
            norm_args.push_back(a);
            bind_single_param(sema, p.name, a);
        } else if (p.has_default && tmpl->tok_base != nullptr && p.default_tok_end > p.default_tok_start) {
            std::vector<token_t>                             def_toks;
            std::vector<std::pair<sym_id_t, template_arg_t>> def_synth;
            std::span<const token_t>                         def_view(tmpl->tok_base + p.default_tok_start,
                                                                      p.default_tok_end - p.default_tok_start);
            bool need_copy = has_norm_pack;
            u32  extra_gt  = 0u;
            if (!need_copy && p.default_tok_end < tmpl->tok_len
                && tmpl->tok_base[p.default_tok_end].kind == tok_kind_t::greater_greater) {
                u32 open_a = 0u;
                for (const token_t& dt : def_view) {
                    if (dt.kind == tok_kind_t::less) ++open_a;
                    else if (dt.kind == tok_kind_t::greater && open_a > 0u) --open_a;
                    else if (dt.kind == tok_kind_t::greater_greater) open_a = open_a >= 2u ? open_a - 2u : 0u;
                }
                if (open_a > 0u) {
                    need_copy = true;
                    extra_gt  = open_a;
                }
            }
            if (need_copy) {
                if (has_norm_pack) {
                    def_toks = expand_template_packs(def_view, norm_params, norm_args, sema, def_synth);
                    if (!def_synth.empty())
                        bind_template_params(sema, {}, {}, def_synth, true);
                    if (p.default_tok_end < tmpl->tok_len
                        && tmpl->tok_base[p.default_tok_end].kind == tok_kind_t::greater_greater) {
                        u32 open_a = 0u;
                        for (const token_t& dt : def_toks) {
                            if (dt.kind == tok_kind_t::less) ++open_a;
                            else if (dt.kind == tok_kind_t::greater && open_a > 0u) --open_a;
                            else if (dt.kind == tok_kind_t::greater_greater) open_a = open_a >= 2u ? open_a - 2u : 0u;
                        }
                        extra_gt = open_a;
                    }
                } else {
                    def_toks.assign(def_view.begin(), def_view.end());
                }
                for (u32 k = 0u; k < extra_gt; ++k)
                    def_toks.push_back(make_punct_tok(tok_kind_t::greater, tmpl->tok_base[p.default_tok_end].offset));
                relink_brackets(def_toks);
                def_view = def_toks;
            }
            parser_t sub(def_view, sema);
            sema.set_active_parser(&sub);

            template_arg_t da;
            if (p.kind == tmpl_param_kind_t::type_param) {
                da.kind = tmpl_arg_kind_t::type_arg;
                da.type = sub.parse_type_name();
                if (da.type == nullptr || da.type->is_error() || (sema.speculating() && sema.spec_had_error())) {
                    sema.set_active_parser(&parser);
                    leave_norm();
                    return false;
                }
            } else if (p.kind == tmpl_param_kind_t::nontype_param) {
                expr_t*     e  = sub.parse_expression();
                const_val_t cv = sema.eval_const_int(e);
                da.kind        = tmpl_arg_kind_t::value_arg;
                da.type        = nt_ty != nullptr ? nt_ty->unq : (e != nullptr ? e->type->unq : sema.types().int_ty());
                da.ival        = cv.valid ? cv.val : 0;
                da.is_unsigned = cv.is_unsigned;
                if (is_bool_nt) {
                    da.ival        = (da.ival != 0 ? 1 : 0);
                    da.type        = sema.types().bool_ty();
                    da.is_unsigned = false;
                }
            }
            sema.set_active_parser(&parser);
            out_args.push_back(da);
            bind_single_param(sema, p.name, da);
        } else {
            leave_norm();
            return false;
        }
    }

    leave_norm();
    return true;
}

// Pattern match a single partial-specialization argument token slice against a concrete template_arg_t.
bool match_spec_pattern(std::span<const token_t>          pat,
                        const template_arg_t&             concrete,
                        std::span<const template_param_t> spec_params,
                        std::span<template_arg_t>         deduced,
                        std::span<u8>                     is_bound,
                        sema_t&                           sema,
                        u32&                              out_specificity,
                        std::span<const u8>               explicit_bound  = {},
                        bool                              allow_qual_conv = false) {
    if (pat.empty())
        return false;

    auto find_sparam = [&](sym_id_t s) -> i32 {
        for (u32 i = 0; i < spec_params.size(); ++i) {
            if (spec_params[i].name == s)
                return static_cast<i32>(i);
        }
        return -1;
    };

    auto bind_check = [&](u32 idx, const template_arg_t& val) -> bool {
        if (!explicit_bound.empty() && idx < explicit_bound.size() && explicit_bound[idx] != 0u)
            return true; // Explicitly specified template arg converts via normal overload resolution.
        if (is_bound[idx]) {
            if (!same_template_arg(sema.types(), deduced[idx], val))
                return false;
            ++out_specificity; // Repeated template param (`<T, T>` vs `<T, U>`) is strictly more specialized.
            return true;
        }
        deduced[idx]  = val;
        is_bound[idx] = 1u;
        return true;
    };

    // Case 0: Template-template argument matching (`template <class...> class _Op`).
    if (concrete.kind == tmpl_arg_kind_t::template_arg) {
        if (pat.size() == 1u && pat[0].kind == tok_kind_t::ident) {
            i32 idx = find_sparam(pat[0].sym);
            if (idx >= 0 && spec_params[idx].kind == tmpl_param_kind_t::template_param)
                return bind_check(static_cast<u32>(idx), concrete);
            if (template_decl_t* pt = sema.lookup_template(pat[0].sym)) {
                template_decl_t* a = pt->alias_target ? pt->alias_target : pt;
                template_decl_t* b = concrete.tmpl && concrete.tmpl->alias_target
                                         ? concrete.tmpl->alias_target
                                         : concrete.tmpl;
                if (a == b) {
                    out_specificity += 3u;
                    return true;
                }
            }
        }
        return false;
    }

    // Case 1: Value argument matching.
    if (concrete.kind == tmpl_arg_kind_t::value_arg) {
        if (pat.size() == 1u && pat[0].kind == tok_kind_t::ident) {
            i32 idx = find_sparam(pat[0].sym);
            if (idx >= 0 && spec_params[idx].kind == tmpl_param_kind_t::nontype_param)
                return bind_check(static_cast<u32>(idx), concrete);
            if (pat[0].sym == sym_kw_true) {
                ++out_specificity;
                return concrete.ival != 0;
            }
            if (pat[0].sym == sym_kw_false) {
                ++out_specificity;
                return concrete.ival == 0;
            }
        }
        // Evaluate constant integer expression in pattern (with already-deduced spec params bound!).
        u64             saved_ep  = sema.persist_epoch();
        arena_t::mark_t sema_mark = sema.tu().sema_arena.mark();
        arena_t::mark_t ast_mark  = sema.tu().ast_arena.mark();
        auto      tx        = sema.undo().begin();
        bool      prev_sp   = sema.speculating();
        bool      prev_serr = sema.spec_had_error();
        parser_t* prev_p    = sema.active_parser();
        sema.set_speculating(true);
        sema.clear_spec_error();
        sema.push_scope();
        for (std::size_t bi = 0; bi < spec_params.size() && bi < deduced.size(); ++bi) {
            if (!is_bound[bi] || spec_params[bi].name == sym_invalid)
                continue;
            bind_single_param(sema, spec_params[bi].name, deduced[bi]);
        }
        parser_t    sub(pat, sema);
        sema.set_active_parser(&sub);
        expr_t*     e   = sub.parse_expression();
        const_val_t cv  = sema.eval_const_int(e);
        bool        ok  = (!sema.spec_had_error() && cv.valid && cv.val == concrete.ival);
        sema.set_active_parser(prev_p);
        sema.pop_scope();
        sema.set_speculating(prev_sp);
        if (!prev_serr)
            sema.clear_spec_error();
        tx.rollback();
        if (sema.persist_epoch() == saved_ep) {
            sema.tu().sema_arena.rewind(sema_mark);
            sema.tu().ast_arena.rewind(ast_mark);
        }
        if (ok) {
            out_specificity += 2u;
            return true;
        }
        return false;
    }

    if (concrete.kind != tmpl_arg_kind_t::type_arg || concrete.type == nullptr)
        return false;

    type_t*     ty = concrete.type;
    std::size_t lo = 0u;
    std::size_t hi = pat.size();

    // Strip ONLY trailing (top-level) cv-qualifiers BEFORE checking trailing `*`/`&`/`&&`/`[]`!
    // Leading `const` in `const T*` or `const T&` applies to the pointee/referent, NOT the pointer/reference itself.
    {
        u8 top_quals = qual_none;
        while (hi > lo && pat[hi - 1u].kind == tok_kind_t::ident
               && (pat[hi - 1u].sym == sym_kw_const || pat[hi - 1u].sym == sym_kw_volatile)) {
            if (pat[hi - 1u].sym == sym_kw_const) top_quals |= qual_const;
            if (pat[hi - 1u].sym == sym_kw_volatile) top_quals |= qual_volatile;
            --hi;
        }
        if (top_quals != qual_none) {
            if (!allow_qual_conv && (ty->is_reference() || (ty->quals & top_quals) != top_quals))
                return false;
            out_specificity += 2u;
            ty = sema.types().qual_of(ty->unq, static_cast<u8>(ty->quals & ~top_quals));
        }
    }

    if (lo >= hi)
        return false;

    // Trailing `&`, `&&`, `*`, `[]`, `[N]`!
    tok_kind_t tail = pat[hi - 1u].kind;
    if (tail == tok_kind_t::amp) {
        if (!ty->is_lvalue_ref())
            return false;
        out_specificity += 3u;
        template_arg_t inner{tmpl_arg_kind_t::type_arg, false, ty->pointee, 0, nullptr, nullptr, 0};
        return match_spec_pattern(pat.subspan(lo, hi - lo - 1u), inner, spec_params, deduced, is_bound, sema, out_specificity, explicit_bound, allow_qual_conv);
    }
    if (tail == tok_kind_t::amp_amp) {
        if (!ty->is_rvalue_ref())
            return false;
        out_specificity += 3u;
        template_arg_t inner{tmpl_arg_kind_t::type_arg, false, ty->pointee, 0, nullptr, nullptr, 0};
        return match_spec_pattern(pat.subspan(lo, hi - lo - 1u), inner, spec_params, deduced, is_bound, sema, out_specificity, explicit_bound, allow_qual_conv);
    }
    if (tail == tok_kind_t::star) {
        // Pointer-to-member pattern `_Ret _Class::*` (e.g. `libc++` `__member_pointer_class_type<_Ret _Class::*>`).
        if (hi - lo >= 3u && pat[hi - 2u].kind == tok_kind_t::colon_colon) {
            if (!ty->is_member_ptr() || ty->mptr.cls == nullptr || ty->mptr.member == nullptr)
                return false;
            // Scan backward from `::*` across `_Class` (identifier, optional `<...>`, optional `ns::` prefix).
            std::size_t cls_lo = hi - 2u;
            if (cls_lo > lo && pat[cls_lo - 1u].kind == tok_kind_t::greater) {
                u32 ad = 1u;
                --cls_lo;
                while (cls_lo > lo && ad > 0u) {
                    --cls_lo;
                    if (pat[cls_lo].kind == tok_kind_t::greater) ++ad;
                    else if (pat[cls_lo].kind == tok_kind_t::less) --ad;
                }
            }
            if (cls_lo > lo && pat[cls_lo - 1u].kind == tok_kind_t::ident)
                --cls_lo;
            while (cls_lo >= lo + 2u && pat[cls_lo - 1u].kind == tok_kind_t::colon_colon
                   && pat[cls_lo - 2u].kind == tok_kind_t::ident) {
                cls_lo -= 2u;
            }
            if (cls_lo > lo) {
                out_specificity += 4u;
                template_arg_t cls_arg{tmpl_arg_kind_t::type_arg, false, ty->mptr.cls->self_type, 0, nullptr, nullptr, 0};
                template_arg_t mem_arg{tmpl_arg_kind_t::type_arg, false, ty->mptr.member, 0, nullptr, nullptr, 0};
                if (!match_spec_pattern(pat.subspan(cls_lo, (hi - 2u) - cls_lo), cls_arg,
                                        spec_params, deduced, is_bound, sema, out_specificity, explicit_bound, false)) {
                    return false;
                }
                return match_spec_pattern(pat.subspan(lo, cls_lo - lo), mem_arg,
                                          spec_params, deduced, is_bound, sema, out_specificity, explicit_bound, false);
            }
            return false;
        }
        if (!ty->is_pointer())
            return false;
        out_specificity += 3u;
        template_arg_t inner{tmpl_arg_kind_t::type_arg, false, ty->pointee, 0, nullptr, nullptr, 0};
        return match_spec_pattern(pat.subspan(lo, hi - lo - 1u), inner, spec_params, deduced, is_bound, sema, out_specificity, explicit_bound, allow_qual_conv);
    }

    // Now strip leading cv-qualifiers (`const T`, `volatile T`, `const Foo<T>`) since no outer `*`/`&` remains!
    {
        u8 req_quals = qual_none;
        while (lo < hi && pat[lo].kind == tok_kind_t::ident
               && (pat[lo].sym == sym_kw_const || pat[lo].sym == sym_kw_volatile)) {
            if (pat[lo].sym == sym_kw_const) req_quals |= qual_const;
            if (pat[lo].sym == sym_kw_volatile) req_quals |= qual_volatile;
            ++lo;
        }
        if (req_quals != qual_none) {
            if (!allow_qual_conv && (ty->is_reference() || (ty->quals & req_quals) != req_quals))
                return false;
            out_specificity += 2u;
            ty = sema.types().qual_of(ty->unq, static_cast<u8>(ty->quals & ~req_quals));
        }
    }

    if (lo >= hi)
        return false;
    if (tail == tok_kind_t::r_bracket) {
        // Find matching `[`
        std::size_t lb = hi - 1u;
        while (lb > lo && pat[lb].kind != tok_kind_t::l_bracket)
            --lb;
        if (lb > lo && pat[lb].kind == tok_kind_t::l_bracket) {
            if (!ty->is_array())
                return false;
            bool pat_unbounded = (lb + 1u == hi - 1u);
            bool ty_unbounded  = (ty->flags & tyf_incomplete_array) != 0;
            if (pat_unbounded != ty_unbounded)
                return false;
            out_specificity += 3u;
            if (!pat_unbounded) {
                template_arg_t dim_arg{tmpl_arg_kind_t::value_arg, true, sema.types().size_ty(),
                                       static_cast<i64>(ty->arr.count), nullptr, nullptr, 0};
                if (!match_spec_pattern(pat.subspan(lb + 1u, hi - 1u - (lb + 1u)), dim_arg,
                                        spec_params, deduced, is_bound, sema, out_specificity)) {
                    return false;
                }
            }
            template_arg_t inner{tmpl_arg_kind_t::type_arg, false, ty->arr.elem, 0, nullptr, nullptr, 0};
            return match_spec_pattern(pat.subspan(lo, lb - lo), inner, spec_params, deduced, is_bound, sema, out_specificity);
        }
    }

    // Function type pattern `Ret(Args...)`!
    if (tail == tok_kind_t::r_paren && ty->is_func()) {
        std::size_t lp = hi - 1u;
        u32         dp = 1u;
        while (lp > lo && dp > 0u) {
            --lp;
            if (pat[lp].kind == tok_kind_t::r_paren) ++dp;
            else if (pat[lp].kind == tok_kind_t::l_paren) --dp;
        }
        if (lp > lo && pat[lp].kind == tok_kind_t::l_paren) {
            out_specificity += 4u;
            template_arg_t ret_arg{tmpl_arg_kind_t::type_arg, false, ty->fn.ret, 0, nullptr, nullptr, 0};
            if (!match_spec_pattern(pat.subspan(lo, lp - lo), ret_arg, spec_params, deduced, is_bound, sema, out_specificity))
                return false;

            // Split param list inside `(...)` by top-level comma.
            std::span<const token_t>                  inner_p = pat.subspan(lp + 1u, hi - 1u - (lp + 1u));
            std::vector<std::span<const token_t>>     pparts;
            std::size_t                               ps = 0u;
            u32                                       d  = 0u;
            for (std::size_t k = 0; k < inner_p.size(); ++k) {
                if (is_open_bracket(inner_p[k].kind) || inner_p[k].kind == tok_kind_t::less) ++d;
                else if (is_close_bracket(inner_p[k].kind) || inner_p[k].kind == tok_kind_t::greater) { if (d > 0u) --d; }
                else if (d == 0u && inner_p[k].kind == tok_kind_t::comma) {
                    pparts.push_back(inner_p.subspan(ps, k - ps));
                    ps = k + 1u;
                }
            }
            if (ps < inner_p.size())
                pparts.push_back(inner_p.subspan(ps));

            // Check if trailing pack `Args...`
            if (!pparts.empty() && pparts.back().size() == 2u
                && pparts.back()[0].kind == tok_kind_t::ident
                && pparts.back()[1].kind == tok_kind_t::ellipsis) {
                i32 pidx = find_sparam(pparts.back()[0].sym);
                if (pidx >= 0 && spec_params[pidx].is_pack && ty->fn.param_count >= pparts.size() - 1u) {
                    for (std::size_t k = 0; k + 1u < pparts.size(); ++k) {
                        template_arg_t pa{tmpl_arg_kind_t::type_arg, false, ty->fn.params[k], 0, nullptr, nullptr, 0};
                        if (!match_spec_pattern(pparts[k], pa, spec_params, deduced, is_bound, sema, out_specificity))
                            return false;
                    }
                    u32            rem = ty->fn.param_count - static_cast<u32>(pparts.size() - 1u);
                    template_arg_t pk;
                    pk.kind       = tmpl_arg_kind_t::pack_arg;
                    pk.pack_count = rem;
                    if (rem > 0u) {
                        auto* arr = sema.tu().sema_arena.alloc_array<template_arg_t>(rem);
                        for (u32 k = 0; k < rem; ++k)
                            arr[k] = template_arg_t{tmpl_arg_kind_t::type_arg, false,
                                                    ty->fn.params[pparts.size() - 1u + k], 0, nullptr, nullptr, 0};
                        pk.pack_items = arr;
                    }
                    return bind_check(static_cast<u32>(pidx), pk);
                }
            }

            if (pparts.size() != ty->fn.param_count)
                return false;
            for (std::size_t k = 0; k < pparts.size(); ++k) {
                template_arg_t pa{tmpl_arg_kind_t::type_arg, false, ty->fn.params[k], 0, nullptr, nullptr, 0};
                if (!match_spec_pattern(pparts[k], pa, spec_params, deduced, is_bound, sema, out_specificity))
                    return false;
            }
            return true;
        }
    }

    // Class template specialization pattern `[qual::]Tmpl<PatArgs...>` OR template-template parameter `TT<PatArgs...>`
    // OR alias-template-id pattern (`index_sequence<_Idx...>` -> `integer_sequence<size_t, _Idx...>`)!
    {
        std::size_t      tlo   = lo;
        ns_decl_t*       qns   = nullptr;
        record_decl_t*   qrec  = nullptr;
        bool             qglob = false;
        if (tlo < hi && pat[tlo].kind == tok_kind_t::colon_colon) {
            qns   = sema.tu().global_ns;
            qglob = true;
            ++tlo;
        }
        while (tlo + 1u < hi && pat[tlo].kind == tok_kind_t::ident && pat[tlo + 1u].kind == tok_kind_t::colon_colon) {
            sym_id_t seg = pat[tlo].sym;
            if (qrec != nullptr) {
                decl_t* sub = sema.lookup_in_record(qrec, seg);
                qrec        = (sub != nullptr && sub->type != nullptr && sub->type->unq->is_record())
                                  ? sub->type->unq->record
                                  : nullptr;
            } else if (qns != nullptr) {
                if (ns_decl_t* sub = sema.lookup_sub_namespace(qns, seg)) {
                    qns = sub;
                } else if (decl_t* d = sema.lookup_in_namespace(qns, seg, true);
                           d != nullptr && d->type != nullptr && d->type->unq->is_record()) {
                    qrec = d->type->unq->record;
                    qns  = nullptr;
                } else {
                    qns = nullptr;
                }
            } else {
                ns_decl_t* found_ns = nullptr;
                for (ns_decl_t* ns = sema.current_ns(); ns != nullptr && found_ns == nullptr; ns = ns->parent)
                    found_ns = sema.lookup_sub_namespace(ns, seg);
                if (found_ns != nullptr) {
                    qns = found_ns;
                } else if (decl_t* d = sema.lookup_type(seg);
                           d != nullptr && d->type != nullptr && d->type->unq->is_record()) {
                    qrec = d->type->unq->record;
                }
            }
            tlo += 2u;
        }
        if (tlo + 2u < hi && pat[tlo].kind == tok_kind_t::ident && pat[tlo + 1u].kind == tok_kind_t::less) {
            bool             has_qual = (tlo > lo || qglob);
            i32              tti      = has_qual ? -1 : find_sparam(pat[tlo].sym);
            bool             is_ttp   = (tti >= 0 && spec_params[tti].kind == tmpl_param_kind_t::template_param);
            template_decl_t* pt       = nullptr;
            if (!is_ttp) {
                if (qrec != nullptr)      pt = sema.lookup_template_in_record(qrec, pat[tlo].sym);
                else if (qns != nullptr)  pt = sema.lookup_template_in_namespace(qns, pat[tlo].sym, true);
                else if (!has_qual)       pt = sema.lookup_template(pat[tlo].sym);
            }
            while (pt != nullptr && pt->alias_target != nullptr)
                pt = pt->alias_target;
            std::size_t orig_lo = lo;
            lo                  = tlo;
            if (!is_ttp && pt != nullptr && pt->kind == tmpl_kind_t::alias_tmpl
                && pt->tok_base != nullptr && pt->decl_tok_end > pt->decl_tok_start) {
                std::size_t aclose = hi - 1u;
                // Only syntactically expand an alias template pattern (e.g. `index_sequence<_Idx...>`)
                // when `pat` contains an UNBOUND template parameter; if all parameters are already bound
                // (e.g. `__enable_if_t<sizeof(_Tp) <= sizeof(uint32_t)>` with defaulted `_Tp = void`),
                // let the speculative `parse_type_name()` fallback instantiate it with proper defaults!
                bool has_unbound_in_pat = false;
                for (std::size_t uk = lo + 2u; uk < aclose; ++uk) {
                    if (pat[uk].kind == tok_kind_t::ident) {
                        i32 uidx = find_sparam(pat[uk].sym);
                        if (uidx >= 0 && !is_bound[static_cast<std::size_t>(uidx)]) {
                            has_unbound_in_pat = true;
                            break;
                        }
                    }
                }
                if (has_unbound_in_pat
                    && (pat[aclose].kind == tok_kind_t::greater || pat[aclose].kind == tok_kind_t::greater_greater)) {
                    std::span<const token_t>              ainner = pat.subspan(lo + 2u, aclose - (lo + 2u));
                    std::vector<std::span<const token_t>> aparts;
                    std::size_t                           aps = 0u;
                    u32                                   ad  = 0u;
                    for (std::size_t k = 0; k < ainner.size(); ++k) {
                        if (is_open_bracket(ainner[k].kind) || ainner[k].kind == tok_kind_t::less) ++ad;
                        else if (is_close_bracket(ainner[k].kind) || ainner[k].kind == tok_kind_t::greater) { if (ad > 0u) --ad; }
                        else if (ainner[k].kind == tok_kind_t::greater_greater) { ad = ad >= 2u ? ad - 2u : 0u; }
                        else if (ad == 0u && ainner[k].kind == tok_kind_t::comma) {
                            aparts.push_back(ainner.subspan(aps, k - aps));
                            aps = k + 1u;
                        }
                    }
                    if (aps < ainner.size())
                        aparts.push_back(ainner.subspan(aps));

                    // Substitute alias template params into alias RHS tokens (handling trailing pack `_Ip...` -> `_Idx...`).
                    // Never expand SFINAE-only aliases whose RHS discards all params (like `using __void_t = void;`) —
                    // those MUST be deferred until all params are bound so `sub.parse_type_name()` validates their args!
                    std::vector<token_t> expanded_pat;
                    bool                 any_param_used = false;
                    for (u32 k = pt->decl_tok_start; k < pt->decl_tok_end; ++k) {
                        const token_t& tk = pt->tok_base[k];
                        bool           subbed = false;
                        if (tk.kind == tok_kind_t::ident) {
                            for (u32 pi = 0; pi < pt->param_count; ++pi) {
                                if (pt->params[pi].name != tk.sym)
                                    continue;
                                any_param_used = true;
                                if (pt->params[pi].is_pack) {
                                    bool rhs_has_ell = (k + 1u < pt->decl_tok_end
                                                        && pt->tok_base[k + 1u].kind == tok_kind_t::ellipsis);
                                    for (std::size_t ai = pi; ai < aparts.size(); ++ai) {
                                        if (ai > pi)
                                            expanded_pat.push_back(make_punct_tok(tok_kind_t::comma, tk.offset));
                                        expanded_pat.insert(expanded_pat.end(), aparts[ai].begin(), aparts[ai].end());
                                    }
                                    if (rhs_has_ell && !aparts.empty() && aparts.back().back().kind == tok_kind_t::ellipsis)
                                        ++k;
                                    subbed = true;
                                } else if (pi < aparts.size()) {
                                    expanded_pat.insert(expanded_pat.end(), aparts[pi].begin(), aparts[pi].end());
                                    subbed = true;
                                }
                                break;
                            }
                        }
                        if (!subbed)
                            expanded_pat.push_back(tk);
                    }
                    if (any_param_used && !expanded_pat.empty()) {
                        ns_decl_t* saved_ans = sema.current_ns();
                        if (pt->parent_ns != nullptr)
                            sema.set_current_ns(pt->parent_ns);
                        auto saved_acls = sema.swap_class_stack(pt->parent_rec);
                        bool ok = match_spec_pattern(expanded_pat, concrete, spec_params, deduced, is_bound, sema,
                                                     out_specificity, explicit_bound, allow_qual_conv);
                        sema.restore_class_stack(std::move(saved_acls));
                        sema.set_current_ns(saved_ans);
                        return ok;
                    }
                }
            }
            // ISO C++ [temp.deduct.call]/4.3: if `ty` is a class derived from a unique specialization of `pt`
            // (e.g. `std::ostringstream` -> `std::basic_ostream<char, char_traits<char>>`), deduce from that base!
            record_decl_t* match_rec = nullptr;
            if (ty->is_record() && ty->record != nullptr) {
                if (ty->record->tmpl_info != nullptr
                    && ((is_ttp && ty->record->tmpl_info->primary != nullptr)
                        || (pt != nullptr && ty->record->tmpl_info->primary == pt))) {
                    match_rec = ty->record;
                } else if (allow_qual_conv && !is_ttp && pt != nullptr) {
                    record_decl_t* trec = sema.ensure_record_complete(ty->record);
                    if (trec->base_count > 0u) {
                        std::vector<record_decl_t*> queue;
                        for (u32 bi = 0u; bi < trec->base_count; ++bi) {
                            if (trec->bases[bi].base != nullptr)
                                queue.push_back(trec->bases[bi].base);
                        }
                        for (std::size_t qi = 0u; qi < queue.size(); ++qi) {
                            record_decl_t* b = sema.ensure_record_complete(queue[qi]);
                            if (b->tmpl_info != nullptr && b->tmpl_info->primary == pt) {
                                match_rec = b;
                                break;
                            }
                            for (u32 bi = 0u; bi < b->base_count; ++bi) {
                                if (b->bases[bi].base != nullptr)
                                    queue.push_back(b->bases[bi].base);
                            }
                        }
                    }
                }
            }
            if (match_rec != nullptr) {
                if (is_ttp) {
                    template_arg_t tta;
                    tta.kind = tmpl_arg_kind_t::template_arg;
                    tta.tmpl = match_rec->tmpl_info->primary;
                    if (!bind_check(static_cast<u32>(tti), tta))
                        return false;
                }
                out_specificity += 4u;
                std::size_t close = hi - 1u;
                if (pat[close].kind == tok_kind_t::greater || pat[close].kind == tok_kind_t::greater_greater) {
                    std::span<const token_t>              inner = pat.subspan(lo + 2u, close - (lo + 2u));
                    std::vector<std::span<const token_t>> parts;
                    std::size_t                           ps = 0u;
                    u32                                   d  = 0u;
                    for (std::size_t k = 0; k < inner.size(); ++k) {
                        if (is_open_bracket(inner[k].kind) || inner[k].kind == tok_kind_t::less) ++d;
                        else if (is_close_bracket(inner[k].kind) || inner[k].kind == tok_kind_t::greater) { if (d > 0u) --d; }
                        else if (d == 0u && inner[k].kind == tok_kind_t::comma) {
                            parts.push_back(inner.subspan(ps, k - ps));
                            ps = k + 1u;
                        }
                    }
                    if (ps < inner.size())
                        parts.push_back(inner.subspan(ps));

                    const template_inst_info_t* ti = match_rec->tmpl_info;

                    // Flatten concrete args if the class template itself took a pack.
                    std::vector<template_arg_t> flat;
                    for (u32 k = 0; k < ti->arg_count; ++k) {
                        if (ti->args[k].kind == tmpl_arg_kind_t::pack_arg) {
                            for (u32 j = 0; j < ti->args[k].pack_count; ++j)
                                flat.push_back(ti->args[k].pack_items[j]);
                        } else {
                            flat.push_back(ti->args[k]);
                        }
                    }

                    // Trailing pack pattern `Ts...`
                    if (!parts.empty() && parts.back().size() == 2u
                        && parts.back()[0].kind == tok_kind_t::ident
                        && parts.back()[1].kind == tok_kind_t::ellipsis) {
                        i32 pidx = find_sparam(parts.back()[0].sym);
                        if (pidx >= 0 && spec_params[pidx].is_pack && flat.size() >= parts.size() - 1u) {
                            for (std::size_t k = 0; k + 1u < parts.size(); ++k) {
                                if (!match_spec_pattern(parts[k], flat[k], spec_params, deduced, is_bound, sema, out_specificity))
                                    return false;
                            }
                            u32            rem = static_cast<u32>(flat.size() - (parts.size() - 1u));
                            template_arg_t pk;
                            pk.kind       = tmpl_arg_kind_t::pack_arg;
                            pk.pack_count = rem;
                            if (rem > 0u) {
                                auto* arr = sema.tu().sema_arena.alloc_array<template_arg_t>(rem);
                                std::memcpy(arr, flat.data() + (parts.size() - 1u), rem * sizeof(template_arg_t));
                                pk.pack_items = arr;
                            }
                            return bind_check(static_cast<u32>(pidx), pk);
                        }
                    }

                    if (parts.size() > flat.size())
                        return false;
                    if (parts.size() < flat.size()) {
                        bool defaults_ok = (ti->primary != nullptr && flat.size() <= ti->primary->param_count);
                        for (std::size_t k = parts.size(); defaults_ok && k < flat.size(); ++k) {
                            if (!ti->primary->params[k].has_default)
                                defaults_ok = false;
                        }
                        if (!defaults_ok)
                            return false;
                    }
                    for (std::size_t k = 0; k < parts.size(); ++k) {
                        if (!match_spec_pattern(parts[k], flat[k], spec_params, deduced, is_bound, sema, out_specificity))
                            return false;
                    }
                    return true;
                }
            }
            // Fast-fail: a class template-id `Tmpl<...>` (not followed by `::Nested`) can NEVER match
            // a non-record type or a specialization of a different class template! Avoid falling through
            // to speculative `parse_type_name()` (which would needlessly instantiate `Tmpl<...>`).
            if (!is_ttp && pt != nullptr && pt->kind == tmpl_kind_t::class_tmpl
                && (pat[hi - 1u].kind == tok_kind_t::greater || pat[hi - 1u].kind == tok_kind_t::greater_greater)) {
                return false;
            }
            lo = orig_lo;
        }
    }

    // Single template parameter `T`!
    if (hi - lo == 1u && pat[lo].kind == tok_kind_t::ident) {
        i32 idx = find_sparam(pat[lo].sym);
        if (idx >= 0 && spec_params[idx].kind == tmpl_param_kind_t::type_param) {
            template_arg_t bound{tmpl_arg_kind_t::type_arg, false, ty, 0, nullptr, nullptr, 0};
            return bind_check(static_cast<u32>(idx), bound);
        }
    }

    // Concrete or dependent SFINAE type match (`int`, `void`, `__void_t<...>`, `__enable_if_t<...>`, etc.):
    // expand any bound pack args, bind already-deduced spec_params, parse pattern as type speculatively, and compare!
    {
        std::span<const token_t> raw_pat = pat.subspan(lo, hi - lo);
        // Fast-fail: if `raw_pat` references any UNBOUND template parameter, speculative type parsing can never succeed!
        for (const token_t& tk : raw_pat) {
            if (tk.kind == tok_kind_t::ident) {
                i32 idx = find_sparam(tk.sym);
                if (idx >= 0 && !is_bound[static_cast<std::size_t>(idx)])
                    return false;
            }
        }
        std::vector<std::pair<sym_id_t, template_arg_t>> synth;
        std::vector<template_param_t> bound_params;
        std::vector<template_arg_t>   bound_args;
        bool                          any_bound_pack = false;
        for (std::size_t bi = 0; bi < spec_params.size() && bi < deduced.size(); ++bi) {
            if (is_bound[bi]) {
                if (spec_params[bi].is_pack)
                    any_bound_pack = true;
                bound_params.push_back(spec_params[bi]);
                bound_args.push_back(deduced[bi]);
            }
        }
        std::vector<token_t>     buf;
        std::span<const token_t> pat_view = raw_pat;
        if (any_bound_pack) {
            buf = expand_template_packs(raw_pat, bound_params, bound_args, sema, synth);
            relink_brackets(buf);
            pat_view = buf;
        }
        auto      tx        = sema.undo().begin();
        bool      prev_sp   = sema.speculating();
        bool      prev_serr = sema.spec_had_error();
        parser_t* prev_p    = sema.active_parser();
        sema.set_speculating(true);
        sema.clear_spec_error();
        sema.push_scope();
        bind_template_params(sema, bound_params, bound_args, synth);
        parser_t sub(pat_view, sema);
        sema.set_active_parser(&sub);
        type_t* pty = sub.parse_type_name();
        bool    ok  = (!sema.spec_had_error() && pty != nullptr && !pty->is_error()
                       && sema.types().same_type(pty, ty, false));
        sema.set_active_parser(prev_p);
        sema.pop_scope();
        sema.set_speculating(prev_sp);
        if (!prev_serr)
            sema.clear_spec_error();
        if (ok) {
            out_specificity += 5u;
            return true;
        }
    }

    return false;
}

bool match_partial_spec(const template_spec_t*          spec,
                        const template_decl_t*          primary,
                        std::span<const template_arg_t> args,
                        std::vector<template_arg_t>&    out_deduced,
                        sema_t&                         sema,
                        u32&                            out_specificity) {
    out_specificity = 0u;
    if (spec == nullptr || spec->tok_base == nullptr || spec->spec_args_end <= spec->spec_args_start + 1u)
        return false;

    // Extract inner tokens of `< ... >` (splitting trailing `>>` so `variant_alternative<_Ip, variant<_Types...>>`
    // keeps the inner `>` for `variant<_Types...>`!).
    std::size_t lo = spec->spec_args_start + 1u;
    std::size_t hi = spec->spec_args_end - 1u;
    if (hi < lo)
        return false;
    std::vector<token_t> split_inner;
    std::span<const token_t> inner;
    if (spec->tok_base[hi].kind == tok_kind_t::greater_greater) {
        split_inner.assign(spec->tok_base + lo, spec->tok_base + hi);
        token_t gt = spec->tok_base[hi];
        gt.kind    = tok_kind_t::greater;
        gt.len     = 1u;
        split_inner.push_back(gt);
        inner = split_inner;
    } else {
        inner = std::span<const token_t>(spec->tok_base + lo, hi - lo);
    }

    // Split by top-level commas (stack small_vec_t).
    small_vec_t<std::span<const token_t>, 8> parts;
    std::size_t                              ps = 0u;
    u32                                      d  = 0u;
    for (std::size_t k = 0; k < inner.size(); ++k) {
        tok_kind_t tk = inner[k].kind;
        if (is_open_bracket(tk) || tk == tok_kind_t::less) ++d;
        else if (is_close_bracket(tk) || tk == tok_kind_t::greater) { if (d > 0u) --d; }
        else if (tk == tok_kind_t::greater_greater) { d = d >= 2u ? d - 2u : 0u; }
        else if (d == 0u && tk == tok_kind_t::comma) {
            parts.push_back(inner.subspan(ps, k - ps));
            ps = k + 1u;
        }
    }
    if (ps < inner.size())
        parts.push_back(inner.subspan(ps));

    // Flatten args if primary has a pack.
    small_vec_t<template_arg_t, 8> flat;
    for (const template_arg_t& a : args) {
        if (a.kind == tmpl_arg_kind_t::pack_arg) {
            for (u32 j = 0; j < a.pack_count; ++j)
                flat.push_back(a.pack_items[j]);
        } else {
            flat.push_back(a);
        }
    }

    std::span<const template_param_t> sparams(spec->params, spec->param_count);
    out_deduced.assign(spec->param_count, template_arg_t{});
    small_vec_t<u8, 8> is_bound;
    is_bound.resize(spec->param_count, 0u);
    std::span<template_arg_t> ded_sp(out_deduced.data(), out_deduced.size());
    std::span<u8>             bnd_sp(is_bound.data(), is_bound.size());

    // Handle trailing pack in specialization `<Head, ..., Tail...>` with two-pass matching
    // so dependent SFINAE args (e.g. `__detector<_Default, __void_t<_Op<_Args...>>, _Op, _Args...>`)
    // evaluate AFTER later parameters (`_Op`, `_Args...`) are bound!
    small_vec_t<std::size_t, 8> deferred_indices;
    if (!parts.empty() && parts.back().size() == 2u
        && parts.back()[0].kind == tok_kind_t::ident
        && parts.back()[1].kind == tok_kind_t::ellipsis) {
        i32 pidx = -1;
        for (u32 i = 0; i < spec->param_count; ++i) {
            if (spec->params[i].name == parts.back()[0].sym && spec->params[i].is_pack) {
                pidx = static_cast<i32>(i);
                break;
            }
        }
        if (pidx >= 0 && flat.size() >= parts.size() - 1u) {
            // Bind the trailing pack first so earlier dependent patterns can expand `_Args...`!
            u32            rem = static_cast<u32>(flat.size() - (parts.size() - 1u));
            template_arg_t pk;
            pk.kind       = tmpl_arg_kind_t::pack_arg;
            pk.pack_count = rem;
            if (rem > 0u) {
                auto* arr = sema.tu().sema_arena.alloc_array<template_arg_t>(rem);
                std::memcpy(arr, flat.data() + (parts.size() - 1u), rem * sizeof(template_arg_t));
                pk.pack_items = arr;
            }
            out_deduced[pidx] = pk;
            is_bound[pidx]    = 1u;
            out_specificity  += static_cast<u32>(parts.size());

            // Pass 1: match direct/deducible patterns; defer any that fail due to not-yet-bound params.
            for (std::size_t k = 0; k + 1u < parts.size(); ++k) {
                if (!match_spec_pattern(parts[k], flat[k], sparams, ded_sp, bnd_sp, sema, out_specificity))
                    deferred_indices.push_back(k);
            }
            // Pass 2: retry deferred dependent patterns only if at least one non-pack param was bound in Pass 1.
            if (!deferred_indices.empty()) {
                for (std::size_t k : deferred_indices) {
                    if (!match_spec_pattern(parts[k], flat[k], sparams, ded_sp, bnd_sp, sema, out_specificity))
                        return false;
                }
            }
            for (u8 b : is_bound) {
                if (!b)
                    return false;
            }
            return true;
        }
    }

    if (parts.size() > flat.size())
        return false;
    if (parts.size() < flat.size()) {
        // ISO C++ [temp.spec.partial]: partial specializations may omit trailing defaulted template args
        // (e.g. `template <class T, class U, class = void> var` specialized as `var<T, T>`).
        if (primary == nullptr || primary->param_count < flat.size())
            return false;
        for (std::size_t k = parts.size(); k < flat.size(); ++k) {
            if (!primary->params[k].has_default)
                return false;
        }
    }

    // Pass 1: bind all deducible patterns; defer dependent SFINAE patterns whose params come later.
    u32 bound_count = 0u;
    for (std::size_t k = 0; k < parts.size(); ++k) {
        if (!match_spec_pattern(parts[k], flat[k], sparams, ded_sp, bnd_sp, sema, out_specificity))
            deferred_indices.push_back(k);
    }
    for (u8 b : is_bound)
        bound_count += b ? 1u : 0u;
    if (!deferred_indices.empty()) {
        if (bound_count == 0u)
            return false;
        for (std::size_t k : deferred_indices) {
            if (!match_spec_pattern(parts[k], flat[k], sparams, ded_sp, bnd_sp, sema, out_specificity))
                return false;
        }
    }

    for (u8 b : is_bound) {
        if (!b)
            return false;
    }

    return true;
}

bool is_in_std_namespace(const ns_decl_t* ns, sym_id_t s_std) noexcept {
    while (ns != nullptr && ns->is_inline)
        ns = ns->parent;
    return ns != nullptr && ns->name == s_std && ns->parent != nullptr && ns->parent->parent == nullptr;
}

bool args_have_no_error(std::span<const template_arg_t> args) noexcept {
    for (const template_arg_t& a : args) {
        if (a.kind == tmpl_arg_kind_t::type_arg) {
            if (a.type == nullptr || a.type->is_error())
                return false;
        } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
            for (u32 k = 0u; k < a.pack_count; ++k) {
                if (a.pack_items[k].kind == tmpl_arg_kind_t::type_arg
                    && (a.pack_items[k].type == nullptr || a.pack_items[k].type->is_error())) {
                    return false;
                }
            }
        }
    }
    return true;
}

type_t* lookup_std_bool_constant_ty(const template_decl_t* tmpl,
                                    bool                   val,
                                    sema_t&                sema,
                                    parser_t&              parser) {
    sym_id_t         ic_sym = sema.parser_syms().s_integral_constant;
    template_decl_t* ic_td  = sema.lookup_template_in_namespace(tmpl->parent_ns, ic_sym, true);
    if (ic_td == nullptr || ic_td->kind != tmpl_kind_t::class_tmpl || ic_td->tok_base == nullptr)
        return nullptr;
    template_arg_t ic_args[2]{};
    ic_args[0].kind = tmpl_arg_kind_t::type_arg;
    ic_args[0].type = sema.types().bool_ty();
    ic_args[1].kind = tmpl_arg_kind_t::value_arg;
    ic_args[1].type = sema.types().bool_ty();
    ic_args[1].ival = val ? 1 : 0;
    type_t* ic_ty   = parser.instantiate_class_or_alias(ic_td, ic_args, span_t{}, false);
    if (ic_ty == nullptr || ic_ty->is_error() || !ic_ty->is_record() || ic_ty->record == nullptr
        || !ic_ty->record->is_complete) {
        return nullptr;
    }
    return ic_ty;
}

bool eval_trait_pred_bool(type_t* pred_ty, sema_t& sema, bool& out_val) {
    out_val = false;
    if (pred_ty == nullptr || pred_ty->is_error())
        return false;
    type_t* u = pred_ty->non_ref()->unq;
    if (!u->is_record() || u->record == nullptr)
        return false;
    record_decl_t* r = sema.ensure_record_complete(u->record);
    if (r == nullptr || !r->is_complete || sema.spec_had_error())
        return false;
    decl_t* vd = sema.lookup_in_record(r, sema.parser_syms().s_value);
    if (vd == nullptr || vd->kind != decl_kind_t::var_decl || vd->init == nullptr)
        return false;
    const_val_t cv = sema.eval_const_int(vd->init);
    if (!cv.valid || sema.spec_had_error())
        return false;
    out_val = (cv.val != 0);
    return true;
}

// Fast-path evaluation for ABI-neutral `std::` alias templates from <type_traits>.
// Returns true if handled; sets `out_ty` (`out_err=true` on substitution failure like enable_if_t<false>).
bool try_eval_std_alias_fast(const template_decl_t*          tmpl,
                             std::span<const template_arg_t> supplied,
                             sema_t&                         sema,
                             parser_t&                       parser,
                             type_t*&                        out_ty,
                             bool&                           out_err) {
    out_ty  = nullptr;
    out_err = false;
    if (tmpl->kind != tmpl_kind_t::alias_tmpl || tmpl->parent_rec != nullptr
        || tmpl->requires_end > tmpl->requires_start
        || !is_in_std_namespace(tmpl->parent_ns, sema.parser_syms().s_std)) {
        return false;
    }

    std_fast_kind_t fk = sema.std_fast_kind(tmpl->name);
    if (fk == std_fast_kind_t::none)
        return false;

    if (!args_have_no_error(supplied) || sema.spec_had_error())
        return false;

    auto unary_xform = [&](builtin_type_xform_t xk) -> bool {
        if (supplied.size() != 1u || supplied[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* a1[1] = {supplied[0].type};
        out_ty        = eval_builtin_type_xform(xk, a1, 0u, sema);
        return out_ty != nullptr && !out_ty->is_error();
    };

    switch (fk) {
    case std_fast_kind_t::alias_enable_if_t:
        if ((supplied.size() != 1u && supplied.size() != 2u)
            || supplied[0].kind != tmpl_arg_kind_t::value_arg
            || (supplied.size() == 2u && supplied[1].kind != tmpl_arg_kind_t::type_arg)) {
            return false;
        }
        if (supplied[0].ival != 0) {
            out_ty = supplied.size() == 2u ? supplied[1].type : sema.types().void_ty();
        } else {
            out_err = true;
            out_ty  = sema.types().error_ty();
        }
        return true;

    case std_fast_kind_t::alias_conditional_t:
        if (supplied.size() != 3u || supplied[0].kind != tmpl_arg_kind_t::value_arg
            || supplied[1].kind != tmpl_arg_kind_t::type_arg
            || supplied[2].kind != tmpl_arg_kind_t::type_arg) {
            return false;
        }
        out_ty = supplied[0].ival != 0 ? supplied[1].type : supplied[2].type;
        return true;

    case std_fast_kind_t::alias_remove_cv_t:          return unary_xform(builtin_type_xform_t::remove_cv);
    case std_fast_kind_t::alias_remove_const_t:       return unary_xform(builtin_type_xform_t::remove_const);
    case std_fast_kind_t::alias_remove_volatile_t:    return unary_xform(builtin_type_xform_t::remove_volatile);
    case std_fast_kind_t::alias_remove_reference_t:   return unary_xform(builtin_type_xform_t::remove_reference);
    case std_fast_kind_t::alias_remove_cvref_t:       return unary_xform(builtin_type_xform_t::remove_cvref);
    case std_fast_kind_t::alias_decay_t:              return unary_xform(builtin_type_xform_t::decay);
    case std_fast_kind_t::alias_add_lvalue_ref_t:     return unary_xform(builtin_type_xform_t::add_lvalue_reference);
    case std_fast_kind_t::alias_add_rvalue_ref_t:     return unary_xform(builtin_type_xform_t::add_rvalue_reference);
    case std_fast_kind_t::alias_add_pointer_t:        return unary_xform(builtin_type_xform_t::add_pointer);
    case std_fast_kind_t::alias_remove_pointer_t:     return unary_xform(builtin_type_xform_t::remove_pointer);
    case std_fast_kind_t::alias_remove_extent_t:      return unary_xform(builtin_type_xform_t::remove_extent);
    case std_fast_kind_t::alias_remove_all_extents_t: return unary_xform(builtin_type_xform_t::remove_all_extents);
    case std_fast_kind_t::alias_underlying_type_t:    return unary_xform(builtin_type_xform_t::underlying_type);
    case std_fast_kind_t::alias_make_signed_t:        return unary_xform(builtin_type_xform_t::make_signed);
    case std_fast_kind_t::alias_make_unsigned_t:      return unary_xform(builtin_type_xform_t::make_unsigned);

    case std_fast_kind_t::alias_add_const_t:
    case std_fast_kind_t::alias_add_volatile_t:
    case std_fast_kind_t::alias_add_cv_t: {
        if (supplied.size() != 1u || supplied[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = supplied[0].type;
        if (t->is_reference() || t->is_func()) {
            out_ty = t;
        } else {
            u8 q = t->quals;
            if (fk != std_fast_kind_t::alias_add_volatile_t) q |= qual_const;
            if (fk != std_fast_kind_t::alias_add_const_t)    q |= qual_volatile;
            out_ty = sema.types().qual_of(t->unq, q);
        }
        return true;
    }

    case std_fast_kind_t::alias_type_identity_t:
        if (supplied.size() != 1u || supplied[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        out_ty = supplied[0].type;
        return true;

    case std_fast_kind_t::alias_void_t:
        out_ty = sema.types().void_ty();
        return true;

    case std_fast_kind_t::alias_bool_constant: {
        if (supplied.size() != 1u || supplied[0].kind != tmpl_arg_kind_t::value_arg)
            return false;
        out_ty = lookup_std_bool_constant_ty(tmpl, supplied[0].ival != 0, sema, parser);
        return out_ty != nullptr;
    }

    case std_fast_kind_t::alias_is_same:
    case std_fast_kind_t::alias_is_not_same: {
        if (supplied.size() != 2u || supplied[0].kind != tmpl_arg_kind_t::type_arg
            || supplied[1].kind != tmpl_arg_kind_t::type_arg) {
            return false;
        }
        type_t* a2[2] = {supplied[0].type, supplied[1].type};
        bool    same  = eval_builtin_trait(builtin_trait_kind_t::is_same, a2, 0u, sema) != 0u;
        bool    res   = (fk == std_fast_kind_t::alias_is_same) ? same : !same;
        out_ty        = lookup_std_bool_constant_ty(tmpl, res, sema, parser);
        return out_ty != nullptr;
    }

    case std_fast_kind_t::alias_and: {
        small_vec_t<type_t*, 6> preds;
        for (const template_arg_t& a : supplied) {
            if (a.kind == tmpl_arg_kind_t::type_arg) {
                preds.push_back(a.type);
            } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 pi = 0u; pi < a.pack_count; ++pi) {
                    if (a.pack_items[pi].kind != tmpl_arg_kind_t::type_arg)
                        return false;
                    preds.push_back(a.pack_items[pi].type);
                }
            } else {
                return false;
            }
        }
        bool all_true = true;
        for (type_t* pt : preds) {
            bool pv = false;
            if (!eval_trait_pred_bool(pt, sema, pv))
                return false;
            if (!pv) {
                all_true = false;
                break;
            }
        }
        out_ty = lookup_std_bool_constant_ty(tmpl, all_true, sema, parser);
        return out_ty != nullptr;
    }

    case std_fast_kind_t::alias_or: {
        small_vec_t<type_t*, 6> preds;
        for (const template_arg_t& a : supplied) {
            if (a.kind == tmpl_arg_kind_t::type_arg) {
                preds.push_back(a.type);
            } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 pi = 0u; pi < a.pack_count; ++pi) {
                    if (a.pack_items[pi].kind != tmpl_arg_kind_t::type_arg)
                        return false;
                    preds.push_back(a.pack_items[pi].type);
                }
            } else {
                return false;
            }
        }
        if (preds.empty()) {
            out_ty = lookup_std_bool_constant_ty(tmpl, false, sema, parser);
            return out_ty != nullptr;
        }
        for (std::size_t i = 0u; i < preds.size(); ++i) {
            if (i + 1u == preds.size()) {
                out_ty = preds[i];
                return true;
            }
            bool pv = false;
            if (!eval_trait_pred_bool(preds[i], sema, pv))
                return false;
            if (pv) {
                out_ty = preds[i];
                return true;
            }
        }
        return false;
    }

    default:
        return false;
    }
}

// Fast-path evaluation for simple empty `std::` class traits (`struct X { using type = ...; };`).
bool try_eval_std_cls_trait_fast(const template_decl_t*          tmpl,
                                 std::span<const template_arg_t> args,
                                 sema_t&                         sema,
                                 bool&                           has_type_member,
                                 type_t*&                        nested_ty) {
    has_type_member = false;
    nested_ty       = nullptr;
    if (tmpl->kind != tmpl_kind_t::class_tmpl || tmpl->parent_rec != nullptr
        || tmpl->requires_end > tmpl->requires_start
        || !is_in_std_namespace(tmpl->parent_ns, sema.parser_syms().s_std)) {
        return false;
    }

    std_fast_kind_t fk = sema.std_fast_kind(tmpl->name);
    if (fk == std_fast_kind_t::none)
        return false;
    if (!args_have_no_error(args))
        return false;

    auto unary_xform = [&](builtin_type_xform_t xk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* a1[1]   = {args[0].type};
        nested_ty       = eval_builtin_type_xform(xk, a1, 0u, sema);
        has_type_member = (nested_ty != nullptr && !nested_ty->is_error());
        return has_type_member;
    };

    switch (fk) {
    case std_fast_kind_t::cls_enable_if:
        if (args.size() != 2u || args[0].kind != tmpl_arg_kind_t::value_arg
            || args[1].kind != tmpl_arg_kind_t::type_arg) {
            return false;
        }
        has_type_member = (args[0].ival != 0);
        nested_ty       = has_type_member ? args[1].type : nullptr;
        return true;

    case std_fast_kind_t::cls_conditional:
        if (args.size() != 3u || args[0].kind != tmpl_arg_kind_t::value_arg
            || args[1].kind != tmpl_arg_kind_t::type_arg
            || args[2].kind != tmpl_arg_kind_t::type_arg) {
            return false;
        }
        has_type_member = true;
        nested_ty       = args[0].ival != 0 ? args[1].type : args[2].type;
        return true;

    case std_fast_kind_t::cls_remove_cv:        return unary_xform(builtin_type_xform_t::remove_cv);
    case std_fast_kind_t::cls_remove_const:     return unary_xform(builtin_type_xform_t::remove_const);
    case std_fast_kind_t::cls_remove_volatile:  return unary_xform(builtin_type_xform_t::remove_volatile);
    case std_fast_kind_t::cls_remove_reference: return unary_xform(builtin_type_xform_t::remove_reference);
    case std_fast_kind_t::cls_remove_cvref:     return unary_xform(builtin_type_xform_t::remove_cvref);
    case std_fast_kind_t::cls_decay:            return unary_xform(builtin_type_xform_t::decay);
    case std_fast_kind_t::cls_add_lvalue_ref:       return unary_xform(builtin_type_xform_t::add_lvalue_reference);
    case std_fast_kind_t::cls_add_rvalue_ref:       return unary_xform(builtin_type_xform_t::add_rvalue_reference);
    case std_fast_kind_t::cls_add_pointer:          return unary_xform(builtin_type_xform_t::add_pointer);
    case std_fast_kind_t::cls_remove_pointer:       return unary_xform(builtin_type_xform_t::remove_pointer);
    case std_fast_kind_t::cls_remove_extent:        return unary_xform(builtin_type_xform_t::remove_extent);
    case std_fast_kind_t::cls_remove_all_extents:   return unary_xform(builtin_type_xform_t::remove_all_extents);
    case std_fast_kind_t::cls_underlying_type:      return unary_xform(builtin_type_xform_t::underlying_type);
    case std_fast_kind_t::cls_make_signed:          return unary_xform(builtin_type_xform_t::make_signed);
    case std_fast_kind_t::cls_make_unsigned:        return unary_xform(builtin_type_xform_t::make_unsigned);

    case std_fast_kind_t::cls_add_const:
    case std_fast_kind_t::cls_add_volatile:
    case std_fast_kind_t::cls_add_cv: {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_reference() || t->is_func()) {
            nested_ty = t;
        } else {
            u8 q = t->quals;
            if (fk != std_fast_kind_t::cls_add_volatile) q |= qual_const;
            if (fk != std_fast_kind_t::cls_add_const)    q |= qual_volatile;
            nested_ty = sema.types().qual_of(t->unq, q);
        }
        has_type_member = true;
        return true;
    }

    case std_fast_kind_t::cls_type_identity:
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        has_type_member = true;
        nested_ty       = args[0].type;
        return true;

    default:
        return false;
    }
}

// Fast-path evaluation for `std::is_*<...>` boolean class traits inheriting from
// `std::integral_constant<bool, V>` (avoids replaying `<type_traits>` class bodies).
bool try_eval_std_bool_cls_trait_fast(const template_decl_t*          tmpl,
                                      std::span<const template_arg_t> args,
                                      sema_t&                         sema,
                                      bool&                           out_val) {
    out_val = false;
    if (tmpl->kind != tmpl_kind_t::class_tmpl || tmpl->parent_rec != nullptr
        || tmpl->requires_end > tmpl->requires_start
        || !is_in_std_namespace(tmpl->parent_ns, sema.parser_syms().s_std)) {
        return false;
    }

    std_fast_kind_t fk = sema.std_fast_kind(tmpl->name);
    if (fk == std_fast_kind_t::none || !args_have_no_error(args))
        return false;

    auto unary = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* a1[1] = {args[0].type};
        out_val       = eval_builtin_trait(tk, a1, 0u, sema) != 0u;
        return true;
    };
    auto binary = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 2u || args[0].kind != tmpl_arg_kind_t::type_arg
            || args[1].kind != tmpl_arg_kind_t::type_arg) {
            return false;
        }
        type_t* a2[2] = {args[0].type, args[1].type};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };

    auto nary = [&](builtin_trait_kind_t tk) -> bool {
        if (args.empty())
            return false;
        small_vec_t<type_t*, 4> ts;
        for (const template_arg_t& a : args) {
            if (a.kind == tmpl_arg_kind_t::type_arg) {
                ts.push_back(a.type);
            } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 pi = 0u; pi < a.pack_count; ++pi) {
                    if (a.pack_items[pi].kind != tmpl_arg_kind_t::type_arg)
                        return false;
                    ts.push_back(a.pack_items[pi].type);
                }
            } else {
                return false;
            }
        }
        if (ts.empty())
            return false;
        out_val = eval_builtin_trait(tk, std::span<type_t* const>(ts.data(), ts.size()), 0u, sema) != 0u;
        return true;
    };
    auto copy_ctor_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t   = args[0].type;
        type_t* ct  = (t->is_reference() || t->is_func()) ? t : sema.types().qual_of(t->unq, static_cast<u8>(t->quals | qual_const));
        type_t* arg = (ct->is_void() || ct->is_func()) ? ct : sema.types().lref_of(ct);
        if (t->is_void()) { out_val = false; return true; }
        type_t* a2[2] = {t, arg};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };
    auto move_ctor_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_void()) { out_val = false; return true; }
        type_t* arg   = t->is_func() ? t : sema.types().rref_of(t);
        type_t* a2[2] = {t, arg};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };
    auto copy_assign_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_void() || t->is_func()) { out_val = false; return true; }
        type_t* lhs   = sema.types().lref_of(t);
        type_t* ct    = t->is_reference() ? t : sema.types().qual_of(t->unq, static_cast<u8>(t->quals | qual_const));
        type_t* rhs   = sema.types().lref_of(ct);
        type_t* a2[2] = {lhs, rhs};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };
    auto move_assign_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_void() || t->is_func()) { out_val = false; return true; }
        type_t* lhs   = sema.types().lref_of(t);
        type_t* rhs   = sema.types().rref_of(t);
        type_t* a2[2] = {lhs, rhs};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };

    switch (fk) {
    case std_fast_kind_t::cls_is_same:                   return binary(builtin_trait_kind_t::is_same);
    case std_fast_kind_t::cls_is_const:                  return unary(builtin_trait_kind_t::is_const);
    case std_fast_kind_t::cls_is_volatile:               return unary(builtin_trait_kind_t::is_volatile);
    case std_fast_kind_t::cls_is_reference:              return unary(builtin_trait_kind_t::is_reference);
    case std_fast_kind_t::cls_is_lvalue_ref:             return unary(builtin_trait_kind_t::is_lvalue_reference);
    case std_fast_kind_t::cls_is_rvalue_ref:             return unary(builtin_trait_kind_t::is_rvalue_reference);
    case std_fast_kind_t::cls_is_pointer:                return unary(builtin_trait_kind_t::is_pointer);
    case std_fast_kind_t::cls_is_void:                   return unary(builtin_trait_kind_t::is_void);
    case std_fast_kind_t::cls_is_null_pointer:           return unary(builtin_trait_kind_t::is_null_pointer);
    case std_fast_kind_t::cls_is_integral:               return unary(builtin_trait_kind_t::is_integral);
    case std_fast_kind_t::cls_is_floating_point:         return unary(builtin_trait_kind_t::is_floating_point);
    case std_fast_kind_t::cls_is_arithmetic:             return unary(builtin_trait_kind_t::is_arithmetic);
    case std_fast_kind_t::cls_is_array:                  return unary(builtin_trait_kind_t::is_array);
    case std_fast_kind_t::cls_is_bounded_array:          return unary(builtin_trait_kind_t::is_bounded_array);
    case std_fast_kind_t::cls_is_unbounded_array:        return unary(builtin_trait_kind_t::is_unbounded_array);
    case std_fast_kind_t::cls_is_function:               return unary(builtin_trait_kind_t::is_function);
    case std_fast_kind_t::cls_is_class:                  return unary(builtin_trait_kind_t::is_class);
    case std_fast_kind_t::cls_is_enum:                   return unary(builtin_trait_kind_t::is_enum);
    case std_fast_kind_t::cls_is_scoped_enum:            return unary(builtin_trait_kind_t::is_scoped_enum);
    case std_fast_kind_t::cls_is_union:                  return unary(builtin_trait_kind_t::is_union);
    case std_fast_kind_t::cls_is_scalar:                 return unary(builtin_trait_kind_t::is_scalar);
    case std_fast_kind_t::cls_is_object:                 return unary(builtin_trait_kind_t::is_object);
    case std_fast_kind_t::cls_is_fundamental:            return unary(builtin_trait_kind_t::is_fundamental);
    case std_fast_kind_t::cls_is_compound:               return unary(builtin_trait_kind_t::is_compound);
    case std_fast_kind_t::cls_is_member_pointer:         return unary(builtin_trait_kind_t::is_member_pointer);
    case std_fast_kind_t::cls_is_member_function_pointer:return unary(builtin_trait_kind_t::is_member_function_pointer);
    case std_fast_kind_t::cls_is_member_object_pointer:  return unary(builtin_trait_kind_t::is_member_object_pointer);
    case std_fast_kind_t::cls_is_signed:                 return unary(builtin_trait_kind_t::is_signed);
    case std_fast_kind_t::cls_is_unsigned:               return unary(builtin_trait_kind_t::is_unsigned);
    case std_fast_kind_t::cls_is_empty:                  return unary(builtin_trait_kind_t::is_empty);
    case std_fast_kind_t::cls_is_final:                  return unary(builtin_trait_kind_t::is_final);
    case std_fast_kind_t::cls_is_abstract:               return unary(builtin_trait_kind_t::is_abstract);
    case std_fast_kind_t::cls_is_polymorphic:            return unary(builtin_trait_kind_t::is_polymorphic);
    case std_fast_kind_t::cls_is_trivial:                return unary(builtin_trait_kind_t::is_trivial);
    case std_fast_kind_t::cls_is_standard_layout:        return unary(builtin_trait_kind_t::is_standard_layout);
    case std_fast_kind_t::cls_is_aggregate:              return unary(builtin_trait_kind_t::is_aggregate);
    case std_fast_kind_t::cls_is_trivially_copyable:     return unary(builtin_trait_kind_t::is_trivially_copyable);
    case std_fast_kind_t::cls_is_destructible:           return unary(builtin_trait_kind_t::is_destructible);
    case std_fast_kind_t::cls_is_trivially_destructible: return unary(builtin_trait_kind_t::is_trivially_destructible);
    case std_fast_kind_t::cls_is_nothrow_destructible:   return unary(builtin_trait_kind_t::is_nothrow_destructible);
    case std_fast_kind_t::cls_has_virtual_destructor:    return unary(builtin_trait_kind_t::has_virtual_destructor);
    case std_fast_kind_t::cls_is_base_of:                return binary(builtin_trait_kind_t::is_base_of);
    case std_fast_kind_t::cls_is_convertible:            return binary(builtin_trait_kind_t::is_convertible);
    case std_fast_kind_t::cls_is_nothrow_convertible:    return binary(builtin_trait_kind_t::is_nothrow_convertible);
    case std_fast_kind_t::cls_is_constructible:          return nary(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::cls_is_trivially_constructible:return nary(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::cls_is_nothrow_constructible:  return nary(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::cls_is_default_constructible:  return unary(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::cls_is_trivially_default_constructible: return unary(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::cls_is_nothrow_default_constructible:   return unary(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::cls_is_copy_constructible:              return copy_ctor_trait(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::cls_is_trivially_copy_constructible:    return copy_ctor_trait(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::cls_is_nothrow_copy_constructible:      return copy_ctor_trait(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::cls_is_move_constructible:              return move_ctor_trait(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::cls_is_trivially_move_constructible:    return move_ctor_trait(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::cls_is_nothrow_move_constructible:      return move_ctor_trait(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::cls_is_assignable:                      return binary(builtin_trait_kind_t::is_assignable);
    case std_fast_kind_t::cls_is_trivially_assignable:            return binary(builtin_trait_kind_t::is_trivially_assignable);
    case std_fast_kind_t::cls_is_nothrow_assignable:              return binary(builtin_trait_kind_t::is_nothrow_assignable);
    case std_fast_kind_t::cls_is_copy_assignable:                 return copy_assign_trait(builtin_trait_kind_t::is_assignable);
    case std_fast_kind_t::cls_is_trivially_copy_assignable:       return copy_assign_trait(builtin_trait_kind_t::is_trivially_assignable);
    case std_fast_kind_t::cls_is_nothrow_copy_assignable:         return copy_assign_trait(builtin_trait_kind_t::is_nothrow_assignable);
    case std_fast_kind_t::cls_is_move_assignable:                 return move_assign_trait(builtin_trait_kind_t::is_assignable);
    case std_fast_kind_t::cls_is_trivially_move_assignable:       return move_assign_trait(builtin_trait_kind_t::is_trivially_assignable);
    case std_fast_kind_t::cls_is_nothrow_move_assignable:         return move_assign_trait(builtin_trait_kind_t::is_nothrow_assignable);
    case std_fast_kind_t::cls_all_bools: {
        out_val = true;
        for (const template_arg_t& a : args) {
            if (a.kind == tmpl_arg_kind_t::value_arg) {
                if (a.ival == 0)
                    out_val = false;
            } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 pi = 0u; pi < a.pack_count; ++pi) {
                    if (a.pack_items[pi].kind != tmpl_arg_kind_t::value_arg)
                        return false;
                    if (a.pack_items[pi].ival == 0)
                        out_val = false;
                }
            } else {
                return false;
            }
        }
        return true;
    }
    case std_fast_kind_t::cls_not: {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        bool pv = false;
        if (!eval_trait_pred_bool(args[0].type, sema, pv))
            return false;
        out_val = !pv;
        return true;
    }
    default:                                             return false;
    }
}

// Fast-path evaluation for `std::*_v` bool variable templates.
bool try_eval_std_var_trait_fast(const template_decl_t*          tmpl,
                                 std::span<const template_arg_t> args,
                                 sema_t&                         sema,
                                 bool&                           out_val) {
    out_val = false;
    if (tmpl->kind != tmpl_kind_t::var_tmpl || tmpl->parent_rec != nullptr
        || tmpl->specs != nullptr || tmpl->requires_end > tmpl->requires_start
        || !is_in_std_namespace(tmpl->parent_ns, sema.parser_syms().s_std)) {
        return false;
    }

    std_fast_kind_t fk = sema.std_fast_kind(tmpl->name);
    if (fk == std_fast_kind_t::none || !args_have_no_error(args))
        return false;

    auto unary = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* a1[1] = {args[0].type};
        out_val       = eval_builtin_trait(tk, a1, 0u, sema) != 0u;
        return true;
    };

    auto binary = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 2u || args[0].kind != tmpl_arg_kind_t::type_arg
            || args[1].kind != tmpl_arg_kind_t::type_arg) {
            return false;
        }
        type_t* a2[2] = {args[0].type, args[1].type};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };

    auto nary = [&](builtin_trait_kind_t tk) -> bool {
        if (args.empty())
            return false;
        small_vec_t<type_t*, 4> ts;
        for (const template_arg_t& a : args) {
            if (a.kind == tmpl_arg_kind_t::type_arg) {
                ts.push_back(a.type);
            } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 pi = 0u; pi < a.pack_count; ++pi) {
                    if (a.pack_items[pi].kind != tmpl_arg_kind_t::type_arg)
                        return false;
                    ts.push_back(a.pack_items[pi].type);
                }
            } else {
                return false;
            }
        }
        if (ts.empty())
            return false;
        out_val = eval_builtin_trait(tk, std::span<type_t* const>(ts.data(), ts.size()), 0u, sema) != 0u;
        return true;
    };
    auto copy_ctor_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_void()) { out_val = false; return true; }
        type_t* ct    = (t->is_reference() || t->is_func()) ? t : sema.types().qual_of(t->unq, static_cast<u8>(t->quals | qual_const));
        type_t* arg   = ct->is_func() ? ct : sema.types().lref_of(ct);
        type_t* a2[2] = {t, arg};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };
    auto move_ctor_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_void()) { out_val = false; return true; }
        type_t* arg   = t->is_func() ? t : sema.types().rref_of(t);
        type_t* a2[2] = {t, arg};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };
    auto copy_assign_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_void() || t->is_func()) { out_val = false; return true; }
        type_t* lhs   = sema.types().lref_of(t);
        type_t* ct    = t->is_reference() ? t : sema.types().qual_of(t->unq, static_cast<u8>(t->quals | qual_const));
        type_t* rhs   = sema.types().lref_of(ct);
        type_t* a2[2] = {lhs, rhs};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };
    auto move_assign_trait = [&](builtin_trait_kind_t tk) -> bool {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* t = args[0].type;
        if (t->is_void() || t->is_func()) { out_val = false; return true; }
        type_t* lhs   = sema.types().lref_of(t);
        type_t* rhs   = sema.types().rref_of(t);
        type_t* a2[2] = {lhs, rhs};
        out_val       = eval_builtin_trait(tk, a2, 0u, sema) != 0u;
        return true;
    };

    switch (fk) {
    case std_fast_kind_t::var_is_same_v:                   return binary(builtin_trait_kind_t::is_same);
    case std_fast_kind_t::var_is_const_v:                  return unary(builtin_trait_kind_t::is_const);
    case std_fast_kind_t::var_is_volatile_v:               return unary(builtin_trait_kind_t::is_volatile);
    case std_fast_kind_t::var_is_reference_v:              return unary(builtin_trait_kind_t::is_reference);
    case std_fast_kind_t::var_is_lvalue_ref_v:             return unary(builtin_trait_kind_t::is_lvalue_reference);
    case std_fast_kind_t::var_is_rvalue_ref_v:             return unary(builtin_trait_kind_t::is_rvalue_reference);
    case std_fast_kind_t::var_is_pointer_v:                return unary(builtin_trait_kind_t::is_pointer);
    case std_fast_kind_t::var_is_void_v:                   return unary(builtin_trait_kind_t::is_void);
    case std_fast_kind_t::var_is_null_pointer_v:           return unary(builtin_trait_kind_t::is_null_pointer);
    case std_fast_kind_t::var_is_integral_v:               return unary(builtin_trait_kind_t::is_integral);
    case std_fast_kind_t::var_is_floating_point_v:         return unary(builtin_trait_kind_t::is_floating_point);
    case std_fast_kind_t::var_is_arithmetic_v:             return unary(builtin_trait_kind_t::is_arithmetic);
    case std_fast_kind_t::var_is_array_v:                  return unary(builtin_trait_kind_t::is_array);
    case std_fast_kind_t::var_is_bounded_array_v:          return unary(builtin_trait_kind_t::is_bounded_array);
    case std_fast_kind_t::var_is_unbounded_array_v:        return unary(builtin_trait_kind_t::is_unbounded_array);
    case std_fast_kind_t::var_is_function_v:               return unary(builtin_trait_kind_t::is_function);
    case std_fast_kind_t::var_is_class_v:                  return unary(builtin_trait_kind_t::is_class);
    case std_fast_kind_t::var_is_enum_v:                   return unary(builtin_trait_kind_t::is_enum);
    case std_fast_kind_t::var_is_scoped_enum_v:            return unary(builtin_trait_kind_t::is_scoped_enum);
    case std_fast_kind_t::var_is_union_v:                  return unary(builtin_trait_kind_t::is_union);
    case std_fast_kind_t::var_is_scalar_v:                 return unary(builtin_trait_kind_t::is_scalar);
    case std_fast_kind_t::var_is_object_v:                 return unary(builtin_trait_kind_t::is_object);
    case std_fast_kind_t::var_is_fundamental_v:            return unary(builtin_trait_kind_t::is_fundamental);
    case std_fast_kind_t::var_is_compound_v:               return unary(builtin_trait_kind_t::is_compound);
    case std_fast_kind_t::var_is_member_pointer_v:         return unary(builtin_trait_kind_t::is_member_pointer);
    case std_fast_kind_t::var_is_member_function_pointer_v:return unary(builtin_trait_kind_t::is_member_function_pointer);
    case std_fast_kind_t::var_is_member_object_pointer_v:  return unary(builtin_trait_kind_t::is_member_object_pointer);
    case std_fast_kind_t::var_is_signed_v:                 return unary(builtin_trait_kind_t::is_signed);
    case std_fast_kind_t::var_is_unsigned_v:               return unary(builtin_trait_kind_t::is_unsigned);
    case std_fast_kind_t::var_is_empty_v:                  return unary(builtin_trait_kind_t::is_empty);
    case std_fast_kind_t::var_is_final_v:                  return unary(builtin_trait_kind_t::is_final);
    case std_fast_kind_t::var_is_abstract_v:               return unary(builtin_trait_kind_t::is_abstract);
    case std_fast_kind_t::var_is_polymorphic_v:            return unary(builtin_trait_kind_t::is_polymorphic);
    case std_fast_kind_t::var_is_trivial_v:                return unary(builtin_trait_kind_t::is_trivial);
    case std_fast_kind_t::var_is_standard_layout_v:        return unary(builtin_trait_kind_t::is_standard_layout);
    case std_fast_kind_t::var_is_aggregate_v:              return unary(builtin_trait_kind_t::is_aggregate);
    case std_fast_kind_t::var_is_trivially_copyable_v:     return unary(builtin_trait_kind_t::is_trivially_copyable);
    case std_fast_kind_t::var_is_destructible_v:           return unary(builtin_trait_kind_t::is_destructible);
    case std_fast_kind_t::var_is_trivially_destructible_v: return unary(builtin_trait_kind_t::is_trivially_destructible);
    case std_fast_kind_t::var_is_nothrow_destructible_v:   return unary(builtin_trait_kind_t::is_nothrow_destructible);
    case std_fast_kind_t::var_has_virtual_destructor_v:    return unary(builtin_trait_kind_t::has_virtual_destructor);
    case std_fast_kind_t::var_is_base_of_v:                return binary(builtin_trait_kind_t::is_base_of);
    case std_fast_kind_t::var_is_convertible_v:            return binary(builtin_trait_kind_t::is_convertible);
    case std_fast_kind_t::var_is_nothrow_convertible_v:    return binary(builtin_trait_kind_t::is_nothrow_convertible);
    case std_fast_kind_t::var_is_constructible_v:          return nary(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::var_is_trivially_constructible_v:return nary(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::var_is_nothrow_constructible_v:  return nary(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::var_is_default_constructible_v:  return unary(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::var_is_trivially_default_constructible_v: return unary(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::var_is_nothrow_default_constructible_v:   return unary(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::var_is_copy_constructible_v:              return copy_ctor_trait(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::var_is_trivially_copy_constructible_v:    return copy_ctor_trait(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::var_is_nothrow_copy_constructible_v:      return copy_ctor_trait(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::var_is_move_constructible_v:              return move_ctor_trait(builtin_trait_kind_t::is_constructible);
    case std_fast_kind_t::var_is_trivially_move_constructible_v:    return move_ctor_trait(builtin_trait_kind_t::is_trivially_constructible);
    case std_fast_kind_t::var_is_nothrow_move_constructible_v:      return move_ctor_trait(builtin_trait_kind_t::is_nothrow_constructible);
    case std_fast_kind_t::var_is_assignable_v:                      return binary(builtin_trait_kind_t::is_assignable);
    case std_fast_kind_t::var_is_trivially_assignable_v:            return binary(builtin_trait_kind_t::is_trivially_assignable);
    case std_fast_kind_t::var_is_nothrow_assignable_v:              return binary(builtin_trait_kind_t::is_nothrow_assignable);
    case std_fast_kind_t::var_is_copy_assignable_v:                 return copy_assign_trait(builtin_trait_kind_t::is_assignable);
    case std_fast_kind_t::var_is_trivially_copy_assignable_v:       return copy_assign_trait(builtin_trait_kind_t::is_trivially_assignable);
    case std_fast_kind_t::var_is_nothrow_copy_assignable_v:         return copy_assign_trait(builtin_trait_kind_t::is_nothrow_assignable);
    case std_fast_kind_t::var_is_move_assignable_v:                 return move_assign_trait(builtin_trait_kind_t::is_assignable);
    case std_fast_kind_t::var_is_trivially_move_assignable_v:       return move_assign_trait(builtin_trait_kind_t::is_trivially_assignable);
    case std_fast_kind_t::var_is_nothrow_move_assignable_v:         return move_assign_trait(builtin_trait_kind_t::is_nothrow_assignable);
    case std_fast_kind_t::var_negation_v: {
        if (args.size() != 1u || args[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        bool pv = false;
        if (!eval_trait_pred_bool(args[0].type, sema, pv))
            return false;
        out_val = !pv;
        return true;
    }
    case std_fast_kind_t::var_conjunction_v:
    case std_fast_kind_t::var_disjunction_v: {
        const bool is_conj = (fk == std_fast_kind_t::var_conjunction_v);
        out_val            = is_conj;
        for (const template_arg_t& a : args) {
            if (a.kind == tmpl_arg_kind_t::type_arg) {
                bool pv = false;
                if (!eval_trait_pred_bool(a.type, sema, pv))
                    return false;
                if (is_conj ? !pv : pv) {
                    out_val = pv;
                    return true;
                }
            } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 pi = 0u; pi < a.pack_count; ++pi) {
                    if (a.pack_items[pi].kind != tmpl_arg_kind_t::type_arg)
                        return false;
                    bool pv = false;
                    if (!eval_trait_pred_bool(a.pack_items[pi].type, sema, pv))
                        return false;
                    if (is_conj ? !pv : pv) {
                        out_val = pv;
                        return true;
                    }
                }
            } else {
                return false;
            }
        }
        return true;
    }
    default:                                               return false;
    }
}

bool try_eval_std_concept_fast(const template_decl_t*          cd,
                               std::span<const template_arg_t> supplied,
                               sema_t&                         sema,
                               bool&                           out_sat) {
    out_sat = false;
    if (cd->kind != tmpl_kind_t::concept_decl || cd->parent_rec != nullptr
        || !is_in_std_namespace(cd->parent_ns, sema.parser_syms().s_std)) {
        return false;
    }

    std_fast_kind_t fk = sema.std_fast_kind(cd->name);
    if (fk == std_fast_kind_t::none || !args_have_no_error(supplied))
        return false;

    switch (fk) {
    case std_fast_kind_t::concept_same_as:
        if (supplied.size() != 2u || supplied[0].kind != tmpl_arg_kind_t::type_arg
            || supplied[1].kind != tmpl_arg_kind_t::type_arg) {
            return false;
        }
        out_sat = sema.types().same_type(supplied[0].type, supplied[1].type, false);
        return true;

    case std_fast_kind_t::concept_integral:
    case std_fast_kind_t::concept_signed_integral:
    case std_fast_kind_t::concept_unsigned_integral:
    case std_fast_kind_t::concept_floating_point: {
        if (supplied.size() != 1u || supplied[0].kind != tmpl_arg_kind_t::type_arg)
            return false;
        type_t* a1[1] = {supplied[0].type};
        if (fk == std_fast_kind_t::concept_floating_point) {
            out_sat = eval_builtin_trait(builtin_trait_kind_t::is_floating_point, a1, 0u, sema) != 0u;
        } else {
            bool is_int = eval_builtin_trait(builtin_trait_kind_t::is_integral, a1, 0u, sema) != 0u;
            if (fk == std_fast_kind_t::concept_integral)
                out_sat = is_int;
            else if (fk == std_fast_kind_t::concept_signed_integral)
                out_sat = is_int && eval_builtin_trait(builtin_trait_kind_t::is_signed, a1, 0u, sema) != 0u;
            else
                out_sat = is_int && eval_builtin_trait(builtin_trait_kind_t::is_unsigned, a1, 0u, sema) != 0u;
        }
        return true;
    }

    default:
        return false;
    }
}

} // namespace

bool parser_t::check_param_constraints(const token_t*                    tok_base,
                                       std::span<const template_param_t> params,
                                       std::span<const template_arg_t>   args,
                                       span_t                            sp) {
    if (tok_base == nullptr)
        return true;

    for (std::size_t i = 0; i < params.size() && i < args.size(); ++i) {
        const template_param_t& p = params[i];
        if (!p.has_constraint || p.constraint_tok_end <= p.constraint_tok_start)
            continue;

        // Parse `[::][ns::]Concept` or `Concept<ExtraArgs...>`, prepending `args[i]` as first arg!
        std::vector<token_t> ctoks(tok_base + p.constraint_tok_start, tok_base + p.constraint_tok_end);
        if (ctoks.empty())
            continue;

        // Resolve optional namespace/class qualifier (`std::floating_point`, `::std::integral`).
        std::size_t    ci    = 0u;
        ns_decl_t*     qns   = nullptr;
        record_decl_t* qrec  = nullptr;
        bool           has_q = false;
        if (ctoks[ci].kind == tok_kind_t::colon_colon) {
            qns   = m_sema.tu().global_ns;
            has_q = true;
            ++ci;
        }
        while (ci + 1u < ctoks.size() && ctoks[ci].kind == tok_kind_t::ident
               && ctoks[ci + 1u].kind == tok_kind_t::colon_colon) {
            sym_id_t seg = ctoks[ci].sym;
            has_q        = true;
            if (qrec != nullptr) {
                decl_t* sub = m_sema.lookup_in_record(qrec, seg);
                qrec = (sub != nullptr && sub->type != nullptr && sub->type->unq->is_record())
                           ? sub->type->unq->record
                           : nullptr;
            } else if (qns != nullptr) {
                if (ns_decl_t* sub = m_sema.lookup_sub_namespace(qns, seg))
                    qns = sub;
                else if (decl_t* d = m_sema.lookup_in_namespace(qns, seg, true);
                         d != nullptr && d->type != nullptr && d->type->unq->is_record()) {
                    qrec = d->type->unq->record;
                    qns  = nullptr;
                } else {
                    qns = nullptr;
                }
            } else {
                ns_decl_t* found_ns = nullptr;
                for (ns_decl_t* ns = m_sema.current_ns(); ns != nullptr && found_ns == nullptr; ns = ns->parent)
                    found_ns = m_sema.lookup_sub_namespace(ns, seg);
                if (found_ns != nullptr)
                    qns = found_ns;
                else if (decl_t* d = m_sema.lookup_type(seg);
                         d != nullptr && d->type != nullptr && d->type->unq->is_record()) {
                    qrec = d->type->unq->record;
                }
            }
            ci += 2u;
        }

        sym_id_t         cname = (ci < ctoks.size() && ctoks[ci].kind == tok_kind_t::ident) ? ctoks[ci].sym : sym_invalid;
        template_decl_t* cd    = nullptr;
        if (cname != sym_invalid) {
            if (has_q) {
                if (qrec != nullptr)
                    cd = m_sema.lookup_template_in_record(qrec, cname);
                else if (qns != nullptr)
                    cd = m_sema.lookup_template_in_namespace(qns, cname, true);
            } else {
                cd = m_sema.lookup_template(cname);
            }
        }
        std::vector<template_arg_t> cargs;
        cargs.push_back(args[i]);
        if (ci + 1u < ctoks.size() && ctoks[ci + 1u].kind == tok_kind_t::less) {
            std::vector<token_t> extra_toks(ctoks.begin() + static_cast<std::ptrdiff_t>(ci + 1u), ctoks.end());
            extra_toks.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
            relink_brackets(extra_toks);
            parser_t                    sub(extra_toks, m_sema);
            parser_t*                   prev_p = m_sema.active_parser();
            m_sema.set_active_parser(&sub);
            std::vector<template_arg_t> extra_args;
            sub.parse_template_arg_list(extra_args);
            m_sema.set_active_parser(prev_p);
            cargs.insert(cargs.end(), extra_args.begin(), extra_args.end());
        }

        if (cd != nullptr && cd->kind == tmpl_kind_t::concept_decl) {
            if (!evaluate_concept(cd, cargs, sp))
                return false;
        }
    }

    return true;
}

bool parser_t::evaluate_requires_clause(const token_t* base, u32 tok_len, u32 start, u32 end) {
    (void)tok_len;
    if (base == nullptr || end <= start)
        return true;

    // ISO C++20 [temp.constr.op]/2: short-circuit top-level `||` and `&&` BEFORE parsing RHS
    // so `false && ExpensiveConcept<T>` and `true || ExpensiveConcept<T>` never evaluate RHS!
    auto eval_slice = [&](auto&& self, std::span<const token_t> s) -> bool {
        s = trim_outer_parens(s);
        if (s.empty())
            return true;

        // 1. Split on top-level `||` (lowest precedence): short-circuit on first true disjunct!
        {
            std::vector<std::span<const token_t>> disjs;
            std::size_t                           seg = 0u;
            u32                                   pdep = 0u;
            u32                                   adep = 0u;
            for (std::size_t i = 0; i < s.size(); ++i) {
                tok_kind_t k = s[i].kind;
                if (is_open_bracket(k)) ++pdep;
                else if (is_close_bracket(k) && pdep > 0u) --pdep;
                else if (pdep == 0u && k == tok_kind_t::less) ++adep;
                else if (pdep == 0u && k == tok_kind_t::greater && adep > 0u) --adep;
                else if (pdep == 0u && k == tok_kind_t::greater_greater) adep = adep >= 2u ? adep - 2u : 0u;
                else if (pdep == 0u && adep == 0u && k == tok_kind_t::pipe_pipe) {
                    disjs.push_back(s.subspan(seg, i - seg));
                    seg = i + 1u;
                }
            }
            if (!disjs.empty()) {
                disjs.push_back(s.subspan(seg));
                for (std::span<const token_t> d : disjs) {
                    if (self(self, d))
                        return true;
                }
                return false;
            }
        }

        // 2. Split on top-level `&&`: short-circuit on first false conjunct!
        {
            std::vector<std::span<const token_t>> conjs;
            std::size_t                           seg = 0u;
            u32                                   pdep = 0u;
            u32                                   adep = 0u;
            for (std::size_t i = 0; i < s.size(); ++i) {
                tok_kind_t k = s[i].kind;
                if (is_open_bracket(k)) ++pdep;
                else if (is_close_bracket(k) && pdep > 0u) --pdep;
                else if (pdep == 0u && k == tok_kind_t::less) ++adep;
                else if (pdep == 0u && k == tok_kind_t::greater && adep > 0u) --adep;
                else if (pdep == 0u && k == tok_kind_t::greater_greater) adep = adep >= 2u ? adep - 2u : 0u;
                else if (pdep == 0u && adep == 0u && k == tok_kind_t::amp_amp) {
                    conjs.push_back(s.subspan(seg, i - seg));
                    seg = i + 1u;
                }
            }
            if (!conjs.empty()) {
                conjs.push_back(s.subspan(seg));
                for (std::span<const token_t> c : conjs) {
                    if (!self(self, c))
                        return false;
                }
                return true;
            }
        }

        // 3. Atomic constraint expression (zero-copy directly over pre-linked subspan).
        u64             saved_ep  = m_sema.persist_epoch();
        arena_t::mark_t sema_mark = m_sema.tu().sema_arena.mark();
        arena_t::mark_t ast_mark  = m_sema.tu().ast_arena.mark();
        auto tx        = m_sema.undo().begin();
        bool prev_spec = m_sema.speculating();
        bool prev_serr = m_sema.spec_had_error();
        m_sema.set_speculating(true);
        m_sema.clear_spec_error();

        parser_t sub(s, m_sema);
        m_sema.set_active_parser(&sub);
        expr_t*     e  = sub.parse_expression();
        const_val_t cv = m_sema.eval_const_int(e);
        bool        ok = !m_sema.spec_had_error() && cv.valid && cv.val != 0;

        m_sema.set_active_parser(this);
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        tx.rollback();
        if (m_sema.persist_epoch() == saved_ep) {
            m_sema.tu().sema_arena.rewind(sema_mark);
            m_sema.tu().ast_arena.rewind(ast_mark);
        }

        return ok;
    };

    return eval_slice(eval_slice, std::span<const token_t>(base + start, end - start));
}

bool parser_t::evaluate_concept(template_decl_t* concept_d, std::span<const template_arg_t> supplied, span_t sp) {
    if (concept_d == nullptr || concept_d->kind != tmpl_kind_t::concept_decl)
        return false;

    if (!m_sema.in_std_fast_verify()) {
        bool fast_sat = false;
        if (try_eval_std_concept_fast(concept_d, supplied, m_sema, fast_sat)) {
#ifdef XF_VERIFY_MEMO
            bool prev_ver = m_sema.in_std_fast_verify();
            m_sema.set_in_std_fast_verify(true);
            bool slow_sat = evaluate_concept(concept_d, supplied, sp);
            m_sema.set_in_std_fast_verify(prev_ver);
            assert(fast_sat == slow_sat && "XF_VERIFY_MEMO: std:: concept fast-path mismatch");
#endif
            return fast_sat;
        }
    }

    bool concept_exact = (supplied.size() == concept_d->param_count);
    if (concept_exact) {
        for (u32 pi = 0u; pi < concept_d->param_count; ++pi) {
            const template_param_t& p = concept_d->params[pi];
            const template_arg_t&   a = supplied[pi];
            if (p.is_pack || p.kind == tmpl_param_kind_t::nontype_param || a.kind == tmpl_arg_kind_t::default_arg) {
                concept_exact = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::type_param
                && (a.kind != tmpl_arg_kind_t::type_arg || a.type == nullptr || a.type->is_error())) {
                concept_exact = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::template_param
                && (a.kind != tmpl_arg_kind_t::template_arg || a.tmpl == nullptr)) {
                concept_exact = false;
                break;
            }
        }
    }
    std::vector<template_arg_t> norm_args;
    std::span<const template_arg_t> args;
    if (concept_exact) {
        args = supplied;
    } else {
        if (!normalize_template_args(*this, m_sema, concept_d, supplied, norm_args))
            return false;
        args = norm_args;
    }

    bool cached = false;
    bool hit_concept = m_sema.lookup_concept_cache(concept_d, args, cached);
    if (!hit_concept && m_sema.lookup_shared_concept_cache(concept_d, args, cached)) {
        m_sema.store_concept_cache(concept_d, args, cached);
        hit_concept = true;
    }
    if (hit_concept) {
#ifdef XF_VERIFY_MEMO
        // Re-evaluate directly in the exact same context to cross-check ConceptCache (non-recursively to avoid O(2^d) blowup)!
        if (!m_sema.in_std_fast_verify()) {
        bool       prev_ver     = m_sema.in_std_fast_verify();
        m_sema.set_in_std_fast_verify(true);
        auto       tx           = m_sema.undo().begin();
        bool       prev_spec    = m_sema.speculating();
        bool       prev_serr    = m_sema.spec_had_error();
        u32        v_p1_max     = m_sema.phase1_max_seq();
        u32        v_p1_start   = m_sema.phase1_inst_start();
        decl_t*    v_prev_fn    = m_sema.current_func();
        u32        v_prev_fnd   = m_sema.func_scope_depth();
        m_sema.set_phase1_seq_guard(0u, 0u);
        m_sema.set_current_func(nullptr);
        ns_decl_t* v_ns         = m_sema.current_ns();
        if (concept_d->parent_ns != nullptr)
            m_sema.set_current_ns(concept_d->parent_ns);
        auto v_cls = m_sema.swap_class_stack(concept_d->parent_rec);
        m_sema.set_speculating(true);
        m_sema.clear_spec_error();
        m_sema.push_scope();
        std::vector<std::pair<sym_id_t, template_arg_t>> synth;
        std::span<const token_t> raw(concept_d->tok_base + concept_d->decl_tok_start,
                                     concept_d->decl_tok_end - concept_d->decl_tok_start);
        std::vector<token_t> exp = expand_template_packs(
            raw, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, m_sema, synth);
        bind_template_params(m_sema, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, synth);
        bool fresh = check_param_constraints(concept_d->tok_base,
                                             std::span<const template_param_t>(concept_d->params, concept_d->param_count),
                                             args, sp);
        if (fresh)
            fresh = evaluate_requires_clause(exp.data(), static_cast<u32>(exp.size()), 0u, static_cast<u32>(exp.size()));
        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(v_cls));
        m_sema.set_current_ns(v_ns);
        m_sema.restore_current_func(v_prev_fn, v_prev_fnd);
        m_sema.set_phase1_seq_guard(v_p1_max, v_p1_start);
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        m_sema.set_in_std_fast_verify(prev_ver);
        assert(fresh == cached && "XF_VERIFY_MEMO: ConceptCache mismatch");
        }
#endif
        return cached;
    }

    u64 ckey = hash_template_args(concept_d, args);
    if (m_sema.inst_depth() >= max_inst_depth || m_sema.has_active_inst(concept_d, ckey))
        return false;

    m_sema.push_inst_depth();
    m_sema.push_active_inst(concept_d, ckey);
    u32        saved_p1_max   = m_sema.phase1_max_seq();
    u32        saved_p1_start = m_sema.phase1_inst_start();
    decl_t*    saved_fn       = m_sema.current_func();
    u32        saved_fn_depth = m_sema.func_scope_depth();
    m_sema.set_phase1_seq_guard(0u, 0u);
    m_sema.set_current_func(nullptr);
    ns_decl_t* saved_ns  = m_sema.current_ns();
    if (concept_d->parent_ns != nullptr)
        m_sema.set_current_ns(concept_d->parent_ns);
    auto saved_cls = m_sema.swap_class_stack(concept_d->parent_rec);

    m_sema.push_scope();
    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    std::span<const token_t> raw(concept_d->tok_base + concept_d->decl_tok_start,
                                 concept_d->decl_tok_end - concept_d->decl_tok_start);
    std::vector<token_t> exp = expand_template_packs(
        raw, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, m_sema, synth);
    bind_template_params(m_sema, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, synth);

    bool sat = check_param_constraints(concept_d->tok_base,
                                       std::span<const template_param_t>(concept_d->params, concept_d->param_count),
                                       args, sp);
    if (sat)
        sat = evaluate_requires_clause(exp.data(), static_cast<u32>(exp.size()), 0u, static_cast<u32>(exp.size()));

    m_sema.pop_scope();
    m_sema.restore_class_stack(std::move(saved_cls));
    m_sema.set_current_ns(saved_ns);
    m_sema.restore_current_func(saved_fn, saved_fn_depth);
    m_sema.set_phase1_seq_guard(saved_p1_max, saved_p1_start);
    m_sema.pop_active_inst();
    m_sema.pop_inst_depth();

    m_sema.store_concept_cache(concept_d, args, sat);
    m_sema.store_shared_concept_cache(concept_d, args, sat);

    return sat;
}

expr_t* parser_t::parse_requires_expr() {
    u32 start_off = cur().offset;
    advance(); // 'requires'

    // Parse optional parameter list `(T a, U b)` in an isolated scope.
    bool pushed = false;
    bool ok     = true;

    u64             saved_ep  = m_sema.persist_epoch();
    arena_t::mark_t sema_mark = m_sema.tu().sema_arena.mark();
    arena_t::mark_t ast_mark  = m_sema.tu().ast_arena.mark();
    auto tx        = m_sema.undo().begin();
    bool prev_spec = m_sema.speculating();
    bool prev_serr = m_sema.spec_had_error();
    bool prev_unev = m_sema.in_unevaluated();
    m_sema.set_speculating(true);
    m_sema.set_in_unevaluated(true);
    m_sema.clear_spec_error();

    if (match(tok_kind_t::l_paren)) {
        m_sema.push_scope();
        pushed = true;
        while (!at_eof() && kind() != tok_kind_t::r_paren) {
            decl_spec_t      ps = parse_decl_specs();
            declarator_res_t pd = parse_declarator(ps.base_type, true);
            if (pd.type == nullptr || pd.type->is_error() || m_sema.spec_had_error()) {
                ok = false;
            } else if (pd.name != sym_invalid) {
                decl_t* pdecl = m_sema.make_decl(decl_kind_t::param_decl, pd.name, pd.name_span, pd.type);
                m_sema.declare_ordinary(pdecl);
            }
            if (!match(tok_kind_t::comma))
                break;
        }
        if (!match(tok_kind_t::r_paren))
            ok = false;
    }

    if (!match(tok_kind_t::l_brace)) {
        if (pushed)
            m_sema.pop_scope();
        m_sema.set_in_unevaluated(prev_unev);
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        return m_sema.make_bool_lit(false, span_t{start_off, cur().offset});
    }

    // Evaluate each requirement inside `{ ... }`:
    //   1. Type requirement: `typename T::type;`
    //   2. Nested requirement: `requires expr;`
    //   3. Compound requirement: `{ expr } [noexcept] [-> TypeConstraint];`
    //   4. Simple requirement: `expr;`
    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (!ok) {
            if (is_open_bracket(kind()))
                skip_balanced();
            else
                advance();
            continue;
        }

        m_sema.clear_spec_error();

        if (at_sym(sym_kw_typename)) {
            advance();
            type_t* ty = parse_type_name();
            if (ty == nullptr || ty->is_error() || m_sema.spec_had_error())
                ok = false;
            if (!match(tok_kind_t::semi))
                ok = false;
            continue;
        }

        if (at_sym(sym_kw_requires)) {
            advance();
            expr_t*     ne = parse_expression();
            const_val_t cv = m_sema.eval_const_int(ne);
            if (m_sema.spec_had_error() || !cv.valid || cv.val == 0)
                ok = false;
            if (!match(tok_kind_t::semi))
                ok = false;
            continue;
        }

        if (match(tok_kind_t::l_brace)) {
            expr_t* ce = parse_expression();
            if (ce == nullptr || ce->type->is_error() || m_sema.spec_had_error())
                ok = false;
            if (!match(tok_kind_t::r_brace))
                ok = false;

            if (at_sym(sym_kw_noexcept)) {
                advance();
                // Check if expression is potentially throwing (conservative: check callee noexcept flag).
                if (ce != nullptr && ce->kind == expr_kind_t::call && ce->call.callee != nullptr
                    && ce->call.callee->kind == expr_kind_t::decl_ref && ce->call.callee->ref.decl != nullptr) {
                    if ((ce->call.callee->ref.decl->type->flags & tyf_noexcept) == 0)
                        ok = false;
                } else if (ce != nullptr && ce->kind == expr_kind_t::member_call && ce->mcall.method != nullptr) {
                    if ((ce->mcall.method->type->flags & tyf_noexcept) == 0)
                        ok = false;
                }
            }

            if (match(tok_kind_t::arrow)) {
                // Type-constraint: `Concept` or `Concept<ExtraArgs...>`!
                qual_scope_t qs;
                bool         has_q = try_parse_qualified_scope(qs);
                if (kind() == tok_kind_t::ident) {
                    template_decl_t* cd = has_q
                                              ? m_sema.lookup_template_in_namespace(qs.ns, cur().sym, true)
                                              : m_sema.lookup_template(cur().sym);
                    advance();
                    std::vector<template_arg_t> cargs;
                    type_t*                     expr_ty = ce != nullptr ? ce->type : m_sema.types().error_ty();
                    if (ce != nullptr && ce->is_lvalue() && !expr_ty->is_reference())
                        expr_ty = m_sema.types().lref_of(expr_ty);
                    else if (ce != nullptr && ce->is_xvalue() && !expr_ty->is_reference())
                        expr_ty = m_sema.types().rref_of(expr_ty);
                    cargs.push_back(template_arg_t{tmpl_arg_kind_t::type_arg, false, expr_ty, 0, nullptr, nullptr, 0});
                    if (kind() == tok_kind_t::less) {
                        std::vector<template_arg_t> extra;
                        parse_template_arg_list(extra);
                        cargs.insert(cargs.end(), extra.begin(), extra.end());
                    }
                    if (cd != nullptr && cd->kind == tmpl_kind_t::concept_decl) {
                        if (!evaluate_concept(cd, cargs, span_t{start_off, cur().offset}))
                            ok = false;
                    } else {
                        ok = false;
                    }
                } else {
                    ok = false;
                }
            }
            if (!match(tok_kind_t::semi))
                ok = false;
            continue;
        }

        // Simple requirement: `expr;`
        expr_t* se = parse_expression();
        if (se == nullptr || se->type->is_error() || m_sema.spec_had_error())
            ok = false;
        if (!match(tok_kind_t::semi))
            ok = false;
    }

    u32 end_off = cur().offset + cur().len;
    match(tok_kind_t::r_brace);

    if (pushed)
        m_sema.pop_scope();
    m_sema.set_in_unevaluated(prev_unev);
    m_sema.set_speculating(prev_spec);
    if (!prev_serr)
        m_sema.clear_spec_error();

    // Note: tx rolls back any speculative decls created inside requires-expr, but we want m_pos to stay advanced!
    std::size_t final_pos = m_pos;
    tx.rollback();
    m_pos = final_pos;
    if (m_sema.persist_epoch() == saved_ep) {
        m_sema.tu().sema_arena.rewind(sema_mark);
        m_sema.tu().ast_arena.rewind(ast_mark);
    }

    return m_sema.make_bool_lit(ok, span_t{start_off, end_off});
}

type_t* parser_t::instantiate_class_or_alias(template_decl_t*                tmpl,
                                             std::span<const template_arg_t> supplied,
                                             span_t                          sp,
                                             bool                            defer_body) {
    if (tmpl == nullptr)
        return m_sema.types().error_ty();
    while (tmpl->alias_target != nullptr)
        tmpl = tmpl->alias_target;

    // Special compiler builtin template: `__make_integer_seq<SeqTmpl, IntT, N>`!
    if (tmpl->name == m_syms.s___make_integer_seq
        && supplied.size() == 3u
        && supplied[0].kind == tmpl_arg_kind_t::template_arg
        && supplied[1].kind == tmpl_arg_kind_t::type_arg
        && supplied[2].kind == tmpl_arg_kind_t::value_arg) {
        std::vector<template_arg_t> seq_args;
        seq_args.push_back(supplied[1]);
        i64 n = std::max<i64>(0, supplied[2].ival);
        for (i64 k = 0; k < n; ++k) {
            template_arg_t va;
            va.kind        = tmpl_arg_kind_t::value_arg;
            va.type        = supplied[1].type;
            va.ival        = k;
            va.is_unsigned = !supplied[1].type->is_signed();
            seq_args.push_back(va);
        }
        return instantiate_class_or_alias(supplied[0].tmpl, seq_args, sp);
    }

    // ABI-neutral fast-path for hot `std::` alias templates (<type_traits>).
    if (!m_sema.in_std_fast_verify()) {
        type_t* fast_ty  = nullptr;
        bool    fast_err = false;
        if (try_eval_std_alias_fast(tmpl, supplied, m_sema, *this, fast_ty, fast_err)) {
#ifdef XF_VERIFY_MEMO
            {
                bool prev_ver  = m_sema.in_std_fast_verify();
                bool prev_spec = m_sema.speculating();
                bool prev_serr = m_sema.spec_had_error();
                m_sema.set_in_std_fast_verify(true);
                m_sema.set_speculating(true);
                m_sema.clear_spec_error();
                type_t* slow     = instantiate_class_or_alias(tmpl, supplied, sp, defer_body);
                bool    slow_err = (slow == nullptr || slow->is_error() || m_sema.spec_had_error());
                m_sema.set_speculating(prev_spec);
                m_sema.set_spec_error(prev_serr);
                m_sema.set_in_std_fast_verify(prev_ver);
                assert(fast_err == slow_err && "XF_VERIFY_MEMO: std:: alias trait error mismatch");
                if (!fast_err)
                    assert(m_sema.types().same_type(fast_ty, slow, false)
                           && "XF_VERIFY_MEMO: std:: alias trait type mismatch");
            }
#endif
            if (fast_err) {
                if (m_sema.speculating())
                    m_sema.set_spec_error(true);
                else
                    m_sema.error(sp, "substitution failure in '" + std::string(m_sema.interner().view(tmpl->name)) + "'");
            }
            return fast_ty;
        }
    }

    // Fast zero-alloc cache probe BEFORE normalize_template_args (avoids heap std::vector and
    // repeated default-arg evaluation for `std::vector<T>`, `std::unordered_map<K,V>`, etc.).
    bool exact_norm        = (supplied.size() == tmpl->param_count);
    bool exact_norm_strict = exact_norm;
    {
        if (exact_norm) {
            for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
                const template_param_t& p = tmpl->params[pi];
                const template_arg_t&   a = supplied[pi];
                if (p.is_pack || a.kind == tmpl_arg_kind_t::default_arg) {
                    exact_norm        = false;
                    exact_norm_strict = false;
                    break;
                }
                if (p.kind == tmpl_param_kind_t::type_param) {
                    if (a.kind != tmpl_arg_kind_t::type_arg || a.type == nullptr || a.type->is_error()) {
                        exact_norm        = false;
                        exact_norm_strict = false;
                        break;
                    }
                } else if (p.kind == tmpl_param_kind_t::template_param) {
                    if (a.kind != tmpl_arg_kind_t::template_arg || a.tmpl == nullptr) {
                        exact_norm        = false;
                        exact_norm_strict = false;
                        break;
                    }
                } else {
                    exact_norm_strict = false;
                    if (a.kind != tmpl_arg_kind_t::value_arg) {
                        exact_norm = false;
                        break;
                    }
                    if (tmpl->tok_base != nullptr && p.type_tok_end > p.type_tok_start) {
                        if (p.type_tok_end != p.type_tok_start + 1u
                            || tmpl->tok_base[p.type_tok_start].kind != tok_kind_t::ident) {
                            exact_norm = false;
                            break;
                        }
                        sym_id_t ts = tmpl->tok_base[p.type_tok_start].sym;
                        if (ts != sym_kw_bool && ts != sym_kw_int && ts != sym_kw_long
                            && ts != sym_kw_short && ts != sym_kw_char && ts != sym_kw_unsigned) {
                            exact_norm = false;
                            break;
                        }
                    }
                }
            }
        }
        if (exact_norm) {
            type_t* cached_ty   = nullptr;
            decl_t* cached_decl = nullptr;
            if (m_sema.lookup_inst_cache(tmpl, supplied, cached_ty, cached_decl) && cached_ty != nullptr) {
                cached_ty = m_sema.types().resolve_type(cached_ty);
                if (defer_body || tmpl->kind == tmpl_kind_t::alias_tmpl
                    || !cached_ty->is_record() || cached_ty->record == nullptr
                    || cached_ty->record->is_complete) {
                    return cached_ty;
                }
            }
        } else if (!supplied.empty() && supplied.size() <= 4u && !m_sema.in_std_fast_verify()) {
            type_t* cached_ty = nullptr;
            if (m_sema.lookup_raw_inst_cache(tmpl, supplied, cached_ty) && cached_ty != nullptr) {
                cached_ty = m_sema.types().resolve_type(cached_ty);
                if (defer_body || tmpl->kind == tmpl_kind_t::alias_tmpl
                    || !cached_ty->is_record() || cached_ty->record == nullptr
                    || cached_ty->record->is_complete) {
#ifdef XF_VERIFY_MEMO
                    {
                        decl_t* saved_fn    = m_sema.current_func();
                        u32     saved_depth = m_sema.func_scope_depth();
                        m_sema.set_current_func(nullptr);
                        std::vector<template_arg_t> chk_args;
                        if (normalize_template_args(*this, m_sema, tmpl, supplied, chk_args)) {
                            u64 chk_key = hash_template_args(tmpl, chk_args);
                            type_t* slow_ty = nullptr;
                            auto    chk_fn  = [&](template_inst_entry_t* head) {
                                for (template_inst_entry_t* e = head; e != nullptr && slow_ty == nullptr; e = e->next) {
                                    if ((e->key_hash == chk_key || m_sema.types().has_frozen_rec_defs())
                                        && same_template_args(m_sema.types(),
                                                              std::span<const template_arg_t>(e->args, e->arg_count),
                                                              chk_args)) {
                                        slow_ty = m_sema.types().resolve_type(e->res_type);
                                    }
                                }
                            };
                            chk_fn(m_sema.tmpl_local_insts(tmpl));
                            if (slow_ty == nullptr)
                                chk_fn(m_sema.tmpl_frozen_insts(tmpl));
                            assert((slow_ty == cached_ty
                                    || m_sema.types().same_type(slow_ty, cached_ty, false))
                                   && "XF_VERIFY_MEMO: RawInstCache mismatch");
                        }
                        m_sema.restore_current_func(saved_fn, saved_depth);
                    }
#endif
                    return cached_ty;
                }
            }
        }
    }

    struct clear_fn_guard_t {
        sema_t& s;
        decl_t* fn;
        u32     depth;
        explicit clear_fn_guard_t(sema_t& se) : s(se), fn(se.current_func()), depth(se.func_scope_depth()) {
            s.set_current_func(nullptr);
        }
        ~clear_fn_guard_t() { s.restore_current_func(fn, depth); }
    } fn_guard(m_sema);

    std::vector<template_arg_t>     norm_args;
    std::span<const template_arg_t> args;
    if (exact_norm_strict) {
        args = supplied;
    } else {
        if (!normalize_template_args(*this, m_sema, tmpl, supplied, norm_args)) {
            if (m_sema.speculating())
                m_sema.set_spec_error(true);
            else
                m_sema.error(sp, "invalid template arguments for '" + std::string(m_sema.interner().view(tmpl->name)) + "'");
            return m_sema.types().error_ty();
        }
        args = norm_args;

        // ISO C++ [temp.deduct]/8: any ill-formed (`error_ty`) template argument is an immediate
        // substitution failure (prevents `void_t<error_ty>` / `make_void<error_ty>` from yielding `void`!).
        for (const template_arg_t& a : args) {
            if (a.kind == tmpl_arg_kind_t::type_arg && (a.type == nullptr || a.type->is_error())) {
                if (m_sema.speculating())
                    m_sema.set_spec_error(true);
                else
                    m_sema.error(sp, "ill-formed template argument for '" + std::string(m_sema.interner().view(tmpl->name)) + "'");
                return m_sema.types().error_ty();
            }
            if (a.kind == tmpl_arg_kind_t::pack_arg) {
                for (u32 pi = 0; pi < a.pack_count; ++pi) {
                    if (a.pack_items[pi].kind == tmpl_arg_kind_t::type_arg
                        && (a.pack_items[pi].type == nullptr || a.pack_items[pi].type->is_error())) {
                        if (m_sema.speculating())
                            m_sema.set_spec_error(true);
                        else
                            m_sema.error(sp, "ill-formed pack template argument for '" + std::string(m_sema.interner().view(tmpl->name)) + "'");
                        return m_sema.types().error_ty();
                    }
                }
            }
        }

        // Check InstCache -> canonical instantiation chain.
        // Note: if an earlier forward-declared instantiation (e.g. `using string = basic_string<char>;` in <__fwd/string.h>)
        // returned an incomplete record and the template/specialization is now defined, complete that record in-place!
        type_t* cached_ty   = nullptr;
        decl_t* cached_decl = nullptr;
        if (m_sema.lookup_inst_cache(tmpl, args, cached_ty, cached_decl) && cached_ty != nullptr) {
            cached_ty = m_sema.types().resolve_type(cached_ty);
            if (defer_body || tmpl->kind == tmpl_kind_t::alias_tmpl
                || !cached_ty->is_record() || cached_ty->record == nullptr
                || cached_ty->record->is_complete) {
                if (!exact_norm && !m_sema.speculating())
                    m_sema.store_raw_inst_cache(tmpl, supplied, cached_ty);
                return cached_ty;
            }
        }
    }

    u64                    key          = hash_template_args(tmpl, args);
    bool                   relax_hash   = args_mention_rebound_record(m_sema.types(), args);
    record_decl_t*         existing_inc = nullptr;
    template_inst_entry_t* existing_ent = nullptr;
    if (template_inst_entry_t* e = m_sema.find_tmpl_inst(tmpl, key, args, relax_hash, false); e != nullptr) {
        type_t* rty = m_sema.types().resolve_type(e->res_type);
        if (e->in_progress || tmpl->kind == tmpl_kind_t::alias_tmpl
            || !rty->is_record() || rty->record == nullptr
            || rty->record->is_complete) {
            if (!e->in_progress && (tmpl->kind == tmpl_kind_t::alias_tmpl
                                    || !rty->is_record() || rty->record == nullptr
                                    || rty->record->is_complete)) {
                m_sema.store_inst_cache(tmpl, args, rty, e->res_decl, e);
                if (!exact_norm && !m_sema.speculating())
                    m_sema.store_raw_inst_cache(tmpl, supplied, rty);
            }
            return rty;
        }
        existing_inc = rty->record;
        existing_ent = e;
    }

    if (m_sema.inst_depth() >= max_inst_depth || m_sema.has_active_inst(tmpl, key)) {
        m_sema.error(sp, "template instantiation depth exceeded");
        return m_sema.types().error_ty();
    }

    // Alias template instantiation!
    if (tmpl->kind == tmpl_kind_t::alias_tmpl) {
        if (tmpl->tok_base == nullptr || tmpl->decl_tok_end <= tmpl->decl_tok_start)
            return m_sema.types().error_ty();

        if (type_t* shared_ty = nullptr; !m_sema.in_std_fast_verify()
            && m_sema.lookup_shared_alias_cache(tmpl, args, shared_ty) && shared_ty != nullptr) {
#ifdef XF_VERIFY_MEMO
            {
                bool prev_ver = m_sema.in_std_fast_verify();
                m_sema.set_in_std_fast_verify(true);
                type_t* slow = instantiate_class_or_alias(tmpl, supplied, sp, false);
                m_sema.set_in_std_fast_verify(prev_ver);
                assert(slow != nullptr && !slow->is_error() && m_sema.types().same_type(slow, shared_ty, false)
                       && "XF_VERIFY_MEMO: SharedAliasCache mismatch");
                return slow;
            }
#endif
            m_sema.bump_persist_epoch();
            auto* ent      = m_sema.tu().sema_arena.make<template_inst_entry_t>();
            ent->key_hash  = key;
            ent->arg_count = static_cast<u32>(args.size());
            ent->args      = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
            std::memcpy(ent->args, args.data(), args.size() * sizeof(template_arg_t));
            ent->res_type  = shared_ty;
            m_sema.prepend_tmpl_inst(tmpl, ent);
            m_sema.store_inst_cache(tmpl, args, shared_ty, nullptr, ent);
            if (!exact_norm && !m_sema.speculating())
                m_sema.store_raw_inst_cache(tmpl, supplied, shared_ty);
            return shared_ty;
        }

        m_sema.push_inst_depth();
        m_sema.push_active_inst(tmpl, key);
        ns_decl_t* saved_ns  = m_sema.current_ns();
        if (tmpl->parent_ns != nullptr)
            m_sema.set_current_ns(tmpl->parent_ns);
        auto saved_cls = m_sema.swap_class_stack(tmpl->parent_rec);

        m_sema.push_scope();
        if (tmpl->parent_rec != nullptr && tmpl->parent_rec->name != sym_invalid) {
            bool prev_tbs = m_sema.in_tmpl_bind_scope();
            m_sema.set_in_tmpl_bind_scope(true);
            decl_t* icn_tag = m_sema.make_transient_decl(decl_kind_t::record_decl, tmpl->parent_rec->name,
                                                         tmpl->parent_rec->span, tmpl->parent_rec->self_type);
            icn_tag->record = tmpl->parent_rec;
            m_sema.declare_tag(icn_tag);
            m_sema.set_in_tmpl_bind_scope(prev_tbs);
        }
        std::vector<std::pair<sym_id_t, template_arg_t>> synth;
        std::span<const token_t> raw(tmpl->tok_base + tmpl->decl_tok_start,
                                     tmpl->decl_tok_end - tmpl->decl_tok_start);
        std::vector<token_t>     exp_buf;
        std::span<const token_t> parse_toks = raw;
        if (has_any_pack(std::span<const template_param_t>(tmpl->params, tmpl->param_count),
                         std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc))) {
            std::vector<template_param_t> comb_params(tmpl->params, tmpl->params + tmpl->param_count);
            std::vector<template_arg_t>   comb_args(args.begin(), args.end());
            if (tmpl->enclosing_pc > 0u) {
                for (u32 ei = 0; ei < tmpl->enclosing_pc && ei < tmpl->enclosing_argc; ++ei) {
                    bool shadowed = false;
                    for (u32 pi = 0; pi < tmpl->param_count; ++pi) {
                        if (tmpl->params[pi].name == tmpl->enclosing_params[ei].name) {
                            shadowed = true;
                            break;
                        }
                    }
                    if (!shadowed) {
                        comb_params.push_back(tmpl->enclosing_params[ei]);
                        comb_args.push_back(tmpl->enclosing_args[ei]);
                    }
                }
            }
            exp_buf = expand_template_packs(raw, comb_params, comb_args, m_sema, synth);
            exp_buf.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
            relink_brackets(exp_buf);
            parse_toks = exp_buf;
        }

        bind_template_params(m_sema, std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, synth);
        if (tmpl->enclosing_pc > 0u) {
            bind_template_params(m_sema,
                                 std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc),
                                 std::span<const template_arg_t>(tmpl->enclosing_args, tmpl->enclosing_argc),
                                 {}, true);
        }

        // Check constraints / requires clause (expanding parameter packs inside `requires` first!).
        bool ok_c = check_param_constraints(tmpl->tok_base,
                                            std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, sp);
        if (ok_c && tmpl->requires_end > tmpl->requires_start) {
            std::span<const token_t> raw_req(tmpl->tok_base + tmpl->requires_start,
                                             tmpl->requires_end - tmpl->requires_start);
            std::vector<std::pair<sym_id_t, template_arg_t>> req_synth;
            std::vector<token_t> req_exp = expand_template_packs(
                raw_req, std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, m_sema, req_synth);
            if (!req_synth.empty())
                bind_template_params(m_sema, {}, {}, req_synth, true);
            relink_brackets(req_exp);
            ok_c = evaluate_requires_clause(req_exp.data(), static_cast<u32>(req_exp.size()),
                                            0u, static_cast<u32>(req_exp.size()));
        }

        type_t* res_ty = m_sema.types().error_ty();
        if (ok_c) {
            parser_t sub(parse_toks, m_sema);
            m_sema.set_active_parser(&sub);
            res_ty = sub.parse_type_name();
            m_sema.set_active_parser(this);
        } else {
            m_sema.error(sp, "constraints not satisfied for alias template");
        }

        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(saved_cls));
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_active_inst();
        m_sema.pop_inst_depth();

        if (!res_ty->is_error() && !m_sema.spec_had_error()) {
            m_sema.bump_persist_epoch();
            auto* ent      = m_sema.tu().sema_arena.make<template_inst_entry_t>();
            ent->key_hash  = key;
            ent->arg_count = static_cast<u32>(args.size());
            ent->args      = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
            std::memcpy(ent->args, args.data(), args.size() * sizeof(template_arg_t));
            ent->res_type  = res_ty;
            m_sema.prepend_tmpl_inst(tmpl, ent);
            m_sema.store_inst_cache(tmpl, args, res_ty, nullptr, ent);
            m_sema.store_shared_alias_cache(tmpl, args, res_ty);
            if (!exact_norm && !m_sema.speculating()
                && (!res_ty->is_record() || res_ty->record == nullptr || res_ty->record->is_complete)) {
                m_sema.store_raw_inst_cache(tmpl, supplied, res_ty);
            }
        }

        return res_ty;
    }

    // ISO C++ [temp.inst]/2: when deferred, return an incomplete class specialization immediately
    // WITHOUT running partial-specialization matching or constraint evaluation!
    if (defer_body) {
        if (existing_inc != nullptr) {
            m_sema.store_inst_cache(tmpl, args, existing_inc->self_type, nullptr, existing_ent);
            if (!exact_norm && !m_sema.speculating())
                m_sema.store_raw_inst_cache(tmpl, supplied, existing_inc->self_type);
            return existing_inc->self_type;
        }
        m_sema.bump_persist_epoch();
        record_decl_t* rec = m_sema.types().make_record(tmpl->name, false, sp, true);
        rec->parent_ns     = tmpl->parent_ns;
        rec->parent_rec    = tmpl->parent_rec;
        auto* ti           = m_sema.tu().sema_arena.make<template_inst_info_t>();
        ti->primary        = tmpl;
        ti->arg_count      = static_cast<u32>(args.size());
        ti->args           = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
        std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
        rec->tmpl_info     = ti;
        auto* ent          = m_sema.tu().sema_arena.make<template_inst_entry_t>();
        ent->key_hash      = key;
        ent->arg_count     = ti->arg_count;
        ent->args          = ti->args;
        ent->res_type      = rec->self_type;
        ent->in_progress   = false;
        m_sema.prepend_tmpl_inst(tmpl, ent);
        m_sema.store_inst_cache(tmpl, args, rec->self_type, nullptr, ent);
        if (!exact_norm && !m_sema.speculating())
            m_sema.store_raw_inst_cache(tmpl, supplied, rec->self_type);
        return rec->self_type;
    }

    // ABI-faithful fast-path for simple empty `std::` class traits (`struct X { using type = ...; };`).
    if (!defer_body && !m_sema.in_std_fast_verify() && tmpl->kind == tmpl_kind_t::class_tmpl
        && tmpl->tok_base != nullptr && tmpl->decl_tok_end > tmpl->decl_tok_start) {
        bool    has_type_mem = false;
        type_t* nested_ty    = nullptr;
        if (try_eval_std_cls_trait_fast(tmpl, args, m_sema, has_type_mem, nested_ty)) {
#ifdef XF_VERIFY_MEMO
            {
                bool prev_ver = m_sema.in_std_fast_verify();
                m_sema.set_in_std_fast_verify(true);
                type_t* slow = instantiate_class_or_alias(tmpl, supplied, sp, false);
                m_sema.set_in_std_fast_verify(prev_ver);
                assert(slow != nullptr && slow->is_record() && slow->record != nullptr && slow->record->is_complete
                       && "XF_VERIFY_MEMO: std:: class trait slow path failed");
                decl_t* slow_td  = m_sema.lookup_in_record(slow->record, m_syms.s_type);
                bool    slow_has = (slow_td != nullptr && slow_td->kind == decl_kind_t::typedef_decl && slow_td->type != nullptr);
                assert(slow_has == has_type_mem && "XF_VERIFY_MEMO: std:: class trait ::type presence mismatch");
                if (has_type_mem) {
                    assert(m_sema.types().same_type(nested_ty, slow_td->type, false)
                           && "XF_VERIFY_MEMO: std:: class trait ::type mismatch");
                }
                return slow;
            }
#endif
            record_decl_t*         rec = (existing_inc != nullptr && !existing_inc->is_frozen) ? existing_inc : nullptr;
            template_inst_info_t*  ti  = rec != nullptr ? rec->tmpl_info : nullptr;
            template_inst_entry_t* ent = rec != nullptr ? existing_ent : nullptr;
            if (rec == nullptr) {
                m_sema.bump_persist_epoch();
                rec             = m_sema.types().make_record(tmpl->name, false, sp, true);
                rec->parent_ns  = tmpl->parent_ns;
                rec->parent_rec = tmpl->parent_rec;
                ti              = m_sema.tu().sema_arena.make<template_inst_info_t>();
                ti->primary     = tmpl;
                ti->arg_count   = static_cast<u32>(args.size());
                ti->args        = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
                std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
                rec->tmpl_info  = ti;
                if (existing_inc != nullptr && existing_inc->is_frozen)
                    m_sema.types().bind_frozen_record_def(existing_inc, rec);

                ent             = m_sema.tu().sema_arena.make<template_inst_entry_t>();
                ent->key_hash   = key;
                ent->arg_count  = ti->arg_count;
                ent->args       = ti->args;
                ent->res_type   = rec->self_type;
                m_sema.prepend_tmpl_inst(tmpl, ent);
            }

            if (has_type_mem) {
                decl_t* td        = m_sema.make_decl(decl_kind_t::typedef_decl, m_syms.s_type, sp, nested_ty);
                td->parent_rec    = rec;
                td->access        = access_t::pub;
                decl_t* nested[1] = {td};
                m_sema.finalize_class(rec, {}, {}, {}, {}, nested, 1u);
            } else {
                m_sema.finalize_class(rec, {}, {}, {}, {}, {}, 1u);
            }
            if (ent != nullptr) {
                ent->in_progress = false;
                ent->res_type    = rec->self_type;
            }
            if (!m_sema.spec_had_error()) {
                m_sema.store_inst_cache(tmpl, args, rec->self_type, nullptr, ent);
                if (!exact_norm && !m_sema.speculating() && rec->is_complete)
                    m_sema.store_raw_inst_cache(tmpl, supplied, rec->self_type);
            }
            return rec->self_type;
        }

        bool btrait_val = false;
        if (try_eval_std_bool_cls_trait_fast(tmpl, args, m_sema, btrait_val)) {
            sym_id_t         ic_sym = m_syms.s_integral_constant;
            template_decl_t* ic_td  = m_sema.lookup_template_in_namespace(tmpl->parent_ns, ic_sym, true);
            if (ic_td != nullptr && ic_td->kind == tmpl_kind_t::class_tmpl && ic_td->tok_base != nullptr) {
                template_arg_t ic_args[2]{};
                ic_args[0].kind = tmpl_arg_kind_t::type_arg;
                ic_args[0].type = m_sema.types().bool_ty();
                ic_args[1].kind = tmpl_arg_kind_t::value_arg;
                ic_args[1].type = m_sema.types().bool_ty();
                ic_args[1].ival = btrait_val ? 1 : 0;
                type_t* ic_ty   = instantiate_class_or_alias(ic_td, ic_args, sp, false);
                if (ic_ty != nullptr && ic_ty->is_record() && ic_ty->record != nullptr && ic_ty->record->is_complete) {
#ifdef XF_VERIFY_MEMO
                    {
                        bool prev_ver = m_sema.in_std_fast_verify();
                        m_sema.set_in_std_fast_verify(true);
                        type_t* slow = instantiate_class_or_alias(tmpl, supplied, sp, false);
                        m_sema.set_in_std_fast_verify(prev_ver);
                        assert(slow != nullptr && slow->is_record() && slow->record != nullptr && slow->record->is_complete
                               && "XF_VERIFY_MEMO: std:: bool class trait slow path failed");
                        sym_id_t val_s   = m_syms.s_value;
                        decl_t*  slow_vd = m_sema.lookup_in_record(slow->record, val_s);
                        assert(slow_vd != nullptr && slow_vd->init != nullptr
                               && "XF_VERIFY_MEMO: std:: bool class trait ::value missing");
                        const_val_t scv = m_sema.eval_const_int(slow_vd->init);
                        assert(scv.valid && (scv.val != 0) == btrait_val
                               && "XF_VERIFY_MEMO: std:: bool class trait ::value mismatch");
                        return slow;
                    }
#endif
                    record_decl_t*         rec = (existing_inc != nullptr && !existing_inc->is_frozen) ? existing_inc : nullptr;
                    template_inst_info_t*  ti  = rec != nullptr ? rec->tmpl_info : nullptr;
                    template_inst_entry_t* ent = rec != nullptr ? existing_ent : nullptr;
                    if (rec == nullptr) {
                        m_sema.bump_persist_epoch();
                        rec             = m_sema.types().make_record(tmpl->name, false, sp, true);
                        rec->parent_ns  = tmpl->parent_ns;
                        rec->parent_rec = tmpl->parent_rec;
                        ti              = m_sema.tu().sema_arena.make<template_inst_info_t>();
                        ti->primary     = tmpl;
                        ti->arg_count   = static_cast<u32>(args.size());
                        ti->args        = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
                        std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
                        rec->tmpl_info  = ti;
                        if (existing_inc != nullptr && existing_inc->is_frozen)
                            m_sema.types().bind_frozen_record_def(existing_inc, rec);

                        ent             = m_sema.tu().sema_arena.make<template_inst_entry_t>();
                        ent->key_hash   = key;
                        ent->arg_count  = ti->arg_count;
                        ent->args       = ti->args;
                        ent->res_type   = rec->self_type;
                        m_sema.prepend_tmpl_inst(tmpl, ent);
                    }

                    base_spec_t bs{};
                    bs.base   = ic_ty->record;
                    bs.access = access_t::pub;
                    base_spec_t bases_arr[1] = {bs};
                    m_sema.finalize_class(rec, bases_arr, {}, {}, {}, {}, 1u);
                    if (ent != nullptr) {
                        ent->in_progress = false;
                        ent->res_type    = rec->self_type;
                    }
                    if (!m_sema.spec_had_error()) {
                        m_sema.store_inst_cache(tmpl, args, rec->self_type, nullptr, ent);
                        if (!exact_norm && !m_sema.speculating() && rec->is_complete)
                            m_sema.store_raw_inst_cache(tmpl, supplied, rec->self_type);
                    }
                    return rec->self_type;
                }
            }
        }
    }

    // Class template instantiation: select explicit specialization -> best partial specialization -> primary!
    struct active_inst_guard_t {
        sema_t& s;
        active_inst_guard_t(sema_t& se, const template_decl_t* t, u64 k) : s(se) { s.push_active_inst(t, k); }
        ~active_inst_guard_t() { s.pop_active_inst(); }
    } active_guard(m_sema, tmpl, key);

    ns_decl_t* saved_spec_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);
    auto saved_spec_cls = m_sema.swap_class_stack(tmpl->parent_rec);
    u32  saved_spec_p1m = m_sema.phase1_max_seq();
    u32  saved_spec_p1s = m_sema.phase1_inst_start();

    const template_spec_t* chosen_spec = nullptr;
    std::vector<template_arg_t> spec_args;
    u32                         best_specificity = 0u;
    constraint_dnf_t            best_dnf;

    template_spec_t* spec_lists[2] = {m_sema.tmpl_local_specs(tmpl), m_sema.tmpl_frozen_specs(tmpl)};
    for (int si = 0; si < 2; ++si)
    for (template_spec_t* spc = spec_lists[si]; spc != nullptr; spc = spc->next) {
        m_sema.set_phase1_seq_guard(spc->decl_seq, m_sema.current_decl_seq());
        if (spc->is_explicit) {
            std::span<const template_arg_t> eargs(spc->explicit_args, spc->explicit_argc);
            std::vector<template_arg_t>     norm_eargs;
            if (eargs.size() < args.size() && normalize_template_args(*this, m_sema, tmpl, eargs, norm_eargs))
                eargs = norm_eargs;
            if (same_template_args(m_sema.types(), eargs, args)) {
                chosen_spec = spc;
                spec_args.clear();
                break;
            }
            continue;
        }
        std::vector<template_arg_t> deduced;
        u32                         specificity = 0u;
        bool                        prev_spec   = m_sema.speculating();
        bool                        prev_serr   = m_sema.spec_had_error();
        m_sema.set_speculating(true);
        m_sema.clear_spec_error();
        bool matched = match_partial_spec(spc, tmpl, args, deduced, m_sema, specificity);
        if (matched) {
            bool has_pconstr = false;
            for (u32 pi = 0; pi < spc->param_count; ++pi) {
                if (spc->params[pi].has_constraint) {
                    has_pconstr = true;
                    break;
                }
            }
            if (has_pconstr || spc->requires_end > spc->requires_start) {
                m_sema.push_scope();
                bind_template_params(m_sema, std::span<const template_param_t>(spc->params, spc->param_count), deduced, {});
                if (has_pconstr) {
                    matched = check_param_constraints(spc->tok_base,
                                                      std::span<const template_param_t>(spc->params, spc->param_count),
                                                      deduced, sp);
                }
                if (matched && spc->requires_end > spc->requires_start) {
                    std::span<const token_t> raw_req(spc->tok_base + spc->requires_start,
                                                     spc->requires_end - spc->requires_start);
                    std::vector<std::pair<sym_id_t, template_arg_t>> req_synth;
                    std::vector<token_t> req_exp = expand_template_packs(
                        raw_req, std::span<const template_param_t>(spc->params, spc->param_count),
                        deduced, m_sema, req_synth);
                    if (!req_synth.empty())
                        bind_template_params(m_sema, {}, {}, req_synth, true);
                    relink_brackets(req_exp);
                    matched = evaluate_requires_clause(req_exp.data(), static_cast<u32>(req_exp.size()),
                                                       0u, static_cast<u32>(req_exp.size()));
                }
                m_sema.pop_scope();
            }
        }
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        if (matched) {
            bool take = (chosen_spec == nullptr || specificity > best_specificity);
            constraint_dnf_t cur_dnf;
            if (!take && specificity == best_specificity) {
                auto build_dnf = [&](const template_spec_t* s) -> constraint_dnf_t {
                    constraint_dnf_t d;
                    if (s == nullptr || s->tok_base == nullptr)
                        return d;
                    if (s->requires_end > s->requires_start) {
                        d = normalize_constraint(
                            std::span<const token_t>(s->tok_base + s->requires_start,
                                                     s->requires_end - s->requires_start),
                            m_sema);
                    }
                    for (u32 pi = 0; pi < s->param_count; ++pi) {
                        if (s->params[pi].has_constraint) {
                            constraint_dnf_t pd = normalize_constraint(
                                std::span<const token_t>(s->tok_base + s->params[pi].constraint_tok_start,
                                                         s->params[pi].constraint_tok_end - s->params[pi].constraint_tok_start),
                                m_sema);
                            if (d.clauses.empty()) {
                                d = std::move(pd);
                            } else if (!pd.clauses.empty()) {
                                for (auto& cl : d.clauses)
                                    cl.atoms.insert(cl.atoms.end(), pd.clauses[0].atoms.begin(), pd.clauses[0].atoms.end());
                            }
                        }
                    }
                    return d;
                };
                if (best_dnf.clauses.empty())
                    best_dnf = build_dnf(chosen_spec);
                cur_dnf = build_dnf(spc);
                if (constraint_subsumes(cur_dnf, best_dnf) && !constraint_subsumes(best_dnf, cur_dnf))
                    take = true;
            }
            if (take) {
                chosen_spec      = spc;
                spec_args        = std::move(deduced);
                best_specificity = specificity;
                best_dnf         = std::move(cur_dnf);
            }
        }
    }
    m_sema.set_phase1_seq_guard(saved_spec_p1m, saved_spec_p1s);
    m_sema.restore_class_stack(std::move(saved_spec_cls));
    m_sema.set_current_ns(saved_spec_ns);

    const frozen_tmpl_ext_t* fdef      = m_sema.lookup_frozen_tmpl_def(tmpl);
    const token_t*           prim_base = fdef != nullptr ? fdef->tok_base : tmpl->tok_base;
    u32                      prim_lo   = fdef != nullptr ? fdef->decl_tok_start : tmpl->decl_tok_start;
    u32                      prim_hi   = fdef != nullptr ? fdef->decl_tok_end : tmpl->decl_tok_end;
    const template_param_t*  prim_ps   = fdef != nullptr ? fdef->params : tmpl->params;
    u32                      prim_pc   = fdef != nullptr ? fdef->param_count : tmpl->param_count;
    const token_t*           body_base = chosen_spec ? chosen_spec->tok_base : prim_base;
    u32                      body_lo   = chosen_spec ? chosen_spec->decl_tok_start : prim_lo;
    u32                      body_hi   = chosen_spec ? chosen_spec->decl_tok_end : prim_hi;
    std::span<const template_param_t> use_params = chosen_spec
                                                       ? std::span<const template_param_t>(chosen_spec->params, chosen_spec->param_count)
                                                       : std::span<const template_param_t>(prim_ps, prim_pc);
    std::span<const template_arg_t>   use_args   = chosen_spec
                                                       ? std::span<const template_arg_t>(spec_args)
                                                       : std::span<const template_arg_t>(args);

    if (defer_body || body_base == nullptr || body_hi <= body_lo) {
        // Forward-declared or deferred class template (ISO C++ [temp.inst]/2, e.g. `using pointer = __bit_iterator<vector, false>;`
        // inside `vector<bool>` before `__storage_pointer` is declared): return incomplete record (reusing existing if any)!
        bool no_def = (!defer_body && (body_base == nullptr || body_hi <= body_lo));
        if (existing_inc != nullptr) {
            if (no_def)
                m_sema.mark_record_no_def(existing_inc);
            return existing_inc->self_type;
        }
        m_sema.bump_persist_epoch();
        record_decl_t* rec = m_sema.types().make_record(tmpl->name, false, sp, true);
        rec->parent_ns     = tmpl->parent_ns;
        rec->parent_rec    = tmpl->parent_rec;
        auto* ti           = m_sema.tu().sema_arena.make<template_inst_info_t>();
        ti->primary        = tmpl;
        ti->arg_count      = static_cast<u32>(args.size());
        ti->args           = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
        std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
        rec->tmpl_info     = ti;
        auto* ent          = m_sema.tu().sema_arena.make<template_inst_entry_t>();
        ent->key_hash      = key;
        ent->arg_count     = ti->arg_count;
        ent->args          = ti->args;
        ent->res_type      = rec->self_type;
        ent->in_progress   = false;
        m_sema.prepend_tmpl_inst(tmpl, ent);
        if (no_def)
            m_sema.mark_record_no_def(rec);
        return rec->self_type;
    }

    // Reserve canonical instantiation entry BEFORE replaying body (reusing `existing_inc` in-place if mutable,
    // or creating a CoW mutable record bound via `bind_frozen_record_def` if `existing_inc` is frozen!).
    m_sema.bump_persist_epoch();
    record_decl_t*         frozen_inc = (existing_inc != nullptr && existing_inc->is_frozen) ? existing_inc : nullptr;
    record_decl_t*         pre_rec    = (frozen_inc == nullptr) ? existing_inc : nullptr;
    template_inst_info_t*  ti         = pre_rec != nullptr ? pre_rec->tmpl_info : nullptr;
    template_inst_entry_t* ent        = pre_rec != nullptr ? existing_ent : nullptr;
    if (pre_rec == nullptr) {
        pre_rec             = m_sema.types().make_record(tmpl->name, false, sp, true);
        pre_rec->parent_ns  = tmpl->parent_ns;
        pre_rec->parent_rec = tmpl->parent_rec;
        ti                  = m_sema.tu().sema_arena.make<template_inst_info_t>();
        ti->primary         = tmpl;
        ti->arg_count       = static_cast<u32>(args.size());
        ti->args            = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
        std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
        pre_rec->tmpl_info  = ti;
        if (frozen_inc != nullptr)
            m_sema.types().bind_frozen_record_def(frozen_inc, pre_rec);

        ent              = m_sema.tu().sema_arena.make<template_inst_entry_t>();
        ent->key_hash    = key;
        ent->arg_count   = static_cast<u32>(args.size());
        ent->args        = ti->args;
        ent->res_type    = pre_rec->self_type;
        ent->in_progress = true;
        m_sema.prepend_tmpl_inst(tmpl, ent);
    } else {
        if (ent != nullptr)
            ent->in_progress = true;
    }

    struct defining_guard_t {
        record_decl_t* r;
        bool           prev;
        explicit defining_guard_t(record_decl_t* rec) noexcept : r(rec), prev(rec != nullptr ? rec->is_defining : false) {
            if (r != nullptr && !r->is_frozen)
                r->is_defining = true;
        }
        ~defining_guard_t() {
            if (r != nullptr && !r->is_frozen)
                r->is_defining = prev;
        }
    } def_guard(pre_rec);

    // Build token stream for class definition, stripping `<spec_args>` if it's a specialization.
    // For non-pack primary templates, reuse `body_base + body_lo` directly (zero copy, zero relink_brackets!).
    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    const token_t*                                   cls_tok_ptr = nullptr;
    std::size_t                                      cls_tok_len = 0u;
    std::vector<token_t>                             exp;
    std::span<const template_param_t>                enc_params(tmpl->enclosing_params, tmpl->enclosing_pc);
    bool need_class_copy = (chosen_spec != nullptr
                            && (chosen_spec->spec_args_end > chosen_spec->spec_args_start
                                || chosen_spec->qual_tok_end > chosen_spec->qual_tok_start))
                        || has_any_pack(use_params, enc_params);
    if (!need_class_copy) {
        cls_tok_ptr = body_base + body_lo;
        cls_tok_len = body_hi - body_lo;
    } else {
        std::vector<token_t> raw_class;
        raw_class.reserve(body_hi - body_lo + 4u);
        for (u32 k = body_lo; k < body_hi; ++k) {
            if (chosen_spec != nullptr
                && ((k >= chosen_spec->spec_args_start && k < chosen_spec->spec_args_end)
                    || (k >= chosen_spec->qual_tok_start && k < chosen_spec->qual_tok_end))) {
                continue;
            }
            raw_class.push_back(body_base[k]);
        }
        std::vector<template_param_t> comb_params(use_params.begin(), use_params.end());
        std::vector<template_arg_t>   comb_args(use_args.begin(), use_args.end());
        if (tmpl->enclosing_pc > 0u) {
            for (u32 ei = 0u; ei < tmpl->enclosing_pc && ei < tmpl->enclosing_argc; ++ei) {
                bool shadowed = false;
                for (const template_param_t& up : use_params) {
                    if (up.name != sym_invalid && up.name == tmpl->enclosing_params[ei].name) {
                        shadowed = true;
                        break;
                    }
                }
                if (!shadowed) {
                    comb_params.push_back(tmpl->enclosing_params[ei]);
                    comb_args.push_back(tmpl->enclosing_args[ei]);
                }
            }
        }
        exp = expand_template_packs(raw_class, comb_params, comb_args, m_sema, synth);
        exp.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
        relink_brackets(exp);
    }

    m_sema.push_inst_depth();
    ns_decl_t* saved_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);
    auto saved_body_cls = m_sema.swap_class_stack(tmpl->parent_rec);

    m_sema.push_scope();
    u32 inst_start_seq = m_sema.current_decl_seq();

    // Bind enclosing class injected-class-names (e.g. `SeparatedSyntaxList` inside nested `iterator_base<U>`)
    // and own injected-class-name (`Foo` inside `Foo<T>` refers to `pre_rec`!).
    m_sema.set_in_tmpl_bind_scope(true);
    for (record_decl_t* enc = tmpl->parent_rec; enc != nullptr; enc = enc->parent_rec) {
        if (enc->name != sym_invalid && enc->name != tmpl->name) {
            decl_t* enc_tag = m_sema.make_transient_decl(decl_kind_t::record_decl, enc->name, enc->span, enc->self_type);
            enc_tag->record = enc;
            m_sema.declare_tag(enc_tag);
        }
    }
    decl_t* icn_tag  = m_sema.make_transient_decl(decl_kind_t::record_decl, tmpl->name, sp, pre_rec->self_type);
    icn_tag->record  = pre_rec;
    m_sema.declare_tag(icn_tag);
    m_sema.set_in_tmpl_bind_scope(false);

    bind_template_params(m_sema, use_params, use_args, synth);
    if (tmpl->enclosing_pc > 0u) {
        bind_template_params(m_sema,
                             std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc),
                             std::span<const template_arg_t>(tmpl->enclosing_args, tmpl->enclosing_argc),
                             {}, true);
    }

    // Check primary constraints if not a specialization.
    bool ok_c = true;
    if (chosen_spec == nullptr) {
        ok_c = check_param_constraints(tmpl->tok_base, use_params, use_args, sp);
        if (ok_c && tmpl->requires_end > tmpl->requires_start) {
            std::span<const token_t> raw_req(tmpl->tok_base + tmpl->requires_start,
                                             tmpl->requires_end - tmpl->requires_start);
            std::vector<std::pair<sym_id_t, template_arg_t>> req_synth;
            std::vector<token_t> req_exp = expand_template_packs(raw_req, use_params, use_args, m_sema, req_synth);
            if (!req_synth.empty())
                bind_template_params(m_sema, {}, {}, req_synth, true);
            relink_brackets(req_exp);
            ok_c = evaluate_requires_clause(req_exp.data(), static_cast<u32>(req_exp.size()),
                                            0u, static_cast<u32>(req_exp.size()));
        }
    }

    if (!ok_c) {
        if (m_sema.speculating())
            m_sema.set_spec_error(true);
        else
            m_sema.error(sp, "constraints not satisfied for class template '"
                                 + std::string(m_sema.interner().view(tmpl->name)) + "'");
        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(saved_body_cls));
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_inst_depth();
        m_sema.pop_tmpl_inst(tmpl, ent);
        return m_sema.types().error_ty();
    }

    // Two-phase lookup guard: save/restore across nested instantiations!
    u32 prev_p1_max   = m_sema.phase1_max_seq();
    u32 prev_p1_start = m_sema.phase1_inst_start();
    u32 eff_decl_seq  = chosen_spec ? chosen_spec->decl_seq : (fdef != nullptr ? fdef->decl_seq : tmpl->decl_seq);
    m_sema.set_phase1_seq_guard(eff_decl_seq, inst_start_seq);

    const token_t*     arena_exp     = cls_tok_ptr;
    std::size_t        arena_exp_len = cls_tok_len;
    lazy_method_env_t* lenv          = nullptr;
    bool               cls_needs_env = false;
    {
        const token_t* scan_p   = arena_exp != nullptr ? arena_exp : exp.data();
        std::size_t    scan_len = arena_exp != nullptr ? arena_exp_len : exp.size();
        u32            bdepth   = 0u;
        for (std::size_t si = 0u; si < scan_len; ++si) {
            tok_kind_t tk = scan_p[si].kind;
            if (tk == tok_kind_t::l_brace) {
                ++bdepth;
                if (bdepth >= 2u) {
                    cls_needs_env = true;
                    break;
                }
            } else if (tk == tok_kind_t::r_brace && bdepth > 0u) {
                --bdepth;
            } else if (bdepth >= 1u && tk == tok_kind_t::ident && scan_p[si].sym == sym_kw_template) {
                cls_needs_env = true;
                break;
            }
        }
    }

    if (arena_exp == nullptr) {
        if (cls_needs_env) {
            token_t* copy = m_sema.tu().sema_arena.alloc_array<token_t>(exp.size());
            std::memcpy(copy, exp.data(), exp.size() * sizeof(token_t));
            arena_exp     = copy;
            arena_exp_len = exp.size();
        } else {
            arena_exp     = exp.data();
            arena_exp_len = exp.size();
        }
    }

    // Allocate shared lazy-method environment only when the class body has nested braces or member templates.
    if (cls_needs_env) {
        lenv             = m_sema.tu().sema_arena.make<lazy_method_env_t>();
        lenv->tok_base   = arena_exp;
        lenv->tok_len    = static_cast<u32>(arena_exp_len);
        lenv->decl_seq   = eff_decl_seq;
        lenv->rec        = pre_rec;
        lenv->ns         = tmpl->parent_ns;
        lenv->param_count = static_cast<u32>(use_params.size());
        if (!use_params.empty()) {
            auto* pcopy = m_sema.tu().sema_arena.alloc_array<template_param_t>(use_params.size());
            std::memcpy(pcopy, use_params.data(), use_params.size() * sizeof(template_param_t));
            lenv->params = pcopy;
        }
        lenv->arg_count = static_cast<u32>(use_args.size());
        if (!use_args.empty()) {
            auto* acopy = m_sema.tu().sema_arena.alloc_array<template_arg_t>(use_args.size());
            std::memcpy(acopy, use_args.data(), use_args.size() * sizeof(template_arg_t));
            lenv->args = acopy;
        }
        lenv->synth_count = static_cast<u32>(synth.size());
        if (!synth.empty()) {
            auto* ssyms = m_sema.tu().sema_arena.alloc_array<sym_id_t>(synth.size());
            auto* sargs = m_sema.tu().sema_arena.alloc_array<template_arg_t>(synth.size());
            for (std::size_t si = 0; si < synth.size(); ++si) {
                ssyms[si] = synth[si].first;
                sargs[si] = synth[si].second;
            }
            lenv->synth_syms = ssyms;
            lenv->synth_args = sargs;
        }
        lenv->enclosing_params = tmpl->enclosing_params;
        lenv->enclosing_pc     = tmpl->enclosing_pc;
        lenv->enclosing_args   = tmpl->enclosing_args;
        lenv->enclosing_argc   = tmpl->enclosing_argc;
    }

    parser_t sub(std::span<const token_t>(arena_exp, arena_exp_len), m_sema);
    m_sema.set_active_parser(&sub);
    bool is_u = (arena_exp[0].kind == tok_kind_t::ident && arena_exp[0].sym == sym_kw_union);
    bool is_c = (arena_exp[0].kind == tok_kind_t::ident && arena_exp[0].sym == sym_kw_class);
    pre_rec->is_union = is_u;
    pre_rec->is_class = is_c;
    type_t* parsed_ty = sub.parse_cxx_class_spec(is_u, is_c, lenv);
    m_sema.set_active_parser(this);

    m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
    m_sema.pop_scope();
    m_sema.restore_class_stack(std::move(saved_body_cls));
    m_sema.set_current_ns(saved_ns);
    m_sema.pop_inst_depth();

    // Wire any out-of-line nested class or member class template definitions
    // (e.g. `basic_ostream<_CharT, _Traits>::sentry`, `elements_view<_View, _Np>::__iterator<_Const>`)
    // onto the forward-declared nested `record_decl_t*` or `template_decl_t*`!
    template_decl_t* ool_n_lists[2] = {m_sema.tmpl_local_ool_nested(tmpl),
                                       tmpl->is_frozen ? tmpl->ool_nested : nullptr};
    for (int oi = 0; oi < 2; ++oi)
    for (template_decl_t* ool = ool_n_lists[oi]; ool != nullptr; ool = ool->next_overload) {
        if (ool->is_member) {
            template_decl_t* mt = m_sema.lookup_template_in_record(pre_rec, ool->name);
            if (mt != nullptr && mt->kind == tmpl_kind_t::class_tmpl && mt->decl_tok_end <= mt->decl_tok_start) {
                mt->decl_tok_start = ool->decl_tok_start;
                mt->decl_tok_end   = ool->decl_tok_end;
                m_sema.bump_tmpl_def_epoch();
                mt->requires_start = ool->requires_start;
                mt->requires_end   = ool->requires_end;
                mt->tok_base       = ool->tok_base;
                mt->tok_len        = ool->tok_len;
                mt->decl_seq       = ool->decl_seq;
                if (ool->param_count > 0u) {
                    auto* merged = m_sema.tu().sema_arena.alloc_array<template_param_t>(ool->param_count);
                    std::memcpy(merged, ool->params, ool->param_count * sizeof(template_param_t));
                    for (u32 pi = 0u; pi < ool->param_count && pi < mt->param_count; ++pi) {
                        if (!merged[pi].has_default && mt->params[pi].has_default) {
                            merged[pi].has_default       = true;
                            merged[pi].default_tok_start = mt->params[pi].default_tok_start;
                            merged[pi].default_tok_end   = mt->params[pi].default_tok_end;
                        }
                    }
                    mt->param_count = ool->param_count;
                    mt->params      = merged;
                }
                if (ool->enclosing_pc == use_args.size() && ool->enclosing_pc > 0u) {
                    std::vector<template_param_t> ep(ool->enclosing_params, ool->enclosing_params + ool->enclosing_pc);
                    std::vector<template_arg_t>   ea(use_args.begin(), use_args.end());
                    for (const auto& [ssym, sarg] : synth) {
                        template_param_t sp_item;
                        sp_item.kind = (sarg.kind == tmpl_arg_kind_t::value_arg)
                                           ? tmpl_param_kind_t::nontype_param
                                           : (sarg.kind == tmpl_arg_kind_t::template_arg
                                                  ? tmpl_param_kind_t::template_param
                                                  : tmpl_param_kind_t::type_param);
                        sp_item.name = ssym;
                        ep.push_back(sp_item);
                        ea.push_back(sarg);
                    }
                    mt->enclosing_pc     = static_cast<u32>(ep.size());
                    mt->enclosing_params = m_sema.tu().sema_arena.alloc_array<template_param_t>(ep.size());
                    std::memcpy(mt->enclosing_params, ep.data(), ep.size() * sizeof(template_param_t));
                    mt->enclosing_argc   = static_cast<u32>(ea.size());
                    mt->enclosing_args   = m_sema.tu().sema_arena.alloc_array<template_arg_t>(ea.size());
                    std::memcpy(mt->enclosing_args, ea.data(), ea.size() * sizeof(template_arg_t));
                }
            }
            continue;
        }
        decl_t* nd = m_sema.lookup_in_record(pre_rec, ool->name);
        if (nd != nullptr && nd->kind == decl_kind_t::record_decl && nd->record != nullptr
            && !nd->record->is_complete && nd->record->tmpl_info == nullptr) {
            auto* ool_clone            = m_sema.tu().sema_arena.make<template_decl_t>(*ool);
            ool_clone->parent_rec      = pre_rec;
            ool_clone->insts           = nullptr;
            ool_clone->inst_hash_slots = nullptr;
            ool_clone->inst_hash_cap   = 0u;
            ool_clone->inst_count      = 0u;
            ool_clone->next_overload   = nullptr;

            auto* nti                  = m_sema.tu().sema_arena.make<template_inst_info_t>();
            nti->primary               = ool_clone;
            nti->arg_count             = static_cast<u32>(use_args.size());
            nti->is_ool_nested_nontmpl = true;
            if (!use_args.empty()) {
                nti->args = m_sema.tu().sema_arena.alloc_array<template_arg_t>(use_args.size());
                std::memcpy(nti->args, use_args.data(), use_args.size() * sizeof(template_arg_t));
            }
            nd->record->tmpl_info = nti;

            auto* nent        = m_sema.tu().sema_arena.make<template_inst_entry_t>();
            nent->key_hash    = hash_template_args(ool_clone, use_args);
            nent->arg_count   = nti->arg_count;
            nent->args        = nti->args;
            nent->res_type    = nd->record->self_type;
            nent->in_progress = false;
            nent->next        = nullptr;
            m_sema.prepend_tmpl_inst(ool_clone, nent);
        }
    }

    // Attach enclosing template bindings (including expanded pack `synth` typedefs!) onto EVERY overload
    // of any member templates declared inside this instantiated class OR its nested non-template classes
    // (e.g. `std::optional<_Tp>::_CheckOptionalArgsCtor::__enable_implicit<_Up>()`!)
    auto has_any_mt = [&](auto&& self, record_decl_t* r) -> bool {
        if (r == nullptr)
            return false;
        if (r->member_template_count > 0u)
            return true;
        for (u32 ni = 0; ni < r->nested_decl_count; ++ni) {
            decl_t* nd = r->nested_decls[ni];
            if (nd != nullptr && nd->kind == decl_kind_t::record_decl && nd->record != nullptr
                && nd->record->tmpl_info == nullptr && self(self, nd->record)) {
                return true;
            }
        }
        return false;
    };
    if (has_any_mt(has_any_mt, pre_rec)) {
        std::vector<template_param_t> enc_p(use_params.begin(), use_params.end());
        std::vector<template_arg_t>   enc_a(use_args.begin(), use_args.end());
        for (const auto& [ssym, sarg] : synth) {
            template_param_t sp_item;
            sp_item.kind = (sarg.kind == tmpl_arg_kind_t::value_arg)
                               ? tmpl_param_kind_t::nontype_param
                               : (sarg.kind == tmpl_arg_kind_t::template_arg ? tmpl_param_kind_t::template_param
                                                                             : tmpl_param_kind_t::type_param);
            sp_item.name = ssym;
            enc_p.push_back(sp_item);
            enc_a.push_back(sarg);
        }
        template_param_t* shared_ep = nullptr;
        template_arg_t*   shared_ea = nullptr;
        if (!enc_p.empty()) {
            shared_ep = m_sema.tu().sema_arena.alloc_array<template_param_t>(enc_p.size());
            std::memcpy(shared_ep, enc_p.data(), enc_p.size() * sizeof(template_param_t));
        }
        if (!enc_a.empty()) {
            shared_ea = m_sema.tu().sema_arena.alloc_array<template_arg_t>(enc_a.size());
            std::memcpy(shared_ea, enc_a.data(), enc_a.size() * sizeof(template_arg_t));
        }
        auto attach_enc = [&](auto&& self, record_decl_t* r) -> void {
            if (r == nullptr)
                return;
            for (u32 mi = 0; mi < r->member_template_count; ++mi) {
                for (template_decl_t* mt = r->member_templates[mi]; mt != nullptr; mt = mt->next_overload) {
                    if (mt->parent_rec != r)
                        continue; // Inherited via `using Base::mem;` — preserve Base's enclosing bindings.
                    if (mt->enclosing_pc > 0u)
                        continue;
                    mt->enclosing_pc     = static_cast<u32>(enc_p.size());
                    mt->enclosing_params = shared_ep;
                    mt->enclosing_argc   = static_cast<u32>(enc_a.size());
                    mt->enclosing_args   = shared_ea;
                }
            }
            for (u32 ni = 0; ni < r->nested_decl_count; ++ni) {
                decl_t* nd = r->nested_decls[ni];
                if (nd != nullptr && nd->kind == decl_kind_t::record_decl && nd->record != nullptr
                    && nd->record->tmpl_info == nullptr) {
                    self(self, nd->record);
                }
            }
        };
        attach_enc(attach_enc, pre_rec);
    }

    ent->in_progress = false;
    ent->res_type    = parsed_ty != nullptr && !parsed_ty->is_error() ? parsed_ty : pre_rec->self_type;
    if (ent->res_type->is_record() && ent->res_type->record != nullptr)
        ent->res_type->record->tmpl_info = ti;

    if (!ent->res_type->is_error() && !m_sema.spec_had_error()) {
        m_sema.store_inst_cache(tmpl, args, ent->res_type, nullptr, ent);
        if (!exact_norm && !m_sema.speculating()
            && (!ent->res_type->is_record() || ent->res_type->record == nullptr
                || ent->res_type->record->is_complete)) {
            m_sema.store_raw_inst_cache(tmpl, supplied, ent->res_type);
        }
    }

    return ent->res_type;
}

void parser_t::instantiate_lazy_method(decl_t* method) {
    if (method == nullptr || method->kind != decl_kind_t::func_decl || m_sema.tu().fn_body(method) != nullptr
        || method->fn.lazy_env == nullptr || m_sema.is_lazy_active(method)
        || m_sema.tu().is_extern_tmpl_func(method)) {
        return;
    }
    bool need_ret_deduce = (method->type != nullptr && method->type->is_func()
                            && method->type->fn.ret->contains_auto());
    bool is_ce           = (method->cxx_flags & (df_constexpr | df_consteval)) != 0;
    if ((m_sema.in_unevaluated() && !need_ret_deduce)
        || (m_sema.speculating() && !is_ce && !need_ret_deduce)
        || m_sema.inst_depth() >= max_inst_depth) {
        return;
    }

    const lazy_method_env_t* env = method->fn.lazy_env;
    if (env->tok_base == nullptr || env->tok_len == 0u)
        return;

    m_sema.set_lazy_active(method, true);

    m_sema.push_inst_depth();
    ns_decl_t* saved_ns       = m_sema.current_ns();
    decl_t*    saved_fn       = m_sema.current_func();
    u32        saved_fn_depth = m_sema.func_scope_depth();
    u32        prev_p1_max    = m_sema.phase1_max_seq();
    u32        prev_p1_start  = m_sema.phase1_inst_start();
    if (env->ns != nullptr)
        m_sema.set_current_ns(env->ns);
    record_decl_t* target_rec     = method->parent_rec != nullptr ? method->parent_rec : env->rec;
    auto           saved_lazy_cls = m_sema.swap_class_stack(target_rec ? target_rec->parent_rec : nullptr);

    m_sema.push_scope();
    u32 inst_start_seq = m_sema.current_decl_seq();

    // Re-bind injected-class-name (`allocator`, `basic_string`, etc.) for the lazy method's enclosing class template!
    if (env->rec != nullptr && env->rec->name != sym_invalid) {
        bool prev_tbs = m_sema.in_tmpl_bind_scope();
        m_sema.set_in_tmpl_bind_scope(true);
        decl_t* icn_tag  = m_sema.make_transient_decl(decl_kind_t::record_decl, env->rec->name, env->rec->span, env->rec->self_type);
        icn_tag->record  = env->rec;
        m_sema.declare_tag(icn_tag);
        m_sema.set_in_tmpl_bind_scope(prev_tbs);
    }

    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    synth.reserve(env->synth_count);
    for (u32 si = 0; si < env->synth_count; ++si)
        synth.emplace_back(env->synth_syms[si], env->synth_args[si]);

    bind_template_params(m_sema,
                         std::span<const template_param_t>(env->params, env->param_count),
                         std::span<const template_arg_t>(env->args, env->arg_count),
                         synth);
    if (env->enclosing_pc > 0u) {
        bind_template_params(m_sema,
                             std::span<const template_param_t>(env->enclosing_params, env->enclosing_pc),
                             std::span<const template_arg_t>(env->enclosing_args, env->enclosing_argc),
                             {}, true);
    }

    m_sema.set_phase1_seq_guard(env->decl_seq, inst_start_seq);

    parser_t sub(std::span<const token_t>(env->tok_base, env->tok_len), m_sema);
    m_sema.set_active_parser(&sub);
    sub.parse_deferred_method_body(method, target_rec);
    m_sema.set_active_parser(this);

    m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
    m_sema.pop_scope();
    m_sema.restore_class_stack(std::move(saved_lazy_cls));
    m_sema.restore_current_func(saved_fn, saved_fn_depth);
    m_sema.set_current_ns(saved_ns);
    m_sema.pop_inst_depth();

    m_sema.set_lazy_active(method, false);
    m_sema.tu().add_fn_cxx_flags(method, df_is_defined);
    m_sema.bump_persist_epoch();
    if (m_sema.allow_sema_odr_skip() && m_sema.tu().fn_body(method) != nullptr)
        m_sema.publish_sema_odr_verified(method);
}

void parser_t::instantiate_ool_method(decl_t* method) {
    if (method == nullptr || method->kind != decl_kind_t::func_decl || m_sema.tu().fn_body(method) != nullptr
        || method->is_deleted() || method->is_defaulted() || m_sema.is_lazy_active(method)
        || method->parent_rec == nullptr || m_sema.tu().is_extern_tmpl_func(method)) {
        return;
    }
    if (m_sema.in_unevaluated() || m_sema.speculating() || m_sema.inst_depth() >= max_inst_depth)
        return;

    auto has_ool_methods = [&](const template_decl_t* p) -> bool {
        return p != nullptr && (p->ool_methods != nullptr || m_sema.tmpl_local_ool_methods(p) != nullptr);
    };
    record_decl_t* rec        = method->parent_rec;
    record_decl_t* owner_rec  = nullptr;
    sym_id_t       nested_sym = sym_invalid;
    if (rec->tmpl_info != nullptr && has_ool_methods(rec->tmpl_info->primary)) {
        owner_rec = rec;
    } else if (rec->parent_rec != nullptr && rec->parent_rec->tmpl_info != nullptr
               && rec->parent_rec->tmpl_info->primary != nullptr) {
        owner_rec  = rec->parent_rec;
        nested_sym = rec->name;
    } else {
        return;
    }

    template_decl_t* primary = owner_rec->tmpl_info->primary;
    if (primary == nullptr || (primary->ool_methods == nullptr && m_sema.tmpl_local_ool_methods(primary) == nullptr))
        return;

    m_sema.set_lazy_active(method, true);

    const u32 target_pc = (method->type != nullptr && method->type->is_func()) ? method->type->fn.param_count : 0u;
    const u16 target_cv = (method->type != nullptr)
                              ? static_cast<u16>(method->type->flags & (tyf_const_method | tyf_volatile_method
                                                                        | tyf_lref_method | tyf_rref_method))
                              : 0u;

    // Collect all candidate out-of-line definitions whose class-specialization pattern matches `owner_rec`,
    // ordered by descending partial-specialization specificity (so `vector<bool, _Alloc>` beats `vector<_Tp, _Alloc>`!).
    struct ool_cand_t {
        template_decl_t*            ool = nullptr;
        std::vector<template_arg_t> bound_args;
        u32                         spec_score = 0u;
    };
    std::vector<ool_cand_t> ool_cands;
    std::span<const template_arg_t> owner_args(owner_rec->tmpl_info->args, owner_rec->tmpl_info->arg_count);

    template_decl_t* ool_m_lists[2] = {m_sema.tmpl_local_ool_methods(primary),
                                       primary->is_frozen ? primary->ool_methods : nullptr};
    bool matched_any_ool = false;
    for (int oi = 0; oi < 2 && !matched_any_ool; ++oi)
    for (template_decl_t* ool = ool_m_lists[oi]; ool != nullptr; ool = ool->next_overload) {
        if (ool->enclosing_pc > 0u)
            continue; // double-template member function templates are handled in instantiate_func_template
        if (ool->ool_nested_rec != nested_sym || ool->ool_is_dtor != method->is_dtor()
            || ool->is_ctor != method->is_ctor()) {
            continue;
        }
        if (method->op_kind != cxx_op_t::none) {
            if (ool->op_kind != method->op_kind)
                continue;
        } else if (!method->is_ctor() && !method->is_dtor()) {
            if (ool->name != method->name)
                continue;
        }
        if (ool->tok_base == nullptr || ool->ool_lparen >= ool->decl_tok_end)
            continue;

        std::vector<template_arg_t> matched_args;
        u32                         spec_score = 0u;
        if (ool->ool_spec_end > ool->ool_spec_start + 1u) {
            template_spec_t fake_spec{};
            fake_spec.spec_args_start = ool->ool_spec_start;
            fake_spec.spec_args_end   = ool->ool_spec_end;
            fake_spec.tok_base        = ool->tok_base;
            fake_spec.tok_len         = ool->tok_len;
            fake_spec.params          = ool->params;
            fake_spec.param_count     = ool->param_count;
            ns_decl_t* prev_mns       = m_sema.current_ns();
            if (ool->parent_ns != nullptr)
                m_sema.set_current_ns(ool->parent_ns);
            bool pat_ok = match_partial_spec(&fake_spec, primary, owner_args, matched_args, m_sema, spec_score);
            m_sema.set_current_ns(prev_mns);
            if (!pat_ok)
                continue;
        } else {
            matched_args.assign(owner_args.begin(), owner_args.end());
        }
        ool_cands.push_back(ool_cand_t{ool, std::move(matched_args), spec_score});
    }

    std::stable_sort(ool_cands.begin(), ool_cands.end(),
                     [](const ool_cand_t& a, const ool_cand_t& b) { return a.spec_score > b.spec_score; });

    for (const ool_cand_t& oc : ool_cands) {
        template_decl_t* ool = oc.ool;

        // ISO C++ [temp.explicit]/12: `extern template class C<Args...>;` suppresses implicit
        // instantiation of non-inline, non-constexpr out-of-line member definitions.
        if (m_sema.tu().is_extern_tmpl_record(owner_rec) && method->fn.lazy_env == nullptr
            && (method->storage & sc_inline) == 0 && !method->is_constexpr() && !method->is_consteval()) {
            bool ool_is_inline = false;
            for (u32 ti = ool->decl_tok_start; ti < ool->ool_lparen && ti < ool->decl_tok_end; ++ti) {
                if (ool->tok_base[ti].kind == tok_kind_t::ident
                    && (ool->tok_base[ti].sym == sym_kw_inline || ool->tok_base[ti].sym == sym_kw_constexpr
                        || ool->tok_base[ti].sym == sym_kw_consteval)) {
                    ool_is_inline = true;
                    break;
                }
            }
            if (!ool_is_inline) {
                m_sema.tu().mark_extern_tmpl_func(method);
                m_sema.set_lazy_active(method, false);
                return;
            }
        }

        m_sema.push_inst_depth();
        ns_decl_t* saved_ns       = m_sema.current_ns();
        decl_t*    saved_fn       = m_sema.current_func();
        u32        saved_fn_depth = m_sema.func_scope_depth();
        u32        prev_p1_max    = m_sema.phase1_max_seq();
        u32        prev_p1_start  = m_sema.phase1_inst_start();
        if (ool->parent_ns != nullptr)
            m_sema.set_current_ns(ool->parent_ns);
        auto saved_cls = m_sema.swap_class_stack(rec->parent_rec);

        m_sema.push_scope();
        u32 inst_start_seq = m_sema.current_decl_seq();

        if (owner_rec->name != sym_invalid) {
            bool prev_tbs = m_sema.in_tmpl_bind_scope();
            m_sema.set_in_tmpl_bind_scope(true);
            decl_t* icn_tag = m_sema.make_transient_decl(decl_kind_t::record_decl, owner_rec->name, owner_rec->span, owner_rec->self_type);
            icn_tag->record = owner_rec;
            m_sema.declare_tag(icn_tag);
            m_sema.set_in_tmpl_bind_scope(prev_tbs);
        }

        std::span<const token_t> raw_slice(ool->tok_base + ool->ool_lparen, ool->decl_tok_end - ool->ool_lparen);
        std::vector<std::pair<sym_id_t, template_arg_t>> osynth;
        std::vector<token_t> slice = expand_template_packs(
            raw_slice, std::span<const template_param_t>(ool->params, ool->param_count),
            oc.bound_args, m_sema, osynth);
        bind_template_params(m_sema,
                             std::span<const template_param_t>(ool->params, ool->param_count),
                             oc.bound_args,
                             osynth);

        m_sema.set_phase1_seq_guard(ool->decl_seq, inst_start_seq);
        m_sema.push_class(rec);

        token_t eof_tok{};
        eof_tok.kind = tok_kind_t::eof;
        slice.push_back(eof_tok);

        // Speculatively parse parameter list + qualifiers to verify overload match against `method`.
        parser_t             sub(slice, m_sema);
        std::vector<param_info_t> parsed_params;
        u16                       parsed_cv = 0u;
        bool                      matched   = false;
        {
            bool prev_spec = m_sema.speculating();
            bool prev_serr = m_sema.spec_had_error();
            m_sema.set_speculating(true);
            m_sema.clear_spec_error();
            m_sema.set_active_parser(&sub);

            if (sub.match(tok_kind_t::l_paren)) {
                bool ok = true;
                if (sub.kind() != tok_kind_t::r_paren) {
                    if (!(sub.at_sym(sym_kw_void) && sub.peek().kind == tok_kind_t::r_paren)) {
                        for (;;) {
                            if (sub.kind() == tok_kind_t::ellipsis) {
                                sub.advance();
                                break;
                            }
                            decl_spec_t pds = sub.parse_decl_specs();
                            if (m_sema.spec_had_error() || pds.base_type == nullptr || pds.base_type->is_error()) {
                                ok = false;
                                break;
                            }
                            declarator_res_t pd = sub.parse_declarator(pds.base_type, true, false, false);
                            type_t*          pt = pd.type;
                            if (pt != nullptr && pt->is_array())
                                pt = m_sema.types().ptr_of(pt->arr.elem);
                            else if (pt != nullptr && pt->is_func())
                                pt = m_sema.types().ptr_of(pt);
                            param_info_t pi;
                            pi.name = pd.name;
                            pi.span = pd.name_span;
                            pi.type = pt;
                            if (sub.match(tok_kind_t::eq)) {
                                // Skip default argument in out-of-line definition.
                                while (!sub.at_eof() && sub.kind() != tok_kind_t::comma && sub.kind() != tok_kind_t::r_paren) {
                                    if (is_open_bracket(sub.kind()))
                                        sub.skip_balanced();
                                    else
                                        sub.advance();
                                }
                            }
                            parsed_params.push_back(pi);
                            if (!sub.match(tok_kind_t::comma))
                                break;
                        }
                    } else {
                        sub.advance(); // 'void'
                    }
                }
                if (ok && sub.match(tok_kind_t::r_paren) && !m_sema.spec_had_error()
                    && parsed_params.size() == target_pc) {
                    // Parse trailing cv/ref/noexcept/requires qualifiers before `:` or `{`.
                    for (;;) {
                        if (sub.at_sym(sym_kw_const)) { parsed_cv |= tyf_const_method; sub.advance(); }
                        else if (sub.at_sym(sym_kw_volatile)) { parsed_cv |= tyf_volatile_method; sub.advance(); }
                        else if (sub.match(tok_kind_t::amp_amp)) { parsed_cv |= tyf_rref_method; }
                        else if (sub.match(tok_kind_t::amp)) { parsed_cv |= tyf_lref_method; }
                        else if (sub.at_sym(sym_kw_noexcept)) {
                            sub.advance();
                            if (sub.kind() == tok_kind_t::l_paren) sub.skip_balanced();
                        } else if (sub.at_sym(sym_kw_requires)) {
                            sub.advance();
                            while (!sub.at_eof() && sub.kind() != tok_kind_t::l_brace && sub.kind() != tok_kind_t::colon) {
                                if (is_open_bracket(sub.kind())) sub.skip_balanced();
                                else sub.advance();
                            }
                        } else if (sub.kind() == tok_kind_t::arrow) {
                            sub.advance();
                            while (!sub.at_eof() && sub.kind() != tok_kind_t::l_brace && sub.kind() != tok_kind_t::colon) {
                                if (is_open_bracket(sub.kind())) sub.skip_balanced();
                                else sub.advance();
                            }
                        } else {
                            break;
                        }
                    }
                    if (parsed_cv == target_cv && (sub.kind() == tok_kind_t::l_brace || sub.kind() == tok_kind_t::colon)) {
                        matched = true;
                        for (u32 pi = 0; pi < target_pc; ++pi) {
                            if (parsed_params[pi].type == nullptr || method->type->fn.params[pi] == nullptr
                                || !m_sema.types().same_type(parsed_params[pi].type->unq,
                                                             method->type->fn.params[pi]->unq, true)) {
                                matched = false;
                                break;
                            }
                        }
                    }
                }
            }

            m_sema.set_speculating(prev_spec);
            if (!prev_serr)
                m_sema.clear_spec_error();
        }

        if (matched) {
            m_sema.push_scope();
            m_sema.set_current_func(method);
            if (target_pc > 0u) {
                if (method->fn.params == nullptr) {
                    method->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(target_pc);
                    decl_t** parr = m_sema.tu().sema_arena.alloc_array<decl_t*>(target_pc);
                    for (u32 pi = 0; pi < target_pc; ++pi)
                        parr[pi] = m_sema.make_decl(decl_kind_t::param_decl, parsed_params[pi].name,
                                                    parsed_params[pi].span, method->type->fn.params[pi]);
                    m_sema.tu().set_fn_params(method, parr, target_pc);
                } else {
                    if ((method->flags & decl_flag_frozen) != 0) {
                        decl_t** parr = m_sema.tu().sema_arena.alloc_array<decl_t*>(target_pc);
                        for (u32 pi = 0; pi < target_pc; ++pi) {
                            decl_t* orig = method->fn.params[pi];
                            if (orig != nullptr && pi < parsed_params.size() && parsed_params[pi].name != sym_invalid) {
                                decl_t* cp = m_sema.make_decl(decl_kind_t::param_decl, parsed_params[pi].name, orig->span, orig->type);
                                parr[pi]   = cp;
                            } else {
                                parr[pi] = orig;
                            }
                        }
                        m_sema.tu().set_fn_params(method, parr, target_pc);
                    } else {
                        for (u32 pi = 0; pi < target_pc && pi < parsed_params.size(); ++pi) {
                            if (method->fn.params[pi] != nullptr && parsed_params[pi].name != sym_invalid)
                                method->fn.params[pi]->name = parsed_params[pi].name;
                        }
                    }
                }
                decl_t** mparams = m_sema.tu().fn_params(method);
                for (u32 pi = 0; pi < target_pc; ++pi) {
                    if (mparams[pi] != nullptr)
                        m_sema.declare_ordinary(mparams[pi]);
                }
            }

            if (method->is_ctor() && sub.kind() == tok_kind_t::colon)
                sub.parse_ctor_init_list(method, rec);
            if (sub.kind() == tok_kind_t::l_brace) {
                m_sema.tu().set_fn_body(method, sub.parse_compound_stmt(false));
                m_sema.tu().add_fn_cxx_flags(method, df_is_defined | df_in_class_defined);
                m_sema.bump_persist_epoch();
                if (m_sema.allow_sema_odr_skip() && m_sema.tu().fn_body(method) != nullptr)
                    m_sema.publish_sema_odr_verified(method);
            }
            m_sema.pop_scope();
        }

        m_sema.set_active_parser(this);
        m_sema.pop_class();
        m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(saved_cls));
        m_sema.restore_current_func(saved_fn, saved_fn_depth);
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_inst_depth();

        if (matched) {
            matched_any_ool = true;
            break;
        }
    }

    m_sema.set_lazy_active(method, false);
}

void parser_t::finalize_lazy_special_members() {
    // Resolve deferred `extern template` member/free function declarations ONLY for specializations
    // that were actually completed/instantiated in this TU (avoids instantiating unused `wchar_t` etc.).
    if (!m_sema.tu().extern_tmpl_decls.empty()) {
        auto resolve_extern_tmpl_decls = [&]() {
            bool prev_spec = m_sema.speculating();
            bool prev_serr = m_sema.spec_had_error();
            m_sema.set_speculating(true);

            struct ext_cls_cache_entry_t {
                const token_t* tok_base = nullptr;
                u32            lt_pos   = 0u;
                u32            cc_pos   = 0u;
                record_decl_t* rec      = nullptr;
            };
            std::unordered_map<const template_decl_t*, bool>                              cls_has_complete;
            std::unordered_map<const template_decl_t*, std::vector<ext_cls_cache_entry_t>> cls_arg_cache;

            auto has_any_complete_inst = [&](const template_decl_t* td) -> bool {
                auto it = cls_has_complete.find(td);
                if (it != cls_has_complete.end())
                    return it->second;
                bool found = false;
                auto scan  = [&](template_inst_entry_t* head) {
                    for (template_inst_entry_t* e = head; e != nullptr && !found; e = e->next) {
                        if (e->res_type == nullptr)
                            continue;
                        type_t* rt = m_sema.types().resolve_type(e->res_type);
                        if (rt != nullptr && rt->is_record() && rt->record != nullptr && rt->record->is_complete)
                            found = true;
                    }
                };
                scan(m_sema.tmpl_local_insts(td));
                if (!found)
                    scan(m_sema.tmpl_frozen_insts(td));
                cls_has_complete.emplace(td, found);
                return found;
            };

            auto same_tok_slice = [](const token_t* a, u32 alen, const token_t* b, u32 blen) noexcept -> bool {
                if (alen != blen)
                    return false;
                for (u32 i = 0u; i < alen; ++i) {
                    if (a[i].kind != b[i].kind || a[i].sym != b[i].sym)
                        return false;
                }
                return true;
            };

            for (const auto& ed : m_sema.tu().extern_tmpl_decls) {
                if (ed.tok_base == nullptr || ed.tok_end <= ed.tok_start)
                    continue;
                // Find the declarator's `Cls<Args...>::` scope (before the final parameter list `(`).
                // Scan top-level tokens up to the last top-level `(` (parameter list).
                u32 lp_pos = ed.tok_end;
                {
                    u32 ad = 0u;
                    for (u32 i = ed.tok_start; i < ed.tok_end; ++i) {
                        tok_kind_t tk = ed.tok_base[i].kind;
                        if (tk == tok_kind_t::l_paren && ad == 0u) {
                            lp_pos = i;
                            break;
                        }
                        if (tk == tok_kind_t::less) { ++ad; continue; }
                        if (tk == tok_kind_t::greater) { if (ad > 0u) --ad; continue; }
                        if (tk == tok_kind_t::greater_greater) { ad = ad >= 2u ? ad - 2u : 0u; continue; }
                        if (is_open_bracket(tk) && ed.tok_base[i].ival > 0)
                            i += static_cast<u32>(ed.tok_base[i].ival);
                    }
                }
                if (lp_pos >= ed.tok_end)
                    continue;

                // Look for `::` directly before the method/ctor/dtor/operator name preceding `lp_pos`.
                u32 cc_pos = ed.tok_end;
                for (u32 i = lp_pos; i > ed.tok_start; --i) {
                    if (ed.tok_base[i - 1u].kind == tok_kind_t::colon_colon) {
                        cc_pos = i - 1u;
                        break;
                    }
                }
                if (cc_pos < ed.tok_end && cc_pos > ed.tok_start + 2u
                    && (ed.tok_base[cc_pos - 1u].kind == tok_kind_t::greater
                        || ed.tok_base[cc_pos - 1u].kind == tok_kind_t::greater_greater)) {
                    // Find matching `<` for `Cls<Args...>::`.
                    u32 lt_pos = ed.tok_end;
                    u32 ad     = 0u;
                    for (u32 i = cc_pos; i > ed.tok_start; --i) {
                        tok_kind_t tk = ed.tok_base[i - 1u].kind;
                        if (tk == tok_kind_t::greater) {
                            ++ad;
                        } else if (tk == tok_kind_t::greater_greater) {
                            ad += 2u;
                        } else if (tk == tok_kind_t::less) {
                            if (ad > 0u)
                                --ad;
                            if (ad == 0u) {
                                lt_pos = i - 1u;
                                break;
                            }
                        }
                    }
                    if (lt_pos > ed.tok_start && lt_pos < cc_pos
                        && ed.tok_base[lt_pos - 1u].kind == tok_kind_t::ident) {
                        sym_id_t cls_sym = ed.tok_base[lt_pos - 1u].sym;
                        ns_decl_t* saved_ns = m_sema.current_ns();
                        if (ed.ns != nullptr)
                            m_sema.set_current_ns(ed.ns);
                        template_decl_t* cls_td = m_sema.lookup_template(cls_sym);
                        while (cls_td != nullptr && cls_td->alias_target != nullptr)
                            cls_td = cls_td->alias_target;
                        if (cls_td != nullptr && cls_td->kind == tmpl_kind_t::class_tmpl
                            && has_any_complete_inst(cls_td)) {
                            record_decl_t* rec    = nullptr;
                            bool           cached = false;
                            auto&          cvec   = cls_arg_cache[cls_td];
                            const u32      slen   = cc_pos - lt_pos;
                            for (const auto& ce : cvec) {
                                if (same_tok_slice(ce.tok_base + ce.lt_pos, ce.cc_pos - ce.lt_pos,
                                                   ed.tok_base + lt_pos, slen)) {
                                    rec    = ce.rec;
                                    cached = true;
                                    break;
                                }
                            }
                            if (!cached) {
                                m_sema.clear_spec_error();
                                std::vector<token_t> arg_slice(ed.tok_base + lt_pos, ed.tok_base + cc_pos);
                                arg_slice.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
                                relink_brackets(arg_slice);
                                parser_t sub(arg_slice, m_sema);
                                m_sema.set_active_parser(&sub);
                                std::vector<template_arg_t> cargs;
                                sub.parse_template_arg_list(cargs);
                                std::vector<template_arg_t> norm_cargs;
                                if (!m_sema.spec_had_error()
                                    && normalize_template_args(sub, m_sema, cls_td, cargs, norm_cargs)) {
                                    u64  ckey  = hash_template_args(cls_td, norm_cargs);
                                    bool relax = args_mention_rebound_record(m_sema.types(), norm_cargs);
                                    if (template_inst_entry_t* ie = m_sema.find_tmpl_inst(cls_td, ckey, norm_cargs, relax, false);
                                        ie != nullptr && ie->res_type != nullptr) {
                                        type_t* cty = m_sema.types().resolve_type(ie->res_type);
                                        if (cty != nullptr && cty->is_record() && cty->record != nullptr
                                            && cty->record->is_complete) {
                                            rec = cty->record;
                                        }
                                    }
                                }
                                m_sema.set_active_parser(this);
                                cvec.push_back(ext_cls_cache_entry_t{ed.tok_base, lt_pos, cc_pos, rec});
                            }
                            if (rec != nullptr && rec->is_complete) {
                                u32 mstart = cc_pos + 1u;
                                if (mstart < lp_pos && ed.tok_base[mstart].kind == tok_kind_t::tilde) {
                                    if (rec->dtor != nullptr)
                                        m_sema.tu().mark_extern_tmpl_func(rec->dtor);
                                } else if (mstart < lp_pos) {
                                    bool     want_ctor = false;
                                    cxx_op_t want_op   = cxx_op_t::none;
                                    sym_id_t want_name = sym_invalid;
                                    if (ed.tok_base[mstart].kind == tok_kind_t::ident
                                        && ed.tok_base[mstart].sym == sym_kw_operator) {
                                        if (mstart + 1u < lp_pos) {
                                            tok_kind_t ok = ed.tok_base[mstart + 1u].kind;
                                            if (ok == tok_kind_t::eq)           want_op = cxx_op_t::assign;
                                            else if (ok == tok_kind_t::plus_eq) want_op = cxx_op_t::plus_eq;
                                        }
                                    } else if (ed.tok_base[mstart].kind == tok_kind_t::ident) {
                                        want_name = ed.tok_base[mstart].sym;
                                        want_ctor = (want_name == rec->name);
                                    }
                                    if (want_ctor || want_op != cxx_op_t::none || want_name != sym_invalid) {
                                        // Parse `(Params...) [const]` inside `rec`'s class scope!
                                        auto saved_cls = m_sema.swap_class_stack(rec);
                                        m_sema.clear_spec_error();
                                        std::vector<token_t> pslice(ed.tok_base + lp_pos, ed.tok_base + ed.tok_end);
                                        pslice.push_back(token_t{tok_kind_t::semi, tf_none, 0u, 0u, sym_invalid, 0u, 0});
                                        pslice.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
                                        relink_brackets(pslice);
                                        parser_t psub(pslice, m_sema);
                                        m_sema.set_active_parser(&psub);
                                        declarator_res_t pdr = psub.parse_declarator(m_sema.types().void_ty(), false, false, true);
                                        m_sema.set_active_parser(this);
                                        m_sema.restore_class_stack(std::move(saved_cls));
                                        if (!m_sema.spec_had_error() && pdr.type != nullptr && pdr.type->is_func()) {
                                            bool want_const = (pdr.type->flags & tyf_const_method) != 0;
                                            for (u32 mi = 0u; mi < rec->method_count; ++mi) {
                                                decl_t* m = rec->methods[mi];
                                                if (m == nullptr || m->type == nullptr || !m->type->is_func())
                                                    continue;
                                                if (want_ctor) {
                                                    if (!m->is_ctor())
                                                        continue;
                                                } else if (want_op != cxx_op_t::none) {
                                                    if (m->op_kind != want_op)
                                                        continue;
                                                } else {
                                                    if (m->is_ctor() || m->is_dtor() || m->name != want_name)
                                                        continue;
                                                }
                                                if (((m->type->flags & tyf_const_method) != 0) != want_const)
                                                    continue;
                                                if (m->type->fn.param_count != pdr.type->fn.param_count)
                                                    continue;
                                                bool same_p = true;
                                                for (u32 pi = 0u; pi < pdr.type->fn.param_count; ++pi) {
                                                    if (!m_sema.types().same_type(m->type->fn.params[pi],
                                                                                  pdr.type->fn.params[pi], true)) {
                                                        same_p = false;
                                                        break;
                                                    }
                                                }
                                                if (same_p) {
                                                    m_sema.tu().mark_extern_tmpl_func(m);
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        m_sema.set_current_ns(saved_ns);
                    }
                }
            }
            m_sema.set_speculating(prev_spec);
            if (!prev_serr)
                m_sema.clear_spec_error();
        };
        resolve_extern_tmpl_decls();
    }

    // Fixpoint: instantiate lazy / out-of-line bodies for any base/field special members,
    // virtual overrides, deferred member function templates, and callees referenced inside
    // inline bodies (ISO C++ [temp.point]: point of instantiation at end of TU).
    bool prev_fin = m_sema.in_tu_finalize();
    m_sema.set_in_tu_finalize(true);
    std::unordered_set<const decl_t*>        walked_fns;
    std::unordered_set<const decl_t*>        walked_ctors;
    std::unordered_set<const decl_t*>        walked_specials;
    std::unordered_set<const record_decl_t*> walked_recs;
    std::unordered_set<const record_decl_t*> ensured_def_ctors;
    std::vector<record_decl_t*>              pending_incomplete_recs;
    std::vector<decl_t*>                     special_queue;
    std::size_t                              scanned_decls = 0u;
    std::size_t                              scanned_recs  = 0u;
    for (u32 pass = 0; pass < 64u; ++pass) {
        std::size_t before_recs  = m_sema.tu().records.size();
        std::size_t before_decls = m_sema.tu().decls.size();
        bool        any_work     = false;
        std::vector<decl_t*> fn_queue;
        auto mark_special_ready = [&](decl_t* m) {
            if (m == nullptr || m->parent_rec == nullptr || m->is_deleted() || m->is_pure())
                return;
            if (m->is_ctor() || m->is_dtor() || (m->op_kind == cxx_op_t::assign && m->is_defaulted())) {
                if (m_sema.tu().fn_body(m) != nullptr
                    || (m->is_defaulted() && (m_sema.tu().fn_cxx_flags(m) & df_is_defined) != 0)) {
                    if (walked_specials.insert(m).second) {
                        special_queue.push_back(m);
                        any_work = true;
                    }
                }
            }
        };
        auto        pending_lm   = m_sema.take_pending_lazy_methods();
        for (decl_t* pfn : pending_lm) {
            if (pfn != nullptr && m_sema.tu().fn_body(pfn) == nullptr && !pfn->is_deleted() && !pfn->is_defaulted()
                && !m_sema.is_lazy_active(pfn) && (m_sema.tu().fn_cxx_flags(pfn) & df_odr_cached) == 0
                && !m_sema.tu().is_extern_tmpl_func(pfn)) {
                m_sema.ensure_lazy_defined(pfn);
                if (m_sema.tu().fn_body(pfn) != nullptr) {
                    any_work = true;
                    fn_queue.push_back(pfn);
                    mark_special_ready(pfn);
                }
            }
        }
        auto pending_ft = m_sema.take_pending_func_tmpls();
        for (const auto& p : pending_ft) {
            if (p.fn != nullptr && m_sema.tu().fn_body(p.fn) == nullptr && !p.fn->is_deleted() && !p.fn->is_defaulted()
                && (m_sema.tu().fn_cxx_flags(p.fn) & df_odr_cached) == 0
                && !m_sema.tu().is_extern_tmpl_func(p.fn)) {
                instantiate_func_template(p.tmpl, p.args, p.sp, false, p.fn);
                if (m_sema.tu().fn_body(p.fn) != nullptr) {
                    any_work = true;
                    fn_queue.push_back(p.fn);
                    mark_special_ready(p.fn);
                }
            }
        }
        auto try_ensure = [&](decl_t* fn) {
            if (fn == nullptr || fn->kind != decl_kind_t::func_decl || fn->is_deleted()
                || m_sema.tu().is_extern_tmpl_func(fn))
                return;
            if (fn->is_defaulted()) {
                if ((m_sema.tu().fn_cxx_flags(fn) & df_is_defined) == 0) {
                    m_sema.tu().add_fn_cxx_flags(fn, df_is_defined);
                    any_work = true;
                }
                mark_special_ready(fn);
                return;
            }
            if (m_sema.tu().fn_body(fn) == nullptr
                && !m_sema.is_lazy_active(fn) && (m_sema.tu().fn_cxx_flags(fn) & df_odr_cached) == 0
                && (fn->fn.lazy_env != nullptr || fn->parent_rec != nullptr)) {
                m_sema.ensure_lazy_defined(fn);
                if (m_sema.tu().fn_body(fn) != nullptr)
                    any_work = true;
            }
            if (m_sema.tu().fn_body(fn) != nullptr) {
                mark_special_ready(fn);
                if (!walked_fns.contains(fn)) {
                    fn_queue.push_back(fn);
                    any_work = true;
                }
            }
        };
        auto ensure_default_ctor = [&](record_decl_t* r) {
            r = m_sema.types().resolve_record(r);
            if (r == nullptr || !r->is_complete || r->is_trivial)
                return;
            if (decl_t* dc = m_sema.tu().record_default_ctor(r); dc != nullptr) {
                try_ensure(dc);
                return;
            }
            if (r->member_template_count == 0u || !ensured_def_ctors.insert(r).second)
                return;
            // Resolve 0-arg template default constructors (e.g. `std::unique_ptr<>()`).
            for (u32 mi = 0; mi < r->member_template_count; ++mi) {
                template_decl_t* mt = r->member_templates[mi];
                if (mt == nullptr || !mt->is_ctor)
                    continue;
                decl_t* c = resolve_func_template_call(mt, {}, {}, r, r->self_type, false, r->span);
                if (c != nullptr && !c->is_deleted()) {
                    if (c->parent_rec != nullptr && c->parent_rec != r)
                        c = m_sema.synthesize_inherited_ctor(r, c, r->span);
                    m_sema.tu().set_record_default_ctor(r, c);
                    try_ensure(c);
                    any_work = true;
                    break;
                }
            }
        };
        auto walk_expr = [&](auto&& self, const expr_t* e) -> void {
            if (e == nullptr)
                return;
            switch (e->kind) {
            case expr_kind_t::decl_ref:
                if (e->ref.decl != nullptr && e->ref.decl->kind == decl_kind_t::func_decl)
                    try_ensure(e->ref.decl);
                break;
            case expr_kind_t::unary:
            case expr_kind_t::throw_ex:
                self(self, e->unary.operand);
                break;
            case expr_kind_t::delete_ex:
                self(self, e->unary.operand);
                if (e->unary.operand != nullptr && e->unary.operand->type != nullptr) {
                    type_t* pt = e->unary.operand->type->non_ref();
                    if (pt->is_pointer() && pt->pointee != nullptr && pt->pointee->is_record()
                        && pt->pointee->record != nullptr) {
                        try_ensure(m_sema.types().resolve_record(pt->pointee->record)->dtor);
                    }
                }
                break;
            case expr_kind_t::binary:
            case expr_kind_t::assign:
            case expr_kind_t::subscript:
                self(self, e->binary.lhs);
                self(self, e->binary.rhs);
                break;
            case expr_kind_t::ternary:
                self(self, e->ternary.cond);
                self(self, e->ternary.then_ex);
                self(self, e->ternary.else_ex);
                break;
            case expr_kind_t::call:
                self(self, e->call.callee);
                for (u32 i = 0; i < e->aux; ++i)
                    self(self, e->call.args[i]);
                break;
            case expr_kind_t::member_call:
                self(self, e->mcall.base);
                try_ensure(e->mcall.method);
                for (u32 i = 0; i < e->mcall.arg_count; ++i)
                    self(self, e->mcall.args[i]);
                break;
            case expr_kind_t::construct_ex:
                try_ensure(e->ctor.ctor);
                for (u32 i = 0; i < e->ctor.arg_count; ++i)
                    self(self, e->ctor.args[i]);
                break;
            case expr_kind_t::member:
                self(self, e->member.base);
                break;
            case expr_kind_t::member_addr:
                if (e->maddr.decl != nullptr)
                    try_ensure(e->maddr.decl);
                break;
            case expr_kind_t::cast:
            case expr_kind_t::cxx_cast:
            case expr_kind_t::typeid_ex:
            case expr_kind_t::bit_cast_ex:
            case expr_kind_t::va_arg:
                self(self, e->cast.operand);
                break;
            case expr_kind_t::derived_to_base:
            case expr_kind_t::base_to_derived:
                self(self, e->base_conv.operand);
                break;
            case expr_kind_t::member_ptr_op:
                self(self, e->binary.lhs);
                self(self, e->binary.rhs);
                break;
            case expr_kind_t::bind_temp:
                self(self, e->bind_temp.operand);
                try_ensure(e->bind_temp.dtor);
                break;
            case expr_kind_t::init_list:
            case expr_kind_t::compound_lit:
                for (u32 i = 0; i < e->aux; ++i) {
                    expr_t* item = e->init_list.items[i];
                    self(self, item);
                    if (item != nullptr && item->kind != expr_kind_t::construct_ex && item->type != nullptr) {
                        type_t* it = item->type->non_ref();
                        if (it->is_record() && it->record != nullptr) {
                            record_decl_t* ir = m_sema.types().resolve_record(it->record);
                            if (!ir->is_trivially_copyable) {
                                bool prefer_mv = !item->is_lvalue() || item->is_xvalue();
                                if (prefer_mv && ir->move_ctor != nullptr
                                    && !ir->move_ctor->is_deleted()) {
                                    try_ensure(ir->move_ctor);
                                } else {
                                    try_ensure(ir->copy_ctor);
                                }
                            }
                            try_ensure(ir->dtor);
                        }
                    }
                }
                if (e->type != nullptr && e->type->is_array() && e->aux < e->type->arr.count) {
                    type_t* et = e->type->arr.elem;
                    while (et != nullptr && et->is_array())
                        et = et->arr.elem;
                    if (et != nullptr && et->is_record() && et->record != nullptr) {
                        ensure_default_ctor(et->record);
                        try_ensure(et->record->dtor);
                    }
                }
                break;
            case expr_kind_t::designated_init:
                self(self, e->designated.value);
                break;
            case expr_kind_t::new_ex:
                if (e->new_ex != nullptr) {
                    self(self, e->new_ex->array_len);
                    self(self, e->new_ex->placement);
                    try_ensure(e->new_ex->ctor);
                    for (u32 i = 0; i < e->new_ex->arg_count; ++i)
                        self(self, e->new_ex->args[i]);
                    self(self, e->new_ex->init_expr);
                    if (e->new_ex->ctor == nullptr && e->new_ex->init_expr == nullptr
                        && e->new_ex->alloc_ty != nullptr && e->new_ex->alloc_ty->unq->is_record()
                        && e->new_ex->alloc_ty->unq->record != nullptr) {
                        ensure_default_ctor(e->new_ex->alloc_ty->unq->record);
                    }
                }
                break;
            case expr_kind_t::lambda_ex:
                if (e->lambda_ex != nullptr) {
                    record_decl_t* lrec = e->lambda_ex->closure_rec;
                    if (lrec != nullptr) {
                        for (u32 mi = 0u; mi < lrec->method_count; ++mi)
                            try_ensure(lrec->methods[mi]);
                    }
                    if (e->lambda_ex->capture_inits != nullptr) {
                        for (u32 i = 0; i < e->lambda_ex->capture_count; ++i) {
                            expr_t* ci = e->lambda_ex->capture_inits[i];
                            self(self, ci);
                            if (lrec != nullptr && i < lrec->field_count && lrec->fields[i].type != nullptr
                                && !lrec->fields[i].type->is_reference() && lrec->fields[i].type->is_record()
                                && lrec->fields[i].type->record != nullptr && ci != nullptr && ci->type != nullptr
                                && ci->kind != expr_kind_t::construct_ex
                                && ci->type->non_ref()->record == lrec->fields[i].type->record) {
                                record_decl_t* cr = lrec->fields[i].type->record;
                                if (!cr->is_trivially_copyable) {
                                    bool prefer_mv = !ci->is_lvalue() || ci->is_xvalue();
                                    if (prefer_mv && cr->move_ctor != nullptr && !cr->move_ctor->is_deleted())
                                        try_ensure(cr->move_ctor);
                                    else
                                        try_ensure(cr->copy_ctor);
                                }
                                try_ensure(cr->dtor);
                            }
                        }
                    }
                }
                break;
            default:
                break;
            }
        };
        const decl_t* cur_walk_fn = nullptr;
        auto walk_stmt = [&](auto&& self, const stmt_t* s) -> void {
            if (s == nullptr)
                return;
            switch (s->kind) {
            case stmt_kind_t::compound_st:
                for (u32 i = 0; i < s->count; ++i)
                    self(self, s->items[i]);
                break;
            case stmt_kind_t::expr_st:
                walk_expr(walk_expr, s->expr);
                break;
            case stmt_kind_t::return_st:
                walk_expr(walk_expr, s->expr);
                if (s->expr != nullptr && s->expr->type != nullptr && s->expr->kind != expr_kind_t::construct_ex
                    && cur_walk_fn != nullptr && cur_walk_fn->type != nullptr && cur_walk_fn->type->is_func()
                    && cur_walk_fn->type->fn.ret != nullptr && !cur_walk_fn->type->fn.ret->is_reference()) {
                    type_t* rt = cur_walk_fn->type->fn.ret->unq;
                    if (rt->is_record() && rt->record != nullptr && s->expr->type->non_ref()->record == rt->record) {
                        if (!rt->record->is_trivially_copyable) {
                            bool prefer_mv = !s->expr->is_lvalue() || s->expr->is_xvalue();
                            if (prefer_mv && rt->record->move_ctor != nullptr && !rt->record->move_ctor->is_deleted())
                                try_ensure(rt->record->move_ctor);
                            else
                                try_ensure(rt->record->copy_ctor);
                        }
                        try_ensure(rt->record->dtor);
                    }
                }
                break;
            case stmt_kind_t::decl_st:
                for (u32 i = 0; i < s->count; ++i) {
                    decl_t* ld = s->decls[i];
                    if (ld == nullptr)
                        continue;
                    walk_expr(walk_expr, ld->init);
                    if (ld->kind == decl_kind_t::var_decl && ld->type != nullptr && !ld->type->is_reference()) {
                        type_t* vt = ld->type;
                        while (vt->is_array() && vt->arr.elem != nullptr)
                            vt = vt->arr.elem;
                        if (vt->is_record() && vt->record != nullptr) {
                            record_decl_t* vr = m_sema.types().resolve_record(vt->record);
                            try_ensure(vr->dtor);
                            if (ld->init == nullptr) {
                                ensure_default_ctor(vr);
                            } else if (ld->init->kind != expr_kind_t::construct_ex
                                       && ld->init->type != nullptr
                                       && m_sema.types().resolve_record(ld->init->type->non_ref()->record) == vr
                                       && !vr->is_trivially_copyable) {
                                bool prefer_mv = !ld->init->is_lvalue() || ld->init->is_xvalue();
                                if (prefer_mv && vr->move_ctor != nullptr
                                    && !vr->move_ctor->is_deleted()) {
                                    try_ensure(vr->move_ctor);
                                } else {
                                    try_ensure(vr->copy_ctor);
                                }
                            }
                        }
                    }
                }
                break;
            case stmt_kind_t::if_st:
            case stmt_kind_t::if_consteval_st:
                walk_expr(walk_expr, s->if_s.cond);
                self(self, s->if_s.then_st);
                self(self, s->if_s.else_st);
                break;
            case stmt_kind_t::while_st:
            case stmt_kind_t::do_while_st:
            case stmt_kind_t::switch_st:
                walk_expr(walk_expr, s->loop_s.cond);
                self(self, s->loop_s.body);
                break;
            case stmt_kind_t::for_st:
                self(self, s->for_s.init);
                walk_expr(walk_expr, s->for_s.cond);
                walk_expr(walk_expr, s->for_s.step);
                self(self, s->for_s.body);
                break;
            case stmt_kind_t::case_st:
            case stmt_kind_t::default_st:
                self(self, s->case_s.body);
                break;
            case stmt_kind_t::label_st:
                self(self, s->label_s.body);
                break;
            case stmt_kind_t::try_st:
                if (s->try_s != nullptr) {
                    self(self, s->try_s->try_body);
                    for (u32 i = 0; i < s->try_s->handler_count; ++i)
                        self(self, s->try_s->handlers[i].body);
                }
                break;
            default:
                break;
            }
        };
        auto walk_func_def = [&](decl_t* fn) {
            stmt_t* fbody = m_sema.tu().fn_body(fn);
            if (fn == nullptr || fn->kind != decl_kind_t::func_decl || fbody == nullptr)
                return;
            if (!walked_fns.insert(fn).second)
                return;
            decl_t** fparams = m_sema.tu().fn_params(fn);
            u32      fpc     = m_sema.tu().fn_param_count(fn);
            for (u32 pi = 0; pi < fpc; ++pi) {
                if (decl_t* pd = fparams[pi]; pd != nullptr && pd->type != nullptr
                    && pd->type->is_record() && pd->type->record != nullptr) {
                    try_ensure(m_sema.types().resolve_record(pd->type->record)->dtor);
                }
            }
            const ctor_init_t* cinits = m_sema.tu().fn_ctor_inits(fn);
            u32                cic    = m_sema.tu().fn_ctor_init_count(fn);
            for (u32 ii = 0; ii < cic; ++ii) {
                const ctor_init_t& ci = cinits[ii];
                walk_expr(walk_expr, ci.init_expr);
                if (!ci.is_base && !ci.is_delegating && ci.field != nullptr && ci.field->type != nullptr
                    && !ci.field->type->is_reference() && ci.field->type->is_record()
                    && ci.field->type->record != nullptr && ci.init_expr != nullptr
                    && ci.init_expr->kind != expr_kind_t::construct_ex && ci.init_expr->type != nullptr
                    && ci.init_expr->type->non_ref()->record == ci.field->type->record
                    && !ci.field->type->record->is_trivially_copyable) {
                    record_decl_t* fr = ci.field->type->record;
                    bool prefer_mv    = !ci.init_expr->is_lvalue() || ci.init_expr->is_xvalue();
                    if (prefer_mv && fr->move_ctor != nullptr && !fr->move_ctor->is_deleted())
                        try_ensure(fr->move_ctor);
                    else
                        try_ensure(fr->copy_ctor);
                }
            }
            // When an inherited constructor is ODR-used, also ensure default ctors and dtors
            // for any sibling bases and fields of `fn->parent_rec` not initialized by it.
            if (fn->is_ctor() && fn->parent_rec != nullptr && fn->fn.ctor_init_count == 1u
                && fn->fn.ctor_inits != nullptr && fn->fn.ctor_inits[0].is_inherited) {
                record_decl_t* cr = fn->parent_rec;
                record_decl_t* ib = fn->fn.ctor_inits[0].base_cls;
                for (u32 bi = 0; bi < cr->base_count; ++bi) {
                    record_decl_t* br = cr->bases[bi].base;
                    if (br == nullptr)
                        continue;
                    if (br != ib)
                        ensure_default_ctor(br);
                    try_ensure(br->dtor);
                }
                for (u32 fi = 0; fi < cr->field_count; ++fi) {
                    type_t* ft = cr->fields[fi].type;
                    while (ft != nullptr && ft->is_array())
                        ft = ft->arr.elem;
                    if (ft == nullptr || !ft->is_record() || ft->record == nullptr)
                        continue;
                    if (cr->fields[fi].default_init == nullptr)
                        ensure_default_ctor(ft->record);
                    try_ensure(ft->record->dtor);
                }
            }
            const decl_t* prev_wfn = cur_walk_fn;
            cur_walk_fn            = fn;
            walk_stmt(walk_stmt, fbody);
            cur_walk_fn            = prev_wfn;
        };
        for (std::size_t di = scanned_decls; di < m_sema.tu().decls.size(); ++di) {
            scanned_decls = di + 1u;
            decl_t* d = m_sema.tu().decls[di];
            if (d != nullptr && d->kind == decl_kind_t::var_decl && (d->storage & sc_extern) == 0
                && d->type != nullptr) {
                type_t* vt = d->type;
                while (vt->is_array() && vt->arr.elem != nullptr)
                    vt = vt->arr.elem;
                if (vt->is_record() && vt->record != nullptr) {
                    try_ensure(vt->record->dtor);
                    if (d->init == nullptr)
                        ensure_default_ctor(vt->record);
                }
                if (d->init != nullptr)
                    walk_expr(walk_expr, d->init);
            }
            walk_func_def(d);
            // Instantiated constructor templates (e.g. `vector(InputIt, InputIt)`) implicitly initialize
            // bases and fields NOT listed in `ctor_inits` whose default constructors/destructors may still be lazy.
            if (d != nullptr && d->kind == decl_kind_t::func_decl && d->is_ctor() && d->parent_rec != nullptr
                && (m_sema.tu().fn_body(d) != nullptr
                    || (d->is_defaulted() && (m_sema.tu().fn_cxx_flags(d) & df_is_defined) != 0))
                && walked_ctors.insert(d).second) {
                record_decl_t* cr = d->parent_rec;
                bool is_delegating = false;
                ctor_init_t* cinits = m_sema.tu().fn_ctor_inits(d);
                u32          ncinit = m_sema.tu().fn_ctor_init_count(d);
                for (u32 ii = 0; ii < ncinit; ++ii) {
                    if (cinits[ii].is_delegating) {
                        is_delegating = true;
                        break;
                    }
                }
                if (!is_delegating) {
                    for (u32 bi = 0; bi < cr->base_count; ++bi) {
                        record_decl_t* br = m_sema.types().resolve_record(cr->bases[bi].base);
                        if (br == nullptr)
                            continue;
                        bool has_init = false;
                        for (u32 ii = 0; ii < ncinit; ++ii) {
                            if (cinits[ii].is_base && cinits[ii].base_cls == br) {
                                has_init = true;
                                break;
                            }
                        }
                        if (!has_init)
                            ensure_default_ctor(br);
                        try_ensure(br->dtor);
                    }
                    for (u32 fi = 0; fi < cr->field_count; ++fi) {
                        type_t* ft = cr->fields[fi].type;
                        while (ft != nullptr && ft->is_array())
                            ft = ft->arr.elem;
                        if (ft == nullptr || !ft->is_record() || ft->record == nullptr)
                            continue;
                        record_decl_t* fr = m_sema.types().resolve_record(ft->record);
                        bool has_init = (cr->fields[fi].default_init != nullptr);
                        for (u32 ii = 0; !has_init && ii < ncinit; ++ii) {
                            if (!cinits[ii].is_base && !cinits[ii].is_delegating
                                && cinits[ii].field == &cr->fields[fi]) {
                                has_init = true;
                                break;
                            }
                        }
                        if (!has_init)
                            ensure_default_ctor(fr);
                        try_ensure(fr->dtor);
                    }
                }
            }
        }
        auto process_complete_record = [&](record_decl_t* rec) {
            if (rec == nullptr || !rec->is_complete)
                return;
            if (rec->field_count == 0u && rec->method_count == 0u && !rec->is_polymorphic
                && rec->static_member_count == 0u) {
                return;
            }
            if (!walked_recs.insert(rec).second)
                return;
            // Walk default member initializers (e.g. `T* m_data = inline_ptr();` in defaulted ctors).
            for (u32 fi = 0; fi < rec->field_count; ++fi) {
                if (rec->fields[fi].default_init != nullptr)
                    walk_expr(walk_expr, rec->fields[fi].default_init);
            }
            // Instantiate out-of-line static data member definitions for class template instantiations
            // (e.g. `deque<T, Alloc>::__block_size` and `__deque_iterator<...>::__block_size`).
            if (!m_sema.tu().is_extern_tmpl_record(rec)
                && rec->tmpl_info != nullptr && rec->tmpl_info->primary != nullptr
                && (rec->tmpl_info->primary->ool_statics != nullptr
                    || m_sema.tmpl_local_ool_statics(rec->tmpl_info->primary) != nullptr)
                && rec->static_member_count > 0u) {
                template_decl_t* primary = rec->tmpl_info->primary;
                template_decl_t* ool_lists[2]{
                    m_sema.tmpl_local_ool_statics(primary),
                    primary->is_frozen ? primary->ool_statics : nullptr,
                };
                std::span<const template_arg_t> rec_args(rec->tmpl_info->args, rec->tmpl_info->arg_count);
                for (u32 si = 0; si < rec->static_member_count; ++si) {
                    decl_t* sm = rec->static_members[si];
                    if (sm == nullptr || m_sema.tu().var_init(sm) != nullptr
                        || (m_sema.tu().fn_cxx_flags(sm) & df_is_defined) != 0)
                        continue;
                    bool found_ool = false;
                    for (template_decl_t* ohead : ool_lists) {
                        for (template_decl_t* ool = ohead; ool != nullptr && !found_ool; ool = ool->next_overload) {
                            if (ool->name != sm->name || ool->ool_nested_rec != sym_invalid || ool->tok_base == nullptr)
                                continue;
                            std::vector<template_arg_t> bound_args;
                            if (ool->ool_spec_end > ool->ool_spec_start + 1u) {
                                template_spec_t fake_spec{};
                                fake_spec.spec_args_start = ool->ool_spec_start;
                                fake_spec.spec_args_end   = ool->ool_spec_end;
                                fake_spec.tok_base        = ool->tok_base;
                                fake_spec.tok_len         = ool->tok_len;
                                fake_spec.params          = ool->params;
                                fake_spec.param_count     = ool->param_count;
                                u32 spec_score            = 0u;
                                if (!match_partial_spec(&fake_spec, primary, rec_args, bound_args, m_sema, spec_score))
                                    continue;
                            } else {
                                bound_args.assign(rec_args.begin(), rec_args.end());
                            }
                            if (ool->ool_eq_pos > 0u && ool->ool_eq_pos + 1u < ool->decl_tok_end) {
                                ns_decl_t* saved_ns = m_sema.current_ns();
                                if (ool->parent_ns != nullptr)
                                    m_sema.set_current_ns(ool->parent_ns);
                                auto saved_cls = m_sema.swap_class_stack(rec);
                                m_sema.push_scope();
                                std::span<const token_t> raw_rhs(ool->tok_base + ool->ool_eq_pos + 1u,
                                                                 ool->decl_tok_end - (ool->ool_eq_pos + 1u));
                                std::vector<std::pair<sym_id_t, template_arg_t>> osynth;
                                std::vector<token_t> exp_rhs = expand_template_packs(
                                    raw_rhs, std::span<const template_param_t>(ool->params, ool->param_count),
                                    bound_args, m_sema, osynth);
                                bind_template_params(m_sema,
                                                     std::span<const template_param_t>(ool->params, ool->param_count),
                                                     bound_args, osynth);
                                token_t eof_tok{};
                                eof_tok.kind = tok_kind_t::eof;
                                exp_rhs.push_back(eof_tok);
                                parser_t sub(exp_rhs, m_sema);
                                m_sema.set_active_parser(&sub);
                                expr_t* iv = sub.parse_initializer(sm->type);
                                m_sema.set_active_parser(this);
                                m_sema.pop_scope();
                                m_sema.restore_class_stack(std::move(saved_cls));
                                m_sema.set_current_ns(saved_ns);
                                if (iv != nullptr) {
                                    m_sema.tu().set_var_init(sm, iv);
                                    m_sema.tu().add_fn_cxx_flags(sm, df_is_defined);
                                    any_work = true;
                                }
                            } else {
                                m_sema.tu().add_fn_cxx_flags(sm, df_is_defined);
                                any_work = true;
                            }
                            found_ool = true;
                        }
                        if (found_ool)
                            break;
                    }
                }
            }
            for (u32 mi = 0; mi < rec->method_count; ++mi) {
                decl_t* m = rec->methods[mi];
                if (m == nullptr || m->is_deleted() || m->is_pure())
                    continue;
                // ISO C++ [class.inhctor.init]/2: inherited constructors are only defined (and
                // only ODR-use their base constructor) when actually ODR-used.
                if (m->is_ctor() && m->fn.ctor_init_count == 1u && m->fn.ctor_inits != nullptr
                    && m->fn.ctor_inits[0].is_inherited) {
                    continue;
                }
                walk_func_def(m);
                mark_special_ready(m);
            }
            if (rec->is_polymorphic && rec->vtable != nullptr && !m_sema.tu().is_extern_tmpl_record(rec)) {
                for (u32 si = 0; si < rec->vtable->section_count; ++si) {
                    const vtable_section_t& sec = rec->vtable->sections[si];
                    for (u32 ki = 0; ki < sec.slot_count; ++ki) {
                        if (!sec.slots[ki].is_pure && sec.slots[ki].fn != nullptr)
                            try_ensure(sec.slots[ki].fn);
                    }
                }
            }
        };
        if (!pending_incomplete_recs.empty()) {
            std::vector<record_decl_t*> still_inc;
            for (record_decl_t* rec : pending_incomplete_recs) {
                if (rec != nullptr && rec->is_complete)
                    process_complete_record(rec);
                else if (rec != nullptr)
                    still_inc.push_back(rec);
            }
            pending_incomplete_recs.swap(still_inc);
        }
        for (std::size_t ri = scanned_recs; ri < m_sema.tu().records.size(); ++ri) {
            scanned_recs = ri + 1u;
            record_decl_t* rec = m_sema.tu().records[ri];
            if (rec == nullptr)
                continue;
            if (!rec->is_complete) {
                pending_incomplete_recs.push_back(rec);
                continue;
            }
            process_complete_record(rec);
        }
        while (!special_queue.empty()) {
            decl_t* m = special_queue.back();
            special_queue.pop_back();
            record_decl_t* rec = m->parent_rec;
            if (rec == nullptr)
                continue;
            if (m->is_ctor() && m->fn.ctor_init_count == 1u && m->fn.ctor_inits != nullptr
                && m->fn.ctor_inits[0].is_inherited) {
                continue;
            }
            if (m->is_ctor()) {
                ctor_init_t* m_inits = m_sema.tu().fn_ctor_inits(m);
                u32          m_nic   = m_sema.tu().fn_ctor_init_count(m);
                bool is_copy = (m->is_defaulted() && m_sema.tu().fn_body(m) == nullptr && m == rec->copy_ctor);
                bool is_move = (m->is_defaulted() && m_sema.tu().fn_body(m) == nullptr && m == rec->move_ctor);
                bool is_def  = (!is_copy && !is_move);
                for (u32 bi = 0; bi < rec->base_count; ++bi) {
                    record_decl_t* br = m_sema.types().resolve_record(rec->bases[bi].base);
                    if (br == nullptr) continue;
                    bool has_init = false;
                    for (u32 ii = 0; ii < m_nic; ++ii) {
                        if (m_inits[ii].is_base && m_inits[ii].base_cls == br) {
                            has_init = true;
                            break;
                        }
                    }
                    if (is_def && !has_init) ensure_default_ctor(br);
                    else if (is_copy) try_ensure(br->copy_ctor);
                    else if (is_move) try_ensure(br->move_ctor ? br->move_ctor : br->copy_ctor);
                    try_ensure(br->dtor);
                }
                for (u32 fi = 0; fi < rec->field_count; ++fi) {
                    type_t* ft = rec->fields[fi].type;
                    while (ft != nullptr && ft->is_array())
                        ft = ft->arr.elem;
                    if (ft == nullptr || !ft->is_record() || ft->record == nullptr) continue;
                    record_decl_t* fr = m_sema.types().resolve_record(ft->record);
                    bool has_init = (rec->fields[fi].default_init != nullptr);
                    for (u32 ii = 0; !has_init && ii < m_nic; ++ii) {
                        if (!m_inits[ii].is_base && !m_inits[ii].is_delegating
                            && m_inits[ii].field == &rec->fields[fi]) {
                            has_init = true;
                            break;
                        }
                    }
                    if (is_def && !has_init) ensure_default_ctor(fr);
                    else if (is_copy) try_ensure(fr->copy_ctor);
                    else if (is_move) try_ensure(fr->move_ctor ? fr->move_ctor : fr->copy_ctor);
                    try_ensure(fr->dtor);
                }
            } else if (m->is_dtor()) {
                for (u32 bi = 0; bi < rec->base_count; ++bi) {
                    if (record_decl_t* br = m_sema.types().resolve_record(rec->bases[bi].base))
                        try_ensure(br->dtor);
                }
                for (u32 fi = 0; fi < rec->field_count; ++fi) {
                    type_t* ft = rec->fields[fi].type;
                    while (ft != nullptr && ft->is_array())
                        ft = ft->arr.elem;
                    if (ft != nullptr && ft->is_record() && ft->record != nullptr)
                        try_ensure(m_sema.types().resolve_record(ft->record)->dtor);
                }
            } else if (m->op_kind == cxx_op_t::assign && m->is_defaulted()) {
                bool is_mv = (m->type != nullptr && m->type->is_func() && m->type->fn.param_count >= 1u
                              && m->type->fn.params[0]->is_rvalue_ref());
                for (u32 bi = 0; bi < rec->base_count; ++bi) {
                    if (record_decl_t* br = m_sema.types().resolve_record(rec->bases[bi].base))
                        try_ensure(is_mv && br->move_assign && !br->move_assign->is_deleted() ? br->move_assign : br->copy_assign);
                }
                for (u32 fi = 0; fi < rec->field_count; ++fi) {
                    type_t* ft = rec->fields[fi].type;
                    while (ft != nullptr && ft->is_array())
                        ft = ft->arr.elem;
                    if (ft != nullptr && ft->is_record() && ft->record != nullptr) {
                        record_decl_t* fr = m_sema.types().resolve_record(ft->record);
                        try_ensure(is_mv && fr->move_assign && !fr->move_assign->is_deleted() ? fr->move_assign : fr->copy_assign);
                    }
                }
            }
        }
        while (!fn_queue.empty()) {
            decl_t* qfn = fn_queue.back();
            fn_queue.pop_back();
            walk_func_def(qfn);
        }
        if (!any_work && special_queue.empty() && !m_sema.has_pending_lazy_methods()
            && !m_sema.has_pending_func_tmpls()
            && m_sema.tu().records.size() == before_recs
            && m_sema.tu().decls.size() == before_decls) {
            break;
        }
    }

    // When the ODR cache skipped parsing a constexpr callee referenced by a non-scalar
    // constexpr/constinit global initializer (e.g. `constexpr std::array` table builder),
    // materialize those callees while `m_sema` is still alive so IR lowering can fold them.
    if (m_sema.tu().cpp_mode && m_sema.has_odr_probe()) {
        std::vector<u8> tmp_bytes;
        for (decl_t* d : m_sema.tu().decls) {
            if (d == nullptr || d->kind != decl_kind_t::var_decl || d->type == nullptr)
                continue;
            if (!d->is_constexpr() && (m_sema.tu().fn_cxx_flags(d) & df_constinit) == 0)
                continue;
            const type_t* dt = m_sema.types().resolve_type_unqual(d->type);
            if (dt == nullptr || (!dt->is_record() && !dt->is_array()))
                continue;
            expr_t* vi = m_sema.tu().var_init(d);
            if (vi == nullptr)
                continue;
            tmp_bytes.clear();
            m_sema.set_active_parser(this);
            (void)eval_constexpr_bytes(dt, vi, m_sema.tu(), m_sema.interner(), tmp_bytes, &m_sema);
        }
    }

    m_sema.set_in_tu_finalize(prev_fin);
}

decl_t* parser_t::instantiate_var_template(template_decl_t*                tmpl,
                                           std::span<const template_arg_t> supplied,
                                           span_t                          sp) {
    if (tmpl == nullptr)
        return nullptr;
    while (tmpl->alias_target != nullptr)
        tmpl = tmpl->alias_target;
    if (tmpl->kind != tmpl_kind_t::var_tmpl)
        return nullptr;

    // Zero-alloc exact-arity InstCache fast path for variable templates (e.g. `is_same_v<A, B>`).
    if (supplied.size() == tmpl->param_count) {
        bool exact_norm = true;
        for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
            const template_param_t& p = tmpl->params[pi];
            const template_arg_t&   a = supplied[pi];
            if (p.is_pack || a.kind == tmpl_arg_kind_t::default_arg) {
                exact_norm = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::type_param) {
                if (a.kind != tmpl_arg_kind_t::type_arg || a.type == nullptr || a.type->is_error()) {
                    exact_norm = false;
                    break;
                }
            } else if (p.kind == tmpl_param_kind_t::template_param) {
                if (a.kind != tmpl_arg_kind_t::template_arg || a.tmpl == nullptr) {
                    exact_norm = false;
                    break;
                }
            } else {
                exact_norm = false;
                break;
            }
        }
        if (exact_norm) {
            type_t* cached_ty   = nullptr;
            decl_t* cached_decl = nullptr;
            if (m_sema.lookup_inst_cache(tmpl, supplied, cached_ty, cached_decl) && cached_decl != nullptr)
                return cached_decl;
        }
    }

    struct clear_fn_guard_t {
        sema_t& s;
        decl_t* fn;
        u32     depth;
        explicit clear_fn_guard_t(sema_t& se) : s(se), fn(se.current_func()), depth(se.func_scope_depth()) {
            s.set_current_func(nullptr);
        }
        ~clear_fn_guard_t() { s.restore_current_func(fn, depth); }
    } fn_guard(m_sema);

    bool var_exact = (supplied.size() == tmpl->param_count);
    if (var_exact) {
        for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
            const template_param_t& p = tmpl->params[pi];
            const template_arg_t&   a = supplied[pi];
            if (p.is_pack || p.kind == tmpl_param_kind_t::nontype_param || a.kind == tmpl_arg_kind_t::default_arg) {
                var_exact = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::type_param
                && (a.kind != tmpl_arg_kind_t::type_arg || a.type == nullptr || a.type->is_error())) {
                var_exact = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::template_param
                && (a.kind != tmpl_arg_kind_t::template_arg || a.tmpl == nullptr)) {
                var_exact = false;
                break;
            }
        }
    }
    std::vector<template_arg_t>     norm_args;
    std::span<const template_arg_t> args;
    if (var_exact) {
        args = supplied;
    } else {
        if (!normalize_template_args(*this, m_sema, tmpl, supplied, norm_args))
            return nullptr;
        args = norm_args;
    }

    type_t* cached_ty   = nullptr;
    decl_t* cached_decl = nullptr;
    if (m_sema.lookup_inst_cache(tmpl, args, cached_ty, cached_decl) && cached_decl != nullptr)
        return cached_decl;

    u64  key          = hash_template_args(tmpl, args);
    bool v_relax_hash = args_mention_rebound_record(m_sema.types(), args);
    if (template_inst_entry_t* e = m_sema.find_tmpl_inst(tmpl, key, args, v_relax_hash, true); e != nullptr) {
        m_sema.store_inst_cache(tmpl, args, e->res_decl->type, e->res_decl, e);
        return e->res_decl;
    }

    if (m_sema.inst_depth() >= max_inst_depth || m_sema.has_active_inst(tmpl, key))
        return nullptr;

    // ABI-faithful fast-path for `std::*_v` inline constexpr bool variable templates.
    if (!m_sema.in_std_fast_verify()) {
        bool fast_val = false;
        if (try_eval_std_var_trait_fast(tmpl, args, m_sema, fast_val)) {
#ifdef XF_VERIFY_MEMO
            {
                bool prev_ver = m_sema.in_std_fast_verify();
                m_sema.set_in_std_fast_verify(true);
                decl_t*     slow = instantiate_var_template(tmpl, supplied, sp);
                const_val_t cv   = (slow != nullptr && slow->init != nullptr)
                                       ? m_sema.eval_const_int(slow->init)
                                       : const_val_t{};
                m_sema.set_in_std_fast_verify(prev_ver);
                assert(cv.valid && (cv.val != 0) == fast_val
                       && "XF_VERIFY_MEMO: std:: var trait fast-path mismatch");
                return slow;
            }
#endif
            type_t* cbool = m_sema.types().qual_of(m_sema.types().bool_ty(), qual_const);
            decl_t* vd    = m_sema.make_decl(decl_kind_t::var_decl, tmpl->name, sp, cbool);
            vd->init       = m_sema.make_bool_lit(fast_val, sp);
            vd->storage    = sc_inline;
            vd->cxx_flags  = df_constexpr | df_is_template_inst;
            vd->parent_ns  = tmpl->parent_ns;
            vd->parent_rec = tmpl->parent_rec;
            auto* ti       = m_sema.tu().sema_arena.make<template_inst_info_t>();
            ti->primary    = tmpl;
            ti->arg_count  = static_cast<u32>(args.size());
            ti->args       = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
            std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
            vd->tmpl_info  = ti;

            if (!m_sema.spec_had_error()) {
                m_sema.bump_persist_epoch();
                if (!m_sema.speculating())
                    m_sema.tu().decls.push_back(vd);
                auto* ent      = m_sema.tu().sema_arena.make<template_inst_entry_t>();
                ent->key_hash  = key;
                ent->arg_count = ti->arg_count;
                ent->args      = ti->args;
                ent->res_type  = vd->type;
                ent->res_decl  = vd;
                m_sema.prepend_tmpl_inst(tmpl, ent);
                m_sema.store_inst_cache(tmpl, args, vd->type, vd, ent);
            }
            return vd;
        }

        // Cross-TU shared variable template constant evaluation cache (guarded by XF_VERIFY_MEMO).
        type_t* shared_ty   = nullptr;
        i64     shared_ival = 0;
        bool    shared_uns  = false;
        if (m_sema.lookup_shared_var_cache(tmpl, args, shared_ty, shared_ival, shared_uns) && shared_ty != nullptr) {
#ifdef XF_VERIFY_MEMO
            {
                bool prev_ver = m_sema.in_std_fast_verify();
                m_sema.set_in_std_fast_verify(true);
                decl_t*     slow = instantiate_var_template(tmpl, supplied, sp);
                const_val_t cv   = (slow != nullptr && slow->init != nullptr)
                                       ? m_sema.eval_const_int(slow->init)
                                       : const_val_t{};
                m_sema.set_in_std_fast_verify(prev_ver);
                assert(cv.valid && cv.val == shared_ival && slow->type != nullptr
                       && m_sema.types().same_type(slow->type, shared_ty, false)
                       && "XF_VERIFY_MEMO: SharedVarTmplCache mismatch");
                return slow;
            }
#endif
            decl_t* vd     = m_sema.make_decl(decl_kind_t::var_decl, tmpl->name, sp, shared_ty);
            if (shared_ty->kind == type_kind_t::bool_ty) {
                vd->init = m_sema.make_bool_lit(shared_ival != 0, sp);
            } else {
                expr_t* lit = m_sema.make_expr(expr_kind_t::int_lit, sp, shared_ty->unq);
                lit->uval   = static_cast<u64>(shared_ival);
                if (shared_uns)
                    lit->flags |= ef_unsigned;
                vd->init = lit;
            }
            vd->storage    = sc_inline;
            vd->cxx_flags  = df_constexpr | df_is_template_inst;
            vd->parent_ns  = tmpl->parent_ns;
            vd->parent_rec = tmpl->parent_rec;
            auto* ti       = m_sema.tu().sema_arena.make<template_inst_info_t>();
            ti->primary    = tmpl;
            ti->arg_count  = static_cast<u32>(args.size());
            ti->args       = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
            std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
            vd->tmpl_info  = ti;

            if (!m_sema.spec_had_error()) {
                m_sema.bump_persist_epoch();
                if (!m_sema.speculating())
                    m_sema.tu().decls.push_back(vd);
                auto* ent      = m_sema.tu().sema_arena.make<template_inst_entry_t>();
                ent->key_hash  = key;
                ent->arg_count = ti->arg_count;
                ent->args      = ti->args;
                ent->res_type  = vd->type;
                ent->res_decl  = vd;
                m_sema.prepend_tmpl_inst(tmpl, ent);
                m_sema.store_inst_cache(tmpl, args, vd->type, vd, ent);
            }
            return vd;
        }
    }

    // Match specializations for variable template (inside primary's namespace with SFINAE protection)!
    ns_decl_t* saved_vspec_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);

    const template_spec_t* chosen_spec = nullptr;
    std::vector<template_arg_t> spec_args;
    u32                         best_spec = 0u;
    template_spec_t* vspec_lists[2] = {m_sema.tmpl_local_specs(tmpl), m_sema.tmpl_frozen_specs(tmpl)};
    for (int vsi = 0; vsi < 2; ++vsi)
    for (template_spec_t* spc = vspec_lists[vsi]; spc != nullptr; spc = spc->next) {
        if (spc->is_explicit) {
            std::span<const template_arg_t> eargs(spc->explicit_args, spc->explicit_argc);
            std::vector<template_arg_t>     norm_eargs;
            if (eargs.size() < args.size() && normalize_template_args(*this, m_sema, tmpl, eargs, norm_eargs))
                eargs = norm_eargs;
            if (same_template_args(m_sema.types(), eargs, args)) {
                chosen_spec = spc;
                spec_args.clear();
                break;
            }
            continue;
        }
        std::vector<template_arg_t> deduced;
        u32                         specificity = 0u;
        bool                        prev_spec   = m_sema.speculating();
        bool                        prev_serr   = m_sema.spec_had_error();
        m_sema.set_speculating(true);
        m_sema.clear_spec_error();
        bool matched = match_partial_spec(spc, tmpl, args, deduced, m_sema, specificity);
        if (matched) {
            // Check parameter concept constraints & trailing `requires` clause on variable template partial spec
            // (e.g. `template <__integral_constant_like _Tp> inline constexpr size_t __maybe_static_ext<_Tp>`).
            bool has_c = (spc->requires_end > spc->requires_start);
            for (u32 pi = 0u; !has_c && pi < spc->param_count; ++pi)
                has_c = spc->params[pi].has_constraint;
            if (has_c) {
                m_sema.push_scope();
                bind_template_params(m_sema, std::span<const template_param_t>(spc->params, spc->param_count),
                                     deduced, {});
                matched = check_param_constraints(
                    spc->tok_base, std::span<const template_param_t>(spc->params, spc->param_count), deduced, sp);
                if (matched && spc->requires_end > spc->requires_start) {
                    std::span<const token_t> raw_req(spc->tok_base + spc->requires_start,
                                                     spc->requires_end - spc->requires_start);
                    std::vector<std::pair<sym_id_t, template_arg_t>> req_synth;
                    std::vector<token_t> req_exp = expand_template_packs(
                        raw_req, std::span<const template_param_t>(spc->params, spc->param_count),
                        deduced, m_sema, req_synth);
                    if (!req_synth.empty())
                        bind_template_params(m_sema, {}, {}, req_synth, true);
                    relink_brackets(req_exp);
                    matched = evaluate_requires_clause(req_exp.data(), static_cast<u32>(req_exp.size()),
                                                       0u, static_cast<u32>(req_exp.size()));
                }
                m_sema.pop_scope();
            }
        }
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        if (matched && specificity >= best_spec) {
            chosen_spec = spc;
            spec_args   = std::move(deduced);
            best_spec   = specificity;
        }
    }
    m_sema.set_current_ns(saved_vspec_ns);

    const token_t*                    body_base  = chosen_spec ? chosen_spec->tok_base : tmpl->tok_base;
    u32                               body_lo    = chosen_spec ? chosen_spec->decl_tok_start : tmpl->decl_tok_start;
    u32                               body_hi    = chosen_spec ? chosen_spec->decl_tok_end : tmpl->decl_tok_end;
    std::span<const template_param_t> use_params = chosen_spec
                                                       ? std::span<const template_param_t>(chosen_spec->params, chosen_spec->param_count)
                                                       : std::span<const template_param_t>(tmpl->params, tmpl->param_count);
    std::span<const template_arg_t>   use_args   = chosen_spec
                                                       ? std::span<const template_arg_t>(spec_args)
                                                       : std::span<const template_arg_t>(args);

    if (body_base == nullptr || body_hi <= body_lo)
        return nullptr;

    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    std::vector<token_t>                             exp;
    std::span<const token_t>                         var_view;
    bool has_trailing_semi = (body_hi < tmpl->tok_len && body_base[body_hi].kind == tok_kind_t::semi);
    bool need_var_copy = (chosen_spec != nullptr && chosen_spec->spec_args_end > chosen_spec->spec_args_start)
                      || has_any_pack(use_params) || !has_trailing_semi;
    if (!need_var_copy) {
        var_view = std::span<const token_t>(body_base + body_lo, (body_hi - body_lo) + 1u);
    } else {
        std::vector<token_t> raw;
        raw.reserve(body_hi - body_lo + 2u);
        for (u32 k = body_lo; k < body_hi; ++k) {
            if (chosen_spec != nullptr && k >= chosen_spec->spec_args_start && k < chosen_spec->spec_args_end)
                continue;
            raw.push_back(body_base[k]);
        }
        raw.push_back(make_punct_tok(tok_kind_t::semi, sp.begin));
        if (has_any_pack(use_params)) {
            exp = expand_template_packs(raw, use_params, use_args, m_sema, synth);
            relink_brackets(exp);
            var_view = exp;
        } else {
            exp = std::move(raw);
            if (chosen_spec != nullptr)
                relink_brackets(exp);
            var_view = exp;
        }
    }

    m_sema.push_inst_depth();
    m_sema.push_active_inst(tmpl, key);
    ns_decl_t* saved_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);
    auto saved_var_cls = m_sema.swap_class_stack(tmpl->parent_rec);

    m_sema.push_scope();
    bind_template_params(m_sema, use_params, use_args, synth);

    std::vector<decl_t*> tmp_decls;
    parser_t             sub(var_view, m_sema);
    m_sema.set_active_parser(&sub);
    bool prev_tbs = m_sema.in_tmpl_bind_scope();
    m_sema.set_in_tmpl_bind_scope(true);
    sub.parse_local_decl(tmp_decls);
    m_sema.set_in_tmpl_bind_scope(prev_tbs);
    m_sema.set_active_parser(this);

    m_sema.pop_scope();
    m_sema.restore_class_stack(std::move(saved_var_cls));
    m_sema.set_current_ns(saved_ns);
    m_sema.pop_active_inst();
    m_sema.pop_inst_depth();

    decl_t* vd = tmp_decls.empty() ? nullptr : tmp_decls[0];
    if (vd != nullptr) {
        vd->parent_ns  = tmpl->parent_ns;
        vd->parent_rec = tmpl->parent_rec;
        vd->storage   |= sc_inline;
        vd->cxx_flags |= df_is_template_inst;
        auto* ti       = m_sema.tu().sema_arena.make<template_inst_info_t>();
        ti->primary    = tmpl;
        ti->arg_count  = static_cast<u32>(args.size());
        ti->args       = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
        std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
        vd->tmpl_info  = ti;

        if (!m_sema.spec_had_error()) {
            m_sema.bump_persist_epoch();
            if (!m_sema.speculating())
                m_sema.tu().decls.push_back(vd);
            auto* ent      = m_sema.tu().sema_arena.make<template_inst_entry_t>();
            ent->key_hash  = key;
            ent->arg_count = ti->arg_count;
            ent->args      = ti->args;
            ent->res_type  = vd->type;
            ent->res_decl  = vd;
            m_sema.prepend_tmpl_inst(tmpl, ent);
            m_sema.store_inst_cache(tmpl, args, vd->type, vd, ent);
            if (!m_sema.in_std_fast_verify() && vd->is_constexpr() && vd->init != nullptr
                && vd->type != nullptr && vd->type->kind >= type_kind_t::bool_ty
                && vd->type->kind <= type_kind_t::ullong_ty) {
                const_val_t cv = m_sema.eval_const_int(vd->init);
                if (cv.valid && !m_sema.spec_had_error())
                    m_sema.store_shared_var_cache(tmpl, args, vd->type, cv.val, !vd->type->is_signed());
            }
        }
    }

    return vd;
}

decl_t* parser_t::instantiate_func_template(template_decl_t*                tmpl,
                                            std::span<const template_arg_t> supplied,
                                            span_t                          sp,
                                            bool                            signature_only,
                                            decl_t*                         fill_existing) {
    if (tmpl == nullptr)
        return nullptr;
    while (tmpl->alias_target != nullptr)
        tmpl = tmpl->alias_target;
    const frozen_tmpl_ext_t* ftdef   = m_sema.lookup_frozen_tmpl_def(tmpl);
    const token_t*           ft_base = ftdef ? ftdef->tok_base : tmpl->tok_base;
    u32                      ft_lo   = ftdef ? ftdef->decl_tok_start : tmpl->decl_tok_start;
    u32                      ft_hi   = ftdef ? ftdef->decl_tok_end : tmpl->decl_tok_end;
    u32                      ft_rlo  = ftdef ? ftdef->requires_start : tmpl->requires_start;
    u32                      ft_rhi  = ftdef ? ftdef->requires_end : tmpl->requires_end;
    u32                      ft_seq  = ftdef ? ftdef->decl_seq : tmpl->decl_seq;
    const template_param_t*  ft_ps   = ftdef ? ftdef->params : tmpl->params;
    u32                      ft_pc   = ftdef ? ftdef->param_count : tmpl->param_count;
    if (tmpl->kind != tmpl_kind_t::func_tmpl
        || ft_base == nullptr || ft_hi <= ft_lo) {
        return nullptr;
    }

    bool fn_exact = (supplied.size() == ft_pc);
    if (fn_exact) {
        for (u32 pi = 0u; pi < ft_pc; ++pi) {
            const template_param_t& p = ft_ps[pi];
            const template_arg_t&   a = supplied[pi];
            if (p.is_pack || p.kind == tmpl_param_kind_t::nontype_param || a.kind == tmpl_arg_kind_t::default_arg) {
                fn_exact = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::type_param
                && (a.kind != tmpl_arg_kind_t::type_arg || a.type == nullptr || a.type->is_error())) {
                fn_exact = false;
                break;
            }
            if (p.kind == tmpl_param_kind_t::template_param
                && (a.kind != tmpl_arg_kind_t::template_arg || a.tmpl == nullptr)) {
                fn_exact = false;
                break;
            }
        }
    }
    std::vector<template_arg_t>     norm_args;
    std::span<const template_arg_t> args;
    if (fn_exact) {
        args = supplied;
    } else {
        if (!normalize_template_args(*this, m_sema, tmpl, supplied, norm_args))
            return nullptr;
        args = norm_args;
    }

    u64 key = hash_template_args(tmpl, args);
    if (fill_existing == nullptr) {
        type_t* cached_ty   = nullptr;
        decl_t* cached_decl = nullptr;
        if (m_sema.lookup_inst_cache(tmpl, args, cached_ty, cached_decl) && cached_decl != nullptr)
            return cached_decl;

        bool f_relax_hash = args_mention_rebound_record(m_sema.types(), args);
        if (template_inst_entry_t* e = m_sema.find_tmpl_inst(tmpl, key, args, f_relax_hash, true); e != nullptr) {
            m_sema.store_inst_cache(tmpl, args, e->res_decl->type, e->res_decl, e);
            return e->res_decl;
        }
    }

    if (m_sema.inst_depth() >= max_inst_depth || m_sema.has_active_inst(tmpl, key))
        return nullptr;

    m_sema.push_inst_depth();
    m_sema.push_active_inst(tmpl, key);
    ns_decl_t* saved_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);
    record_decl_t* scope_rec = tmpl->parent_rec != nullptr ? tmpl->parent_rec : tmpl->friend_of_rec;
    auto saved_fn_cls = m_sema.swap_class_stack(scope_rec);

    m_sema.push_scope();
    u32 inst_start_seq = m_sema.current_decl_seq();

    // Re-bind injected-class-name (`allocator`, `basic_string`, `__wrap_iter`, etc.) for enclosing/friend class!
    if (scope_rec != nullptr && scope_rec->name != sym_invalid) {
        bool prev_tbs = m_sema.in_tmpl_bind_scope();
        m_sema.set_in_tmpl_bind_scope(true);
        decl_t* icn_tag  = m_sema.make_transient_decl(decl_kind_t::record_decl, scope_rec->name,
                                                      scope_rec->span, scope_rec->self_type);
        icn_tag->record  = scope_rec;
        m_sema.declare_tag(icn_tag);
        m_sema.set_in_tmpl_bind_scope(prev_tbs);
    }

    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    std::span<const token_t> raw(ft_base + ft_lo, ft_hi - ft_lo);
    std::vector<token_t>     exp;
    const token_t*           fn_tok_ptr = raw.data();
    std::size_t              fn_tok_len = raw.size();
    bool                     need_fn_pack = has_any_pack(
        std::span<const template_param_t>(ft_ps, ft_pc),
        std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc));
    if (need_fn_pack) {
        // Combine function template's own params with enclosing class template's params (e.g. `__dispatcher<_Is...>::__dispatch<_Fp, _Vs...>`)
        // so lockstep multi-pack expansions referencing BOTH enclosing and member packs expand together!
        std::vector<template_param_t> comb_params(ft_ps, ft_ps + ft_pc);
        std::vector<template_arg_t>   comb_args(args.begin(), args.end());
        if (tmpl->enclosing_pc > 0u) {
            for (u32 ei = 0u; ei < tmpl->enclosing_pc && ei < tmpl->enclosing_argc; ++ei) {
                bool shadowed = false;
                for (u32 pi = 0u; pi < ft_pc; ++pi) {
                    if (ft_ps[pi].name == tmpl->enclosing_params[ei].name) {
                        shadowed = true;
                        break;
                    }
                }
                if (!shadowed) {
                    comb_params.push_back(tmpl->enclosing_params[ei]);
                    comb_args.push_back(tmpl->enclosing_args[ei]);
                }
            }
        }
        exp = expand_template_packs(raw, comb_params, comb_args, m_sema, synth);
        exp.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
        relink_brackets(exp);
        fn_tok_ptr = nullptr;
    }

    bind_template_params(m_sema, std::span<const template_param_t>(ft_ps, ft_pc), args, synth);
    if (tmpl->enclosing_pc > 0u) {
        bind_template_params(m_sema,
                             std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc),
                             std::span<const template_arg_t>(tmpl->enclosing_args, tmpl->enclosing_argc),
                             {}, true);
    }

    // Check parameter constraints & leading `requires` clause!
    bool ok_c = check_param_constraints(ft_base,
                                        std::span<const template_param_t>(ft_ps, ft_pc), args, sp);
    if (ok_c && ft_rhi > ft_rlo) {
        std::span<const token_t> raw_req(ft_base + ft_rlo, ft_rhi - ft_rlo);
        std::vector<std::pair<sym_id_t, template_arg_t>> req_synth;
        std::vector<token_t> req_exp = expand_template_packs(
            raw_req, std::span<const template_param_t>(ft_ps, ft_pc), args, m_sema, req_synth);
        if (!req_synth.empty())
            bind_template_params(m_sema, {}, {}, req_synth, true);
        relink_brackets(req_exp);
        ok_c = evaluate_requires_clause(req_exp.data(), static_cast<u32>(req_exp.size()),
                                        0u, static_cast<u32>(req_exp.size()));
    }

    if (!ok_c) {
        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(saved_fn_cls));
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_active_inst();
        m_sema.pop_inst_depth();
        return nullptr;
    }

    // Parse signature + trailing requires clause + body inside a fresh sub-parser (save/restore phase1 guard)!
    // Keep pack-expanded tokens in stack vector `exp` (zero sema_arena copy!) unless a non-signature body
    // actually contains a lambda/local class/nested template that could store `tok_base`.
    u32 prev_p1_max   = m_sema.phase1_max_seq();
    u32 prev_p1_start = m_sema.phase1_inst_start();
    m_sema.set_phase1_seq_guard(ft_seq, inst_start_seq);

    const token_t* parse_exp     = fn_tok_ptr != nullptr ? fn_tok_ptr : exp.data();
    std::size_t    parse_exp_len = fn_tok_ptr != nullptr ? fn_tok_len : exp.size();
    parser_t sub(std::span<const token_t>(parse_exp, parse_exp_len), m_sema);
    m_sema.set_active_parser(&sub);

    decl_spec_t      ds = sub.parse_decl_specs(tmpl->is_ctor);
    declarator_res_t d  = sub.parse_declarator(ds.base_type, false, false, false);

    // Check trailing `requires` clause after parameter list (`auto f(T x) requires Integral<T> { ... }`)!
    // ISO C++20 [dcl.decl.general]: function parameters (`__x`, `__y`) are in scope inside a trailing requires-clause!
    if (sub.at_sym(sym_kw_requires)) {
        sub.advance();
        u32 r0 = static_cast<u32>(sub.m_pos);
        while (!sub.at_eof() && sub.kind() != tok_kind_t::l_brace && sub.kind() != tok_kind_t::semi
               && sub.kind() != tok_kind_t::eq && (!tmpl->is_ctor || sub.kind() != tok_kind_t::colon)) {
            if (sub.at_sym(sym_kw_requires)) {
                sub.advance();
                if (sub.kind() == tok_kind_t::l_paren)
                    sub.skip_balanced();
                if (sub.kind() == tok_kind_t::l_brace)
                    sub.skip_balanced();
            } else if (is_open_bracket(sub.kind())) {
                sub.skip_balanced();
            } else {
                sub.advance();
            }
        }
        u32 r1 = static_cast<u32>(sub.m_pos);
        m_sema.push_scope();
        for (const auto& pi : d.fn_params) {
            if (pi.name != sym_invalid && pi.type != nullptr) {
                decl_t* pd = m_sema.make_transient_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
                m_sema.declare_ordinary(pd);
            }
        }
        bool trail_ok = evaluate_requires_clause(parse_exp, static_cast<u32>(parse_exp_len), r0, r1);
        m_sema.pop_scope();
        if (!trail_ok) {
            m_sema.set_active_parser(this);
            m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
            m_sema.pop_scope();
            m_sema.restore_class_stack(std::move(saved_fn_cls));
            m_sema.set_current_ns(saved_ns);
            m_sema.pop_active_inst();
            m_sema.pop_inst_depth();
            return nullptr;
        }
    }

    if (d.type == nullptr || !d.type->is_func() || d.type->fn.ret->is_error() || m_sema.spec_had_error()) {
        m_sema.set_active_parser(this);
        m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(saved_fn_cls));
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_active_inst();
        m_sema.pop_inst_depth();
        return nullptr;
    }

    if (tmpl->is_ctor && !d.type->fn.ret->is_void()) {
        std::vector<type_t*> ptypes(d.type->fn.params, d.type->fn.params + d.type->fn.param_count);
        d.type = m_sema.types().func_of(m_sema.types().void_ty(), ptypes,
                                        (d.type->flags & tyf_variadic) != 0, false, d.type->flags);
    }

    bool    is_transient_sig = (fill_existing == nullptr && signature_only);
    decl_t* fn               = fill_existing != nullptr
                                   ? fill_existing
                                   : (is_transient_sig
                                          ? m_sema.make_transient_decl(decl_kind_t::func_decl,
                                                                       d.name != sym_invalid ? d.name : tmpl->name,
                                                                       d.name_span, d.type)
                                          : m_sema.make_decl(decl_kind_t::func_decl,
                                                             d.name != sym_invalid ? d.name : tmpl->name,
                                                             d.name_span, d.type));
    if (fill_existing == nullptr) {
        fn->parent_ns  = m_sema.resolve_mutable_ns(tmpl->parent_ns);
        fn->parent_rec = tmpl->parent_rec;
        fn->access     = tmpl->access;
        fn->storage    = static_cast<u16>(ds.storage | sc_inline);
        fn->op_kind    = d.op_kind != cxx_op_t::none ? d.op_kind : tmpl->op_kind;
        fn->cxx_flags  = (is_transient_sig ? df_transient_tparam : df_none)
                       | ds.cxx_flags | df_is_template_inst | df_in_class_defined
                       | (tmpl->is_member ? df_is_method : df_none)
                       | (tmpl->is_static_member ? df_static_member : df_none)
                       | (tmpl->is_ctor ? df_ctor : df_none)
                       | (d.has_explicit_obj ? df_explicit_obj : df_none)
                       | (fn->op_kind != cxx_op_t::none ? df_operator : df_none)
                       | (fn->op_kind == cxx_op_t::conv ? df_conv_op : df_none);
    }

    template_inst_info_t* ti = fill_existing != nullptr ? fill_existing->tmpl_info : nullptr;
    if (fill_existing == nullptr && !signature_only) {
        ti             = m_sema.tu().sema_arena.make<template_inst_info_t>();
        ti->primary    = tmpl;
        ti->arg_count  = static_cast<u32>(args.size());
        ti->args       = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
        std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
        fn->tmpl_info  = ti;
    }

    // Record instantiation entry early so recursive template calls (`fact<N-1>()`) find `fn`!
    template_inst_entry_t* ent = nullptr;
    if (fill_existing == nullptr && !m_sema.speculating() && !signature_only) {
        m_sema.bump_persist_epoch();
        ent            = m_sema.tu().sema_arena.make<template_inst_entry_t>();
        ent->key_hash  = key;
        ent->arg_count = ti->arg_count;
        ent->args      = ti->args;
        ent->res_type  = fn->type;
        ent->res_decl  = fn;
        m_sema.prepend_tmpl_inst(tmpl, ent);
    }

    // SFINAE only validates the signature (not the body!); skip body parsing when signature_only is requested,
    // or when speculating in an unevaluated context on a non-auto, non-constexpr function template.
    bool skip_body_for_spec = m_sema.speculating() && m_sema.in_unevaluated()
                           && fill_existing == nullptr
                           && !fn->type->fn.ret->contains_auto()
                           && !fn->is_constexpr()
                           && (fn->cxx_flags & df_consteval) == 0;
    if (signature_only || skip_body_for_spec) {
        if (!d.fn_params.empty()) {
            bool any_def = false;
            for (const auto& pi : d.fn_params) {
                if (pi.default_arg != nullptr)
                    any_def = true;
            }
            fn->fn.param_count = static_cast<u32>(d.fn_params.size());
            if (any_def) {
                fn->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                    fn->fn.default_args[pi] = d.fn_params[pi].default_arg;
            }
        }
        if (sub.match(tok_kind_t::eq)) {
            if (sub.at_sym(sym_kw_delete))
                fn->cxx_flags |= df_deleted;
            else if (sub.at_sym(sym_kw_default))
                fn->cxx_flags |= df_defaulted;
        }
        m_sema.set_active_parser(this);
        m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(saved_fn_cls));
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_active_inst();
        m_sema.pop_inst_depth();
        return m_sema.spec_had_error() ? nullptr : fn;
    }

    // Cross-TU ODR cache fast-path: if this function template specialization is already verified in
    // the shared ODR cache, skip parsing its body completely (and materialize on demand if constexpr-evaluated!).
    if (fill_existing == nullptr && sub.kind() != tok_kind_t::eq && m_sema.try_odr_skip_func(fn)) {
        if (!d.fn_params.empty()) {
            bool any_def = false;
            for (const auto& pi : d.fn_params) {
                if (pi.default_arg != nullptr)
                    any_def = true;
            }
            fn->fn.param_count = static_cast<u32>(d.fn_params.size());
            if (any_def) {
                fn->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                    fn->fn.default_args[pi] = d.fn_params[pi].default_arg;
            }
        }
        m_sema.set_active_parser(this);
        m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
        m_sema.pop_scope();
        m_sema.restore_class_stack(std::move(saved_fn_cls));
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_active_inst();
        m_sema.pop_inst_depth();
        m_sema.tu().decls.push_back(fn);
        m_sema.store_inst_cache(tmpl, args, fn->type, fn, ent);
        return fn;
    }

    // Bind function parameters and parse body (unless pure declaration or `= delete`).
    if (sub.match(tok_kind_t::eq)) {
        if (sub.at_sym(sym_kw_delete)) {
            fn->cxx_flags |= df_deleted;
            sub.advance();
        } else if (sub.at_sym(sym_kw_default)) {
            fn->cxx_flags |= df_defaulted;
            sub.advance();
        }
    } else if (sub.kind() == tok_kind_t::l_brace || sub.kind() == tok_kind_t::colon) {
        // ISO C++ [temp.point]: defer non-constexpr, non-auto member function template bodies
        // (and any non-auto/non-constexpr callee reached while speculating) until end-of-TU finalization
        // so forward-declared types are complete and speculative probes never fail on non-immediate callee bodies!
        if ((!m_sema.in_tu_finalize() || m_sema.speculating()) && fill_existing == nullptr && !signature_only
            && !m_sema.in_unevaluated() && m_sema.current_func() != nullptr
            && !fn->is_constexpr() && (fn->cxx_flags & df_consteval) == 0
            && !fn->type->fn.ret->contains_auto()
            && (m_sema.speculating() || tmpl->is_ctor || tmpl->parent_rec != nullptr)) {
            if (!d.fn_params.empty()) {
                fn->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(d.fn_params.size());
                fn->fn.param_count = static_cast<u32>(d.fn_params.size());
                bool any_def       = false;
                for (u32 pi = 0; pi < d.fn_params.size(); ++pi) {
                    decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, d.fn_params[pi].name,
                                                  d.fn_params[pi].span, d.fn_params[pi].type);
                    if (d.fn_params[pi].is_explicit_obj)
                        pd->cxx_flags |= df_explicit_obj;
                    if (d.fn_params[pi].is_tmpl_dep)
                        pd->flags |= decl_flag_tmpl_dep;
                    fn->fn.params[pi] = pd;
                    if (d.fn_params[pi].default_arg != nullptr)
                        any_def = true;
                }
                if (any_def) {
                    fn->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                    for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                        fn->fn.default_args[pi] = d.fn_params[pi].default_arg;
                }
            }
            m_sema.add_pending_func_tmpl(tmpl, std::vector<template_arg_t>(args.begin(), args.end()), fn, sp);
            m_sema.set_active_parser(this);
            m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
            m_sema.pop_scope();
            m_sema.restore_class_stack(std::move(saved_fn_cls));
            m_sema.set_current_ns(saved_ns);
            m_sema.pop_active_inst();
            m_sema.pop_inst_depth();
            m_sema.tu().decls.push_back(fn);
            m_sema.store_inst_cache(tmpl, args, fn->type, fn, ent);
            return fn;
        }
        // ISO C++ [temp.inst]/4: instantiating an `auto`-returning function body to deduce its return type
        // (even inside `decltype(...)`) requires evaluated instantiation of constexpr calls inside the body!
        bool prev_unev = m_sema.in_unevaluated();
        if (fn->type->fn.ret->contains_auto() || fn->is_constexpr()
            || (fn->cxx_flags & df_consteval) != 0) {
            m_sema.set_in_unevaluated(false);
        }
        m_sema.push_scope();
        decl_t* prev_fn       = m_sema.current_func();
        u32     prev_fn_depth = m_sema.func_scope_depth();
        m_sema.set_current_func(fn);

        std::vector<decl_t*> pdecls;
        pdecls.reserve(d.fn_params.size());
        bool any_def = false;
        for (const auto& pi : d.fn_params) {
            decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
            if (pi.is_explicit_obj)
                pd->cxx_flags |= df_explicit_obj;
            if (pi.is_tmpl_dep)
                pd->flags |= decl_flag_tmpl_dep;
            m_sema.declare_ordinary(pd);
            pdecls.push_back(pd);
            if (pi.default_arg != nullptr)
                any_def = true;
        }
        if (!pdecls.empty()) {
            decl_t** parr = m_sema.tu().sema_arena.alloc_array<decl_t*>(pdecls.size());
            std::memcpy(parr, pdecls.data(), pdecls.size() * sizeof(decl_t*));
            m_sema.tu().set_fn_params(fn, parr, static_cast<u32>(pdecls.size()));
            if (any_def && (fn->flags & decl_flag_frozen) == 0) {
                fn->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                    fn->fn.default_args[pi] = d.fn_params[pi].default_arg;
            }
        }

        if (fn_tok_ptr == nullptr) {
            bool body_needs_arena = false;
            for (std::size_t ti_idx = sub.m_pos; ti_idx < exp.size(); ++ti_idx) {
                tok_kind_t tk = exp[ti_idx].kind;
                if (tk == tok_kind_t::l_bracket
                    || (tk == tok_kind_t::ident
                        && (exp[ti_idx].sym == sym_kw_struct || exp[ti_idx].sym == sym_kw_class
                            || exp[ti_idx].sym == sym_kw_union || exp[ti_idx].sym == sym_kw_template))) {
                    body_needs_arena = true;
                    break;
                }
            }
            if (body_needs_arena) {
                token_t* copy = m_sema.tu().sema_arena.alloc_array<token_t>(exp.size());
                std::memcpy(copy, exp.data(), exp.size() * sizeof(token_t));
                sub.m_toks    = std::span<const token_t>(copy, exp.size());
                sub.m_tok_ptr = copy;
                sub.m_tok_len = exp.size();
            }
        }

        if (tmpl->is_ctor && tmpl->parent_rec != nullptr && sub.kind() == tok_kind_t::colon)
            sub.parse_ctor_init_list(fn, tmpl->parent_rec);

        if (sub.kind() == tok_kind_t::l_brace) {
            m_sema.tu().set_fn_body(fn, sub.parse_compound_stmt(false));
            m_sema.tu().add_fn_cxx_flags(fn, df_is_defined);
            if (m_sema.allow_sema_odr_skip() && m_sema.tu().fn_body(fn) != nullptr)
                m_sema.publish_sema_odr_verified(fn);
        }

        // Deduce `auto` / `auto*` / `decltype(auto)` return type from first return statement!
        if (fn->type->fn.ret->contains_auto() && m_sema.tu().fn_body(fn) != nullptr) {
            type_t* deduced_ret = nullptr;
            auto    find_ret    = [&](auto&& self, const stmt_t* st) -> void {
                if (st == nullptr || deduced_ret != nullptr)
                    return;
                if (st->kind == stmt_kind_t::return_st && st->expr != nullptr
                    && st->expr->type != nullptr && !st->expr->type->contains_auto()) {
                    deduced_ret = m_sema.deduce_auto_type(fn->type->fn.ret, st->expr, st->span);
                    return;
                }
                if (st->kind == stmt_kind_t::compound_st) {
                    for (u32 i = 0; i < st->count; ++i)
                        self(self, st->items[i]);
                } else if (st->kind == stmt_kind_t::if_st || st->kind == stmt_kind_t::if_consteval_st) {
                    self(self, st->if_s.then_st);
                    self(self, st->if_s.else_st);
                } else if (st->kind == stmt_kind_t::while_st || st->kind == stmt_kind_t::do_while_st
                           || st->kind == stmt_kind_t::switch_st) {
                    self(self, st->loop_s.body);
                } else if (st->kind == stmt_kind_t::for_st) {
                    self(self, st->for_s.body);
                } else if (st->kind == stmt_kind_t::label_st) {
                    self(self, st->label_s.body);
                } else if (st->kind == stmt_kind_t::case_st || st->kind == stmt_kind_t::default_st) {
                    self(self, st->case_s.body);
                } else if (st->kind == stmt_kind_t::try_st && st->try_s != nullptr) {
                    self(self, st->try_s->try_body);
                    for (u32 hi = 0u; hi < st->try_s->handler_count; ++hi)
                        self(self, st->try_s->handlers[hi].body);
                }
            };
            find_ret(find_ret, fn->fn.body);
            if (deduced_ret == nullptr || deduced_ret->contains_auto())
                deduced_ret = m_sema.types().void_ty();
            std::vector<type_t*> ptypes(fn->type->fn.params, fn->type->fn.params + fn->type->fn.param_count);
            fn->type = m_sema.types().func_of(deduced_ret, ptypes,
                                              (fn->type->flags & tyf_variadic) != 0,
                                              false, fn->type->flags);
        }
        if (ent != nullptr)
            ent->res_type = fn->type;

        m_sema.restore_current_func(prev_fn, prev_fn_depth);
        m_sema.pop_scope();
        m_sema.set_in_unevaluated(prev_unev);
    } else if (m_sema.tu().fn_body(fn) == nullptr && !fn->is_deleted() && !fn->is_defaulted()
               && tmpl->parent_rec != nullptr
               && ((tmpl->parent_rec->tmpl_info != nullptr && tmpl->parent_rec->tmpl_info->primary != nullptr
                    && (tmpl->parent_rec->tmpl_info->primary->ool_methods != nullptr
                        || m_sema.tmpl_local_ool_methods(tmpl->parent_rec->tmpl_info->primary) != nullptr))
                   || (tmpl->parent_rec->parent_rec != nullptr && tmpl->parent_rec->parent_rec->tmpl_info != nullptr
                       && tmpl->parent_rec->parent_rec->tmpl_info->primary != nullptr
                       && (tmpl->parent_rec->parent_rec->tmpl_info->primary->ool_methods != nullptr
                           || m_sema.tmpl_local_ool_methods(tmpl->parent_rec->parent_rec->tmpl_info->primary) != nullptr)))) {
        // Out-of-line member function template definition (e.g. `vector::emplace_back`,
        // `basic_string::__init<Iter>`, or nested `IntervalMap<...>::iterator::overflow<TNode>`).
        record_decl_t*   rec        = tmpl->parent_rec;
        record_decl_t*   owner_rec  = nullptr;
        sym_id_t         nested_sym = sym_invalid;
        if (rec->tmpl_info != nullptr && rec->tmpl_info->primary != nullptr
            && (rec->tmpl_info->primary->ool_methods != nullptr
                || m_sema.tmpl_local_ool_methods(rec->tmpl_info->primary) != nullptr)) {
            owner_rec = rec;
        } else if (rec->parent_rec != nullptr && rec->parent_rec->tmpl_info != nullptr
                   && rec->parent_rec->tmpl_info->primary != nullptr
                   && (rec->parent_rec->tmpl_info->primary->ool_methods != nullptr
                       || m_sema.tmpl_local_ool_methods(rec->parent_rec->tmpl_info->primary) != nullptr)) {
            owner_rec  = rec->parent_rec;
            nested_sym = rec->name;
        }
        template_decl_t* primary   = owner_rec ? owner_rec->tmpl_info->primary : nullptr;
        const u32        target_pc = (fn->type != nullptr && fn->type->is_func()) ? fn->type->fn.param_count : 0u;
        std::span<const template_arg_t> rec_args = owner_rec
            ? std::span<const template_arg_t>(owner_rec->tmpl_info->args, owner_rec->tmpl_info->arg_count)
            : std::span<const template_arg_t>{};
        template_decl_t* ool_lists[2]{
            primary != nullptr ? m_sema.tmpl_local_ool_methods(primary) : nullptr,
            (primary != nullptr && primary->is_frozen) ? primary->ool_methods : nullptr,
        };
        bool ool_done = false;
        for (template_decl_t* ohead : ool_lists)
        for (template_decl_t* ool = ohead; ool != nullptr && !ool_done; ool = ool->next_overload) {
            if (ool->enclosing_pc == 0u || ool->name != tmpl->name || ool->ool_nested_rec != nested_sym)
                continue;
            if (ool->param_count != tmpl->param_count || ool->tok_base == nullptr || ool->ool_lparen >= ool->decl_tok_end)
                continue;

            std::vector<template_arg_t> enc_bound;
            if (ool->ool_spec_end > ool->ool_spec_start + 1u) {
                template_spec_t fake_spec{};
                fake_spec.spec_args_start = ool->ool_spec_start;
                fake_spec.spec_args_end   = ool->ool_spec_end;
                fake_spec.tok_base        = ool->tok_base;
                fake_spec.tok_len         = ool->tok_len;
                fake_spec.params          = ool->enclosing_params;
                fake_spec.param_count     = ool->enclosing_pc;
                u32 spec_score            = 0u;
                if (!match_partial_spec(&fake_spec, primary, rec_args, enc_bound, m_sema, spec_score))
                    continue;
            } else {
                enc_bound.assign(rec_args.begin(), rec_args.end());
            }

            m_sema.push_scope();
            std::vector<template_param_t> all_op;
            std::vector<template_arg_t>   all_oa;
            for (u32 i = 0; i < ool->enclosing_pc && i < enc_bound.size(); ++i) {
                all_op.push_back(ool->enclosing_params[i]);
                all_oa.push_back(enc_bound[i]);
            }
            for (u32 i = 0; i < ool->param_count && i < args.size(); ++i) {
                all_op.push_back(ool->params[i]);
                all_oa.push_back(args[i]);
            }
            std::vector<token_t>                             raw_slice(ool->tok_base + ool->ool_lparen, ool->tok_base + ool->decl_tok_end);
            std::vector<std::pair<sym_id_t, template_arg_t>> osynth;
            std::vector<token_t>                             exp_slice = expand_template_packs(raw_slice, all_op, all_oa, m_sema, osynth);
            bind_template_params(m_sema, all_op, all_oa, osynth);
            token_t              eof_tok{};
            eof_tok.kind = tok_kind_t::eof;
            exp_slice.push_back(eof_tok);

            parser_t                  osub(exp_slice, m_sema);
            std::vector<param_info_t> oparams;
            bool                      omatched = false;
            {
                bool prev_spec = m_sema.speculating();
                bool prev_serr = m_sema.spec_had_error();
                m_sema.set_speculating(true);
                m_sema.clear_spec_error();
                m_sema.set_active_parser(&osub);

                if (osub.match(tok_kind_t::l_paren)) {
                    bool ok = true;
                    if (osub.kind() != tok_kind_t::r_paren) {
                        for (;;) {
                            if (osub.kind() == tok_kind_t::ellipsis) { osub.advance(); break; }
                            decl_spec_t pds = osub.parse_decl_specs();
                            if (m_sema.spec_had_error() || pds.base_type == nullptr || pds.base_type->is_error()) {
                                ok = false;
                                break;
                            }
                            declarator_res_t pd = osub.parse_declarator(pds.base_type, true, false, false);
                            type_t*          pt = pd.type;
                            if (pt != nullptr && pt->is_array())
                                pt = m_sema.types().ptr_of(pt->arr.elem);
                            else if (pt != nullptr && pt->is_func())
                                pt = m_sema.types().ptr_of(pt);
                            param_info_t pi;
                            pi.name = pd.name;
                            pi.span = pd.name_span;
                            pi.type = pt;
                            if (osub.match(tok_kind_t::eq)) {
                                while (!osub.at_eof() && osub.kind() != tok_kind_t::comma && osub.kind() != tok_kind_t::r_paren) {
                                    if (is_open_bracket(osub.kind())) osub.skip_balanced();
                                    else osub.advance();
                                }
                            }
                            oparams.push_back(pi);
                            if (!osub.match(tok_kind_t::comma))
                                break;
                        }
                    }
                    if (ok && osub.match(tok_kind_t::r_paren) && !m_sema.spec_had_error()
                        && oparams.size() == target_pc) {
                        u16 ool_cv = tyf_none;
                        while (!osub.at_eof() && osub.kind() != tok_kind_t::l_brace && osub.kind() != tok_kind_t::colon) {
                            if (osub.at_sym(sym_kw_const))         { ool_cv |= tyf_const_method;    osub.advance(); }
                            else if (osub.at_sym(sym_kw_volatile)) { ool_cv |= tyf_volatile_method; osub.advance(); }
                            else if (osub.kind() == tok_kind_t::amp)     { ool_cv |= tyf_lref_method; osub.advance(); }
                            else if (osub.kind() == tok_kind_t::amp_amp) { ool_cv |= tyf_rref_method; osub.advance(); }
                            else if (is_open_bracket(osub.kind())) osub.skip_balanced();
                            else osub.advance();
                        }
                        u16 target_cv = static_cast<u16>(fn->type->flags & (tyf_const_method | tyf_volatile_method
                                                                            | tyf_lref_method | tyf_rref_method));
                        if ((osub.kind() == tok_kind_t::l_brace || osub.kind() == tok_kind_t::colon)
                            && ool_cv == target_cv) {
                            omatched = true;
                            for (u32 pi = 0; pi < target_pc; ++pi) {
                                if (oparams[pi].type == nullptr || fn->type->fn.params[pi] == nullptr
                                    || !m_sema.types().same_type(oparams[pi].type->unq,
                                                                 fn->type->fn.params[pi]->unq, true)) {
                                    omatched = false;
                                    break;
                                }
                            }
                        }
                    }
                }

                m_sema.set_speculating(prev_spec);
                if (!prev_serr)
                    m_sema.clear_spec_error();
            }

            if (omatched) {
                m_sema.push_scope();
                decl_t* prev_fn       = m_sema.current_func();
                u32     prev_fn_depth = m_sema.func_scope_depth();
                m_sema.set_current_func(fn);

                std::vector<decl_t*> pdecls;
                pdecls.reserve(oparams.size());
                for (u32 pi = 0; pi < oparams.size(); ++pi) {
                    decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, oparams[pi].name,
                                                  oparams[pi].span, fn->type->fn.params[pi]);
                    m_sema.declare_ordinary(pd);
                    pdecls.push_back(pd);
                }
                if (!pdecls.empty()) {
                    decl_t** parr = m_sema.tu().sema_arena.alloc_array<decl_t*>(pdecls.size());
                    std::memcpy(parr, pdecls.data(), pdecls.size() * sizeof(decl_t*));
                    m_sema.tu().set_fn_params(fn, parr, static_cast<u32>(pdecls.size()));
                }

                if (tmpl->is_ctor && osub.kind() == tok_kind_t::colon)
                    osub.parse_ctor_init_list(fn, rec);
                if (osub.kind() == tok_kind_t::l_brace) {
                    m_sema.tu().set_fn_body(fn, osub.parse_compound_stmt(false));
                    m_sema.tu().add_fn_cxx_flags(fn, df_is_defined | df_in_class_defined);
                }
                m_sema.restore_current_func(prev_fn, prev_fn_depth);
                m_sema.pop_scope();
            }

            m_sema.set_active_parser(&sub);
            m_sema.pop_scope();
            if (omatched)
                ool_done = true;
        }
    } else if (fn->fn.body == nullptr && !fn->is_deleted() && !fn->is_defaulted()) {
        // Pure declaration of a function template (e.g. `ASTSerializer::visit(const T&, bool = false);`
        // defined out-of-line later in the same TU): preserve params & default arguments and defer
        // body instantiation to end-of-TU finalization!
        if (!d.fn_params.empty() && fn->fn.params == nullptr) {
            fn->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(d.fn_params.size());
            fn->fn.param_count = static_cast<u32>(d.fn_params.size());
            bool any_def       = false;
            for (u32 pi = 0; pi < d.fn_params.size(); ++pi) {
                decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, d.fn_params[pi].name,
                                              d.fn_params[pi].span, d.fn_params[pi].type);
                if (d.fn_params[pi].is_explicit_obj)
                    pd->cxx_flags |= df_explicit_obj;
                if (d.fn_params[pi].is_tmpl_dep)
                    pd->flags |= decl_flag_tmpl_dep;
                fn->fn.params[pi] = pd;
                if (d.fn_params[pi].default_arg != nullptr)
                    any_def = true;
            }
            if (any_def && fn->fn.default_args == nullptr) {
                fn->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                    fn->fn.default_args[pi] = d.fn_params[pi].default_arg;
            }
        }
        if (!m_sema.in_tu_finalize() && fill_existing == nullptr && !m_sema.speculating()
            && !m_sema.in_unevaluated()) {
            m_sema.add_pending_func_tmpl(tmpl, std::vector<template_arg_t>(args.begin(), args.end()), fn, sp);
        }
    }

    m_sema.set_active_parser(this);
    m_sema.set_phase1_seq_guard(prev_p1_max, prev_p1_start);
    m_sema.pop_scope();
    m_sema.restore_class_stack(std::move(saved_fn_cls));
    m_sema.set_current_ns(saved_ns);
    m_sema.pop_active_inst();
    m_sema.pop_inst_depth();

    if (m_sema.spec_had_error())
        return nullptr;

    if (fill_existing == nullptr && !m_sema.speculating()) {
        m_sema.tu().decls.push_back(fn);
        m_sema.store_inst_cache(tmpl, args, fn->type, fn, ent);
    }

    return fn;
}

// ============================================================================
// Function Template Argument Deduction & Overload Resolution
// ============================================================================

bool parser_t::deduce_template_args_from_call(template_decl_t*                tmpl,
                                              std::span<const template_arg_t> explicit_args,
                                              std::span<expr_t* const>        call_args,
                                              std::vector<template_arg_t>&    out_args,
                                              u32*                            out_spec_score) {
    if (out_spec_score != nullptr)
        *out_spec_score = 0u;
    if (tmpl == nullptr)
        return false;
    template_decl_t* orig_tmpl = tmpl;
    template_decl_t  eff_buf;
    if (const frozen_tmpl_ext_t* fdef = m_sema.lookup_frozen_tmpl_def(tmpl)) {
        eff_buf                = *tmpl;
        eff_buf.tok_base       = fdef->tok_base;
        eff_buf.tok_len        = fdef->tok_len;
        eff_buf.decl_tok_start = fdef->decl_tok_start;
        eff_buf.decl_tok_end   = fdef->decl_tok_end;
        eff_buf.requires_start = fdef->requires_start;
        eff_buf.requires_end   = fdef->requires_end;
        eff_buf.decl_seq       = fdef->decl_seq;
        eff_buf.params         = fdef->params;
        eff_buf.param_count    = fdef->param_count;
        eff_buf.deduce_lp_off  = 0u;
        tmpl                   = &eff_buf;
    }
    if (tmpl->tok_base == nullptr || tmpl->decl_tok_end <= tmpl->decl_tok_start)
        return false;

    std::span<const token_t> decl_toks(tmpl->tok_base + tmpl->decl_tok_start,
                                       tmpl->decl_tok_end - tmpl->decl_tok_start);

    // Find (or reuse cached) parameter list `(...)` of the function template and fast-reject arity mismatches
    // BEFORE pushing deduce_ns_guard_t or allocating deduction buffers.
    std::size_t lp = decl_toks.size();
    std::size_t rp = decl_toks.size();
    if (tmpl->deduce_lp_off != 0u) {
        if (call_args.size() < tmpl->deduce_min_args || call_args.size() > tmpl->deduce_max_args)
            return false;
        lp = tmpl->deduce_lp_off - 1u;
        rp = tmpl->deduce_rp_off;
    } else {
        for (std::size_t i = 0; i < decl_toks.size(); ++i) {
            if (decl_toks[i].kind == tok_kind_t::l_bracket) {
                i = find_matching_close(decl_toks, i);
                continue;
            }
            if (decl_toks[i].kind == tok_kind_t::l_paren) {
                bool is_op_tok = (i >= 2u && decl_toks[i - 2u].kind == tok_kind_t::ident
                                  && decl_toks[i - 2u].sym == sym_kw_operator);
                if (!is_op_tok && i > 0u
                    && (decl_toks[i - 1u].kind == tok_kind_t::less
                        || decl_toks[i - 1u].kind == tok_kind_t::l_paren
                        || decl_toks[i - 1u].kind == tok_kind_t::comma
                        || decl_toks[i - 1u].kind == tok_kind_t::bang)) {
                    i = find_matching_close(decl_toks, i);
                    continue;
                }
                if (i > 0u && decl_toks[i - 1u].kind == tok_kind_t::ident) {
                    sym_id_t ps = decl_toks[i - 1u].sym;
                    if (ps == m_syms.s___attribute || ps == m_syms.s___attribute__
                        || ps == sym_kw_decltype || ps == sym_kw_alignas || ps == sym_kw_requires
                        || ps == sym_kw_noexcept || ps == sym_kw_explicit || ps == sym_kw_operator
                        || ps == sym_kw_sizeof || ps == sym_kw_alignof
                        || classify_builtin_type_xform(m_sema.interner().view(ps)) != builtin_type_xform_t::none) {
                        i = find_matching_close(decl_toks, i);
                        continue;
                    }
                }
                lp = i;
                rp = find_matching_close(decl_toks, i);
                break;
            }
        }
        if (lp >= decl_toks.size() || rp >= decl_toks.size())
            return false;
    }

    // Split parameter list into individual parameter token slices on stack small_vec_t.
    small_vec_t<std::span<const token_t>, 8> p_slices;
    {
        std::size_t ps = lp + 1u;
        u32         d  = 0u;
        for (std::size_t k = lp + 1u; k < rp; ++k) {
            tok_kind_t tk = decl_toks[k].kind;
            if (is_open_bracket(tk) || tk == tok_kind_t::less) ++d;
            else if (is_close_bracket(tk) || tk == tok_kind_t::greater) { if (d > 0u) --d; }
            else if (d == 0u && tk == tok_kind_t::comma) {
                p_slices.push_back(decl_toks.subspan(ps, k - ps));
                ps = k + 1u;
            }
        }
        if (ps < rp)
            p_slices.push_back(decl_toks.subspan(ps, rp - ps));
    }

    if (tmpl->deduce_lp_off == 0u && !orig_tmpl->is_frozen && tmpl == orig_tmpl) {
        u16  min_a    = 0u;
        u16  max_a    = static_cast<u16>(p_slices.size());
        bool has_this = false;
        bool has_pack = false;
        if (p_slices.size() == 1u && p_slices[0].size() == 1u
            && p_slices[0][0].kind == tok_kind_t::ident && p_slices[0][0].sym == sym_kw_void) {
            min_a = 0u;
            max_a = 0u;
        } else {
            for (const auto& sl : p_slices) {
                bool is_def = false;
                bool is_pk  = false;
                for (std::size_t k = 0u; k < sl.size(); ++k) {
                    if (k == 0u && sl[k].kind == tok_kind_t::ident && sl[k].sym == sym_kw_this)
                        has_this = true;
                    if (sl[k].kind == tok_kind_t::eq)
                        is_def = true;
                    if (sl[k].kind == tok_kind_t::ellipsis)
                        is_pk = true;
                }
                if (is_pk)
                    has_pack = true;
                else if (!is_def)
                    ++min_a;
            }
            if (has_pack)
                max_a = 0xFFFFu;
            if (has_this) {
                min_a = 0u;
                max_a = 0xFFFFu;
            }
        }
        orig_tmpl->deduce_lp_off   = static_cast<u32>(lp + 1u);
        orig_tmpl->deduce_rp_off   = static_cast<u32>(rp);
        orig_tmpl->deduce_min_args = min_a;
        orig_tmpl->deduce_max_args = max_a;
        if (call_args.size() < min_a || call_args.size() > max_a)
            return false;
    }

    struct deduce_ns_guard_t {
        sema_t&               s;
        ns_decl_t*            saved_ns;
        sema_t::class_stack_t saved_cls;
        bool                  pushed_scope = false;
        deduce_ns_guard_t(sema_t& se, template_decl_t* t)
            : s(se),
              saved_ns(se.current_ns()),
              saved_cls(se.swap_class_stack(t->parent_rec != nullptr ? t->parent_rec : t->friend_of_rec)) {
            if (t->parent_ns != nullptr)
                s.set_current_ns(t->parent_ns);
            if (t->enclosing_pc > 0u) {
                s.push_scope();
                pushed_scope = true;
                bind_template_params(s,
                                     std::span<const template_param_t>(t->enclosing_params, t->enclosing_pc),
                                     std::span<const template_arg_t>(t->enclosing_args, t->enclosing_argc),
                                     {}, true);
            }
        }
        ~deduce_ns_guard_t() {
            if (pushed_scope)
                s.pop_scope();
            s.restore_class_stack(std::move(saved_cls));
            s.set_current_ns(saved_ns);
        }
    } ns_guard(m_sema, tmpl);

    small_vec_t<template_arg_t, 8> deduced;
    small_vec_t<u8, 8>             bound;
    small_vec_t<u8, 8>             explicit_bound;
    deduced.resize(tmpl->param_count, template_arg_t{});
    bound.resize(tmpl->param_count, 0u);
    explicit_bound.resize(tmpl->param_count, 0u);
    std::span<template_arg_t> ded_sp(deduced.data(), deduced.size());
    std::span<u8>             bnd_sp(bound.data(), bound.size());
    std::span<const u8>       exp_sp(explicit_bound.data(), explicit_bound.size());

    // Apply explicit template arguments first (verifying kind compatibility for SFINAE overload selection!).
    for (std::size_t i = 0; i < explicit_args.size() && i < tmpl->param_count; ++i) {
        auto arg_matches_param = [](tmpl_param_kind_t pk, tmpl_arg_kind_t ak) noexcept -> bool {
            if (pk == tmpl_param_kind_t::type_param)     return ak == tmpl_arg_kind_t::type_arg;
            if (pk == tmpl_param_kind_t::nontype_param)  return ak == tmpl_arg_kind_t::value_arg;
            if (pk == tmpl_param_kind_t::template_param) return ak == tmpl_arg_kind_t::template_arg;
            return true;
        };
        if (tmpl->params[i].is_pack) {
            small_vec_t<template_arg_t, 8> pk_items;
            for (std::size_t k = i; k < explicit_args.size(); ++k)
                pk_items.push_back(explicit_args[k]);
            for (const template_arg_t& pa : pk_items) {
                if (!arg_matches_param(tmpl->params[i].kind, pa.kind))
                    return false;
            }
            template_arg_t pk;
            pk.kind       = tmpl_arg_kind_t::pack_arg;
            pk.pack_count = static_cast<u32>(pk_items.size());
            if (!pk_items.empty()) {
                auto* arr = m_sema.tu().sema_arena.alloc_array<template_arg_t>(pk_items.size());
                std::memcpy(arr, pk_items.data(), pk_items.size() * sizeof(template_arg_t));
                pk.pack_items = arr;
            }
            deduced[i]        = pk;
            bound[i]          = 1u;
            explicit_bound[i] = 1u;
            break;
        }
        if (!arg_matches_param(tmpl->params[i].kind, explicit_args[i].kind))
            return false;
        deduced[i]        = explicit_args[i];
        bound[i]          = 1u;
        explicit_bound[i] = 1u;
    }

    auto find_tp = [&](sym_id_t s) -> i32 {
        for (u32 i = 0; i < tmpl->param_count; ++i) {
            if (tmpl->params[i].name == s)
                return static_cast<i32>(i);
        }
        return -1;
    };

    auto deduce_one_param = [&](std::span<const token_t> ptoks, const expr_t* arg) -> bool {
        if (ptoks.empty() || arg == nullptr || arg->type == nullptr)
            return true;

        // Strip leading `this` (C++23 deducing this), leading `[[...]]`/`__attribute__((...))`,
        // and trailing default argument `= ...` and parameter name.
        std::size_t lo = 0u;
        std::size_t hi = ptoks.size();
        if (lo < hi && ptoks[lo].kind == tok_kind_t::ident && ptoks[lo].sym == sym_kw_this)
            ++lo;
        while (lo < hi) {
            if (lo + 1u < hi && ptoks[lo].kind == tok_kind_t::l_bracket && ptoks[lo + 1u].kind == tok_kind_t::l_bracket) {
                std::size_t close = find_matching_close(ptoks, lo);
                lo                = close < hi ? close + 1u : hi;
                continue;
            }
            if (ptoks[lo].kind == tok_kind_t::ident
                && (ptoks[lo].sym == m_syms.s___attribute__
                    || ptoks[lo].sym == m_syms.s___attribute)) {
                ++lo;
                if (lo < hi && ptoks[lo].kind == tok_kind_t::l_paren) {
                    std::size_t close = find_matching_close(ptoks, lo);
                    lo                = close < hi ? close + 1u : hi;
                }
                continue;
            }
            break;
        }
        for (std::size_t k = lo; k < hi; ++k) {
            if (ptoks[k].kind == tok_kind_t::eq) {
                hi = k;
                break;
            }
        }
        // Drop trailing parameter name if it's an identifier following a complete type (even if a class
        // with the same name exists in scope, e.g. `KeyType&& key` when `class key` is in scope, or
        // postfix cv-qualifier `_RandomAccessIterator const __first`!).
        if (hi > lo + 1u && ptoks[hi - 1u].kind == tok_kind_t::ident) {
            sym_id_t   last = ptoks[hi - 1u].sym;
            tok_kind_t pk   = ptoks[hi - 2u].kind;
            sym_id_t   ps   = (pk == tok_kind_t::ident) ? ptoks[hi - 2u].sym : sym_invalid;
            bool all_specs_before = true;
            for (std::size_t k = lo; k + 1u < hi; ++k) {
                if (ptoks[k].kind != tok_kind_t::ident) {
                    all_specs_before = false;
                    break;
                }
                sym_id_t ks = ptoks[k].sym;
                if (ks != sym_kw_const && ks != sym_kw_volatile && ks != sym_kw_struct
                    && ks != sym_kw_class && ks != sym_kw_union && ks != sym_kw_enum
                    && ks != sym_kw_typename && ks != sym_kw_signed && ks != sym_kw_unsigned
                    && ks != sym_kw_long && ks != sym_kw_short) {
                    all_specs_before = false;
                    break;
                }
            }
            bool prev_binds_type = (pk == tok_kind_t::colon_colon)
                                || (all_specs_before
                                    && (ps == sym_kw_const || ps == sym_kw_volatile
                                        || ps == sym_kw_struct || ps == sym_kw_class
                                        || ps == sym_kw_union || ps == sym_kw_enum
                                        || ps == sym_kw_typename || ps == sym_kw_signed
                                        || ps == sym_kw_unsigned || ps == sym_kw_long
                                        || ps == sym_kw_short));
            if (known_name_class(last) == nc_ident && !prev_binds_type)
                --hi;
        }
        if (lo >= hi)
            return true;

        // Reference to array parameter: `T (&name)[N]` or `const T (&)[N]` (e.g. `std::begin(arr)` / `std::end(arr)`)!
        if (ptoks[hi - 1u].kind == tok_kind_t::r_bracket) {
            std::size_t lb = hi - 1u;
            while (lb > lo && ptoks[lb].kind != tok_kind_t::l_bracket)
                --lb;
            if (lb > lo && ptoks[lb].kind == tok_kind_t::l_bracket && ptoks[lb - 1u].kind == tok_kind_t::r_paren) {
                std::size_t lp = lb - 1u;
                while (lp > lo && ptoks[lp].kind != tok_kind_t::l_paren)
                    --lp;
                if (lp > lo && ptoks[lp].kind == tok_kind_t::l_paren && lp + 1u < lb - 1u
                    && (ptoks[lp + 1u].kind == tok_kind_t::amp || ptoks[lp + 1u].kind == tok_kind_t::amp_amp)) {
                    if (arg->kind == expr_kind_t::init_list) {
                        // Braced-init-list `{exprs...}` binding to `T (&&)[N]` or `const T (&)[N]`:
                        // non-deduced if already bound (or deduce `T` from elements if present).
                        if (arg->aux > 0u && arg->init_list.items[0] != nullptr
                            && arg->init_list.items[0]->type != nullptr) {
                            template_arg_t elem_arg{tmpl_arg_kind_t::type_arg, false,
                                                    arg->init_list.items[0]->type->non_ref(), 0, nullptr, nullptr, 0};
                            u32            spec_score = 0u;
                            match_spec_pattern(ptoks.subspan(lo, lp - lo), elem_arg,
                                               std::span<const template_param_t>(tmpl->params, tmpl->param_count),
                                               ded_sp, bnd_sp, m_sema, spec_score, exp_sp, true);
                        }
                        return true;
                    }
                    type_t* aty_arr = arg->type->non_ref();
                    if (!aty_arr->is_array() || (aty_arr->flags & tyf_incomplete_array) != 0)
                        return false;
                    // Match element type against `ptoks[lo .. lp)` and bound against `ptoks[lb+1 .. hi-1)`.
                    template_arg_t elem_arg{tmpl_arg_kind_t::type_arg, false, aty_arr->arr.elem, 0, nullptr, nullptr, 0};
                    u32            spec_score = 0u;
                    if (!match_spec_pattern(ptoks.subspan(lo, lp - lo), elem_arg,
                                            std::span<const template_param_t>(tmpl->params, tmpl->param_count),
                                            ded_sp, bnd_sp, m_sema, spec_score, exp_sp, true)) {
                        // Non-deduced element context (e.g. `type_identity_t<element_type> (&)[_Sz]` in `std::span`):
                        // still deduce `_Sz` if `ptoks[lo..lp)` mentions no unbound template params!
                        bool elem_has_unbound = false;
                        for (std::size_t k = lo; k < lp; ++k) {
                            if (ptoks[k].kind == tok_kind_t::ident) {
                                i32 tidx = find_tp(ptoks[k].sym);
                                if (tidx >= 0 && !bound[tidx]) {
                                    elem_has_unbound = true;
                                    break;
                                }
                            }
                        }
                        if (elem_has_unbound)
                            return false;
                    }
                    template_arg_t dim_arg{tmpl_arg_kind_t::value_arg, true, m_sema.types().size_ty(),
                                           static_cast<i64>(aty_arr->arr.count), nullptr, nullptr, 0};
                    return match_spec_pattern(ptoks.subspan(lb + 1u, hi - 1u - (lb + 1u)), dim_arg,
                                              std::span<const template_param_t>(tmpl->params, tmpl->param_count),
                                              ded_sp, bnd_sp, m_sema, spec_score, exp_sp);
                }
            }
        }

        // ISO C++ [temp.deduct.call]/1: a braced-init-list `{...}` is a non-deduced context unless `P` is
        // `std::initializer_list<T>` or a reference to array `T (&)[N]` (handled above)!
        // Leave `T` unbound so default template arguments (e.g. `optional::operator=(U&&)` with `U = T`,
        // `ranges::stable_sort(r, {}, proj)` with `Comp = ranges::less`) kick in!
        if (arg->kind == expr_kind_t::init_list) {
            bool is_il_param = false;
            for (std::size_t k = lo; k < hi; ++k) {
                if (ptoks[k].kind == tok_kind_t::ident
                    && m_sema.interner().view(ptoks[k].sym) == "initializer_list") {
                    is_il_param = true;
                    break;
                }
            }
            if (!is_il_param)
                return true;
            if (arg->aux > 0u && arg->init_list.items[0] != nullptr
                && arg->init_list.items[0]->type != nullptr) {
                // Deduce `T` from first element for `initializer_list<T>`.
                for (std::size_t k = lo; k < hi; ++k) {
                    if (ptoks[k].kind == tok_kind_t::ident) {
                        i32 tidx = find_tp(ptoks[k].sym);
                        if (tidx >= 0 && tmpl->params[tidx].kind == tmpl_param_kind_t::type_param && !bound[tidx]) {
                            type_t* et = m_sema.types().decay(arg->init_list.items[0]->type->non_ref());
                            deduced[tidx] = template_arg_t{tmpl_arg_kind_t::type_arg, false, et, 0, nullptr, nullptr, 0};
                            bound[tidx]   = true;
                            break;
                        }
                    }
                }
            }
            return true;
        }

        // Detect forwarding reference `T&&` (unqualified template type param followed immediately by `&&`)!
        bool is_lref   = (ptoks[hi - 1u].kind == tok_kind_t::amp);
        bool is_rref   = (ptoks[hi - 1u].kind == tok_kind_t::amp_amp);
        bool is_const  = false;
        for (std::size_t k = lo; k < hi; ++k) {
            if (ptoks[k].kind == tok_kind_t::ident && ptoks[k].sym == sym_kw_const)
                is_const = true;
        }

        if (is_rref && !is_const && hi - lo == 2u && ptoks[lo].kind == tok_kind_t::ident) {
            i32 tidx = find_tp(ptoks[lo].sym);
            if (tidx >= 0 && tmpl->params[tidx].kind == tmpl_param_kind_t::type_param) {
                // C++ forwarding reference rule ([temp.deduct.call]/3):
                // lvalue `U` deduces `T = U&`, rvalue `U` deduces `T = U` (preserving cv on `U`!).
                type_t* base = arg->type->non_ref();
                type_t* ded  = arg->is_lvalue() ? m_sema.types().lref_of(base) : base;
                template_arg_t ta{tmpl_arg_kind_t::type_arg, false, ded, 0, nullptr, nullptr, 0};
                if (bound[tidx])
                    return same_template_arg(m_sema.types(), deduced[tidx], ta);
                deduced[tidx] = ta;
                bound[tidx]   = true;
                return true;
            }
        }

        // Strip outer `&` / `&&` and top-level trailing cv-qualifiers; leave leading `const`
        // (e.g. `const T*` or `const T&`) for `match_spec_pattern(..., allow_qual_conv=true)` so
        // `const T*` against `const char*` deduces `T = char`, NOT `const char`!
        type_t* aty = arg->type->non_ref();
        if (is_lref || is_rref)
            --hi;
        else
            aty = m_sema.types().decay(aty);

        while (hi > lo && ptoks[hi - 1u].kind == tok_kind_t::ident
               && (ptoks[hi - 1u].sym == sym_kw_const || ptoks[hi - 1u].sym == sym_kw_volatile)) {
            --hi;
            aty = aty->unq;
        }
        if (lo >= hi)
            return true;

        // Delegate structural pattern deduction (`T`, `const T*`, `Box<T, N>`, `R(Args...)`, etc.) to `match_spec_pattern`!
        bool mentions_tp = false;
        for (std::size_t k = lo; k < hi; ++k) {
            if (ptoks[k].kind == tok_kind_t::ident && find_tp(ptoks[k].sym) >= 0) {
                mentions_tp = true;
                break;
            }
        }
        template_arg_t concrete{tmpl_arg_kind_t::type_arg, false, aty, 0, nullptr, nullptr, 0};
        u32            spec_score = 0u;
        if (match_spec_pattern(ptoks.subspan(lo, hi - lo), concrete,
                               std::span<const template_param_t>(tmpl->params, tmpl->param_count),
                               ded_sp, bnd_sp, m_sema, spec_score, exp_sp, true)) {
            if (out_spec_score != nullptr)
                *out_spec_score += spec_score + (mentions_tp ? 0u : 6u);
            return true;
        }
        // ISO C++ [temp.deduct.call]: a non-deduced context (`Trait<T>::type`, `alias_tmpl<T>`,
        // `format_string<T...>`, `decltype(...)`) does NOT deduce template parameters (even if those
        // parameters are not yet bound and will be deduced from a later parameter like `T&&... args`)!
        // Only reject when a deduced context has an unbound param or a deduction conflict.
        bool has_unbound       = false;
        bool has_deduced_param = false;
        bool has_nondeduced    = false;
        for (std::size_t k = lo; k < hi; ++k) {
            if (ptoks[k].kind == tok_kind_t::colon_colon) {
                if (k > lo && (ptoks[k - 1u].kind == tok_kind_t::greater
                               || (ptoks[k - 1u].kind == tok_kind_t::ident && find_tp(ptoks[k - 1u].sym) >= 0))) {
                    has_nondeduced = true;
                }
            } else if (ptoks[k].kind == tok_kind_t::ident) {
                sym_id_t ks = ptoks[k].sym;
                if (ks == sym_kw_decltype)
                    has_nondeduced = true;
                i32 tidx = find_tp(ks);
                if (tidx >= 0) {
                    if (!bound[tidx])
                        has_unbound = true;
                    else if (!explicit_bound[tidx])
                        has_deduced_param = true;
                } else if (k + 1u < hi && ptoks[k + 1u].kind == tok_kind_t::less) {
                    template_decl_t* pt = m_sema.lookup_template(ks);
                    if (pt == nullptr && k >= lo + 2u && ptoks[k - 1u].kind == tok_kind_t::colon_colon
                        && ptoks[k - 2u].kind == tok_kind_t::ident) {
                        for (ns_decl_t* ns = m_sema.current_ns(); ns != nullptr && pt == nullptr; ns = ns->parent) {
                            if (ns_decl_t* sub = m_sema.lookup_sub_namespace(ns, ptoks[k - 2u].sym))
                                pt = m_sema.lookup_template_in_namespace(sub, ks, true);
                        }
                        if (pt == nullptr) {
                            if (ns_decl_t* sub = m_sema.lookup_sub_namespace(m_sema.tu().global_ns, ptoks[k - 2u].sym))
                                pt = m_sema.lookup_template_in_namespace(sub, ks, true);
                        }
                    }
                    if (pt != nullptr && pt->kind == tmpl_kind_t::alias_tmpl)
                        has_nondeduced = true;
                }
            }
        }
        if (has_nondeduced)
            return true;
        if (has_unbound)
            return false;
        if (has_deduced_param && !has_nondeduced) {
            // Check whether `ptoks` contains a template-id `<...>` mentioning a deduced template param
            // (like `const bitmask<T>&`); if so, `match_spec_pattern` failing is a true deduction conflict!
            bool has_angle = false;
            for (std::size_t k = lo; k < hi; ++k) {
                if (ptoks[k].kind == tok_kind_t::less) {
                    has_angle = true;
                    break;
                }
            }
            if (has_angle)
                return false;
        }
        return true;
    };

    // Match each call argument against corresponding parameter slice (supporting parameter packs!).
    std::size_t ai = 0u;
    for (std::size_t pi = 0u; pi < p_slices.size(); ++pi) {
        std::span<const token_t> ps = p_slices[pi];

        // Check if this parameter is a function parameter pack (`Ts... args`, `const Ts&... args`, `Ts&&... args`),
        // NOT a single parameter whose template-id contains a pack expansion (`const variant<_Types...>& __v`)!
        bool has_ell = false;
        u32  e_adep  = 0u;
        u32  e_bdep  = 0u;
        for (const token_t& t : ps) {
            if (is_open_bracket(t.kind)) ++e_bdep;
            else if (is_close_bracket(t.kind) && e_bdep > 0u) --e_bdep;
            else if (e_bdep == 0u && t.kind == tok_kind_t::less) ++e_adep;
            else if (e_bdep == 0u && t.kind == tok_kind_t::greater && e_adep > 0u) --e_adep;
            else if (e_bdep == 0u && t.kind == tok_kind_t::greater_greater && e_adep > 0u)
                e_adep = e_adep >= 2u ? e_adep - 2u : 0u;
            else if (e_bdep == 0u && e_adep == 0u && t.kind == tok_kind_t::ellipsis) {
                has_ell = true;
                break;
            }
        }
        if (has_ell) {
            // Find which template pack parameter appears in `ps`, and locate top-level `...`.
            i32         pack_tidx = -1;
            bool        is_fwd    = false;
            bool        is_const  = false;
            std::size_t ell_idx   = ps.size();
            {
                u32 ad = 0u, bd = 0u;
                for (std::size_t k = 0u; k < ps.size(); ++k) {
                    const token_t& t = ps[k];
                    if (is_open_bracket(t.kind)) ++bd;
                    else if (is_close_bracket(t.kind) && bd > 0u) --bd;
                    else if (bd == 0u && t.kind == tok_kind_t::less) ++ad;
                    else if (bd == 0u && t.kind == tok_kind_t::greater && ad > 0u) --ad;
                    else if (bd == 0u && t.kind == tok_kind_t::greater_greater && ad > 0u)
                        ad = ad >= 2u ? ad - 2u : 0u;
                    else if (bd == 0u && ad == 0u && t.kind == tok_kind_t::ellipsis && ell_idx == ps.size())
                        ell_idx = k;
                    if (t.kind == tok_kind_t::amp_amp) is_fwd = true;
                    if (t.kind == tok_kind_t::ident && t.sym == sym_kw_const) is_const = true;
                    if (t.kind == tok_kind_t::ident) {
                        i32 ti = find_tp(t.sym);
                        if (ti >= 0 && tmpl->params[ti].is_pack)
                            pack_tidx = ti;
                    }
                }
            }
            if (pack_tidx >= 0 && !bound[pack_tidx]) {
                // Check if the pack pattern before `...` is structured (e.g. `mp_identity<W>*...`,
                // `const Foo<W>&...`) vs a bare pack (`W...`, `W&&...`, `const W&...`).
                std::span<const token_t> pat_pre = ps.subspan(0u, ell_idx);
                bool                     is_structured = false;
                for (const token_t& t : pat_pre) {
                    if (t.kind == tok_kind_t::less || t.kind == tok_kind_t::star || t.kind == tok_kind_t::colon_colon) {
                        is_structured = true;
                        break;
                    }
                }
                std::vector<template_arg_t> pk_elems;
                if (is_structured) {
                    // Strip trailing `&` / `&&` and cv qualifiers from pattern before matching.
                    std::size_t plo = 0u, phi = pat_pre.size();
                    bool        pat_ref = false;
                    if (phi > plo && (pat_pre[phi - 1u].kind == tok_kind_t::amp || pat_pre[phi - 1u].kind == tok_kind_t::amp_amp)) {
                        pat_ref = true;
                        --phi;
                    }
                    template_param_t single_p = tmpl->params[pack_tidx];
                    single_p.is_pack          = false;
                    while (ai < call_args.size()) {
                        const expr_t* ca = call_args[ai++];
                        type_t*       at = ca->type->non_ref();
                        if (!pat_ref)
                            at = m_sema.types().decay(at);
                        template_arg_t conc{tmpl_arg_kind_t::type_arg, false, at, 0, nullptr, nullptr, 0};
                        template_arg_t sded[1]{};
                        u8             sbnd[1]{0u};
                        u32            sscore = 0u;
                        if (!match_spec_pattern(pat_pre.subspan(plo, phi - plo), conc,
                                                std::span<const template_param_t>(&single_p, 1u),
                                                std::span<template_arg_t>(sded, 1u),
                                                std::span<u8>(sbnd, 1u),
                                                m_sema, sscore, {}, true)
                            || !sbnd[0]) {
                            return false;
                        }
                        pk_elems.push_back(sded[0]);
                    }
                } else {
                    while (ai < call_args.size()) {
                        const expr_t* ca = call_args[ai++];
                        type_t*       at = ca->type->non_ref();
                        type_t*       dt = (is_fwd && !is_const)
                                               ? (ca->is_lvalue() ? m_sema.types().lref_of(at) : at)
                                               : m_sema.types().decay(at);
                        pk_elems.push_back(template_arg_t{tmpl_arg_kind_t::type_arg, false, dt, 0, nullptr, nullptr, 0});
                    }
                }
                template_arg_t pk;
                pk.kind       = tmpl_arg_kind_t::pack_arg;
                pk.pack_count = static_cast<u32>(pk_elems.size());
                if (!pk_elems.empty()) {
                    auto* arr = m_sema.tu().sema_arena.alloc_array<template_arg_t>(pk_elems.size());
                    std::memcpy(arr, pk_elems.data(), pk_elems.size() * sizeof(template_arg_t));
                    pk.pack_items = arr;
                }
                deduced[pack_tidx] = pk;
                bound[pack_tidx]   = true;
            } else {
                // Explicitly-bound pack or C-style variadic `...` parameter consumes all remaining args!
                ai = call_args.size();
            }
            break;
        }

        if (ai >= call_args.size()) {
            // Remaining params must have default arguments!
            bool has_def = false;
            for (const token_t& t : ps) {
                if (t.kind == tok_kind_t::eq) {
                    has_def = true;
                    break;
                }
            }
            if (!has_def)
                return false;
            continue;
        }

        if (!deduce_one_param(ps, call_args[ai++]))
            return false;
        if (out_spec_score != nullptr)
            *out_spec_score += 2u;
    }

    if (ai < call_args.size())
        return false; // too many arguments

    // Check that all non-default, non-pack template parameters were deduced (or fill empty pack /
    // mark leading or interior defaulted parameters as `default_arg` so `normalize_template_args`
    // evaluates their defaults without wiping out later deduced packs like `fmt::make_format_args`!).
    for (u32 i = 0; i < tmpl->param_count; ++i) {
        if (!bound[i]) {
            if (tmpl->params[i].is_pack) {
                deduced[i] = template_arg_t{tmpl_arg_kind_t::pack_arg, false, nullptr, 0, nullptr, nullptr, 0};
                bound[i]   = true;
            } else if (tmpl->params[i].has_default) {
                deduced[i] = template_arg_t{tmpl_arg_kind_t::default_arg, false, nullptr, 0, nullptr, nullptr, 0};
            } else {
                return false;
            }
        }
    }
    while (!deduced.empty() && deduced.back().kind == tmpl_arg_kind_t::default_arg)
        deduced.pop_back();

    out_args.assign(deduced.begin(), deduced.end());

    return true;
}

decl_t* parser_t::resolve_func_template_call(template_decl_t*                tmpl_head,
                                             std::span<const template_arg_t> explicit_args,
                                             std::span<expr_t* const>        call_args,
                                             record_decl_t*                  obj_cls,
                                             type_t*                         obj_ty,
                                             bool                            obj_is_lval,
                                             span_t                          sp,
                                             std::vector<decl_t*>*           out_extra_cands,
                                             std::span<decl_t* const>        competing_nt,
                                             bool                            sig_only) {
    (void)obj_cls;
    struct inst_cand_t {
        decl_t*                     sig_fn = nullptr;
        template_decl_t*            tmpl   = nullptr;
        std::vector<template_arg_t> deduced;
        constraint_dnf_t            dnf;
        bool                        has_constraints = false;
        u32                         deduce_spec     = 0u;
    };

    std::vector<inst_cand_t> cands;

    for (template_decl_t* t = tmpl_head; t != nullptr; t = t->next_overload) {
        if (t->kind != tmpl_kind_t::func_tmpl)
            continue;

        // For C++23 `deducing this` member function templates, prepend object expression if applicable.
        std::vector<template_arg_t> deduced;
        u32                         deduce_spec = 0u;
        if (!deduce_template_args_from_call(t, explicit_args, call_args, deduced, &deduce_spec))
            continue;

        // SFINAE via RAII UndoLog: validate signature + constraints speculatively (ISO C++ [temp.deduct])!
        // Keep the arena-allocated signature decl for overload resolution; defer body instantiation to the winner!
        decl_t* sig_fn    = nullptr;
        bool    sfinae_ok = false;
        {
            u64             saved_ep  = m_sema.persist_epoch();
            arena_t::mark_t sema_mark = m_sema.tu().sema_arena.mark();
            arena_t::mark_t ast_mark  = m_sema.tu().ast_arena.mark();
            auto tx        = m_sema.undo().begin();
            bool prev_spec = m_sema.speculating();
            bool prev_serr = m_sema.spec_had_error();
            m_sema.set_speculating(true);
            m_sema.clear_spec_error();

            sig_fn    = instantiate_func_template(t, deduced, sp, true);
            sfinae_ok = (sig_fn != nullptr && !m_sema.spec_had_error());

            m_sema.set_speculating(prev_spec);
            if (!prev_serr)
                m_sema.clear_spec_error();
            tx.rollback();
            if (!sfinae_ok) {
                m_sema.recycle_transient_decl(sig_fn);
                if (m_sema.persist_epoch() == saved_ep) {
                    m_sema.tu().sema_arena.rewind(sema_mark);
                    m_sema.tu().ast_arena.rewind(ast_mark);
                }
            }
            // tx rolls back any scope/name mutations automatically; surviving sig_fn->type lives in arena!
        }

        if (!sfinae_ok)
            continue;

        inst_cand_t ic;
        ic.sig_fn      = sig_fn;
        ic.tmpl        = t;
        ic.deduced     = std::move(deduced);
        ic.deduce_spec = deduce_spec;
        if (t->requires_end > t->requires_start && t->tok_base != nullptr) {
            ic.has_constraints = true;
        } else if (t->tok_base != nullptr) {
            for (u32 pi = 0; pi < t->param_count; ++pi) {
                if (t->params[pi].has_constraint) {
                    ic.has_constraints = true;
                    break;
                }
            }
        }
        cands.push_back(std::move(ic));
    }

    if (cands.empty())
        return nullptr;

    // Deduplicate forward-declaration + definition redeclarations of the exact same function template
    // (e.g. `libc++`'s forward decl of `std::__copy` followed by its later definition!).
    if (cands.size() > 1u) {
        auto tmpl_has_body = [&](const template_decl_t* t) -> bool {
            if (t == nullptr)
                return false;
            const frozen_tmpl_ext_t* fd = m_sema.lookup_frozen_tmpl_def(t);
            const token_t*           tb = fd ? fd->tok_base : t->tok_base;
            u32                      lo = fd ? fd->decl_tok_start : t->decl_tok_start;
            u32                      hi = fd ? fd->decl_tok_end : t->decl_tok_end;
            if (tb == nullptr || hi <= lo)
                return false;
            return tb[hi - 1u].kind == tok_kind_t::r_brace;
        };
        std::vector<inst_cand_t> uniq;
        uniq.reserve(cands.size());
        for (auto& ic : cands) {
            bool merged = false;
            for (auto& u : uniq) {
                if (u.sig_fn != nullptr && ic.sig_fn != nullptr
                    && m_sema.types().same_type(u.sig_fn->type, ic.sig_fn->type, true)) {
                    // Prefer strictly more specialized pattern (`in_place_index_t<0>` > `in_place_index_t<_Ip>`),
                    // or on equal specificity prefer the definition over a forward declaration!
                    if (ic.deduce_spec > u.deduce_spec
                        || (ic.deduce_spec == u.deduce_spec && !tmpl_has_body(u.tmpl) && tmpl_has_body(ic.tmpl))) {
                        m_sema.recycle_transient_decl(u.sig_fn);
                        u = std::move(ic);
                    } else {
                        m_sema.recycle_transient_decl(ic.sig_fn);
                    }
                    merged = true;
                    break;
                }
            }
            if (!merged)
                uniq.push_back(std::move(ic));
        }
        cands = std::move(uniq);
    }

    // Pick the winning candidate using signatures BEFORE instantiating any function body!
    std::size_t winner_idx = cands.size();
    if (cands.size() == 1u) {
        if (out_extra_cands != nullptr) {
            // Only instantiate body if this template candidate is actually viable for the call arguments.
            decl_t*        one[1] = {cands[0].sig_fn};
            overload_res_t r      = m_sema.resolve_overload(one, call_args, obj_ty, obj_is_lval);
            if (r.best != nullptr)
                winner_idx = 0u;
        } else {
            winner_idx = 0u;
        }
    } else {
        std::vector<decl_t*> fns;
        fns.reserve(cands.size());
        for (const auto& ic : cands)
            fns.push_back(ic.sig_fn);

        overload_res_t r = m_sema.resolve_overload(fns, call_args, obj_ty, obj_is_lval);
        if (r.best != nullptr) {
            for (std::size_t i = 0; i < cands.size(); ++i) {
                if (cands[i].sig_fn == r.best) {
                    winner_idx = i;
                    break;
                }
            }
        } else if (r.ambiguous) {
            // Compute normalized constraint DNFs lazily — only needed when overload resolution ties!
            for (auto& ic : cands) {
                const template_decl_t* t = ic.tmpl;
                if (!ic.has_constraints || t == nullptr || t->tok_base == nullptr)
                    continue;
                if (t->requires_end > t->requires_start) {
                    ic.dnf = normalize_constraint(
                        std::span<const token_t>(t->tok_base + t->requires_start,
                                                 t->requires_end - t->requires_start),
                        m_sema);
                }
                for (u32 pi = 0; pi < t->param_count; ++pi) {
                    if (t->params[pi].has_constraint) {
                        constraint_dnf_t pd = normalize_constraint(
                            std::span<const token_t>(t->tok_base + t->params[pi].constraint_tok_start,
                                                     t->params[pi].constraint_tok_end - t->params[pi].constraint_tok_start),
                            m_sema);
                        if (ic.dnf.clauses.empty()) {
                            ic.dnf = std::move(pd);
                        } else {
                            for (auto& cl : ic.dnf.clauses) {
                                if (!pd.clauses.empty()) {
                                    cl.atoms.insert(cl.atoms.end(), pd.clauses[0].atoms.begin(),
                                                    pd.clauses[0].atoms.end());
                                }
                            }
                        }
                    }
                }
            }
            // Tie-break by C++20 constraint subsumption!
            std::size_t best_idx = 0u;
            for (std::size_t i = 1u; i < cands.size(); ++i) {
                bool i_sub_b = constraint_subsumes(cands[i].dnf, cands[best_idx].dnf);
                bool b_sub_i = constraint_subsumes(cands[best_idx].dnf, cands[i].dnf);
                if (i_sub_b && !b_sub_i)
                    best_idx = i;
            }
            bool unique_best = true;
            for (std::size_t i = 0u; i < cands.size(); ++i) {
                if (i == best_idx)
                    continue;
                if (!constraint_subsumes(cands[best_idx].dnf, cands[i].dnf)
                    || constraint_subsumes(cands[i].dnf, cands[best_idx].dnf)) {
                    unique_best = false;
                    break;
                }
            }
            if (unique_best) {
                winner_idx = best_idx;
            } else {
                // ISO C++ [temp.func.order] partial-ordering specificity tie-breaker:
                // prefer more specialized parameter patterns (`T*` > `Iter`, `Cls<T>` > `T`,
                // repeated `T*, T*` > `Iter, Sent`, SFINAE-constrained > unconstrained).
                auto func_tmpl_spec_score = [&](const inst_cand_t& ic) -> u32 {
                    const template_decl_t* t = ic.tmpl;
                    if (t == nullptr || t->tok_base == nullptr || t->decl_tok_end <= t->decl_tok_start)
                        return 0u;
                    u32  score    = ic.deduce_spec * 6u;
                    bool has_pack = false;
                    for (u32 pi = 0; pi < t->param_count; ++pi) {
                        if (t->params[pi].is_pack)
                            has_pack = true;
                        if (t->params[pi].kind == tmpl_param_kind_t::nontype_param && t->params[pi].has_default
                            && t->params[pi].type_tok_end > t->params[pi].type_tok_start + 1u) {
                            score += 4u;
                        }
                    }
                    // When comparing variadic vs variadic (`(_Fp&&, _Args&&...)` > `(_Args&&...)`), reward fixed
                    // params before the pack; otherwise fewer free template params (`in_place_index_t<0>` > `<I>`) wins!
                    if (has_pack) {
                        for (u32 pi = 0; pi < t->param_count; ++pi) {
                            if (!t->params[pi].is_pack)
                                score += 3u;
                        }
                    } else {
                        score += 12u;
                        if (t->param_count < 8u)
                            score += (8u - t->param_count) * 2u;
                    }
                    std::span<const token_t> dtoks(t->tok_base + t->decl_tok_start,
                                                   t->decl_tok_end - t->decl_tok_start);
                    std::size_t lp = dtoks.size();
                    std::size_t rp = dtoks.size();
                    for (std::size_t i = 0; i < dtoks.size(); ++i) {
                        if (dtoks[i].kind == tok_kind_t::l_bracket) {
                            i = find_matching_close(dtoks, i);
                            continue;
                        }
                        if (dtoks[i].kind == tok_kind_t::l_paren) {
                            if (i > 0u && dtoks[i - 1u].kind == tok_kind_t::ident) {
                                sym_id_t ps = dtoks[i - 1u].sym;
                                if (ps == m_syms.s___attribute || ps == m_syms.s___attribute__
                                    || ps == sym_kw_decltype || ps == sym_kw_alignas || ps == sym_kw_requires
                                    || ps == sym_kw_noexcept || ps == sym_kw_explicit || ps == sym_kw_operator) {
                                    i = find_matching_close(dtoks, i);
                                    continue;
                                }
                            }
                            lp = i;
                            rp = find_matching_close(dtoks, i);
                            break;
                        }
                    }
                    if (lp < rp && rp < dtoks.size()) {
                        std::unordered_set<sym_id_t> seen_tp;
                        for (std::size_t k = lp + 1u; k < rp; ++k) {
                            tok_kind_t tk = dtoks[k].kind;
                            if (tk == tok_kind_t::star) score += 4u;
                            else if (tk == tok_kind_t::less) score += 3u;
                            else if (tk == tok_kind_t::ident && dtoks[k].sym == sym_kw_const) score += 1u;
                            else if (tk == tok_kind_t::ident) {
                                for (u32 pi = 0; pi < t->param_count; ++pi) {
                                    if (t->params[pi].name == dtoks[k].sym) {
                                        if (!seen_tp.insert(dtoks[k].sym).second)
                                            score += 3u; // repeated param e.g. `(_Tp*, _Tp*)` > `(_Iter, _Sent)`
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    return score;
                };

                u32         top_score  = 0u;
                std::size_t top_idx    = 0u;
                bool        tied_top   = false;
                for (std::size_t i = 0; i < cands.size(); ++i) {
                    u32 sc = func_tmpl_spec_score(cands[i]);
                    if (i == 0u || sc > top_score) {
                        top_score = sc;
                        top_idx   = i;
                        tied_top  = false;
                    } else if (sc == top_score) {
                        tied_top = true;
                    }
                }
                if (!tied_top)
                    winner_idx = top_idx;
            }
        }
    }

    if (winner_idx >= cands.size()) {
        for (const auto& ic : cands)
            m_sema.recycle_transient_decl(ic.sig_fn);
        return nullptr;
    }

    auto promote_winner_sig = [&](const inst_cand_t& w, bool attach_ti) -> decl_t* {
        decl_t* pfn = m_sema.make_decl(decl_kind_t::func_decl, w.sig_fn->name, w.sig_fn->span, w.sig_fn->type);
        *pfn        = *w.sig_fn;
        pfn->cxx_flags &= ~df_transient_tparam;
        if (attach_ti && pfn->tmpl_info == nullptr && w.tmpl != nullptr) {
            auto* ti      = m_sema.tu().sema_arena.make<template_inst_info_t>();
            ti->primary   = w.tmpl;
            ti->arg_count = static_cast<u32>(w.deduced.size());
            if (!w.deduced.empty()) {
                ti->args = m_sema.tu().sema_arena.alloc_array<template_arg_t>(w.deduced.size());
                std::memcpy(ti->args, w.deduced.data(), w.deduced.size() * sizeof(template_arg_t));
            }
            pfn->tmpl_info = ti;
        }
        return pfn;
    };

    if (sig_only && cands[winner_idx].sig_fn != nullptr) {
        decl_t* res_fn = promote_winner_sig(cands[winner_idx], m_sema.in_unevaluated());
        for (const auto& ic : cands)
            m_sema.recycle_transient_decl(ic.sig_fn);
        if (out_extra_cands != nullptr)
            out_extra_cands->push_back(res_fn);
        return res_fn;
    }

    // In unevaluated contexts (`decltype`, `sizeof`, `noexcept`, `requires`), ISO C++ [temp.inst]/4
    // forbids odr-use body instantiation EXCEPT when return type deduction (`auto` / `decltype(auto)`)
    // or `constexpr`/`consteval` evaluation (e.g. `enable_if` / SFINAE helpers) requires it!
    if (m_sema.in_unevaluated() && cands[winner_idx].sig_fn != nullptr
        && !cands[winner_idx].sig_fn->is_constexpr()
        && (cands[winner_idx].sig_fn->cxx_flags & df_consteval) == 0
        && !cands[winner_idx].sig_fn->type->fn.ret->contains_auto()) {
        decl_t* res_fn = promote_winner_sig(cands[winner_idx], true);
        for (const auto& ic : cands)
            m_sema.recycle_transient_decl(ic.sig_fn);
        if (out_extra_cands != nullptr)
            out_extra_cands->push_back(res_fn);
        return res_fn;
    }

    // ISO C++ [temp.inst] + [over.match.best]: if competing non-template candidates exist,
    // resolve against the winning template signature BEFORE instantiating its body! If a
    // non-template wins or ties, skip template body instantiation completely.
    if (!competing_nt.empty() && cands[winner_idx].sig_fn != nullptr) {
        std::vector<decl_t*> combined(competing_nt.begin(), competing_nt.end());
        combined.push_back(cands[winner_idx].sig_fn);
        overload_res_t cr = m_sema.resolve_overload(combined, call_args, obj_ty, obj_is_lval);
        bool           nt_beats_tmpl = false;
        if (cr.best != nullptr && cr.best != cands[winner_idx].sig_fn) {
            nt_beats_tmpl = true;
        } else if (cr.ambiguous) {
            overload_res_t ntr = m_sema.resolve_overload(competing_nt, call_args, obj_ty, obj_is_lval);
            if (ntr.best != nullptr)
                nt_beats_tmpl = true;
        }
        if (nt_beats_tmpl) {
            for (const auto& ic : cands)
                m_sema.recycle_transient_decl(ic.sig_fn);
            return nullptr;
        }
    }

    // Recycle all temporary SFINAE signature decls before instantiating the winning body!
    template_decl_t*            win_tmpl = cands[winner_idx].tmpl;
    std::vector<template_arg_t> win_args = std::move(cands[winner_idx].deduced);
    for (const auto& ic : cands)
        m_sema.recycle_transient_decl(ic.sig_fn);

    // Now instantiate the full body of ONLY the winning overload!
    decl_t* win_fn = instantiate_func_template(win_tmpl, win_args, sp, false);
    if (win_fn != nullptr && out_extra_cands != nullptr)
        out_extra_cands->push_back(win_fn);

    return win_fn;
}

decl_t* parser_t::resolve_conv_op_template(record_decl_t* src_rec, type_t* dst_ty, span_t sp) {
    if (src_rec == nullptr || dst_ty == nullptr || dst_ty->is_error())
        return nullptr;

    sym_id_t         csym = m_syms.s_operator_conv;
    template_decl_t* head = m_sema.lookup_template_in_record(src_rec, csym);
    if (head == nullptr)
        return nullptr;

    type_t* dst_u = dst_ty->non_ref()->unq;
    for (template_decl_t* t = head; t != nullptr; t = t->next_overload) {
        if (t->kind != tmpl_kind_t::func_tmpl || t->op_kind != cxx_op_t::conv
            || t->tok_base == nullptr || t->decl_tok_end <= t->decl_tok_start) {
            continue;
        }
        std::span<const token_t> dtoks(t->tok_base + t->decl_tok_start, t->decl_tok_end - t->decl_tok_start);
        std::size_t              op_pos = dtoks.size();
        for (std::size_t i = 0; i < dtoks.size(); ++i) {
            if (dtoks[i].kind == tok_kind_t::ident && dtoks[i].sym == sym_kw_operator) {
                op_pos = i;
                break;
            }
        }
        if (op_pos + 1u >= dtoks.size())
            continue;
        std::size_t lp = op_pos + 1u;
        while (lp < dtoks.size() && dtoks[lp].kind != tok_kind_t::l_paren)
            ++lp;
        if (lp <= op_pos + 1u || lp >= dtoks.size())
            continue;

        std::span<const token_t>       pat = dtoks.subspan(op_pos + 1u, lp - (op_pos + 1u));
        small_vec_t<template_arg_t, 8> deduced_sv;
        small_vec_t<u8, 8>             bound;
        deduced_sv.resize(t->param_count, template_arg_t{});
        bound.resize(t->param_count, 0u);
        u32                            spec_score = 0u;
        template_arg_t                 target_arg{tmpl_arg_kind_t::type_arg, false, dst_u, 0, nullptr, nullptr, 0};

        ns_decl_t* saved_ns = m_sema.current_ns();
        if (t->parent_ns != nullptr)
            m_sema.set_current_ns(t->parent_ns);
        auto saved_cls = m_sema.swap_class_stack(src_rec);
        bool matched   = match_spec_pattern(pat, target_arg,
                                            std::span<const template_param_t>(t->params, t->param_count),
                                            std::span<template_arg_t>(deduced_sv.data(), deduced_sv.size()),
                                            std::span<u8>(bound.data(), bound.size()),
                                            m_sema, spec_score, {}, true);
        m_sema.restore_class_stack(std::move(saved_cls));
        m_sema.set_current_ns(saved_ns);

        if (!matched)
            continue;
        bool all_bound = true;
        for (u32 pi = 0; pi < t->param_count; ++pi) {
            if (!bound[pi] && !t->params[pi].has_default) {
                all_bound = false;
                break;
            }
        }
        if (!all_bound)
            continue;

        std::vector<template_arg_t> deduced(deduced_sv.begin(), deduced_sv.end());

        bool prev_spec = m_sema.speculating();
        bool prev_serr = m_sema.spec_had_error();
        m_sema.set_speculating(true);
        m_sema.clear_spec_error();
        decl_t* sig_fn = instantiate_func_template(t, deduced, sp, true);
        bool    ok     = (sig_fn != nullptr && !m_sema.spec_had_error() && !sig_fn->is_deleted()
                          && (sig_fn->cxx_flags & df_explicit) == 0
                          && sig_fn->type != nullptr && sig_fn->type->is_func()
                          && sig_fn->type->fn.ret != nullptr
                          && m_sema.types().same_type(sig_fn->type->fn.ret->non_ref()->unq, dst_u, true));
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        if (sig_fn != nullptr)
            m_sema.recycle_transient_decl(sig_fn);
        if (ok) {
            if (decl_t* fn = instantiate_func_template(t, deduced, sp, false))
                return fn;
        }
    }

    return nullptr;
}

// ============================================================================
// CTAD — Class Template Argument Deduction (explicit guides + implicit ctors)
// ============================================================================

type_t* parser_t::deduce_class_template_ctad(template_decl_t*         tmpl,
                                             std::span<expr_t* const> args,
                                             span_t                   sp,
                                             bool                     is_braced) {
    if (tmpl == nullptr || tmpl->kind != tmpl_kind_t::class_tmpl)
        return m_sema.types().error_ty();

    // 1. Check explicit deduction guides first (`template <...> Foo(Args...) -> Foo<Out...>;`).
    // ISO C++ [over.match.class.deduct]/1: each guide acts as a function template whose template
    // defaults, constraints, and parameter types must all succeed for `args` under SFINAE.
    template_decl_t* g_lists[2] = {m_sema.tmpl_local_guides(tmpl), m_sema.tmpl_frozen_guides(tmpl)};
    for (int gi = 0; gi < 2; ++gi)
    for (template_decl_t* g = g_lists[gi]; g != nullptr; g = g->next_overload) {
        std::vector<template_arg_t> deduced;
        if (!deduce_template_args_from_call(g, {}, args, deduced))
            continue;

        // Find `-> Name<...>` in guide tokens.
        std::span<const token_t> gtoks(g->tok_base + g->decl_tok_start, g->decl_tok_end - g->decl_tok_start);
        std::size_t              arrow_idx = gtoks.size();
        for (std::size_t i = 0; i < gtoks.size(); ++i) {
            if (gtoks[i].kind == tok_kind_t::arrow && i + 1u < gtoks.size()) {
                arrow_idx = i;
                break;
            }
        }
        if (arrow_idx >= gtoks.size())
            continue;

        bool prev_spec = m_sema.speculating();
        bool prev_serr = m_sema.spec_had_error();
        m_sema.set_speculating(true);
        m_sema.clear_spec_error();

        ns_decl_t* saved_ns = m_sema.current_ns();
        if (g->parent_ns != nullptr)
            m_sema.set_current_ns(g->parent_ns);

        // Normalize defaulted template parameters (including SFINAE `enable_if_t<...>` defaults).
        std::vector<template_arg_t> gargs;
        bool                        guide_ok = normalize_template_args(*this, m_sema, g, deduced, gargs)
                                            && !m_sema.spec_had_error();

        type_t* rty = nullptr;
        if (guide_ok) {
            m_sema.push_scope();
            std::vector<std::pair<sym_id_t, template_arg_t>> synth;
            std::vector<token_t> exp_all = expand_template_packs(
                gtoks,
                std::span<const template_param_t>(g->params, g->param_count),
                gargs, m_sema, synth);
            exp_all.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
            relink_brackets(exp_all);
            bind_template_params(m_sema, std::span<const template_param_t>(g->params, g->param_count), gargs, synth);

            // Check guide template parameter constraints (`ranges::input_range _Range`, etc.) & `requires`.
            guide_ok = check_param_constraints(
                g->tok_base, std::span<const template_param_t>(g->params, g->param_count), gargs, sp);
            if (guide_ok && g->requires_end > g->requires_start) {
                std::span<const token_t> raw_req(g->tok_base + g->requires_start,
                                                 g->requires_end - g->requires_start);
                std::vector<std::pair<sym_id_t, template_arg_t>> req_synth;
                std::vector<token_t> req_exp = expand_template_packs(
                    raw_req, std::span<const template_param_t>(g->params, g->param_count), gargs, m_sema, req_synth);
                if (!req_synth.empty())
                    bind_template_params(m_sema, {}, {}, req_synth, true);
                relink_brackets(req_exp);
                guide_ok = evaluate_requires_clause(req_exp.data(), static_cast<u32>(req_exp.size()),
                                                    0u, static_cast<u32>(req_exp.size()));
            }

            // Validate guide parameter list against `args` (rejects `vector(from_range_t, ...)` for `(it, it)`!).
            if (guide_ok && !m_sema.spec_had_error()) {
                parser_t sub(exp_all, m_sema);
                m_sema.set_active_parser(&sub);
                // Skip optional `explicit` and guide class name to reach `(` of parameter list.
                while (!sub.at_eof() && sub.kind() != tok_kind_t::l_paren && sub.kind() != tok_kind_t::arrow)
                    sub.advance();
                if (sub.kind() == tok_kind_t::l_paren) {
                    declarator_res_t gd = sub.parse_declarator(m_sema.types().void_ty(), true);
                    if (!m_sema.spec_had_error() && gd.type != nullptr && gd.type->is_func()) {
                        decl_t* gfn = m_sema.make_transient_decl(decl_kind_t::func_decl, g->name, sp, gd.type);
                        if (!gd.fn_params.empty()) {
                            gfn->fn.default_args = m_sema.tu().sema_arena.alloc_array<expr_t*>(gd.fn_params.size());
                            for (std::size_t pi = 0; pi < gd.fn_params.size(); ++pi)
                                gfn->fn.default_args[pi] = gd.fn_params[pi].default_arg;
                        }
                        decl_t*        one[1] = {gfn};
                        overload_res_t gr     = m_sema.resolve_overload(one, args);
                        if (gr.best == nullptr)
                            guide_ok = false;
                        else if (gd.type->fn.ret != nullptr && !gd.type->fn.ret->is_void())
                            rty = gd.type->fn.ret;
                    } else {
                        guide_ok = false;
                    }
                }
                if (guide_ok && rty == nullptr && !m_sema.spec_had_error()) {
                    while (!sub.at_eof() && sub.kind() != tok_kind_t::arrow)
                        sub.advance();
                    if (sub.match(tok_kind_t::arrow))
                        rty = sub.parse_type_name();
                }
                m_sema.set_active_parser(this);
            }
            m_sema.pop_scope();
        }

        m_sema.set_current_ns(saved_ns);
        bool had_err = m_sema.spec_had_error();
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();

        if (guide_ok && !had_err && rty != nullptr && !rty->is_error())
            return rty;
    }

    // 2. Implicit CTAD from constructors inside class template body!
    if (tmpl->tok_base != nullptr && tmpl->decl_tok_end > tmpl->decl_tok_start) {
        std::span<const token_t> body(tmpl->tok_base + tmpl->decl_tok_start,
                                      tmpl->decl_tok_end - tmpl->decl_tok_start);
        // Find opening `{` of class body and scan top-level constructors `ClsName(...)`.
        std::size_t lb = 0u;
        while (lb < body.size() && body[lb].kind != tok_kind_t::l_brace)
            ++lb;
        if (lb < body.size()) {
            // Collect simple member type aliases `using value_type = _Tp;` / `typedef _Tp value_type;`
            // so implicit CTAD handles constructors written in terms of member aliases (e.g. `vector(initializer_list<value_type>)`).
            std::unordered_map<sym_id_t, sym_id_t> alias_to_tparam;
            auto is_tparam = [&](sym_id_t s) -> bool {
                for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
                    if (tmpl->params[pi].name == s)
                        return true;
                }
                return false;
            };
            {
                u32 adep = 0u;
                for (std::size_t i = lb + 1u; i + 3u < body.size(); ++i) {
                    if (body[i].kind == tok_kind_t::l_brace) { ++adep; continue; }
                    if (body[i].kind == tok_kind_t::r_brace) { if (adep == 0u) break; --adep; continue; }
                    if (adep != 0u)
                        continue;
                    if (body[i].kind == tok_kind_t::ident && body[i].sym == sym_kw_using
                        && i + 4u < body.size() && body[i + 1u].kind == tok_kind_t::ident
                        && body[i + 2u].kind == tok_kind_t::eq && body[i + 3u].kind == tok_kind_t::ident
                        && body[i + 4u].kind == tok_kind_t::semi && is_tparam(body[i + 3u].sym)) {
                        alias_to_tparam[body[i + 1u].sym] = body[i + 3u].sym;
                    } else if (body[i].kind == tok_kind_t::ident && body[i].sym == sym_kw_typedef
                               && body[i + 1u].kind == tok_kind_t::ident && body[i + 2u].kind == tok_kind_t::ident
                               && body[i + 3u].kind == tok_kind_t::semi && is_tparam(body[i + 1u].sym)) {
                        alias_to_tparam[body[i + 2u].sym] = body[i + 1u].sym;
                    }
                }
            }
            u32 depth = 0u;
            for (std::size_t i = lb + 1u; i + 1u < body.size(); ++i) {
                if (body[i].kind == tok_kind_t::l_brace) { ++depth; continue; }
                if (body[i].kind == tok_kind_t::r_brace) { if (depth == 0u) break; --depth; continue; }
                if (depth == 0u && body[i].kind == tok_kind_t::ident && body[i].sym == tmpl->name
                    && body[i + 1u].kind == tok_kind_t::l_paren) {
                    std::size_t close = find_matching_close(body, i + 1u);
                    if (close < body.size()) {
                        template_decl_t      synth_ctor = *tmpl;
                        synth_ctor.kind                 = tmpl_kind_t::func_tmpl;
                        std::vector<token_t> rewritten;
                        if (!alias_to_tparam.empty()) {
                            rewritten.assign(body.begin() + static_cast<std::ptrdiff_t>(i),
                                             body.begin() + static_cast<std::ptrdiff_t>(close + 1u));
                            for (token_t& tk : rewritten) {
                                if (tk.kind == tok_kind_t::ident) {
                                    if (auto it = alias_to_tparam.find(tk.sym); it != alias_to_tparam.end())
                                        tk.sym = it->second;
                                }
                            }
                            synth_ctor.tok_base       = rewritten.data();
                            synth_ctor.tok_len        = static_cast<u32>(rewritten.size());
                            synth_ctor.decl_tok_start = 0u;
                            synth_ctor.decl_tok_end   = static_cast<u32>(rewritten.size());
                        } else {
                            synth_ctor.decl_tok_start = tmpl->decl_tok_start + static_cast<u32>(i);
                            synth_ctor.decl_tok_end   = tmpl->decl_tok_start + static_cast<u32>(close + 1u);
                        }
                        std::vector<template_arg_t> deduced;
                        if (deduce_template_args_from_call(&synth_ctor, {}, args, deduced))
                            return instantiate_class_or_alias(tmpl, deduced, sp);
                        if (is_braced && !args.empty()) {
                            expr_t* il = m_sema.make_expr(expr_kind_t::init_list, sp, m_sema.types().void_ty());
                            il->aux    = static_cast<u32>(args.size());
                            il->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(args.size());
                            std::memcpy(il->init_list.items, args.data(), args.size() * sizeof(expr_t*));
                            expr_t* one[1] = {il};
                            deduced.clear();
                            if (deduce_template_args_from_call(&synth_ctor, {}, one, deduced))
                                return instantiate_class_or_alias(tmpl, deduced, sp);
                        }
                    }
                }
            }
        }

        // 3. C++20 aggregate CTAD (when no user constructors match and field types match template params!).
        if (args.size() >= tmpl->param_count) {
            std::vector<template_arg_t> agg_args;
            for (u32 pi = 0; pi < tmpl->param_count; ++pi) {
                if (tmpl->params[pi].kind == tmpl_param_kind_t::type_param && pi < args.size()) {
                    agg_args.push_back(template_arg_t{tmpl_arg_kind_t::type_arg, false,
                                                      m_sema.types().decay(args[pi]->type), 0, nullptr, nullptr, 0});
                }
            }
            if (agg_args.size() == tmpl->param_count)
                return instantiate_class_or_alias(tmpl, agg_args, sp);
        }
    }

    m_sema.error(sp, "cannot deduce class template arguments for '"
                         + std::string(m_sema.interner().view(tmpl->name)) + "'");

    return m_sema.types().error_ty();
}

} // namespace xf
