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

namespace xf {

namespace {

u64 hash_single_arg(const template_arg_t& a) noexcept {
    u64 h = hash_u64(static_cast<u64>(a.kind) + 1u);
    switch (a.kind) {
    case tmpl_arg_kind_t::type_arg:
        h ^= hash_u64(reinterpret_cast<u64>(a.type));
        break;
    case tmpl_arg_kind_t::value_arg:
        h ^= hash_u64(static_cast<u64>(a.ival)) ^ hash_u64(reinterpret_cast<u64>(a.type) + 17u);
        break;
    case tmpl_arg_kind_t::template_arg:
        h ^= hash_u64(reinterpret_cast<u64>(a.tmpl) + 31u);
        break;
    case tmpl_arg_kind_t::pack_arg:
        h ^= hash_u64(a.pack_count + 97u);
        for (u32 i = 0; i < a.pack_count; ++i)
            h = hash_u64(h ^ hash_single_arg(a.pack_items[i]));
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
    u32        depth = 1u;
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

bool same_template_arg(const type_system_t& ts, const template_arg_t& a, const template_arg_t& b) noexcept {
    if (a.kind != b.kind)
        return false;
    switch (a.kind) {
    case tmpl_arg_kind_t::type_arg:
        return ts.same_type(a.type, b.type, false);
    case tmpl_arg_kind_t::value_arg:
        return a.ival == b.ival && (a.type == nullptr || b.type == nullptr || ts.same_type(a.type, b.type, true));
    case tmpl_arg_kind_t::template_arg:
        return a.tmpl == b.tmpl;
    case tmpl_arg_kind_t::pack_arg:
        if (a.pack_count != b.pack_count)
            return false;
        for (u32 i = 0; i < a.pack_count; ++i) {
            if (!same_template_arg(ts, a.pack_items[i], b.pack_items[i]))
                return false;
        }
        return true;
    }
    return false;
}

bool same_template_args(const type_system_t& ts,
                        std::span<const template_arg_t> a,
                        std::span<const template_arg_t> b) noexcept {
    if (a.size() != b.size())
        return false;
    for (std::size_t i = 0; i < a.size(); ++i) {
        if (!same_template_arg(ts, a[i], b[i]))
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
    interner_t&                               in = sema.interner();
    static u64                                s_pack_uid = 1u;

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
        for (const token_t& t : pat) {
            if (t.kind == tok_kind_t::ident) {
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
        for (const token_t& t : pat) {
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

    auto expand_seq = [&](auto&& self, std::span<const token_t> seq, std::vector<token_t>& dst) -> void {
        for (std::size_t i = 0; i < seq.size(); ++i) {
            const token_t& t = seq[i];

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
            if (t.kind == tok_kind_t::l_paren) {
                std::size_t close = find_matching_close(seq, i);
                if (close < seq.size() && close > i + 2u) {
                    // Find top-level `...` inside this `(...)`.
                    std::size_t ell_pos = close;
                    u32         dep     = 0u;
                    for (std::size_t k = i + 1u; k < close; ++k) {
                        if (is_open_bracket(seq[k].kind)) ++dep;
                        else if (is_close_bracket(seq[k].kind) && dep > 0u) --dep;
                        else if (dep == 0u && seq[k].kind == tok_kind_t::ellipsis) {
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
                                        substitute_elem(expr, static_cast<std::size_t>(k), dst);
                                        dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                    }
                                }
                                dst.push_back(make_punct_tok(tok_kind_t::r_paren, t.offset));
                                i = close;
                                continue;
                            }
                        }

                        // Case B: Unary right fold: `( expr op ... )`
                        if (ell_pos == close - 1u && ell_pos >= i + 3u && is_fold_binop(seq[ell_pos - 1u].kind)) {
                            tok_kind_t               op   = seq[ell_pos - 1u].kind;
                            std::span<const token_t> expr = seq.subspan(i + 1u, ell_pos - 1u - (i + 1u));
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
                                    // Unary right fold: `(e0 op (e1 op (... op e_{n-1})))`
                                    for (i64 k = 0; k < n; ++k) {
                                        if (k > 0) {
                                            dst.push_back(make_punct_tok(op, t.offset));
                                            dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                        }
                                        dst.push_back(make_punct_tok(tok_kind_t::l_paren, t.offset));
                                        substitute_elem(expr, static_cast<std::size_t>(k), dst);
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
                                    substitute_elem(rhs, static_cast<std::size_t>(k), dst);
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
                                    substitute_elem(lhs, static_cast<std::size_t>(k), dst);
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
                    }
                    --pat_start;
                }

                std::vector<token_t> pat(dst.begin() + static_cast<std::ptrdiff_t>(pat_start), dst.end());
                i64                  n = find_pack_len_in(pat);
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
                        for (i64 k = 0; k < n; ++k) {
                            if (k > 0)
                                dst.push_back(make_punct_tok(tok_kind_t::comma, t.offset));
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
                                      sema_t&                  sema,
                                      u32                      depth) {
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
                constraint_dnf_t lhs = normalize_constraint(toks.subspan(0u, i), sema, depth + 1u);
                constraint_dnf_t rhs = normalize_constraint(toks.subspan(i + 1u), sema, depth + 1u);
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
                constraint_dnf_t lhs = normalize_constraint(toks.subspan(0u, i), sema, depth + 1u);
                constraint_dnf_t rhs = normalize_constraint(toks.subspan(i + 1u), sema, depth + 1u);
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

    // Check if this atomic expression is a named concept `Concept<Args...>` — if so, expand recursively!
    if (toks[0].kind == tok_kind_t::ident) {
        if (template_decl_t* cd = sema.lookup_template(toks[0].sym);
            cd != nullptr && cd->kind == tmpl_kind_t::concept_decl
            && cd->tok_base != nullptr && cd->decl_tok_end > cd->decl_tok_start) {
            // Recursively normalize the concept's body (preserving concept identity as an atom too for fast match).
            std::span<const token_t> body(cd->tok_base + cd->decl_tok_start,
                                          cd->decl_tok_end - cd->decl_tok_start);
            constraint_dnf_t         sub = normalize_constraint(body, sema, depth + 1u);
            if (!sub.clauses.empty()) {
                // Also attach the concept's own pointer identity to every clause so identical concepts match directly!
                constraint_atom_t self_atom;
                self_atom.tok_base = toks.data();
                self_atom.identity = hash_u64(reinterpret_cast<u64>(cd));
                for (auto& cl : sub.clauses)
                    cl.atoms.push_back(self_atom);
                return sub;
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
        else if (at_sym(sym_kw_typename) || at_sym(sym_kw_class)) {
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
                    if (angle == 0u && (k == tok_kind_t::comma || k == tok_kind_t::greater
                                        || k == tok_kind_t::greater_greater || k == tok_kind_t::eq)) {
                        break;
                    }
                    advance();
                    end_p = m_pos;
                }

                // Extract parameter name and optional `...` from tail of `[type_tok_start, end_p)`.
                std::size_t ty_end = end_p;
                if (ty_end > tp.type_tok_start && m_toks[ty_end - 1u].kind == tok_kind_t::ident) {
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
        // Check if this argument is a template-template argument (plain template name followed by `,` or `>`).
        {
            parse_tx_t tx(*this);
            qual_scope_t qs;
            bool         has_q = try_parse_qualified_scope(qs);
            if (kind() == tok_kind_t::ident) {
                template_decl_t* td = has_q
                                          ? (qs.rec ? m_sema.lookup_template_in_record(qs.rec, cur().sym)
                                                    : m_sema.lookup_template_in_namespace(qs.ns, cur().sym, true))
                                          : m_sema.lookup_template(cur().sym);
                if (td != nullptr && (td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)
                    && (peek().kind == tok_kind_t::comma || peek().kind == tok_kind_t::greater
                        || peek().kind == tok_kind_t::greater_greater)) {
                    advance();
                    tx.commit();
                    template_arg_t a;
                    a.kind = tmpl_arg_kind_t::template_arg;
                    a.tmpl = td;
                    out_args.push_back(a);
                    if (match(tok_kind_t::comma))
                        continue;
                    expect_template_gt("'>'");
                    break;
                }
            }
        }

        // Try parsing as a type-id first (C++ disambiguation rule: if it can be a type-id, it IS a type-id!).
        bool parsed_type = false;
        {
            parse_tx_t tx(*this);
            bool prev_spec = m_sema.speculating();
            m_sema.set_speculating(true);
            m_sema.clear_spec_error();

            type_t* ty = nullptr;
            bool    starts_type = is_type_spec_start() || kind() == tok_kind_t::colon_colon
                               || at_sym(sym_kw_const) || at_sym(sym_kw_volatile) || at_sym(sym_kw_typename)
                               || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)
                               || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less
                                   && m_sema.is_template_name(cur().sym))
                               || (kind() == tok_kind_t::ident
                                   && classify_builtin_type_xform(m_sema.interner().view(cur().sym)) != builtin_type_xform_t::none);
            if (starts_type)
                ty = parse_type_name();

            bool at_delim = (m_pending_gt > 0u || kind() == tok_kind_t::comma
                             || kind() == tok_kind_t::greater || kind() == tok_kind_t::greater_greater);
            bool had_err  = m_sema.spec_had_error();
            m_sema.set_speculating(prev_spec);

            if (ty != nullptr && !ty->is_error() && !had_err && at_delim) {
                tx.commit();
                template_arg_t a;
                a.kind = tmpl_arg_kind_t::type_arg;
                a.type = ty;
                out_args.push_back(a);
                parsed_type = true;
            }
        }

        if (!parsed_type) {
            expr_t*     e  = parse_assignment_expr();
            const_val_t cv = m_sema.eval_const_int(e);
            template_arg_t a;
            a.kind        = tmpl_arg_kind_t::value_arg;
            a.type        = e != nullptr ? e->type->unq : m_sema.types().int_ty();
            a.ival        = cv.valid ? cv.val : 0;
            a.is_unsigned = cv.is_unsigned;
            out_args.push_back(a);
        }

        if (match(tok_kind_t::comma))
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
                                   std::vector<template_decl_t*>* out_member_tmpls) {
    u32 start_off = cur().offset;
    advance(); // 'template'

    // Explicit instantiation declaration/definition: `template struct Foo<int>;` or `template int f<int>(int);`
    if (kind() != tok_kind_t::less) {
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
        while (at_sym(sym_kw_alignas) || at_sym(m_s_Alignas)) {
            advance();
            if (kind() == tok_kind_t::l_paren)
                skip_balanced();
            skip_attributes();
        }
        sym_id_t tag_name = sym_invalid;
        if (kind() == tok_kind_t::ident && !at_sym(m_s_final)) {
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
        if (at_sym(m_s_final))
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
                template_decl_t* primary = m_sema.lookup_template(tag_name);
                if (primary == nullptr && member_of != nullptr)
                    primary = m_sema.lookup_template_in_record(member_of, tag_name);
                if (primary != nullptr && has_body) {
                    auto* sp           = m_sema.tu().sema_arena.make<template_spec_t>();
                    sp->is_explicit    = params.empty();
                    sp->spec_args_start = spec_args_start;
                    sp->spec_args_end   = spec_args_end;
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
                    sp->next       = primary->specs;
                    primary->specs = sp;
                }
                return;
            }

            // Primary class template (may be forward-declared first, then defined later!).
            template_decl_t* existing = m_sema.lookup_template(tag_name);
            if (existing != nullptr && existing->kind == tmpl_kind_t::class_tmpl
                && existing->parent_ns == m_sema.current_ns() && existing->parent_rec == member_of) {
                if (has_body) {
                    existing->decl_tok_start = static_cast<u32>(save_pos);
                    existing->decl_tok_end   = decl_end;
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
                    gd->next_overload  = target_cls->guides;
                    target_cls->guides = gd;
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
    bool     is_static_mem   = false;
    bool     is_ctor_tmpl    = false;
    cxx_op_t op_kind         = cxx_op_t::none;
    sym_id_t decl_name       = sym_invalid;

    // Detect `friend template ...` or static member flag.
    std::size_t scan = m_pos;
    while (scan < m_toks.size() && m_toks[scan].kind != tok_kind_t::eof) {
        tok_kind_t k = m_toks[scan].kind;
        if (k == tok_kind_t::ident && m_toks[scan].sym == sym_kw_static)
            is_static_mem = true;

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
        if (k == tok_kind_t::ident && (m_toks[scan].sym == m_s___attribute || m_toks[scan].sym == m_s___attribute__)) {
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
            std::size_t save = m_pos;
            m_pos            = scan;
            type_t* cty      = nullptr;
            decl_name        = parse_operator_name(op_kind, cty);
            scan             = m_pos;
            m_pos            = save;
            break;
        }

        // Function parameter list `(`: the preceding ident is the function name!
        if (k == tok_kind_t::l_paren && scan > m_pos) {
            // Skip `decltype(...)`, `alignas(...)`, `noexcept(...)`, `requires(...)`, builtin trait `(...)`!
            sym_id_t prev_s = m_toks[scan - 1u].kind == tok_kind_t::ident ? m_toks[scan - 1u].sym : sym_invalid;
            if (prev_s == sym_kw_decltype || prev_s == sym_kw_alignas || prev_s == sym_kw_noexcept
                || prev_s == sym_kw_requires || prev_s == sym_kw_explicit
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
            }
            break;
        }

        // Variable template `... name [= expr] ;` or specialization `... name<args> = expr;`
        if (k == tok_kind_t::eq || k == tok_kind_t::semi) {
            is_var_tmpl = true;
            if (scan > m_pos && m_toks[scan - 1u].kind == tok_kind_t::ident) {
                decl_name = m_toks[scan - 1u].sym;
            } else if (scan > m_pos && (m_toks[scan - 1u].kind == tok_kind_t::greater
                                        || m_toks[scan - 1u].kind == tok_kind_t::greater_greater)) {
                // Walk back to matching `<` for variable template specialization!
                u32 dep = 0u;
                for (std::size_t b = scan; b > m_pos; --b) {
                    tok_kind_t bk = m_toks[b - 1u].kind;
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
    bool has_fn_body = false;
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
        if (kind() == tok_kind_t::l_brace && !is_var_tmpl) {
            has_fn_body = true;
            skip_balanced();
            break;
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
            sp->next       = primary->specs;
            primary->specs = sp;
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

    auto* td             = m_sema.tu().sema_arena.make<template_decl_t>();
    td->kind             = is_var_tmpl ? tmpl_kind_t::var_tmpl : tmpl_kind_t::func_tmpl;
    td->name             = decl_name;
    td->decl_seq         = m_sema.current_decl_seq();
    td->span             = span_t{start_off, m_toks[decl_start].offset + m_toks[decl_start].len};
    td->parent_ns        = m_sema.current_ns();
    td->parent_rec       = member_of;
    td->access           = member_acc;
    td->is_member        = (member_of != nullptr);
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

    if (out_member_tmpls != nullptr)
        out_member_tmpls->push_back(td);
    else if (decl_name != sym_invalid)
        m_sema.declare_template(td);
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
        decl_t* td  = sema.make_decl(decl_kind_t::typedef_decl, name, span_t{}, arg.type);
        td->storage = sc_typedef;
        sema.declare_ordinary(td);
    } else if (arg.kind == tmpl_arg_kind_t::value_arg) {
        type_t* vt     = arg.type != nullptr ? arg.type : sema.types().int_ty();
        decl_t* vd     = sema.make_decl(decl_kind_t::enum_const_decl, name, span_t{}, vt);
        vd->enum_value = arg.ival;
        vd->cxx_flags  = df_constexpr;
        sema.declare_ordinary(vd);
    } else if (arg.kind == tmpl_arg_kind_t::template_arg && arg.tmpl != nullptr) {
        auto* alias          = sema.tu().sema_arena.make<template_decl_t>(*arg.tmpl);
        alias->name          = name;
        alias->next_overload = nullptr;
        sema.declare_template(alias);
    }
    sema.set_in_tmpl_bind_scope(false);
}

void bind_template_params(sema_t&                                               sema,
                          std::span<const template_param_t>                     params,
                          std::span<const template_arg_t>                       args,
                          const std::vector<std::pair<sym_id_t, template_arg_t>>& synth_binds) {
    for (std::size_t i = 0; i < params.size() && i < args.size(); ++i) {
        if (!params[i].is_pack && params[i].name != sym_invalid)
            bind_single_param(sema, params[i].name, args[i]);
    }
    for (const auto& [sym, arg] : synth_binds)
        bind_single_param(sema, sym, arg);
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

    std::size_t si = 0u;
    sema.push_scope();

    for (u32 pi = 0u; pi < tmpl->param_count; ++pi) {
        const template_param_t& p = tmpl->params[pi];

        if (p.is_pack) {
            // Bundle all remaining supplied arguments (or unwrap if already a pack_arg!).
            std::vector<template_arg_t> elems;
            while (si < supplied.size()) {
                if (supplied[si].kind == tmpl_arg_kind_t::pack_arg) {
                    for (u32 k = 0; k < supplied[si].pack_count; ++k)
                        elems.push_back(supplied[si].pack_items[k]);
                } else {
                    elems.push_back(supplied[si]);
                }
                ++si;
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
            break;
        }

        if (si < supplied.size()) {
            template_arg_t a = supplied[si++];
            out_args.push_back(a);
            bind_single_param(sema, p.name, a);
        } else if (p.has_default && tmpl->tok_base != nullptr && p.default_tok_end > p.default_tok_start) {
            std::vector<token_t> def_toks(tmpl->tok_base + p.default_tok_start,
                                          tmpl->tok_base + p.default_tok_end);
            // If the default argument ended right before a split `>>` token, append the missing closing `>`!
            if (p.default_tok_end < tmpl->tok_len
                && tmpl->tok_base[p.default_tok_end].kind == tok_kind_t::greater_greater) {
                u32 open_a = 0u;
                for (const token_t& dt : def_toks) {
                    if (dt.kind == tok_kind_t::less) ++open_a;
                    else if (dt.kind == tok_kind_t::greater && open_a > 0u) --open_a;
                    else if (dt.kind == tok_kind_t::greater_greater) open_a = open_a >= 2u ? open_a - 2u : 0u;
                }
                for (u32 k = 0u; k < open_a; ++k)
                    def_toks.push_back(make_punct_tok(tok_kind_t::greater, tmpl->tok_base[p.default_tok_end].offset));
            }
            def_toks.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
            relink_brackets(def_toks);
            parser_t sub(def_toks, sema);
            sema.set_active_parser(&sub);

            template_arg_t da;
            if (p.kind == tmpl_param_kind_t::type_param) {
                da.kind = tmpl_arg_kind_t::type_arg;
                da.type = sub.parse_type_name();
                if (da.type == nullptr || da.type->is_error()) {
                    sema.set_active_parser(&parser);
                    sema.pop_scope();
                    return false;
                }
            } else if (p.kind == tmpl_param_kind_t::nontype_param) {
                expr_t*     e  = sub.parse_expression();
                const_val_t cv = sema.eval_const_int(e);
                da.kind        = tmpl_arg_kind_t::value_arg;
                da.type        = e != nullptr ? e->type->unq : sema.types().int_ty();
                da.ival        = cv.valid ? cv.val : 0;
                da.is_unsigned = cv.is_unsigned;
            }
            sema.set_active_parser(&parser);
            out_args.push_back(da);
            bind_single_param(sema, p.name, da);
        } else {
            sema.pop_scope();
            return false;
        }
    }

    sema.pop_scope();
    return true;
}

// Pattern match a single partial-specialization argument token slice against a concrete template_arg_t.
bool match_spec_pattern(std::span<const token_t>          pat,
                        const template_arg_t&             concrete,
                        std::span<const template_param_t> spec_params,
                        std::vector<template_arg_t>&      deduced,
                        std::vector<bool>&                is_bound,
                        sema_t&                           sema,
                        u32&                              out_specificity,
                        const std::vector<bool>*          explicit_bound = nullptr) {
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
        if (explicit_bound != nullptr && idx < explicit_bound->size() && (*explicit_bound)[idx])
            return true; // Explicitly specified template arg converts via normal overload resolution.
        if (is_bound[idx])
            return same_template_arg(sema.types(), deduced[idx], val);
        deduced[idx]  = val;
        is_bound[idx] = true;
        return true;
    };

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
        // Evaluate constant integer expression in pattern.
        std::vector<token_t> buf(pat.begin(), pat.end());
        buf.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
        relink_brackets(buf);
        parser_t    sub(buf, sema);
        bool        prev_sp = sema.speculating();
        sema.set_speculating(true);
        expr_t*     e  = sub.parse_expression();
        const_val_t cv = sema.eval_const_int(e);
        sema.set_speculating(prev_sp);
        if (cv.valid && cv.val == concrete.ival) {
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
            if (ty->is_reference() || (ty->quals & top_quals) != top_quals)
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
        return match_spec_pattern(pat.subspan(lo, hi - lo - 1u), inner, spec_params, deduced, is_bound, sema, out_specificity, explicit_bound);
    }
    if (tail == tok_kind_t::amp_amp) {
        if (!ty->is_rvalue_ref())
            return false;
        out_specificity += 3u;
        template_arg_t inner{tmpl_arg_kind_t::type_arg, false, ty->pointee, 0, nullptr, nullptr, 0};
        return match_spec_pattern(pat.subspan(lo, hi - lo - 1u), inner, spec_params, deduced, is_bound, sema, out_specificity, explicit_bound);
    }
    if (tail == tok_kind_t::star) {
        if (!ty->is_pointer())
            return false;
        out_specificity += 3u;
        template_arg_t inner{tmpl_arg_kind_t::type_arg, false, ty->pointee, 0, nullptr, nullptr, 0};
        return match_spec_pattern(pat.subspan(lo, hi - lo - 1u), inner, spec_params, deduced, is_bound, sema, out_specificity, explicit_bound);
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
            if (ty->is_reference() || (ty->quals & req_quals) != req_quals)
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

    // Class template specialization pattern `Tmpl<PatArgs...>`!
    if (pat[lo].kind == tok_kind_t::ident && lo + 2u < hi && pat[lo + 1u].kind == tok_kind_t::less) {
        template_decl_t* pt = sema.lookup_template(pat[lo].sym);
        if (pt != nullptr && ty->is_record() && ty->record != nullptr && ty->record->tmpl_info != nullptr
            && ty->record->tmpl_info->primary == pt) {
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

                const template_inst_info_t* ti = ty->record->tmpl_info;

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

                if (parts.size() != flat.size())
                    return false;
                for (std::size_t k = 0; k < parts.size(); ++k) {
                    if (!match_spec_pattern(parts[k], flat[k], spec_params, deduced, is_bound, sema, out_specificity))
                        return false;
                }
                return true;
            }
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

    // Concrete type match (`int`, `void`, `bool`, `Foo`, etc.): parse pattern as type and compare!
    {
        std::vector<token_t> buf(pat.begin() + static_cast<std::ptrdiff_t>(lo),
                                 pat.begin() + static_cast<std::ptrdiff_t>(hi));
        buf.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
        relink_brackets(buf);
        parser_t sub(buf, sema);
        bool     prev_sp = sema.speculating();
        sema.set_speculating(true);
        type_t*  pty = sub.parse_type_name();
        sema.set_speculating(prev_sp);
        if (pty != nullptr && !pty->is_error() && sema.types().same_type(pty, ty, false)) {
            out_specificity += 5u;
            return true;
        }
    }

    return false;
}

bool match_partial_spec(const template_spec_t*          spec,
                        std::span<const template_arg_t> args,
                        std::vector<template_arg_t>&    out_deduced,
                        sema_t&                         sema,
                        u32&                            out_specificity) {
    out_specificity = 0u;
    if (spec == nullptr || spec->tok_base == nullptr || spec->spec_args_end <= spec->spec_args_start + 1u)
        return false;

    // Extract inner tokens of `< ... >`
    std::size_t lo = spec->spec_args_start + 1u;
    std::size_t hi = spec->spec_args_end - 1u;
    if (hi < lo)
        return false;
    std::span<const token_t> inner(spec->tok_base + lo, hi - lo);

    // Split by top-level commas.
    std::vector<std::span<const token_t>> parts;
    std::size_t                           ps = 0u;
    u32                                   d  = 0u;
    for (std::size_t k = 0; k < inner.size(); ++k) {
        tok_kind_t tk = inner[k].kind;
        if (is_open_bracket(tk) || tk == tok_kind_t::less) ++d;
        else if (is_close_bracket(tk) || tk == tok_kind_t::greater) { if (d > 0u) --d; }
        else if (d == 0u && tk == tok_kind_t::comma) {
            parts.push_back(inner.subspan(ps, k - ps));
            ps = k + 1u;
        }
    }
    if (ps < inner.size())
        parts.push_back(inner.subspan(ps));

    // Flatten args if primary has a pack.
    std::vector<template_arg_t> flat;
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
    std::vector<bool> is_bound(spec->param_count, false);

    // Handle trailing pack in specialization `<Head, Tail...>`.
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
            for (std::size_t k = 0; k + 1u < parts.size(); ++k) {
                if (!match_spec_pattern(parts[k], flat[k], sparams, out_deduced, is_bound, sema, out_specificity))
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
            out_deduced[pidx] = pk;
            is_bound[pidx]    = true;
            out_specificity  += static_cast<u32>(parts.size());
            for (bool b : is_bound) {
                if (!b)
                    return false;
            }
            return true;
        }
    }

    if (parts.size() != flat.size())
        return false;

    for (std::size_t k = 0; k < parts.size(); ++k) {
        if (!match_spec_pattern(parts[k], flat[k], sparams, out_deduced, is_bound, sema, out_specificity))
            return false;
    }

    for (bool b : is_bound) {
        if (!b)
            return false;
    }

    return true;
}

bool check_param_constraints(parser_t&                         parser,
                             sema_t&                           sema,
                             const token_t*                    tok_base,
                             std::span<const template_param_t> params,
                             std::span<const template_arg_t>   args,
                             span_t                            sp) {
    if (tok_base == nullptr)
        return true;

    for (std::size_t i = 0; i < params.size() && i < args.size(); ++i) {
        const template_param_t& p = params[i];
        if (!p.has_constraint || p.constraint_tok_end <= p.constraint_tok_start)
            continue;

        // Parse `Concept` or `Concept<ExtraArgs...>`, prepending `args[i]` as first arg!
        std::vector<token_t> ctoks(tok_base + p.constraint_tok_start, tok_base + p.constraint_tok_end);
        ctoks.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
        relink_brackets(ctoks);

        parser_t sub(ctoks, sema);
        sema.set_active_parser(&sub);

        // Find concept decl.
        sym_id_t         cname = ctoks[0].sym;
        template_decl_t* cd    = sema.lookup_template(cname);
        std::vector<template_arg_t> cargs;
        cargs.push_back(args[i]);

        // If `Concept<Extra...>`, extract extra args after `<`.
        for (std::size_t k = 0; k < ctoks.size(); ++k) {
            if (ctoks[k].kind == tok_kind_t::less) {
                std::vector<token_t> atoks(ctoks.begin() + static_cast<std::ptrdiff_t>(k), ctoks.end());
                relink_brackets(atoks);
                parser_t asub(atoks, sema);
                // parse_template_arg_list is private; call via concept evaluation using rewritten token slice!
                (void)asub;
                break;
            }
        }

        sema.set_active_parser(&parser);
        if (cd != nullptr && cd->kind == tmpl_kind_t::concept_decl) {
            if (!parser.evaluate_concept(cd, cargs, sp))
                return false;
        }
    }

    return true;
}

} // namespace

bool parser_t::evaluate_requires_clause(const token_t* base, u32 tok_len, u32 start, u32 end) {
    (void)tok_len;
    if (base == nullptr || end <= start)
        return true;

    std::vector<token_t> toks(base + start, base + end);
    toks.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
    relink_brackets(toks);

    auto tx        = m_sema.undo().begin();
    bool prev_spec = m_sema.speculating();
    m_sema.set_speculating(true);
    m_sema.clear_spec_error();

    parser_t sub(toks, m_sema);
    m_sema.set_active_parser(&sub);
    expr_t*     e  = sub.parse_expression();
    const_val_t cv = m_sema.eval_const_int(e);
    bool        ok = !m_sema.spec_had_error() && cv.valid && cv.val != 0;

    m_sema.set_active_parser(this);
    m_sema.set_speculating(prev_spec);

    return ok;
}

bool parser_t::evaluate_concept(template_decl_t* concept_d, std::span<const template_arg_t> supplied, span_t sp) {
    if (concept_d == nullptr || concept_d->kind != tmpl_kind_t::concept_decl)
        return false;

    std::vector<template_arg_t> args;
    if (!normalize_template_args(*this, m_sema, concept_d, supplied, args))
        return false;

    bool cached = false;
    if (m_sema.lookup_concept_cache(concept_d, args, cached)) {
#ifdef XF_VERIFY_MEMO
        // Re-evaluate directly to cross-check ConceptCache!
        auto tx        = m_sema.undo().begin();
        bool prev_spec = m_sema.speculating();
        m_sema.set_speculating(true);
        m_sema.push_scope();
        std::vector<std::pair<sym_id_t, template_arg_t>> synth;
        std::span<const token_t> raw(concept_d->tok_base + concept_d->decl_tok_start,
                                     concept_d->decl_tok_end - concept_d->decl_tok_start);
        std::vector<token_t> exp = expand_template_packs(
            raw, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, m_sema, synth);
        bind_template_params(m_sema, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, synth);
        bool fresh = evaluate_requires_clause(exp.data(), static_cast<u32>(exp.size()), 0u, static_cast<u32>(exp.size()));
        m_sema.pop_scope();
        m_sema.set_speculating(prev_spec);
        assert(fresh == cached && "XF_VERIFY_MEMO: ConceptCache mismatch");
#endif
        return cached;
    }

    if (m_sema.inst_depth() >= max_inst_depth)
        return false;

    m_sema.push_inst_depth();
    ns_decl_t* saved_ns = m_sema.current_ns();
    if (concept_d->parent_ns != nullptr)
        m_sema.set_current_ns(concept_d->parent_ns);

    m_sema.push_scope();
    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    std::span<const token_t> raw(concept_d->tok_base + concept_d->decl_tok_start,
                                 concept_d->decl_tok_end - concept_d->decl_tok_start);
    std::vector<token_t> exp = expand_template_packs(
        raw, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, m_sema, synth);
    bind_template_params(m_sema, std::span<const template_param_t>(concept_d->params, concept_d->param_count), args, synth);

    bool sat = check_param_constraints(*this, m_sema, concept_d->tok_base,
                                       std::span<const template_param_t>(concept_d->params, concept_d->param_count),
                                       args, sp);
    if (sat)
        sat = evaluate_requires_clause(exp.data(), static_cast<u32>(exp.size()), 0u, static_cast<u32>(exp.size()));

    m_sema.pop_scope();
    m_sema.set_current_ns(saved_ns);
    m_sema.pop_inst_depth();

    m_sema.store_concept_cache(concept_d, args, sat);

    return sat;
}

expr_t* parser_t::parse_requires_expr() {
    u32 start_off = cur().offset;
    advance(); // 'requires'

    // Parse optional parameter list `(T a, U b)` in an isolated scope.
    bool pushed = false;
    bool ok     = true;

    auto tx        = m_sema.undo().begin();
    bool prev_spec = m_sema.speculating();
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

    // Note: tx rolls back any speculative decls created inside requires-expr, but we want m_pos to stay advanced!
    std::size_t final_pos = m_pos;
    tx.rollback();
    m_pos = final_pos;

    return m_sema.make_bool_lit(ok, span_t{start_off, end_off});
}

type_t* parser_t::instantiate_class_or_alias(template_decl_t*                tmpl,
                                             std::span<const template_arg_t> supplied,
                                             span_t                          sp) {
    if (tmpl == nullptr)
        return m_sema.types().error_ty();

    // Special compiler builtin template: `__make_integer_seq<SeqTmpl, IntT, N>`!
    if (tmpl->name != sym_invalid && m_sema.interner().view(tmpl->name) == "__make_integer_seq"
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

    std::vector<template_arg_t> args;
    if (!normalize_template_args(*this, m_sema, tmpl, supplied, args)) {
        m_sema.error(sp, "invalid template arguments for '" + std::string(m_sema.interner().view(tmpl->name)) + "'");
        return m_sema.types().error_ty();
    }

    // Check InstCache -> canonical instantiation chain.
    type_t* cached_ty   = nullptr;
    decl_t* cached_decl = nullptr;
    if (m_sema.lookup_inst_cache(tmpl, args, cached_ty, cached_decl) && cached_ty != nullptr)
        return cached_ty;

    u64 key = hash_template_args(tmpl, args);
    for (template_inst_entry_t* e = tmpl->insts; e != nullptr; e = e->next) {
        if (e->key_hash == key && same_template_args(m_sema.types(),
                                                     std::span<const template_arg_t>(e->args, e->arg_count),
                                                     args)) {
            if (e->res_type != nullptr) {
                m_sema.store_inst_cache(tmpl, args, e->res_type, e->res_decl);
                return e->res_type;
            }
        }
    }

    if (m_sema.inst_depth() >= max_inst_depth || m_sema.has_active_inst(tmpl, key)) {
        m_sema.error(sp, "template instantiation depth exceeded");
        return m_sema.types().error_ty();
    }

    // Alias template instantiation!
    if (tmpl->kind == tmpl_kind_t::alias_tmpl) {
        if (tmpl->tok_base == nullptr || tmpl->decl_tok_end <= tmpl->decl_tok_start)
            return m_sema.types().error_ty();

        m_sema.push_inst_depth();
        m_sema.push_active_inst(tmpl, key);
        ns_decl_t* saved_ns = m_sema.current_ns();
        if (tmpl->parent_ns != nullptr)
            m_sema.set_current_ns(tmpl->parent_ns);

        m_sema.push_scope();
        std::vector<std::pair<sym_id_t, template_arg_t>> synth;
        std::span<const token_t> raw(tmpl->tok_base + tmpl->decl_tok_start,
                                     tmpl->decl_tok_end - tmpl->decl_tok_start);
        std::vector<token_t> exp = expand_template_packs(
            raw, std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, m_sema, synth);
        exp.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
        relink_brackets(exp);

        bind_template_params(m_sema, std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, synth);
        if (tmpl->enclosing_pc > 0u) {
            bind_template_params(m_sema,
                                 std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc),
                                 std::span<const template_arg_t>(tmpl->enclosing_args, tmpl->enclosing_argc),
                                 {});
        }

        // Check constraints / requires clause.
        bool ok_c = check_param_constraints(*this, m_sema, tmpl->tok_base,
                                            std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, sp);
        if (ok_c && tmpl->requires_end > tmpl->requires_start)
            ok_c = evaluate_requires_clause(tmpl->tok_base, tmpl->tok_len, tmpl->requires_start, tmpl->requires_end);

        type_t* res_ty = m_sema.types().error_ty();
        if (ok_c) {
            parser_t sub(exp, m_sema);
            m_sema.set_active_parser(&sub);
            res_ty = sub.parse_type_name();
            m_sema.set_active_parser(this);
        } else {
            m_sema.error(sp, "constraints not satisfied for alias template");
        }

        m_sema.pop_scope();
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_active_inst();
        m_sema.pop_inst_depth();

        if (!res_ty->is_error() && !m_sema.speculating()) {
            auto* ent      = m_sema.tu().sema_arena.make<template_inst_entry_t>();
            ent->key_hash  = key;
            ent->arg_count = static_cast<u32>(args.size());
            ent->args      = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
            std::memcpy(ent->args, args.data(), args.size() * sizeof(template_arg_t));
            ent->res_type  = res_ty;
            ent->next      = tmpl->insts;
            tmpl->insts    = ent;
            m_sema.store_inst_cache(tmpl, args, res_ty, nullptr);
        }

        return res_ty;
    }

    // Class template instantiation: select explicit specialization -> best partial specialization -> primary!
    const template_spec_t* chosen_spec = nullptr;
    std::vector<template_arg_t> spec_args;
    u32                         best_specificity = 0u;
    constraint_dnf_t            best_dnf;

    for (template_spec_t* spc = tmpl->specs; spc != nullptr; spc = spc->next) {
        if (spc->is_explicit) {
            if (same_template_args(m_sema.types(),
                                   std::span<const template_arg_t>(spc->explicit_args, spc->explicit_argc),
                                   args)) {
                chosen_spec = spc;
                spec_args.clear();
                break;
            }
            continue;
        }
        std::vector<template_arg_t> deduced;
        u32                         specificity = 0u;
        if (match_partial_spec(spc, args, deduced, m_sema, specificity)) {
            // Check specialization requires clause!
            bool sat = true;
            if (spc->requires_end > spc->requires_start) {
                m_sema.push_scope();
                bind_template_params(m_sema, std::span<const template_param_t>(spc->params, spc->param_count), deduced, {});
                sat = evaluate_requires_clause(spc->tok_base, spc->tok_len, spc->requires_start, spc->requires_end);
                m_sema.pop_scope();
            }
            if (!sat)
                continue;

            constraint_dnf_t cur_dnf;
            if (spc->requires_end > spc->requires_start) {
                cur_dnf = normalize_constraint(
                    std::span<const token_t>(spc->tok_base + spc->requires_start,
                                             spc->requires_end - spc->requires_start),
                    m_sema);
            }

            bool take = (chosen_spec == nullptr);
            if (!take) {
                if (specificity > best_specificity)
                    take = true;
                else if (specificity == best_specificity
                         && constraint_subsumes(cur_dnf, best_dnf)
                         && !constraint_subsumes(best_dnf, cur_dnf))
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

    const token_t*                    body_base = chosen_spec ? chosen_spec->tok_base : tmpl->tok_base;
    u32                               body_lo   = chosen_spec ? chosen_spec->decl_tok_start : tmpl->decl_tok_start;
    u32                               body_hi   = chosen_spec ? chosen_spec->decl_tok_end : tmpl->decl_tok_end;
    std::span<const template_param_t> use_params = chosen_spec
                                                       ? std::span<const template_param_t>(chosen_spec->params, chosen_spec->param_count)
                                                       : std::span<const template_param_t>(tmpl->params, tmpl->param_count);
    std::span<const template_arg_t>   use_args   = chosen_spec
                                                       ? std::span<const template_arg_t>(spec_args)
                                                       : std::span<const template_arg_t>(args);

    if (body_base == nullptr || body_hi <= body_lo) {
        // Forward-declared class template with no definition yet: return incomplete record!
        record_decl_t* rec = m_sema.types().make_record(tmpl->name, false, sp, true);
        rec->parent_ns     = tmpl->parent_ns;
        rec->parent_rec    = tmpl->parent_rec;
        auto* ti           = m_sema.tu().sema_arena.make<template_inst_info_t>();
        ti->primary        = tmpl;
        ti->arg_count      = static_cast<u32>(args.size());
        ti->args           = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
        std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
        rec->tmpl_info     = ti;
        return rec->self_type;
    }

    // Reserve canonical instantiation entry BEFORE replaying body so recursive self-references (e.g. `Node<T>* next;`) resolve cleanly!
    record_decl_t* pre_rec = m_sema.types().make_record(tmpl->name, false, sp, true);
    pre_rec->parent_ns     = tmpl->parent_ns;
    pre_rec->parent_rec    = tmpl->parent_rec;
    auto* ti               = m_sema.tu().sema_arena.make<template_inst_info_t>();
    ti->primary            = tmpl;
    ti->arg_count          = static_cast<u32>(args.size());
    ti->args               = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
    std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
    pre_rec->tmpl_info     = ti;

    auto* ent        = m_sema.tu().sema_arena.make<template_inst_entry_t>();
    ent->key_hash    = key;
    ent->arg_count   = static_cast<u32>(args.size());
    ent->args        = ti->args;
    ent->res_type    = pre_rec->self_type;
    ent->in_progress = true;
    ent->next        = tmpl->insts;
    tmpl->insts      = ent;

    // Build token stream for class definition, stripping `<spec_args>` if it's a specialization
    // and renaming tag to an internal unique name during parse, then restoring `tmpl->name` + `tmpl_info`!
    std::vector<token_t> raw_class;
    raw_class.reserve(body_hi - body_lo + 4u);
    for (u32 k = body_lo; k < body_hi; ++k) {
        if (chosen_spec != nullptr && k >= chosen_spec->spec_args_start && k < chosen_spec->spec_args_end)
            continue;
        raw_class.push_back(body_base[k]);
    }

    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    std::vector<token_t> exp = expand_template_packs(raw_class, use_params, use_args, m_sema, synth);
    exp.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
    relink_brackets(exp);

    m_sema.push_inst_depth();
    ns_decl_t* saved_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);

    m_sema.push_scope();
    u32 inst_start_seq = m_sema.current_decl_seq();

    // Bind injected-class-name (`Foo` inside `Foo<T>` refers to `pre_rec`!).
    m_sema.set_in_tmpl_bind_scope(true);
    decl_t* icn_tag  = m_sema.make_decl(decl_kind_t::record_decl, tmpl->name, sp, pre_rec->self_type);
    icn_tag->record  = pre_rec;
    m_sema.declare_tag(icn_tag);
    m_sema.set_in_tmpl_bind_scope(false);

    bind_template_params(m_sema, use_params, use_args, synth);
    if (tmpl->enclosing_pc > 0u) {
        bind_template_params(m_sema,
                             std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc),
                             std::span<const template_arg_t>(tmpl->enclosing_args, tmpl->enclosing_argc),
                             {});
    }

    // Check primary constraints if not a specialization.
    bool ok_c = true;
    if (chosen_spec == nullptr) {
        ok_c = check_param_constraints(*this, m_sema, tmpl->tok_base, use_params, use_args, sp);
        if (ok_c && tmpl->requires_end > tmpl->requires_start)
            ok_c = evaluate_requires_clause(tmpl->tok_base, tmpl->tok_len, tmpl->requires_start, tmpl->requires_end);
    }

    if (!ok_c) {
        m_sema.error(sp, "constraints not satisfied for class template '"
                             + std::string(m_sema.interner().view(tmpl->name)) + "'");
        m_sema.pop_scope();
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_inst_depth();
        tmpl->insts = ent->next;
        return m_sema.types().error_ty();
    }

    // Two-phase lookup guard: remember seq before template parameter binding so template params + body decls stay visible!
    m_sema.set_phase1_seq_guard(chosen_spec ? chosen_spec->decl_seq : tmpl->decl_seq, inst_start_seq);

    token_t* arena_exp = m_sema.tu().sema_arena.alloc_array<token_t>(exp.size());
    std::memcpy(arena_exp, exp.data(), exp.size() * sizeof(token_t));

    parser_t sub(std::span<const token_t>(arena_exp, exp.size()), m_sema);
    m_sema.set_active_parser(&sub);
    bool is_u = (arena_exp[0].kind == tok_kind_t::ident && arena_exp[0].sym == sym_kw_union);
    bool is_c = (arena_exp[0].kind == tok_kind_t::ident && arena_exp[0].sym == sym_kw_class);
    pre_rec->is_union = is_u;
    pre_rec->is_class = is_c;
    type_t* parsed_ty = sub.parse_cxx_class_spec(is_u, is_c);
    m_sema.set_active_parser(this);

    m_sema.set_phase1_seq_guard(0u, 0u);
    m_sema.pop_scope();
    m_sema.set_current_ns(saved_ns);
    m_sema.pop_inst_depth();

    // Attach enclosing template bindings onto any member templates declared inside this instantiated class!
    if (pre_rec->member_template_count > 0u) {
        for (u32 mi = 0; mi < pre_rec->member_template_count; ++mi) {
            template_decl_t* mt = pre_rec->member_templates[mi];
            mt->enclosing_pc    = static_cast<u32>(use_params.size());
            if (!use_params.empty()) {
                mt->enclosing_params = m_sema.tu().sema_arena.alloc_array<template_param_t>(use_params.size());
                std::memcpy(mt->enclosing_params, use_params.data(), use_params.size() * sizeof(template_param_t));
            }
            mt->enclosing_argc = static_cast<u32>(use_args.size());
            if (!use_args.empty()) {
                mt->enclosing_args = m_sema.tu().sema_arena.alloc_array<template_arg_t>(use_args.size());
                std::memcpy(mt->enclosing_args, use_args.data(), use_args.size() * sizeof(template_arg_t));
            }
        }
    }

    ent->in_progress = false;
    ent->res_type    = parsed_ty != nullptr && !parsed_ty->is_error() ? parsed_ty : pre_rec->self_type;
    if (ent->res_type->is_record() && ent->res_type->record != nullptr)
        ent->res_type->record->tmpl_info = ti;

    if (!m_sema.speculating())
        m_sema.store_inst_cache(tmpl, args, ent->res_type, nullptr);

    return ent->res_type;
}

decl_t* parser_t::instantiate_var_template(template_decl_t*                tmpl,
                                           std::span<const template_arg_t> supplied,
                                           span_t                          sp) {
    if (tmpl == nullptr || tmpl->kind != tmpl_kind_t::var_tmpl)
        return nullptr;

    std::vector<template_arg_t> args;
    if (!normalize_template_args(*this, m_sema, tmpl, supplied, args))
        return nullptr;

    type_t* cached_ty   = nullptr;
    decl_t* cached_decl = nullptr;
    if (m_sema.lookup_inst_cache(tmpl, args, cached_ty, cached_decl) && cached_decl != nullptr)
        return cached_decl;

    u64 key = hash_template_args(tmpl, args);
    for (template_inst_entry_t* e = tmpl->insts; e != nullptr; e = e->next) {
        if (e->key_hash == key && same_template_args(m_sema.types(),
                                                     std::span<const template_arg_t>(e->args, e->arg_count),
                                                     args)) {
            if (e->res_decl != nullptr) {
                m_sema.store_inst_cache(tmpl, args, e->res_decl->type, e->res_decl);
                return e->res_decl;
            }
        }
    }

    if (m_sema.inst_depth() >= max_inst_depth)
        return nullptr;

    // Match specializations for variable template!
    const template_spec_t* chosen_spec = nullptr;
    std::vector<template_arg_t> spec_args;
    u32                         best_spec = 0u;
    for (template_spec_t* spc = tmpl->specs; spc != nullptr; spc = spc->next) {
        if (spc->is_explicit) {
            if (same_template_args(m_sema.types(),
                                   std::span<const template_arg_t>(spc->explicit_args, spc->explicit_argc),
                                   args)) {
                chosen_spec = spc;
                spec_args.clear();
                break;
            }
            continue;
        }
        std::vector<template_arg_t> deduced;
        u32                         specificity = 0u;
        if (match_partial_spec(spc, args, deduced, m_sema, specificity) && specificity >= best_spec) {
            chosen_spec = spc;
            spec_args   = std::move(deduced);
            best_spec   = specificity;
        }
    }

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

    std::vector<token_t> raw;
    for (u32 k = body_lo; k < body_hi; ++k) {
        if (chosen_spec != nullptr && k >= chosen_spec->spec_args_start && k < chosen_spec->spec_args_end)
            continue;
        raw.push_back(body_base[k]);
    }
    raw.push_back(make_punct_tok(tok_kind_t::semi, sp.begin));

    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    std::vector<token_t> exp = expand_template_packs(raw, use_params, use_args, m_sema, synth);
    exp.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
    relink_brackets(exp);

    m_sema.push_inst_depth();
    ns_decl_t* saved_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);

    m_sema.push_scope();
    bind_template_params(m_sema, use_params, use_args, synth);

    token_t*             arena_exp = m_sema.tu().sema_arena.alloc_array<token_t>(exp.size());
    std::memcpy(arena_exp, exp.data(), exp.size() * sizeof(token_t));
    std::vector<decl_t*> tmp_decls;
    parser_t             sub(std::span<const token_t>(arena_exp, exp.size()), m_sema);
    m_sema.set_active_parser(&sub);
    sub.parse_local_decl(tmp_decls);
    m_sema.set_active_parser(this);

    m_sema.pop_scope();
    m_sema.set_current_ns(saved_ns);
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

        if (!m_sema.speculating()) {
            m_sema.tu().decls.push_back(vd);
            auto* ent      = m_sema.tu().sema_arena.make<template_inst_entry_t>();
            ent->key_hash  = key;
            ent->arg_count = ti->arg_count;
            ent->args      = ti->args;
            ent->res_type  = vd->type;
            ent->res_decl  = vd;
            ent->next      = tmpl->insts;
            tmpl->insts    = ent;
            m_sema.store_inst_cache(tmpl, args, vd->type, vd);
        }
    }

    return vd;
}

decl_t* parser_t::instantiate_func_template(template_decl_t*                tmpl,
                                            std::span<const template_arg_t> supplied,
                                            span_t                          sp) {
    if (tmpl == nullptr || tmpl->kind != tmpl_kind_t::func_tmpl
        || tmpl->tok_base == nullptr || tmpl->decl_tok_end <= tmpl->decl_tok_start) {
        return nullptr;
    }

    std::vector<template_arg_t> args;
    if (!normalize_template_args(*this, m_sema, tmpl, supplied, args))
        return nullptr;

    type_t* cached_ty   = nullptr;
    decl_t* cached_decl = nullptr;
    if (m_sema.lookup_inst_cache(tmpl, args, cached_ty, cached_decl) && cached_decl != nullptr)
        return cached_decl;

    u64 key = hash_template_args(tmpl, args);
    for (template_inst_entry_t* e = tmpl->insts; e != nullptr; e = e->next) {
        if (e->key_hash == key && same_template_args(m_sema.types(),
                                                     std::span<const template_arg_t>(e->args, e->arg_count),
                                                     args)) {
            if (e->res_decl != nullptr) {
                m_sema.store_inst_cache(tmpl, args, e->res_decl->type, e->res_decl);
                return e->res_decl;
            }
        }
    }

    if (m_sema.inst_depth() >= max_inst_depth)
        return nullptr;

    m_sema.push_inst_depth();
    ns_decl_t* saved_ns = m_sema.current_ns();
    if (tmpl->parent_ns != nullptr)
        m_sema.set_current_ns(tmpl->parent_ns);
    bool pushed_cls = false;
    if (tmpl->parent_rec != nullptr && m_sema.current_class() != tmpl->parent_rec) {
        m_sema.push_class(tmpl->parent_rec);
        pushed_cls = true;
    }

    m_sema.push_scope();
    u32 inst_start_seq = m_sema.current_decl_seq();

    std::vector<std::pair<sym_id_t, template_arg_t>> synth;
    std::span<const token_t> raw(tmpl->tok_base + tmpl->decl_tok_start,
                                 tmpl->decl_tok_end - tmpl->decl_tok_start);
    std::vector<token_t> exp = expand_template_packs(
        raw, std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, m_sema, synth);
    exp.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
    relink_brackets(exp);

    bind_template_params(m_sema, std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, synth);
    if (tmpl->enclosing_pc > 0u) {
        bind_template_params(m_sema,
                             std::span<const template_param_t>(tmpl->enclosing_params, tmpl->enclosing_pc),
                             std::span<const template_arg_t>(tmpl->enclosing_args, tmpl->enclosing_argc),
                             {});
    }

    // Check parameter constraints & leading `requires` clause!
    bool ok_c = check_param_constraints(*this, m_sema, tmpl->tok_base,
                                        std::span<const template_param_t>(tmpl->params, tmpl->param_count), args, sp);
    if (ok_c && tmpl->requires_end > tmpl->requires_start)
        ok_c = evaluate_requires_clause(tmpl->tok_base, tmpl->tok_len, tmpl->requires_start, tmpl->requires_end);

    if (!ok_c) {
        m_sema.pop_scope();
        if (pushed_cls)
            m_sema.pop_class();
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_inst_depth();
        return nullptr;
    }

    // Parse signature + trailing requires clause + body inside a fresh sub-parser!
    m_sema.set_phase1_seq_guard(tmpl->decl_seq, inst_start_seq);

    token_t* arena_exp = m_sema.tu().sema_arena.alloc_array<token_t>(exp.size());
    std::memcpy(arena_exp, exp.data(), exp.size() * sizeof(token_t));
    parser_t sub(std::span<const token_t>(arena_exp, exp.size()), m_sema);
    m_sema.set_active_parser(&sub);

    decl_spec_t      ds = sub.parse_decl_specs(tmpl->is_ctor);
    declarator_res_t d  = sub.parse_declarator(ds.base_type, false, false, false);

    // Check trailing `requires` clause after parameter list (`auto f(T x) requires Integral<T> { ... }`)!
    if (sub.at_sym(sym_kw_requires)) {
        sub.advance();
        u32 r0 = static_cast<u32>(sub.m_pos);
        while (!sub.at_eof() && sub.kind() != tok_kind_t::l_brace && sub.kind() != tok_kind_t::semi) {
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
        if (!evaluate_requires_clause(arena_exp, static_cast<u32>(exp.size()), r0, r1)) {
            m_sema.set_active_parser(this);
            m_sema.set_phase1_seq_guard(0u, 0u);
            m_sema.pop_scope();
            if (pushed_cls)
                m_sema.pop_class();
            m_sema.set_current_ns(saved_ns);
            m_sema.pop_inst_depth();
            return nullptr;
        }
    }

    if (d.type == nullptr || !d.type->is_func() || d.type->fn.ret->is_error() || m_sema.spec_had_error()) {
        m_sema.set_active_parser(this);
        m_sema.set_phase1_seq_guard(0u, 0u);
        m_sema.pop_scope();
        if (pushed_cls)
            m_sema.pop_class();
        m_sema.set_current_ns(saved_ns);
        m_sema.pop_inst_depth();
        return nullptr;
    }

    if (tmpl->is_ctor && !d.type->fn.ret->is_void()) {
        std::vector<type_t*> ptypes(d.type->fn.params, d.type->fn.params + d.type->fn.param_count);
        d.type = m_sema.types().func_of(m_sema.types().void_ty(), ptypes,
                                        (d.type->flags & tyf_variadic) != 0, false, d.type->flags);
    }

    decl_t* fn     = m_sema.make_decl(decl_kind_t::func_decl,
                                      d.name != sym_invalid ? d.name : tmpl->name,
                                      d.name_span, d.type);
    fn->parent_ns  = tmpl->parent_ns;
    fn->parent_rec = tmpl->parent_rec;
    fn->access     = tmpl->access;
    fn->storage    = static_cast<u16>(ds.storage | sc_inline);
    fn->op_kind    = d.op_kind != cxx_op_t::none ? d.op_kind : tmpl->op_kind;
    fn->cxx_flags  = ds.cxx_flags | df_is_template_inst | df_in_class_defined
                   | (tmpl->is_member ? df_is_method : df_none)
                   | (tmpl->is_static_member ? df_static_member : df_none)
                   | (tmpl->is_ctor ? df_ctor : df_none)
                   | (d.has_explicit_obj ? df_explicit_obj : df_none)
                   | (fn->op_kind != cxx_op_t::none ? df_operator : df_none);

    auto* ti       = m_sema.tu().sema_arena.make<template_inst_info_t>();
    ti->primary    = tmpl;
    ti->arg_count  = static_cast<u32>(args.size());
    ti->args       = m_sema.tu().sema_arena.alloc_array<template_arg_t>(args.size());
    std::memcpy(ti->args, args.data(), args.size() * sizeof(template_arg_t));
    fn->tmpl_info  = ti;

    // Record instantiation entry early so recursive template calls (`fact<N-1>()`) find `fn`!
    template_inst_entry_t* ent = nullptr;
    if (!m_sema.speculating()) {
        ent            = m_sema.tu().sema_arena.make<template_inst_entry_t>();
        ent->key_hash  = key;
        ent->arg_count = ti->arg_count;
        ent->args      = ti->args;
        ent->res_type  = fn->type;
        ent->res_decl  = fn;
        ent->next      = tmpl->insts;
        tmpl->insts    = ent;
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
        m_sema.push_scope();
        decl_t* prev_fn = m_sema.current_func();
        m_sema.set_current_func(fn);

        std::vector<decl_t*> pdecls;
        pdecls.reserve(d.fn_params.size());
        bool any_def = false;
        for (const auto& pi : d.fn_params) {
            decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
            if (pi.is_explicit_obj)
                pd->cxx_flags |= df_explicit_obj;
            m_sema.declare_ordinary(pd);
            pdecls.push_back(pd);
            if (pi.default_arg != nullptr)
                any_def = true;
        }
        if (!pdecls.empty()) {
            fn->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(pdecls.size());
            fn->fn.param_count = static_cast<u32>(pdecls.size());
            std::memcpy(fn->fn.params, pdecls.data(), pdecls.size() * sizeof(decl_t*));
            if (any_def) {
                fn->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                    fn->fn.default_args[pi] = d.fn_params[pi].default_arg;
            }
        }

        if (tmpl->is_ctor && tmpl->parent_rec != nullptr && sub.kind() == tok_kind_t::colon)
            sub.parse_ctor_init_list(fn, tmpl->parent_rec);

        if (sub.kind() == tok_kind_t::l_brace) {
            fn->fn.body    = sub.parse_compound_stmt(false);
            fn->cxx_flags |= df_is_defined;
        }

        // Deduce `auto` / `decltype(auto)` return type from first return statement!
        if (fn->type->fn.ret->unq->is_auto() && fn->fn.body != nullptr) {
            type_t* deduced_ret = nullptr;
            auto    find_ret    = [&](auto&& self, const stmt_t* st) -> void {
                if (st == nullptr || deduced_ret != nullptr)
                    return;
                if (st->kind == stmt_kind_t::return_st && st->expr != nullptr) {
                    if (fn->type->fn.ret->is_reference())
                        deduced_ret = m_sema.deduce_auto_type(fn->type->fn.ret, st->expr, st->span);
                    else
                        deduced_ret = m_sema.types().decay(st->expr->type);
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
                }
            };
            find_ret(find_ret, fn->fn.body);
            if (deduced_ret == nullptr)
                deduced_ret = m_sema.types().void_ty();
            std::vector<type_t*> ptypes(fn->type->fn.params, fn->type->fn.params + fn->type->fn.param_count);
            fn->type = m_sema.types().func_of(deduced_ret, ptypes,
                                              (fn->type->flags & tyf_variadic) != 0,
                                              false, fn->type->flags);
            if (ent != nullptr)
                ent->res_type = fn->type;
        }

        m_sema.set_current_func(prev_fn);
        m_sema.pop_scope();
    }

    m_sema.set_active_parser(this);
    m_sema.set_phase1_seq_guard(0u, 0u);
    m_sema.pop_scope();
    if (pushed_cls)
        m_sema.pop_class();
    m_sema.set_current_ns(saved_ns);
    m_sema.pop_inst_depth();

    if (m_sema.spec_had_error())
        return nullptr;

    if (!m_sema.speculating()) {
        m_sema.tu().decls.push_back(fn);
        m_sema.store_inst_cache(tmpl, args, fn->type, fn);
    }

    return fn;
}

// ============================================================================
// Function Template Argument Deduction & Overload Resolution
// ============================================================================

bool parser_t::deduce_template_args_from_call(template_decl_t*                tmpl,
                                              std::span<const template_arg_t> explicit_args,
                                              std::span<expr_t* const>        call_args,
                                              std::vector<template_arg_t>&    out_args) {
    if (tmpl == nullptr || tmpl->tok_base == nullptr || tmpl->decl_tok_end <= tmpl->decl_tok_start)
        return false;

    std::span<const token_t> decl_toks(tmpl->tok_base + tmpl->decl_tok_start,
                                       tmpl->decl_tok_end - tmpl->decl_tok_start);

    // Find parameter list `(...)` of the function template.
    std::size_t lp = decl_toks.size();
    std::size_t rp = decl_toks.size();
    for (std::size_t i = 0; i < decl_toks.size(); ++i) {
        if (decl_toks[i].kind == tok_kind_t::l_bracket) {
            i = find_matching_close(decl_toks, i);
            continue;
        }
        if (decl_toks[i].kind == tok_kind_t::l_paren) {
            // Skip `__attribute__((...))`, `decltype(...)`, `alignas(...)`, `requires(...)`, `noexcept(...)`, `explicit(...)`, `operator()`
            if (i > 0u && decl_toks[i - 1u].kind == tok_kind_t::ident) {
                sym_id_t ps = decl_toks[i - 1u].sym;
                if (ps == m_s___attribute || ps == m_s___attribute__
                    || ps == sym_kw_decltype || ps == sym_kw_alignas || ps == sym_kw_requires
                    || ps == sym_kw_noexcept || ps == sym_kw_explicit || ps == sym_kw_operator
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

    // Split parameter list into individual parameter token slices.
    std::vector<std::span<const token_t>> p_slices;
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

    std::vector<template_arg_t> deduced(tmpl->param_count);
    std::vector<bool>           bound(tmpl->param_count, false);
    std::vector<bool>           explicit_bound(tmpl->param_count, false);

    // Apply explicit template arguments first.
    for (std::size_t i = 0; i < explicit_args.size() && i < tmpl->param_count; ++i) {
        if (tmpl->params[i].is_pack) {
            std::vector<template_arg_t> pk_items(explicit_args.begin() + static_cast<std::ptrdiff_t>(i),
                                                 explicit_args.end());
            template_arg_t pk;
            pk.kind       = tmpl_arg_kind_t::pack_arg;
            pk.pack_count = static_cast<u32>(pk_items.size());
            if (!pk_items.empty()) {
                auto* arr = m_sema.tu().sema_arena.alloc_array<template_arg_t>(pk_items.size());
                std::memcpy(arr, pk_items.data(), pk_items.size() * sizeof(template_arg_t));
                pk.pack_items = arr;
            }
            deduced[i]        = pk;
            bound[i]          = true;
            explicit_bound[i] = true;
            break;
        }
        deduced[i]        = explicit_args[i];
        bound[i]          = true;
        explicit_bound[i] = true;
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
                && (m_sema.interner().view(ptoks[lo].sym) == "__attribute__"
                    || m_sema.interner().view(ptoks[lo].sym) == "__attribute")) {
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
        // Drop trailing parameter name if it's an identifier not matching a template param/type keyword.
        if (hi > lo + 1u && ptoks[hi - 1u].kind == tok_kind_t::ident) {
            sym_id_t last = ptoks[hi - 1u].sym;
            if (known_name_class(last) == nc_ident && find_tp(last) < 0 && !m_sema.is_type_name(last))
                --hi;
        }
        if (lo >= hi)
            return true;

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
                // C++ forwarding reference rule: lvalue `U` deduces `T = U&`, rvalue `U` deduces `T = U`!
                type_t* base = arg->type->non_ref();
                type_t* ded  = arg->is_lvalue() ? m_sema.types().lref_of(base) : base->unq;
                template_arg_t ta{tmpl_arg_kind_t::type_arg, false, ded, 0, nullptr, nullptr, 0};
                if (bound[tidx])
                    return same_template_arg(m_sema.types(), deduced[tidx], ta);
                deduced[tidx] = ta;
                bound[tidx]   = true;
                return true;
            }
        }

        // Strip outer `&` / `&&` and cv for normal deduction against `arg->type->non_ref()`.
        type_t* aty = arg->type->non_ref();
        if (is_lref || is_rref)
            --hi;
        else
            aty = m_sema.types().decay(aty);

        // Strip leading/trailing const/volatile on parameter type.
        while (lo < hi && ptoks[lo].kind == tok_kind_t::ident
               && (ptoks[lo].sym == sym_kw_const || ptoks[lo].sym == sym_kw_volatile)) {
            ++lo;
            aty = aty->unq;
        }
        while (hi > lo && ptoks[hi - 1u].kind == tok_kind_t::ident
               && (ptoks[hi - 1u].sym == sym_kw_const || ptoks[hi - 1u].sym == sym_kw_volatile)) {
            --hi;
            aty = aty->unq;
        }
        if (lo >= hi)
            return true;

        // Delegate structural pattern deduction (`T`, `T*`, `Box<T, N>`, `R(Args...)`, etc.) to `match_spec_pattern`!
        template_arg_t concrete{tmpl_arg_kind_t::type_arg, false, aty, 0, nullptr, nullptr, 0};
        u32            spec_score = 0u;
        return match_spec_pattern(ptoks.subspan(lo, hi - lo), concrete,
                                  std::span<const template_param_t>(tmpl->params, tmpl->param_count),
                                  deduced, bound, m_sema, spec_score, &explicit_bound);
    };

    // Match each call argument against corresponding parameter slice (supporting parameter packs!).
    std::size_t ai = 0u;
    for (std::size_t pi = 0u; pi < p_slices.size(); ++pi) {
        std::span<const token_t> ps = p_slices[pi];

        // Check if this parameter is a pack expansion (`Ts... args`, `const Ts&... args`, `Ts&&... args`).
        bool has_ell = false;
        for (const token_t& t : ps) {
            if (t.kind == tok_kind_t::ellipsis) {
                has_ell = true;
                break;
            }
        }
        if (has_ell) {
            // Find which template pack parameter appears in `ps`.
            i32  pack_tidx = -1;
            bool is_fwd    = false;
            bool is_const  = false;
            for (const token_t& t : ps) {
                if (t.kind == tok_kind_t::amp_amp) is_fwd = true;
                if (t.kind == tok_kind_t::ident && t.sym == sym_kw_const) is_const = true;
                if (t.kind == tok_kind_t::ident) {
                    i32 ti = find_tp(t.sym);
                    if (ti >= 0 && tmpl->params[ti].is_pack)
                        pack_tidx = ti;
                }
            }
            if (pack_tidx >= 0 && !bound[pack_tidx]) {
                std::vector<template_arg_t> pk_elems;
                while (ai < call_args.size()) {
                    const expr_t* ca = call_args[ai++];
                    type_t*       at = ca->type->non_ref();
                    type_t*       dt = (is_fwd && !is_const)
                                           ? (ca->is_lvalue() ? m_sema.types().lref_of(at) : at->unq)
                                           : m_sema.types().decay(at);
                    pk_elems.push_back(template_arg_t{tmpl_arg_kind_t::type_arg, false, dt, 0, nullptr, nullptr, 0});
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
    }

    if (ai < call_args.size())
        return false; // too many arguments

    // Check that all non-default, non-pack template parameters were deduced (or fill empty trailing pack).
    for (u32 i = 0; i < tmpl->param_count; ++i) {
        if (!bound[i]) {
            if (tmpl->params[i].is_pack) {
                deduced[i] = template_arg_t{tmpl_arg_kind_t::pack_arg, false, nullptr, 0, nullptr, nullptr, 0};
                bound[i]   = true;
            } else if (tmpl->params[i].has_default) {
                // Trim `deduced` to prefix before defaults so `normalize_template_args` fills them!
                deduced.resize(i);
                break;
            } else {
                return false;
            }
        }
    }

    out_args = std::move(deduced);

    return true;
}

decl_t* parser_t::resolve_func_template_call(template_decl_t*                tmpl_head,
                                             std::span<const template_arg_t> explicit_args,
                                             std::span<expr_t* const>        call_args,
                                             record_decl_t*                  obj_cls,
                                             type_t*                         obj_ty,
                                             bool                            obj_is_lval,
                                             span_t                          sp,
                                             std::vector<decl_t*>*           out_extra_cands) {
    (void)obj_cls;
    struct inst_cand_t {
        decl_t*          fn   = nullptr;
        template_decl_t* tmpl = nullptr;
        constraint_dnf_t dnf;
        bool             has_constraints = false;
    };

    std::vector<inst_cand_t> cands;

    for (template_decl_t* t = tmpl_head; t != nullptr; t = t->next_overload) {
        if (t->kind != tmpl_kind_t::func_tmpl)
            continue;

        // For C++23 `deducing this` member function templates, prepend object expression if applicable.
        std::vector<template_arg_t> deduced;
        if (!deduce_template_args_from_call(t, explicit_args, call_args, deduced))
            continue;

        // SFINAE via RAII UndoLog: try instantiating speculatively first!
        bool sfinae_ok = false;
        {
            auto tx        = m_sema.undo().begin();
            bool prev_spec = m_sema.speculating();
            m_sema.set_speculating(true);
            m_sema.clear_spec_error();

            decl_t* trial = instantiate_func_template(t, deduced, sp);
            sfinae_ok     = (trial != nullptr && !m_sema.spec_had_error());

            m_sema.set_speculating(prev_spec);
            // tx rolls back automatically!
        }

        if (!sfinae_ok)
            continue;

        // Now instantiate for real (will hit cache if already instantiated)!
        decl_t* fn = instantiate_func_template(t, deduced, sp);
        if (fn == nullptr)
            continue;

        inst_cand_t ic;
        ic.fn   = fn;
        ic.tmpl = t;
        if (t->requires_end > t->requires_start && t->tok_base != nullptr) {
            ic.has_constraints = true;
            ic.dnf             = normalize_constraint(
                std::span<const token_t>(t->tok_base + t->requires_start,
                                         t->requires_end - t->requires_start),
                m_sema);
        }
        for (u32 pi = 0; pi < t->param_count; ++pi) {
            if (t->params[pi].has_constraint && t->tok_base != nullptr) {
                ic.has_constraints = true;
                constraint_dnf_t pd = normalize_constraint(
                    std::span<const token_t>(t->tok_base + t->params[pi].constraint_tok_start,
                                             t->params[pi].constraint_tok_end - t->params[pi].constraint_tok_start),
                    m_sema);
                if (ic.dnf.clauses.empty()) {
                    ic.dnf = std::move(pd);
                } else {
                    for (auto& cl : ic.dnf.clauses) {
                        if (!pd.clauses.empty())
                            cl.atoms.insert(cl.atoms.end(), pd.clauses[0].atoms.begin(), pd.clauses[0].atoms.end());
                    }
                }
            }
        }
        cands.push_back(std::move(ic));
    }

    if (out_extra_cands != nullptr) {
        for (const auto& ic : cands)
            out_extra_cands->push_back(ic.fn);
    }

    if (cands.empty())
        return nullptr;
    if (cands.size() == 1u)
        return cands[0].fn;

    std::vector<decl_t*> fns;
    fns.reserve(cands.size());
    for (const auto& ic : cands)
        fns.push_back(ic.fn);

    overload_res_t r = m_sema.resolve_overload(fns, call_args, obj_ty, obj_is_lval);
    if (r.best != nullptr)
        return r.best;

    // Tie-break by C++20 constraint subsumption!
    if (r.ambiguous) {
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
        if (unique_best)
            return cands[best_idx].fn;
    }

    return nullptr;
}

// ============================================================================
// CTAD — Class Template Argument Deduction (explicit guides + implicit ctors)
// ============================================================================

type_t* parser_t::deduce_class_template_ctad(template_decl_t*         tmpl,
                                             std::span<expr_t* const> args,
                                             span_t                   sp) {
    if (tmpl == nullptr || tmpl->kind != tmpl_kind_t::class_tmpl)
        return m_sema.types().error_ty();

    // 1. Check explicit deduction guides first (`template <...> Foo(Args...) -> Foo<Out...>;`).
    for (template_decl_t* g = tmpl->guides; g != nullptr; g = g->next_overload) {
        std::vector<template_arg_t> deduced;
        if (!deduce_template_args_from_call(g, {}, args, deduced))
            continue;

        // Find `-> Name<...>` in guide tokens and instantiate target type in bound scope!
        std::span<const token_t> gtoks(g->tok_base + g->decl_tok_start, g->decl_tok_end - g->decl_tok_start);
        for (std::size_t i = 0; i < gtoks.size(); ++i) {
            if (gtoks[i].kind == tok_kind_t::arrow && i + 1u < gtoks.size()) {
                m_sema.push_scope();
                std::vector<std::pair<sym_id_t, template_arg_t>> synth;
                std::vector<token_t> ret_toks = expand_template_packs(
                    gtoks.subspan(i + 1u),
                    std::span<const template_param_t>(g->params, g->param_count),
                    deduced, m_sema, synth);
                ret_toks.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
                relink_brackets(ret_toks);
                bind_template_params(m_sema, std::span<const template_param_t>(g->params, g->param_count), deduced, synth);
                parser_t sub(ret_toks, m_sema);
                m_sema.set_active_parser(&sub);
                type_t* rty = sub.parse_type_name();
                m_sema.set_active_parser(this);
                m_sema.pop_scope();
                if (rty != nullptr && !rty->is_error())
                    return rty;
            }
        }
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
            u32 depth = 0u;
            for (std::size_t i = lb + 1u; i + 1u < body.size(); ++i) {
                if (body[i].kind == tok_kind_t::l_brace) { ++depth; continue; }
                if (body[i].kind == tok_kind_t::r_brace) { if (depth == 0u) break; --depth; continue; }
                if (depth == 0u && body[i].kind == tok_kind_t::ident && body[i].sym == tmpl->name
                    && body[i + 1u].kind == tok_kind_t::l_paren) {
                    std::size_t close = find_matching_close(body, i + 1u);
                    if (close < body.size()) {
                        template_decl_t synth_ctor = *tmpl;
                        synth_ctor.kind            = tmpl_kind_t::func_tmpl;
                        synth_ctor.decl_tok_start  = tmpl->decl_tok_start + static_cast<u32>(i);
                        synth_ctor.decl_tok_end    = tmpl->decl_tok_start + static_cast<u32>(close + 1u);
                        std::vector<template_arg_t> deduced;
                        if (deduce_template_args_from_call(&synth_ctor, {}, args, deduced))
                            return instantiate_class_or_alias(tmpl, deduced, sp);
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
