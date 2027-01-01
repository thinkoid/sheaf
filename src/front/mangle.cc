#include "xf/front/mangle.hh"

#include <algorithm>
#include <cassert>
#include <charconv>
#include <vector>

#include "xf/front/template.hh"

namespace xf {

namespace {

void append_base36(std::string& out, u32 n) {
    static constexpr char digits[] = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    if (n == 0u) {
        out.push_back('0');
        return;
    }

    char buf[12];
    u32  len = 0u;
    while (n > 0u) {
        buf[len++] = digits[n % 36u];
        n /= 36u;
    }
    while (len > 0u)
        out.push_back(buf[--len]);
}

std::string_view operator_code(cxx_op_t op, u32 arity) noexcept {
    switch (op) {
    case cxx_op_t::plus:          return arity == 0u ? "ps" : "pl";
    case cxx_op_t::minus:         return arity == 0u ? "ng" : "mi";
    case cxx_op_t::mul:           return arity == 0u ? "de" : "ml";
    case cxx_op_t::div:           return "dv";
    case cxx_op_t::mod:           return "rm";
    case cxx_op_t::bit_xor:       return "eo";
    case cxx_op_t::bit_and:       return arity == 0u ? "ad" : "an";
    case cxx_op_t::bit_or:        return "or";
    case cxx_op_t::bit_not:       return "co";
    case cxx_op_t::log_not:       return "nt";
    case cxx_op_t::assign:        return "aS";
    case cxx_op_t::lt:            return "lt";
    case cxx_op_t::gt:            return "gt";
    case cxx_op_t::plus_eq:       return "pL";
    case cxx_op_t::minus_eq:      return "mI";
    case cxx_op_t::mul_eq:        return "mL";
    case cxx_op_t::div_eq:        return "dV";
    case cxx_op_t::mod_eq:        return "rM";
    case cxx_op_t::bit_xor_eq:    return "eO";
    case cxx_op_t::bit_and_eq:    return "aN";
    case cxx_op_t::bit_or_eq:     return "oR";
    case cxx_op_t::shl:           return "ls";
    case cxx_op_t::shr:           return "rs";
    case cxx_op_t::shl_eq:        return "lS";
    case cxx_op_t::shr_eq:        return "rS";
    case cxx_op_t::eq:            return "eq";
    case cxx_op_t::ne:            return "ne";
    case cxx_op_t::le:            return "le";
    case cxx_op_t::ge:            return "ge";
    case cxx_op_t::spaceship:     return "ss";
    case cxx_op_t::log_and:       return "aa";
    case cxx_op_t::log_or:        return "oo";
    case cxx_op_t::inc:           return "pp";
    case cxx_op_t::dec:           return "mm";
    case cxx_op_t::comma:         return "cm";
    case cxx_op_t::arrow_star:    return "pm";
    case cxx_op_t::arrow:         return "pt";
    case cxx_op_t::call:          return "cl";
    case cxx_op_t::subscript:     return "ix";
    case cxx_op_t::op_new:        return "nw";
    case cxx_op_t::op_new_arr:    return "na";
    case cxx_op_t::op_delete:     return "dl";
    case cxx_op_t::op_delete_arr: return "da";
    default:                      return "";
    }
}

void append_source_name(std::string& out, std::string_view name) {
    char buf[24];
    auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), name.size());
    (void)ec;
    out.append(buf, static_cast<std::size_t>(ptr - buf));
    out.append(name.data(), name.size());
}

class mangler_t {
public:
    explicit mangler_t(const interner_t& interner)
        : m_in(interner) {
        m_out.reserve(128u);
        m_subs.reserve(16u);
    }

    std::string take() { return std::move(m_out); }

    void write_raw(std::string_view s) { m_out.append(s.data(), s.size()); }

    bool emit_sub(std::string_view key) {
        for (std::size_t i = 0; i < m_subs.size(); ++i) {
            if (m_subs[i].ty == nullptr && m_subs[i].key == key) {
                m_out.push_back('S');
                if (i > 0u)
                    append_base36(m_out, static_cast<u32>(i - 1u));
                m_out.push_back('_');
                return true;
            }
        }
        return false;
    }

    void add_sub(std::string_view key) {
        for (const sub_entry_t& s : m_subs) {
            if (s.ty == nullptr && s.key == key)
                return;
        }
        m_subs.push_back(sub_entry_t{nullptr, std::string(key)});
    }

    bool emit_type_sub(const type_t* ty) {
        for (std::size_t i = 0; i < m_subs.size(); ++i) {
            if (m_subs[i].ty != nullptr && same_mangle_type(m_subs[i].ty, ty)) {
                m_out.push_back('S');
                if (i > 0u)
                    append_base36(m_out, static_cast<u32>(i - 1u));
                m_out.push_back('_');
                return true;
            }
        }
        return false;
    }

    void add_type_sub(const type_t* ty) {
        for (const sub_entry_t& s : m_subs) {
            if (s.ty != nullptr && same_mangle_type(s.ty, ty))
                return;
        }
        m_subs.push_back(sub_entry_t{ty, {}});
    }

    struct scope_item_t {
        std::string                 name;
        bool                        is_std    = false;
        const template_inst_info_t* tmpl_info = nullptr;
    };

    void collect_ns_chain(const ns_decl_t* ns, std::vector<scope_item_t>& out) const {
        if (ns == nullptr || ns->parent == nullptr)
            return; // global namespace has parent == nullptr
        collect_ns_chain(ns->parent, out);
        if (ns->is_anonymous) {
            out.push_back(scope_item_t{"_GLOBAL__N_1", false, {}});
        } else if (ns->name != sym_invalid) {
            std::string_view sv = m_in.view(ns->name);
            bool             is_std = (ns->parent->parent == nullptr && sv == "std");
            out.push_back(scope_item_t{std::string(sv), is_std, {}});
        }
    }

    void encode_template_arg(const template_arg_t& arg) {
        switch (arg.kind) {
        case tmpl_arg_kind_t::type_arg:
            encode_type(arg.type);
            break;
        case tmpl_arg_kind_t::value_arg:
            if (arg.ref_decl != nullptr) {
                m_out.push_back('X');
                m_out.push_back('L');
                std::string sym = mangle_decl(arg.ref_decl, m_in);
                m_out.append(sym);
                m_out.push_back('E');
                m_out.push_back('E');
                break;
            }
            m_out.push_back('L');
            encode_type(arg.type);
            if (arg.type != nullptr && arg.type->is_bool()) {
                m_out.push_back(arg.ival != 0 ? '1' : '0');
            } else if (arg.ival < 0 && (arg.type == nullptr || arg.type->is_signed())) {
                m_out.push_back('n');
                append_u64(m_out, static_cast<u64>(-(arg.ival + 1)) + 1u);
            } else {
                append_u64(m_out, static_cast<u64>(arg.ival));
            }
            m_out.push_back('E');
            break;
        case tmpl_arg_kind_t::template_arg:
            if (arg.tmpl != nullptr && arg.tmpl->name != sym_invalid)
                append_source_name(m_out, m_in.view(arg.tmpl->name));
            break;
        case tmpl_arg_kind_t::pack_arg:
            m_out.push_back('J');
            for (u32 i = 0; i < arg.pack_count; ++i)
                encode_template_arg(arg.pack_items[i]);
            m_out.push_back('E');
            break;
        case tmpl_arg_kind_t::default_arg:
            break;
        }
    }

    void encode_template_args_inplace(const template_inst_info_t* ti) {
        if (ti == nullptr)
            return;
        m_out.push_back('I');
        for (u32 i = 0; i < ti->arg_count; ++i)
            encode_template_arg(ti->args[i]);
        m_out.push_back('E');
    }

    static void append_u64(std::string& dst, u64 v) {
        char buf[24];
        auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v);
        (void)ec;
        dst.append(buf, static_cast<std::size_t>(ptr - buf));
    }

    static void append_i64(std::string& dst, i64 v) {
        char buf[24];
        auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v);
        (void)ec;
        dst.append(buf, static_cast<std::size_t>(ptr - buf));
    }

    // Unique canonical key for substitution map without mutating m_subs!
    static std::string canonical_ti_key(const template_inst_info_t* ti) {
        if (ti == nullptr)
            return {};
        std::string k;
        k.reserve(static_cast<std::size_t>(ti->arg_count) * 18u + 4u);
        k.push_back('<');
        for (u32 i = 0; i < ti->arg_count; ++i) {
            if (i > 0u) k.push_back(',');
            const auto& a = ti->args[i];
            if (a.kind == tmpl_arg_kind_t::type_arg) {
                k.push_back('T');
                append_u64(k, reinterpret_cast<u64>(a.type));
            } else if (a.kind == tmpl_arg_kind_t::value_arg) {
                k.push_back('V');
                append_u64(k, reinterpret_cast<u64>(a.type));
                k.push_back(':');
                append_i64(k, a.ival);
                if (a.ref_decl != nullptr) {
                    k.push_back('@');
                    append_u64(k, reinterpret_cast<u64>(a.ref_decl));
                }
            } else if (a.kind == tmpl_arg_kind_t::template_arg) {
                k.push_back('M');
                append_u64(k, reinterpret_cast<u64>(a.tmpl));
            } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                k.push_back('P');
                append_u64(k, a.pack_count);
            }
        }
        k.push_back('>');
        return k;
    }

    u64 hash_scoped_parent(const decl_t* fn, u32 depth = 0u) const {
        u64  h     = 14695981039346656037ull;
        auto mix_b = [&](u8 b) {
            h ^= b;
            h *= 1099511628211ull;
        };
        auto mix_u64 = [&](u64 v) {
            for (u32 b = 0u; b < 8u; ++b)
                mix_b(static_cast<u8>((v >> (b * 8u)) & 0xffu));
        };
        auto mix_sv = [&](std::string_view sv) {
            for (unsigned char c : sv)
                mix_b(c);
            mix_b(0xffu);
        };
        auto mix_ns = [&](auto&& self, const ns_decl_t* ns, u32 d) -> void {
            if (ns == nullptr || d > 12u)
                return;
            self(self, ns->parent, d + 1u);
            if (ns->name != sym_invalid)
                mix_sv(m_in.view(ns->name));
            else
                mix_b(0xfdu);
        };
        auto mix_ty = [&](auto&& self_ty, auto&& self_rec, auto&& self_targs, const type_t* t, u32 d) -> void {
            if (t == nullptr || d > 12u) {
                mix_b(0xfeu);
                return;
            }
            mix_b(static_cast<u8>(t->kind));
            mix_b(t->quals);
            if (t->is_reference() || t->is_pointer()) {
                self_ty(self_ty, self_rec, self_targs, t->pointee, d + 1u);
            } else if (t->is_array()) {
                mix_u64(t->arr.count);
                self_ty(self_ty, self_rec, self_targs, t->arr.elem, d + 1u);
            } else if (t->is_func()) {
                mix_u64(t->fn.param_count);
                self_ty(self_ty, self_rec, self_targs, t->fn.ret, d + 1u);
                for (u32 i = 0u; i < t->fn.param_count; ++i)
                    self_ty(self_ty, self_rec, self_targs, t->fn.params[i], d + 1u);
            } else if (t->is_record() && t->record != nullptr) {
                self_rec(self_rec, self_ty, self_targs, t->record, d + 1u);
            } else if (t->is_enum() && t->enm != nullptr) {
                if (t->enm->name != sym_invalid)
                    mix_sv(m_in.view(t->enm->name));
                else
                    mix_b(0xfcu);
            }
        };
        auto mix_targs = [&](auto&& self_targs, auto&& self_ty, auto&& self_rec,
                             const template_arg_t* args, u32 count, u32 d) -> void {
            if (args == nullptr || d > 12u)
                return;
            mix_u64(count);
            for (u32 i = 0u; i < count; ++i) {
                const auto& a = args[i];
                mix_b(static_cast<u8>(a.kind));
                if (a.kind == tmpl_arg_kind_t::type_arg) {
                    self_ty(self_ty, self_rec, self_targs, a.type, d + 1u);
                } else if (a.kind == tmpl_arg_kind_t::value_arg) {
                    mix_u64(static_cast<u64>(a.ival));
                    if (a.ref_decl != nullptr && a.ref_decl->name != sym_invalid)
                        mix_sv(m_in.view(a.ref_decl->name));
                } else if (a.kind == tmpl_arg_kind_t::pack_arg) {
                    self_targs(self_targs, self_ty, self_rec, a.pack_items, a.pack_count, d + 1u);
                }
            }
        };
        auto mix_rec = [&](auto&& self_rec, auto&& self_ty, auto&& self_targs,
                           const record_decl_t* rec, u32 d) -> void {
            if (rec == nullptr || d > 12u) {
                mix_b(0xfbu);
                return;
            }
            if (rec->parent_rec != nullptr)
                self_rec(self_rec, self_ty, self_targs, rec->parent_rec, d + 1u);
            else if (rec->parent_ns != nullptr)
                mix_ns(mix_ns, rec->parent_ns, d + 1u);
            if (rec->name != sym_invalid) {
                mix_sv(m_in.view(rec->name));
                if (rec->parent_func != nullptr && depth + d < 12u)
                    mix_u64(hash_scoped_parent(rec->parent_func, depth + d + 1u));
            } else {
                mix_b(rec->is_lambda ? 0xfau : 0xf9u);
                mix_u64(rec->anon_id);
                if (rec->parent_func != nullptr && depth + d < 12u)
                    mix_u64(hash_scoped_parent(rec->parent_func, depth + d + 1u));
            }
            if (rec->tmpl_info != nullptr)
                self_targs(self_targs, self_ty, self_rec, rec->tmpl_info->args, rec->tmpl_info->arg_count, d + 1u);
        };

        if (fn == nullptr || depth > 12u)
            return h;
        if (fn->parent_rec != nullptr)
            mix_rec(mix_rec, mix_ty, mix_targs, fn->parent_rec, 0u);
        else if (fn->parent_ns != nullptr)
            mix_ns(mix_ns, fn->parent_ns, 0u);
        if (fn->name != sym_invalid)
            mix_sv(m_in.view(fn->name));
        mix_b(static_cast<u8>(fn->op_kind));
        if (fn->type != nullptr && fn->type->is_func()) {
            mix_u64(fn->type->fn.param_count);
            for (u32 i = 0u; i < fn->type->fn.param_count; ++i)
                mix_ty(mix_ty, mix_rec, mix_targs, fn->type->fn.params[i], 0u);
        }
        if (fn->tmpl_info != nullptr)
            mix_targs(mix_targs, mix_ty, mix_rec, fn->tmpl_info->args, fn->tmpl_info->arg_count, 0u);
        return h;
    }

    static void append_hex64(std::string& dst, u64 v) {
        static constexpr char k_hex[] = "0123456789abcdef";
        for (int shift = 60; shift >= 0; shift -= 4)
            dst.push_back(k_hex[(v >> shift) & 0xfu]);
    }

    std::string record_leaf_name(const record_decl_t* rec) const {
        if (rec->name != sym_invalid) {
            if (rec->parent_func != nullptr) {
                std::string s(m_in.view(rec->name));
                s += "_L";
                append_hex64(s, hash_scoped_parent(rec->parent_func));
                return s;
            }
            return std::string(m_in.view(rec->name));
        }
        if (rec->is_lambda) {
            if (rec->parent_func != nullptr) {
                std::string s = "UlvE";
                append_hex64(s, hash_scoped_parent(rec->parent_func));
                s.push_back('_');
                append_u64(s, rec->anon_id);
                s.push_back('_');
                return s;
            }
            return "UlvE" + (rec->anon_id > 1u ? std::to_string(rec->anon_id - 2u) : std::string()) + "_";
        }
        if (rec->parent_func != nullptr) {
            std::string s = "_anon_";
            append_hex64(s, hash_scoped_parent(rec->parent_func));
            s.push_back('_');
            append_u64(s, rec->anon_id);
            return s;
        }
        return "_anon_" + std::to_string(rec->anon_id);
    }

    void collect_record_chain(const record_decl_t* rec, std::vector<scope_item_t>& out) {
        if (rec == nullptr)
            return;
        if (rec->parent_rec != nullptr)
            collect_record_chain(rec->parent_rec, out);
        else if (rec->parent_ns != nullptr)
            collect_ns_chain(rec->parent_ns, out);
        scope_item_t si;
        si.name = record_leaf_name(rec);
        // Out-of-line nested non-template class inside a class template (e.g. `basic_ostream<C,T>::sentry`)
        // carries `tmpl_info` only to drive on-demand completion, NOT its own template argument list.
        // Real member class templates (e.g. `move_only_function<R(Args...)>::func_model<F>`) MUST keep
        // their template argument list!
        bool is_ool_nested_nontmpl = (rec->tmpl_info != nullptr && rec->tmpl_info->is_ool_nested_nontmpl);
        si.tmpl_info               = is_ool_nested_nontmpl ? nullptr : rec->tmpl_info;
        out.push_back(std::move(si));
    }

    void encode_scoped_name(const std::vector<scope_item_t>& prefixes,
                            std::string_view                 leaf_encoded,
                            u16                              method_quals,
                            bool                             record_leaf_sub,
                            const template_inst_info_t*      leaf_ti       = nullptr,
                            std::string_view                 leaf_key_name = {}) {
        std::string_view key_leaf    = leaf_key_name.empty() ? leaf_encoded : leaf_key_name;
        std::string      leaf_ti_key = canonical_ti_key(leaf_ti);

        if (prefixes.empty() && method_quals == 0u) {
            std::string full_unq_key = "N:" + std::string(key_leaf) + leaf_ti_key;
            if (record_leaf_sub && emit_sub(full_unq_key))
                return;
            if (leaf_ti != nullptr && emit_sub("N:" + std::string(key_leaf))) {
                encode_template_args_inplace(leaf_ti);
            } else {
                m_out.append(leaf_encoded.data(), leaf_encoded.size());
                if (leaf_ti != nullptr) {
                    add_sub("N:" + std::string(key_leaf));
                    encode_template_args_inplace(leaf_ti);
                }
            }
            if (record_leaf_sub)
                add_sub(full_unq_key);
            return;
        }

        // Standard shortcut `St` for top-level std::foo when unqualified.
        if (prefixes.size() == 1u && prefixes[0].is_std && method_quals == 0u) {
            std::string full_std_key = "N:std::" + std::string(key_leaf) + leaf_ti_key;
            if (record_leaf_sub && emit_sub(full_std_key))
                return;
            if (leaf_ti != nullptr && emit_sub("N:std::" + std::string(key_leaf))) {
                encode_template_args_inplace(leaf_ti);
            } else {
                m_out += "St";
                m_out.append(leaf_encoded.data(), leaf_encoded.size());
                if (leaf_ti != nullptr) {
                    add_sub("N:std::" + std::string(key_leaf));
                    encode_template_args_inplace(leaf_ti);
                }
            }
            if (record_leaf_sub)
                add_sub(full_std_key);
            return;
        }

        // Precompute template-arg keys and cumulative prefix keys once in O(P) instead of O(P^2).
        std::vector<std::string> p_ti_keys(prefixes.size());
        std::vector<std::string> p_cum_keys(prefixes.size());
        {
            std::string acc = "N:";
            for (std::size_t i = 0u; i < prefixes.size(); ++i) {
                if (i > 0u)
                    acc += "::";
                acc += prefixes[i].name;
                if (prefixes[i].tmpl_info != nullptr) {
                    p_ti_keys[i] = canonical_ti_key(prefixes[i].tmpl_info);
                    acc += p_ti_keys[i];
                }
                p_cum_keys[i] = acc;
            }
        }

        // Check full-name substitution first if recording leaf.
        std::string prefix_leaf_key = p_cum_keys.back() + "::" + std::string(key_leaf);
        std::string full_key        = prefix_leaf_key + leaf_ti_key;
        if (record_leaf_sub && emit_sub(full_key))
            return;

        m_out.push_back('N');

        // Method CV & ref-qualifiers precede prefix in Itanium ABI §5.1.5.
        if ((method_quals & tyf_volatile_method) != 0)
            m_out.push_back('V');
        if ((method_quals & tyf_const_method) != 0)
            m_out.push_back('K');
        if ((method_quals & tyf_lref_method) != 0)
            m_out.push_back('R');
        else if ((method_quals & tyf_rref_method) != 0)
            m_out.push_back('O');

        // Itanium C++ ABI §5.1.8: a nested template-name prefix (`N <prefix> <name>`) is itself
        // a substitution candidate (e.g. `std::__1::allocator` -> `S6_`, emitting `NS6_I<args>EE`).
        if (leaf_ti != nullptr && emit_sub(prefix_leaf_key)) {
            encode_template_args_inplace(leaf_ti);
            m_out.push_back('E');
            if (record_leaf_sub)
                add_sub(full_key);
            return;
        }

        // Emit prefixes with longest matching substitution prefix.
        std::size_t start_idx = 0u;
        for (std::size_t len = prefixes.size(); len > 0u; --len) {
            if (len == 1u && prefixes[0].is_std) {
                m_out += "St";
                start_idx = 1u;
                break;
            }
            if (emit_sub(p_cum_keys[len - 1u])) {
                start_idx = len;
                break;
            }
        }

        std::string running_key = (start_idx > 0u) ? p_cum_keys[start_idx - 1u] : std::string("N:");

        for (std::size_t i = start_idx; i < prefixes.size(); ++i) {
            append_source_name(m_out, prefixes[i].name);
            if (i > 0u) running_key += "::";
            running_key += prefixes[i].name;
            add_sub(running_key);
            if (prefixes[i].tmpl_info != nullptr) {
                encode_template_args_inplace(prefixes[i].tmpl_info);
                running_key += p_ti_keys[i];
                add_sub(running_key);
            }
        }

        m_out.append(leaf_encoded.data(), leaf_encoded.size());
        if (leaf_ti != nullptr) {
            add_sub(prefix_leaf_key);
            encode_template_args_inplace(leaf_ti);
        }
        m_out.push_back('E');

        if (record_leaf_sub)
            add_sub(full_key);
    }

    void encode_record_name(const record_decl_t* rec, bool use_sub) {
        std::vector<scope_item_t> prefixes;
        if (rec->parent_rec != nullptr)
            collect_record_chain(rec->parent_rec, prefixes);
        else if (rec->parent_ns != nullptr)
            collect_ns_chain(rec->parent_ns, prefixes);

        std::string leaf_raw = record_leaf_name(rec);
        std::string leaf_enc;
        if (rec->is_lambda)
            leaf_enc = leaf_raw;
        else
            append_source_name(leaf_enc, leaf_raw);

        encode_scoped_name(prefixes, leaf_enc, 0u, use_sub, rec->tmpl_info, leaf_raw);
    }

    void encode_enum_name(const enum_decl_t* enm) {
        std::vector<scope_item_t> prefixes;
        if (enm->parent_rec != nullptr)
            collect_record_chain(enm->parent_rec, prefixes);
        else if (enm->parent_ns != nullptr)
            collect_ns_chain(enm->parent_ns, prefixes);

        std::string leaf_raw = enm->name != sym_invalid ? std::string(m_in.view(enm->name)) : "_anon_enum";
        std::string leaf_enc;
        append_source_name(leaf_enc, leaf_raw);

        std::string key = "E:";
        for (const auto& p : prefixes) {
            key += p.name;
            key += "::";
        }
        key += leaf_raw;
        if (emit_sub(key))
            return;

        if (prefixes.empty())
            m_out += leaf_enc;
        else
            encode_scoped_name(prefixes, leaf_enc, 0u, false);

        add_sub(key);
    }

    static bool same_mangle_type(const type_t* a, const type_t* b) noexcept {
        if (a == b)
            return true;
        if (a == nullptr || b == nullptr || a->kind != b->kind || a->quals != b->quals)
            return false;
        switch (a->kind) {
        case type_kind_t::pointer_ty:
        case type_kind_t::lvalue_ref_ty:
        case type_kind_t::rvalue_ref_ty:
            return same_mangle_type(a->pointee, b->pointee);
        case type_kind_t::array_ty: {
            bool inc_a = (a->flags & tyf_incomplete_array) != 0;
            bool inc_b = (b->flags & tyf_incomplete_array) != 0;
            return inc_a == inc_b && (inc_a || a->arr.count == b->arr.count)
                && same_mangle_type(a->arr.elem, b->arr.elem);
        }
        case type_kind_t::vector_ty:
            return a->vec.count == b->vec.count && a->vec.is_neon == b->vec.is_neon
                && same_mangle_type(a->vec.elem, b->vec.elem);
        case type_kind_t::record_ty: {
            const record_decl_t* ra = (a->record != nullptr && a->record->frozen_orig != nullptr)
                                          ? a->record->frozen_orig
                                          : a->record;
            const record_decl_t* rb = (b->record != nullptr && b->record->frozen_orig != nullptr)
                                          ? b->record->frozen_orig
                                          : b->record;
            return ra == rb;
        }
        case type_kind_t::enum_ty: {
            const enum_decl_t* ea = (a->enm != nullptr && a->enm->frozen_orig != nullptr)
                                        ? a->enm->frozen_orig
                                        : a->enm;
            const enum_decl_t* eb = (b->enm != nullptr && b->enm->frozen_orig != nullptr)
                                        ? b->enm->frozen_orig
                                        : b->enm;
            return ea == eb;
        }
        case type_kind_t::member_ptr_ty: {
            const record_decl_t* ca = (a->mptr.cls != nullptr && a->mptr.cls->frozen_orig != nullptr)
                                          ? a->mptr.cls->frozen_orig
                                          : a->mptr.cls;
            const record_decl_t* cb = (b->mptr.cls != nullptr && b->mptr.cls->frozen_orig != nullptr)
                                          ? b->mptr.cls->frozen_orig
                                          : b->mptr.cls;
            return ca == cb && same_mangle_type(a->mptr.member, b->mptr.member);
        }
        case type_kind_t::func_ty: {
            static constexpr u16 k_mangle_fn_flags = tyf_const_method | tyf_volatile_method
                                                   | tyf_lref_method | tyf_rref_method | tyf_variadic;
            if (a->fn.param_count != b->fn.param_count
                || (a->flags & k_mangle_fn_flags) != (b->flags & k_mangle_fn_flags)
                || !same_mangle_type(a->fn.ret, b->fn.ret)) {
                return false;
            }
            for (u32 i = 0u; i < a->fn.param_count; ++i) {
                if (!same_mangle_type(a->fn.params[i], b->fn.params[i]))
                    return false;
            }
            return true;
        }
        default:
            return true;
        }
    }

    void encode_type(const type_t* ty) {
        if (ty == nullptr) {
            m_out.push_back('v');
            return;
        }

        if (m_fn_tparam_mask != 0u && m_fn_tparams != nullptr && ty->quals == qual_none) {
            for (u32 k = 0u; k < m_fn_tparams->arg_count && k < 32u; ++k) {
                if ((m_fn_tparam_mask & (1u << k)) != 0u
                    && m_fn_tparams->args[k].kind == tmpl_arg_kind_t::type_arg
                    && same_mangle_type(m_fn_tparams->args[k].type, ty)) {
                    std::string tk = "TP:" + std::to_string(k);
                    if (emit_sub(tk))
                        return;
                    m_out.push_back('T');
                    if (k > 0u)
                        append_u64(m_out, k - 1u);
                    m_out.push_back('_');
                    add_sub(tk);
                    return;
                }
            }
        }

        // CV-qualifiers (on non-reference types) are substitutable as a compound type.
        if (ty->quals != qual_none && !ty->is_reference()) {
            if (m_record_subs && emit_type_sub(ty))
                return;
            if ((ty->quals & qual_restrict) != 0) m_out.push_back('r');
            if ((ty->quals & qual_volatile) != 0) m_out.push_back('V');
            if ((ty->quals & qual_const) != 0)    m_out.push_back('K');
            encode_type(ty->unq);
            if (m_record_subs)
                add_type_sub(ty);
            return;
        }

        switch (ty->kind) {
        case type_kind_t::void_ty:     m_out.push_back('v'); return;
        case type_kind_t::bool_ty:     m_out.push_back('b'); return;
        case type_kind_t::char_ty:     m_out.push_back('c'); return;
        case type_kind_t::schar_ty:    m_out.push_back('a'); return;
        case type_kind_t::uchar_ty:    m_out.push_back('h'); return;
        case type_kind_t::wchar_ty:    m_out.push_back('w'); return;
        case type_kind_t::char8_ty:    m_out += "Du"; return;
        case type_kind_t::char16_ty:   m_out += "Ds"; return;
        case type_kind_t::char32_ty:   m_out += "Di"; return;
        case type_kind_t::short_ty:    m_out.push_back('s'); return;
        case type_kind_t::ushort_ty:   m_out.push_back('t'); return;
        case type_kind_t::int_ty:      m_out.push_back('i'); return;
        case type_kind_t::uint_ty:     m_out.push_back('j'); return;
        case type_kind_t::long_ty:     m_out.push_back('l'); return;
        case type_kind_t::ulong_ty:    m_out.push_back('m'); return;
        case type_kind_t::llong_ty:    m_out.push_back('x'); return;
        case type_kind_t::ullong_ty:   m_out.push_back('y'); return;
        case type_kind_t::int128_ty:   m_out.push_back('n'); return;
        case type_kind_t::uint128_ty:  m_out.push_back('o'); return;
        case type_kind_t::float_ty:    m_out.push_back('f'); return;
        case type_kind_t::double_ty:   m_out.push_back('d'); return;
        case type_kind_t::ldouble_ty:  m_out.push_back('e'); return;
        case type_kind_t::float128_ty: m_out.push_back('g'); return;
        case type_kind_t::nullptr_ty:  m_out += "Dn"; return;

        case type_kind_t::pointer_ty:
        case type_kind_t::lvalue_ref_ty:
        case type_kind_t::rvalue_ref_ty: {
            if (m_record_subs && emit_type_sub(ty))
                return;
            if (ty->kind == type_kind_t::pointer_ty)
                m_out.push_back('P');
            else if (ty->kind == type_kind_t::lvalue_ref_ty)
                m_out.push_back('R');
            else
                m_out.push_back('O');
            encode_type(ty->pointee);
            if (m_record_subs)
                add_type_sub(ty);
            return;
        }

        case type_kind_t::array_ty: {
            if (m_record_subs && emit_type_sub(ty))
                return;
            m_out.push_back('A');
            if ((ty->flags & tyf_incomplete_array) == 0)
                append_u64(m_out, ty->arr.count);
            m_out.push_back('_');
            encode_type(ty->arr.elem);
            if (m_record_subs)
                add_type_sub(ty);
            return;
        }

        case type_kind_t::vector_ty: {
            if (m_record_subs && emit_type_sub(ty))
                return;
            if (ty->vec.is_neon && ty->vec.elem != nullptr) {
                // AAPCS64 C++ ABI §3.1 vendor-extended SIMD vector names (e.g. `12__Uint8x16_t`).
                const type_t* el = ty->vec.elem->unq;
                std::string   nm = "__";
                if (el->is_floating()) {
                    nm += "Float";
                } else if (el->is_signed()) {
                    nm += "Int";
                } else {
                    nm += "Uint";
                }
                append_u64(nm, el->size * 8u);
                nm.push_back('x');
                append_u64(nm, ty->vec.count);
                nm += "_t";
                append_source_name(m_out, nm);
            } else {
                m_out += "Dv";
                append_u64(m_out, ty->vec.count);
                m_out.push_back('_');
                encode_type(ty->vec.elem);
            }
            if (m_record_subs)
                add_type_sub(ty);
            return;
        }

        case type_kind_t::func_ty: {
            if (m_record_subs && emit_type_sub(ty))
                return;
            if ((ty->flags & tyf_volatile_method) != 0) m_out.push_back('V');
            if ((ty->flags & tyf_const_method) != 0)    m_out.push_back('K');
            m_out.push_back('F');
            encode_type(ty->fn.ret);
            encode_bare_fn_params(ty);
            if ((ty->flags & tyf_lref_method) != 0) m_out.push_back('R');
            else if ((ty->flags & tyf_rref_method) != 0) m_out.push_back('O');
            m_out.push_back('E');
            if (m_record_subs)
                add_type_sub(ty);
            return;
        }

        case type_kind_t::member_ptr_ty: {
            if (m_record_subs && emit_type_sub(ty))
                return;
            m_out.push_back('M');
            encode_record_name(ty->mptr.cls, m_record_subs);
            encode_type(ty->mptr.member);
            if (m_record_subs)
                add_type_sub(ty);
            return;
        }

        case type_kind_t::record_ty:
            encode_record_name(ty->record, m_record_subs);
            return;

        case type_kind_t::enum_ty:
            encode_enum_name(ty->enm);
            return;

        default:
            m_out.push_back('v');
            return;
        }
    }

    void encode_bare_fn_params(const type_t* fn_ty) {
        if (fn_ty == nullptr || !fn_ty->is_func()) {
            m_out.push_back('v');
            return;
        }
        bool is_var = (fn_ty->flags & tyf_variadic) != 0;
        if (fn_ty->fn.param_count == 0u && !is_var) {
            m_out.push_back('v');
            return;
        }
        for (u32 i = 0; i < fn_ty->fn.param_count; ++i)
            encode_type(fn_ty->fn.params[i]);
        if (is_var)
            m_out.push_back('z');
    }

    void encode_decl_encoding(const decl_t* d,
                              bool          override_special,
                              std::string_view special_tag) {
        // Function-local static variable: Z<fn-encoding>E<var-name>
        if (d->kind == decl_kind_t::var_decl && d->parent_func != nullptr) {
            m_out.push_back('Z');
            encode_decl_encoding(d->parent_func, false, "");
            m_out.push_back('E');
            append_source_name(m_out, m_in.view(d->name));
            return;
        }

        std::vector<scope_item_t> prefixes;
        if (d->parent_rec != nullptr)
            collect_record_chain(d->parent_rec, prefixes);
        else if (d->parent_ns != nullptr)
            collect_ns_chain(d->parent_ns, prefixes);

        std::string leaf_enc;
        if (override_special) {
            leaf_enc.assign(special_tag.data(), special_tag.size());
        } else if (d->cxx_flags & df_conv_op) {
            mangler_t cv(m_in);
            cv.m_out = "cv";
            cv.encode_type(d->type != nullptr && d->type->is_func() ? d->type->fn.ret : nullptr);
            leaf_enc = cv.take();
        } else if (d->op_kind != cxx_op_t::none) {
            u32 arity = (d->type != nullptr && d->type->is_func()) ? d->type->fn.param_count : 0u;
            if (!d->is_method() && arity > 0u)
                arity -= 1u;
            std::string_view code = operator_code(d->op_kind, arity);
            leaf_enc.assign(code.data(), code.size());
        } else if (std::string_view nm = m_in.view(d->name); nm.starts_with("operator\"\"")) {
            // Itanium ABI §5.1.6: literal operator `operator""_suf` -> `li <source-name>`.
            std::string_view suf = nm.substr(10u);
            while (!suf.empty() && suf.front() == ' ')
                suf.remove_prefix(1u);
            leaf_enc = "li";
            append_source_name(leaf_enc, suf);
        } else if (std::string_view nm = m_in.view(d->name); nm == "operator new") {
            leaf_enc = "nw";
        } else if (std::string_view nm = m_in.view(d->name); nm == "operator new[]") {
            leaf_enc = "na";
        } else if (std::string_view nm = m_in.view(d->name); nm == "operator delete") {
            leaf_enc = "dl";
        } else if (std::string_view nm = m_in.view(d->name); nm == "operator delete[]") {
            leaf_enc = "da";
        } else {
            append_source_name(leaf_enc, m_in.view(d->name));
        }

        u16 method_quals = 0u;
        if (d->is_method() && !d->has_explicit_obj() && d->type != nullptr && d->type->is_func()) {
            method_quals = static_cast<u16>(
                d->type->flags & (tyf_const_method | tyf_volatile_method | tyf_lref_method | tyf_rref_method));
        }

        // Itanium ABI §5.1.5: explicit object member functions (`deducing this`) encode `H` before parameters.
        encode_scoped_name(prefixes, leaf_enc, method_quals, false, d->tmpl_info);

        if (d->kind == decl_kind_t::func_decl) {
            // Function template specializations encode return type before bare parameter types!
            if (d->tmpl_info != nullptr && !d->is_ctor() && !d->is_dtor() && (d->cxx_flags & df_conv_op) == 0
                && d->type != nullptr && d->type->is_func()) {
                u32 mask = 0u;
                if (const template_decl_t* pri = d->tmpl_info->primary;
                    pri != nullptr && pri->tok_base != nullptr && pri->decl_tok_end > pri->decl_tok_start
                    && pri->param_count > 0u && d->type->fn.ret != nullptr && d->type->fn.ret->is_record()
                    && d->type->fn.ret->record != nullptr && d->type->fn.ret->record->tmpl_info != nullptr) {
                    u32 name_pos = pri->decl_tok_end;
                    for (u32 ti = pri->decl_tok_start; ti < pri->decl_tok_end; ++ti) {
                        if (pri->tok_base[ti].kind == tok_kind_t::ident && pri->tok_base[ti].sym == pri->name) {
                            name_pos = ti;
                            break;
                        }
                    }
                    for (u32 k = 0u; k < pri->param_count && k < d->tmpl_info->arg_count && k < 32u; ++k) {
                        if (pri->params[k].kind != tmpl_param_kind_t::type_param || pri->params[k].name == sym_invalid)
                            continue;
                        for (u32 ti = pri->decl_tok_start; ti < name_pos; ++ti) {
                            if (pri->tok_base[ti].kind == tok_kind_t::ident
                                && pri->tok_base[ti].sym == pri->params[k].name) {
                                mask |= (1u << k);
                                break;
                            }
                        }
                    }
                }
                m_fn_tparams     = d->tmpl_info;
                m_fn_tparam_mask = mask;
                encode_type(d->type->fn.ret);
                m_fn_tparams     = nullptr;
                m_fn_tparam_mask = 0u;
            }
            if (d->has_explicit_obj())
                m_out.push_back('H');
            encode_bare_fn_params(d->type);
        }
    }

private:
    struct sub_entry_t {
        const type_t* ty = nullptr;
        std::string   key;
    };

    const interner_t&           m_in;
    std::string                 m_out;
    std::vector<sub_entry_t>    m_subs;
    bool                        m_record_subs    = true;
    const template_inst_info_t* m_fn_tparams     = nullptr;
    u32                         m_fn_tparam_mask = 0u;
};

bool is_unmangled_decl(const decl_t* d, const interner_t& in) noexcept {
    if (d == nullptr)
        return true;

    if (d->is_extern_c())
        return true;

    if (d->kind == decl_kind_t::func_decl && d->parent_rec == nullptr
        && (d->parent_ns == nullptr || d->parent_ns->parent == nullptr)
        && d->name != sym_invalid && in.view(d->name) == "main") {
        return true;
    }

    // Global-scope variables (outside namespaces/classes and not function-local) are unmangled in Itanium ABI.
    if (d->kind == decl_kind_t::var_decl && d->parent_rec == nullptr && d->parent_func == nullptr
        && (d->parent_ns == nullptr || d->parent_ns->parent == nullptr)) {
        return true;
    }

    return false;
}

} // namespace

std::string mangle_decl(const decl_t* d, const interner_t& interner) {
    if (d == nullptr)
        return "__xf_null";

    if (is_unmangled_decl(d, interner))
        return d->name != sym_invalid ? std::string(interner.view(d->name)) : "__xf_anon";

    if (d->is_ctor())
        return mangle_ctor(d, ctor_kind_t::complete, interner);
    if (d->is_dtor())
        return mangle_dtor(d, dtor_kind_t::complete, interner);

    mangler_t m(interner);
    m.write_raw("_Z");
    m.encode_decl_encoding(d, false, "");

    return m.take();
}

std::string mangle_ctor(const decl_t* d, ctor_kind_t kind, const interner_t& interner) {
    mangler_t m(interner);
    m.write_raw("_Z");
    m.encode_decl_encoding(d, true, kind == ctor_kind_t::complete ? "C1" : "C2");

    return m.take();
}

std::string mangle_dtor(const decl_t* d, dtor_kind_t kind, const interner_t& interner) {
    mangler_t m(interner);
    m.write_raw("_Z");
    std::string_view tag = (kind == dtor_kind_t::deleting)
                               ? "D0"
                               : (kind == dtor_kind_t::complete ? "D1" : "D2");
    m.encode_decl_encoding(d, true, tag);

    return m.take();
}

std::string mangle_type(const type_t* ty, const interner_t& interner) {
    mangler_t m(interner);
    m.encode_type(ty);

    return m.take();
}

std::string mangle_record_name(const record_decl_t* rec, const interner_t& interner) {
    mangler_t m(interner);
    m.encode_record_name(rec, false);

    return m.take();
}

std::string mangle_vtable(const record_decl_t* rec, const interner_t& interner) {
    return "_ZTV" + mangle_record_name(rec, interner);
}

std::string mangle_vtt(const record_decl_t* rec, const interner_t& interner) {
    return "_ZTT" + mangle_record_name(rec, interner);
}

std::string mangle_ctor_vtable(const record_decl_t* derived, u64 offset, const record_decl_t* base,
                               const interner_t& interner) {
    return "_ZTC" + mangle_record_name(derived, interner) + std::to_string(offset)
         + "_" + mangle_record_name(base, interner);
}

std::string mangle_rtti(const type_t* ty, const interner_t& interner) {
    return "_ZTI" + mangle_type(ty, interner);
}

std::string mangle_rtti_name(const type_t* ty, const interner_t& interner) {
    return "_ZTS" + mangle_type(ty, interner);
}

std::string mangle_rtti_name_string(const type_t* ty, const interner_t& interner) {
    return mangle_type(ty, interner);
}

std::string mangle_guard(const decl_t* var, const interner_t& interner) {
    mangler_t m(interner);
    m.write_raw("_ZGV");
    m.encode_decl_encoding(var, false, "");

    return m.take();
}

std::string mangle_nv_thunk(const decl_t* fn, i64 this_adj, i64 ret_adj,
                            bool is_dtor, dtor_kind_t dk, const interner_t& interner) {
    std::string target = is_dtor ? mangle_dtor(fn, dk, interner) : mangle_decl(fn, interner);
    // Strip leading "_Z" from target.
    std::string_view enc = target.size() >= 2u && target[0] == '_' && target[1] == 'Z'
                               ? std::string_view(target).substr(2u)
                               : std::string_view(target);

    auto fmt_off = [](i64 v) -> std::string {
        if (v < 0)
            return "n" + std::to_string(-v);
        return std::to_string(v);
    };

    std::string out = "_ZT";
    if (ret_adj != 0) {
        out += "ch" + fmt_off(this_adj) + "_h" + fmt_off(ret_adj) + "_";
    } else {
        out += "h" + fmt_off(this_adj) + "_";
    }
    out.append(enc.data(), enc.size());

    return out;
}

std::string mangle_v_thunk(const decl_t* fn, i64 vcall_off, i64 ret_adj,
                           bool is_dtor, dtor_kind_t dk, const interner_t& interner) {
    std::string target = is_dtor ? mangle_dtor(fn, dk, interner) : mangle_decl(fn, interner);
    std::string_view enc = target.size() >= 2u && target[0] == '_' && target[1] == 'Z'
                               ? std::string_view(target).substr(2u)
                               : std::string_view(target);

    auto fmt_off = [](i64 v) -> std::string {
        if (v < 0)
            return "n" + std::to_string(-v);
        return std::to_string(v);
    };

    std::string out = "_ZT";
    if (ret_adj != 0) {
        out += "cv0_" + fmt_off(vcall_off) + "_h" + fmt_off(ret_adj) + "_";
    } else {
        out += "v0_" + fmt_off(vcall_off) + "_";
    }
    out.append(enc.data(), enc.size());

    return out;
}

} // namespace xf
