#include "lower_impl.hh"

#include <sys/resource.h>

#include <algorithm>
#include <cassert>
#include <cctype>
#include <chrono>
#include <cstring>

#include "xf/front/constexpr.hh"

namespace xf::ir::detail {

static u32 str_lit_unit_bytes(std::string_view lit) noexcept {
    if (lit.starts_with("U\"") || lit.starts_with("UR\"")
        || lit.starts_with("L\"") || lit.starts_with("LR\""))
        return 4u;
    if (lit.starts_with("u\"") || lit.starts_with("uR\""))
        return 2u;
    return 1u;
}

static u32 decode_utf8_cp(std::string_view s, std::size_t& idx, std::size_t end) noexcept {
    u8 b0 = static_cast<u8>(s[idx]);
    if (b0 < 0x80u)
        return b0;
    if ((b0 & 0xe0u) == 0xc0u && idx + 1u < end) {
        u32 cp = (static_cast<u32>(b0 & 0x1fu) << 6) | static_cast<u32>(static_cast<u8>(s[idx + 1u]) & 0x3fu);
        idx += 1u;
        return cp;
    }
    if ((b0 & 0xf0u) == 0xe0u && idx + 2u < end) {
        u32 cp = (static_cast<u32>(b0 & 0x0fu) << 12)
               | (static_cast<u32>(static_cast<u8>(s[idx + 1u]) & 0x3fu) << 6)
               | static_cast<u32>(static_cast<u8>(s[idx + 2u]) & 0x3fu);
        idx += 2u;
        return cp;
    }
    if ((b0 & 0xf8u) == 0xf0u && idx + 3u < end) {
        u32 cp = (static_cast<u32>(b0 & 0x07u) << 18)
               | (static_cast<u32>(static_cast<u8>(s[idx + 1u]) & 0x3fu) << 12)
               | (static_cast<u32>(static_cast<u8>(s[idx + 2u]) & 0x3fu) << 6)
               | static_cast<u32>(static_cast<u8>(s[idx + 3u]) & 0x3fu);
        idx += 3u;
        return cp;
    }
    return b0;
}

static void push_cp_encoded(std::vector<u8>& bytes, u32 cp, u32 unit_bytes) {
    if (unit_bytes == 4u) {
        bytes.push_back(static_cast<u8>(cp & 0xffu));
        bytes.push_back(static_cast<u8>((cp >> 8) & 0xffu));
        bytes.push_back(static_cast<u8>((cp >> 16) & 0xffu));
        bytes.push_back(static_cast<u8>((cp >> 24) & 0xffu));
    } else if (unit_bytes == 2u) {
        if (cp <= 0xffffu) {
            bytes.push_back(static_cast<u8>(cp & 0xffu));
            bytes.push_back(static_cast<u8>((cp >> 8) & 0xffu));
        } else {
            u32 v  = cp - 0x10000u;
            u16 hi = static_cast<u16>(0xd800u | (v >> 10));
            u16 lo = static_cast<u16>(0xdc00u | (v & 0x3ffu));
            bytes.push_back(static_cast<u8>(hi & 0xffu));
            bytes.push_back(static_cast<u8>((hi >> 8) & 0xffu));
            bytes.push_back(static_cast<u8>(lo & 0xffu));
            bytes.push_back(static_cast<u8>((lo >> 8) & 0xffu));
        }
    } else {
        if (cp < 0x80u) {
            bytes.push_back(static_cast<u8>(cp));
        } else if (cp < 0x800u) {
            bytes.push_back(static_cast<u8>(0xc0u | (cp >> 6)));
            bytes.push_back(static_cast<u8>(0x80u | (cp & 0x3fu)));
        } else if (cp < 0x10000u) {
            bytes.push_back(static_cast<u8>(0xe0u | (cp >> 12)));
            bytes.push_back(static_cast<u8>(0x80u | ((cp >> 6) & 0x3fu)));
            bytes.push_back(static_cast<u8>(0x80u | (cp & 0x3fu)));
        } else {
            bytes.push_back(static_cast<u8>(0xf0u | (cp >> 18)));
            bytes.push_back(static_cast<u8>(0x80u | ((cp >> 12) & 0x3fu)));
            bytes.push_back(static_cast<u8>(0x80u | ((cp >> 6) & 0x3fu)));
            bytes.push_back(static_cast<u8>(0x80u | (cp & 0x3fu)));
        }
    }
}

std::vector<u8> decode_c_string(std::string_view lit) {
    u32             unit_bytes = str_lit_unit_bytes(lit);
    std::vector<u8> bytes;
    std::size_t     q0 = lit.find('"');
    std::size_t     q1 = lit.rfind('"');
    if (q0 == std::string_view::npos || q1 <= q0) {
        bytes.resize(unit_bytes, 0u);
        return bytes;
    }

    auto push_unit = [&](u32 v) {
        if (unit_bytes == 1u) {
            bytes.push_back(static_cast<u8>(v & 0xffu));
        } else if (unit_bytes == 2u) {
            bytes.push_back(static_cast<u8>(v & 0xffu));
            bytes.push_back(static_cast<u8>((v >> 8) & 0xffu));
        } else {
            bytes.push_back(static_cast<u8>(v & 0xffu));
            bytes.push_back(static_cast<u8>((v >> 8) & 0xffu));
            bytes.push_back(static_cast<u8>((v >> 16) & 0xffu));
            bytes.push_back(static_cast<u8>((v >> 24) & 0xffu));
        }
    };

    // C++11 raw string literal: `[u8|u|U|L]R"delim(content)delim"` (no escape processing).
    if (q0 > 0u && lit[q0 - 1u] == 'R') {
        std::size_t lp = lit.find('(', q0 + 1u);
        if (lp != std::string_view::npos && lp < q1) {
            std::size_t delim_len = lp - (q0 + 1u);
            if (q1 >= lp + 1u + delim_len + 1u && lit[q1 - delim_len - 1u] == ')') {
                std::size_t start = lp + 1u;
                std::size_t end   = q1 - delim_len - 1u;
                bytes.reserve((end - start + 1u) * unit_bytes);
                for (std::size_t i = start; i < end; ++i) {
                    if (unit_bytes == 1u)
                        bytes.push_back(static_cast<u8>(lit[i]));
                    else
                        push_cp_encoded(bytes, decode_utf8_cp(lit, i, end), unit_bytes);
                }
                for (u32 k = 0; k < unit_bytes; ++k)
                    bytes.push_back(0u);
                return bytes;
            }
        }
    }

    bytes.reserve((q1 - q0) * unit_bytes);
    for (std::size_t i = q0 + 1u; i < q1; ++i) {
        if (lit[i] == '\\' && i + 1u < q1) {
            ++i;
            char e = lit[i];
            switch (e) {
            case 'n':  push_unit('\n'); break;
            case 'r':  push_unit('\r'); break;
            case 't':  push_unit('\t'); break;
            case 'v':  push_unit('\v'); break;
            case 'f':  push_unit('\f'); break;
            case 'a':  push_unit('\a'); break;
            case 'b':  push_unit('\b'); break;
            case '\\': push_unit('\\'); break;
            case '\'': push_unit('\''); break;
            case '"':  push_unit('"'); break;
            case '?':  push_unit('?'); break;
            case 'x': {
                u32 v = 0u;
                while (i + 1u < q1 && std::isxdigit(static_cast<unsigned char>(lit[i + 1u]))) {
                    char c = lit[++i];
                    u32  d = (c >= '0' && c <= '9')
                                 ? static_cast<u32>(c - '0')
                                 : static_cast<u32>(10 + std::tolower(static_cast<unsigned char>(c)) - 'a');
                    v      = (v << 4) | d;
                }
                push_unit(v);
                break;
            }
            case 'u':
            case 'U': {
                u32 nhex = (e == 'u') ? 4u : 8u;
                u32 cp   = 0u;
                for (u32 k = 0; k < nhex && i + 1u < q1 && std::isxdigit(static_cast<unsigned char>(lit[i + 1u])); ++k) {
                    char c = lit[++i];
                    u32  d = (c >= '0' && c <= '9')
                                 ? static_cast<u32>(c - '0')
                                 : static_cast<u32>(10 + std::tolower(static_cast<unsigned char>(c)) - 'a');
                    cp     = (cp << 4) | d;
                }
                push_cp_encoded(bytes, cp, unit_bytes);
                break;
            }
            default:
                if (e >= '0' && e <= '7') {
                    u32 v = static_cast<u32>(e - '0');
                    for (int k = 0; k < 2 && i + 1u < q1 && lit[i + 1u] >= '0' && lit[i + 1u] <= '7'; ++k)
                        v = (v << 3) | static_cast<u32>(lit[++i] - '0');
                    push_unit(v);
                } else {
                    push_unit(static_cast<u8>(e));
                }
                break;
            }
        } else if (unit_bytes == 1u) {
            bytes.push_back(static_cast<u8>(lit[i]));
        } else {
            push_cp_encoded(bytes, decode_utf8_cp(lit, i, q1), unit_bytes);
        }
    }

    for (u32 k = 0; k < unit_bytes; ++k)
        bytes.push_back(0u);

    return bytes;
}

val_ty_t int_ty_for_size(u64 bytes) noexcept {
    if (bytes <= 1u) return val_ty_t::i8;
    if (bytes <= 2u) return val_ty_t::i16;
    if (bytes <= 4u) return val_ty_t::i32;

    return val_ty_t::i64;
}

u32 int_bits(val_ty_t t) noexcept {
    switch (t) {
    case val_ty_t::i1:  return 1u;
    case val_ty_t::i8:  return 8u;
    case val_ty_t::i16: return 16u;
    case val_ty_t::i32: return 32u;
    case val_ty_t::i64:  return 64u;
    case val_ty_t::i128: return 128u;
    default:            return 64u;
    }
}

lowerer_t::lowerer_t(tu_t& tu, interner_t& interner, target_spec_t target,
                     odr_cache_t* odr_cache, u64 odr_lookup_digest, u64 odr_dialect_flags)
    : m_tu(tu),
      m_interner(interner),
      m_odr_cache(odr_cache),
      m_odr_lookup_digest(odr_lookup_digest),
      m_odr_dialect_flags(odr_dialect_flags) {
    m_mod.target = target;
}

bool lowerer_t::type_is_signed(const type_t* ty) const noexcept {
    if (ty == nullptr)
        return true;
    ty = ty->non_ref();
    if (ty->kind == type_kind_t::char_ty)
        return m_tu.types.char_is_signed();

    return ty->is_signed();
}

std::string lowerer_t::decl_symbol_name(decl_t* d) const {
    if (d == nullptr)
        return "__xf_anon";
    if (d->asm_name != sym_invalid) {
        std::string_view sv = m_interner.view(d->asm_name);
        if (!sv.empty() && sv.front() == '\x01')
            sv.remove_prefix(1u);
        return std::string(sv);
    }
    if (m_tu.cpp_mode) {
        if (d->mangled_name != nullptr)
            return std::string(d->mangled_name);
        if ((d->flags & decl_flag_frozen) != 0 || m_tu.has_snapshot) {
            if (auto it = m_frozen_mangled.find(d); it != m_frozen_mangled.end())
                return std::string(it->second);
            std::string ms      = mangle_decl(d, m_interner);
            const char* copied  = m_tu.sema_arena.copy_string(ms).data();
            m_frozen_mangled[d] = copied;
            return ms;
        }
        std::string ms  = mangle_decl(d, m_interner);
        d->mangled_name = m_tu.sema_arena.copy_string(ms).data();
        return ms;
    }

    return d->name != sym_invalid ? std::string(m_interner.view(d->name)) : "__xf_anon";
}

abi_sig_t lowerer_t::classify_method_type_sig(const type_t* fn_ty, bool has_vtt) const {
    abi_sig_t base = classify_func_sig(fn_ty, m_mod.target, m_tu.types.char_is_signed(), &m_tu.types);
    abi_sig_t res;
    res.ret         = base.ret;
    res.is_variadic = base.is_variadic;

    abi_arg_t ptr_a;
    ptr_a.kind      = abi_kind_t::direct;
    ptr_a.direct_ty = val_ty_t::ptr;
    ptr_a.size      = 8u;
    ptr_a.align     = 8u;

    res.params.push_back(ptr_a); // implicit `this`
    if (has_vtt)
        res.params.push_back(ptr_a); // implicit VTT parameter for C2/D2 with virtual bases

    for (const abi_arg_t& p : base.params)
        res.params.push_back(p);
    res.fixed_params = static_cast<u32>(res.params.size());

    return res;
}

abi_sig_t lowerer_t::classify_decl_sig(decl_t* d) const {
    const type_t* fty = m_tu.fn_type(d);
    if (d != nullptr && d->is_method() && (d->cxx_flags & df_static_member) == 0 && !d->has_explicit_obj())
        return classify_method_type_sig(fty, false);

    return classify_func_sig(fty, m_mod.target, m_tu.types.char_is_signed(), &m_tu.types);
}

namespace {

bool is_in_anon_ns(const ns_decl_t* ns) noexcept {
    for (; ns != nullptr; ns = ns->parent) {
        if (ns->is_anonymous)
            return true;
    }

    return false;
}

} // namespace

bool lowerer_t::is_root_func(const decl_t* d) const noexcept {
    if (d == nullptr || d->kind != decl_kind_t::func_decl)
        return false;
    if (d->is_deleted() || d->is_pure() || m_tu.is_extern_tmpl_func(d))
        return false;
    if (m_tu.fn_body(d) == nullptr && !d->is_defaulted())
        return false;
    if ((m_tu.fn_cxx_flags(d) & df_explicit_inst) != 0)
        return true;

    // Internal-linkage functions (static, anonymous namespace, lambdas) are never roots;
    // they are emitted on demand only when reachable from a TU root.
    if (((d->storage & sc_static) != 0 && !d->is_method()) || is_in_anon_ns(d->parent_ns))
        return false;
    if (d->parent_rec != nullptr) {
        if (d->parent_rec->is_lambda || is_in_anon_ns(d->parent_rec->parent_ns))
            return false;
        if (d->parent_rec->tmpl_info != nullptr)
            return false;
    }

    // Inline, in-class, implicit, template-instantiation, and constexpr/consteval definitions
    // have vague linkage and are emitted on demand only when ODR-referenced.
    if ((d->cxx_flags & (df_in_class_defined | df_implicit | df_is_template_inst | df_constexpr | df_consteval)) != 0)
        return false;
    if ((d->storage & sc_inline) != 0) {
        // C99 `extern inline` emits an external definition; C++ `inline` is linkonce_odr.
        if (m_tu.cpp_mode || (d->storage & sc_extern) == 0)
            return false;
    }

    return true;
}

bool lowerer_t::is_root_global(const decl_t* d) const {
    if (d == nullptr || d->kind != decl_kind_t::var_decl)
        return false;
    u16     dstor = m_tu.decl_storage(d);
    u32     dcxx  = m_tu.fn_cxx_flags(d);
    expr_t* dinit = m_tu.var_init(d);
    if ((dstor & sc_extern) != 0 && dinit == nullptr)
        return false;

    bool is_inited_static_const = (dcxx & df_static_member) != 0 && (dcxx & df_is_defined) == 0
                               && dinit != nullptr
                               && ((d->type != nullptr && d->type->is_const())
                                   || (d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr));
    if ((dcxx & df_static_member) != 0 && (dcxx & df_is_defined) == 0
        && (dstor & sc_inline) == 0 && !is_inited_static_const) {
        return false;
    }

    // Non-template, non-constexpr globals with dynamic initialization or non-trivial destructors
    // have observable startup/shutdown side effects (e.g. `std::ios_base::Init`), so they remain
    // TU roots.  `constexpr`/`constinit` variables with trivial destructors are constant-initialized
    // by the standard and never have dynamic startup side effects.
    const record_decl_t* drec = (d->type != nullptr && d->type->is_record())
                                    ? m_tu.types.resolve_record(d->type->record)
                                    : nullptr;
    bool needs_dtor   = m_tu.cpp_mode && drec != nullptr && !drec->is_trivially_destructible;
    bool is_const_var = d->is_constexpr() || (dcxx & df_constinit) != 0;
    bool has_dyn_init = m_tu.cpp_mode && !is_const_var && dinit != nullptr
                     && !is_const_init_expr(d->type, dinit);
    if (has_dyn_init || needs_dtor) {
        if ((d->cxx_flags & df_is_template_inst) != 0
            || (d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr)) {
            return false;
        }
        return true;
    }

    // Constant-initialized internal or vague-linkage globals are emitted on demand only.
    if (((d->storage & sc_static) != 0 && (d->cxx_flags & df_static_member) == 0)
        || is_in_anon_ns(d->parent_ns)) {
        return false;
    }
    if (d->parent_rec != nullptr
        && (d->parent_rec->is_lambda || is_in_anon_ns(d->parent_rec->parent_ns)
            || d->parent_rec->tmpl_info != nullptr)) {
        return false;
    }
    if (m_tu.cpp_mode
        && ((d->storage & sc_inline) != 0
            || (d->cxx_flags & (df_in_class_defined | df_is_template_inst | df_constexpr | df_consteval)) != 0
            || is_inited_static_const)) {
        return false;
    }

    return true;
}

void lowerer_t::enqueue_root_func(decl_t* d) {
    if (d == nullptr)
        return;
    if (d->is_ctor()) {
        ensure_ctor(d, ctor_kind_t::complete);
        ensure_ctor(d, ctor_kind_t::base);
        return;
    }
    if (d->is_dtor()) {
        ensure_dtor(d, dtor_kind_t::base);
        ensure_dtor(d, dtor_kind_t::complete);
        if (d->is_virtual())
            ensure_dtor(d, dtor_kind_t::deleting);
        return;
    }
    ensure_func(d);
}

void lowerer_t::init_global_decl(decl_t* d) {
    if (d == nullptr)
        return;
    u32 gid = ensure_global(d);
    if (m_mod.globals[gid].is_declaration)
        return;
    if (!m_inited_globals.insert(gid).second)
        return;

    bool needs_dtor = m_tu.cpp_mode && d->type != nullptr && d->type->is_record()
                   && d->type->record != nullptr && !d->type->record->is_trivially_destructible;
    bool needs_ctor = m_tu.cpp_mode && d->type != nullptr && d->type->is_record()
                   && d->type->record != nullptr && !d->type->record->is_trivial
                   && d->type->record->default_ctor != nullptr
                   && !d->type->record->default_ctor->is_constexpr();
    // Empty constexpr tag/CPO records (e.g. std::in_place_t, std::nullopt_t) carry no data
    // fields and need no runtime startup constructor call.
    bool empty_const_rec = m_tu.cpp_mode && !needs_dtor && d->type != nullptr && d->type->is_record()
                        && d->type->record != nullptr && d->type->record->is_empty
                        && (d->is_constexpr() || (d->cxx_flags & df_constinit) != 0);
    if (empty_const_rec)
        return;

    expr_t* vinit = m_tu.var_init(d);
    if (vinit != nullptr) {
        bool try_static_ce = (d->is_constexpr() || (d->cxx_flags & df_constinit) != 0
                              || (vinit->kind == expr_kind_t::construct_ex
                                  && vinit->ctor.ctor != nullptr
                                  && vinit->ctor.ctor->is_constexpr()));
        if (m_tu.cpp_mode && !needs_dtor && try_static_ce
            && !is_const_init_expr(d->type, vinit)) {
            std::vector<u8> cbytes;
            if (eval_constexpr_bytes(d->type, vinit, m_tu, m_interner, cbytes)
                && cbytes.size() == m_mod.globals[gid].byte_size) {
                bool all_zero = true;
                for (u8 b : cbytes) {
                    if (b != 0u) {
                        all_zero = false;
                        break;
                    }
                }
                if (!all_zero)
                    m_mod.globals[gid].init_bytes = std::move(cbytes);
                m_mod.globals[gid].is_const = (d->type != nullptr && d->type->is_const());
                return;
            }
        }
        if (m_tu.cpp_mode && (!is_const_init_expr(d->type, vinit) || needs_dtor)) {
            m_mod.globals[gid].is_declaration = false;
            m_mod.globals[gid].is_const       = false;
            m_dyn_init_globals.push_back(d);
        } else {
            fill_global_init(gid, d->type, vinit);
        }
    } else if (needs_dtor || needs_ctor) {
        m_mod.globals[gid].is_declaration = false;
        m_mod.globals[gid].is_const       = false;
        m_dyn_init_globals.push_back(d);
    }
}

u32 lowerer_t::ensure_func(decl_t* d) {
    if (d->is_ctor())
        return ensure_ctor(d, ctor_kind_t::complete);
    if (d->is_dtor())
        return ensure_dtor(d, dtor_kind_t::complete);

    auto it = m_func_map.find(d);
    if (it != m_func_map.end())
        return it->second;

    decl_t*     orig_d = d;
    std::string name   = decl_symbol_name(d);
    auto        nit    = m_func_by_name.find(name);
    if (nit != m_func_by_name.end()) {
        u32  fid     = nit->second;
        if (d->is_dtor() || (d->type != nullptr && (d->type->flags & tyf_noexcept) != 0))
            m_mod.funcs[fid].is_nounwind = true;
        bool has_def = !m_tu.is_extern_tmpl_func(d)
                    && (m_tu.fn_body(d) != nullptr || d->is_defaulted()
                        || (m_tu.fn_cxx_flags(d) & df_odr_cached) != 0);
        if (has_def) {
            m_mod.funcs[fid].is_declaration = false;
            m_mod.funcs[fid].sig            = classify_decl_sig(d);
            if ((d->storage & sc_static) != 0 && !d->is_method())
                m_mod.funcs[fid].linkage = linkage_t::internal;
            if (!m_lowered_funcs.contains(fid))
                m_pending_funcs.push_back(pending_func_t{d, pending_func_t::kind_t::normal});
        }
        m_func_map[orig_d] = fid;
        return fid;
    }

    // Resolve unmerged forward declaration against a same-TU definition if one exists.
    if (!m_tu.is_extern_tmpl_func(d) && m_tu.fn_body(d) == nullptr && !d->is_defaulted()
        && (m_tu.fn_cxx_flags(d) & df_odr_cached) == 0 && d->name != sym_invalid) {
        auto dit = m_defined_funcs_by_sym.find(d->name);
        if (dit != m_defined_funcs_by_sym.end()) {
            for (decl_t* cand : dit->second) {
                if (cand != d && decl_symbol_name(cand) == name) {
                    d = cand;
                    break;
                }
            }
        }
    }

    bool   is_ext_tmpl = m_tu.is_extern_tmpl_func(d);
    bool   has_def     = !is_ext_tmpl
                      && (m_tu.fn_body(d) != nullptr || d->is_defaulted()
                          || (m_tu.fn_cxx_flags(d) & df_odr_cached) != 0);
    func_t fn;
    fn.name           = name;
    fn.is_declaration = !has_def;
    fn.is_nounwind    = d->is_dtor() || (d->type != nullptr && (d->type->flags & tyf_noexcept) != 0);
    fn.sig            = classify_decl_sig(d);

    bool in_anon_ns = is_in_anon_ns(d->parent_ns)
                   || (d->parent_rec != nullptr && is_in_anon_ns(d->parent_rec->parent_ns));
    bool is_tmpl_mem = d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr;

    if (is_ext_tmpl) {
        fn.linkage = linkage_t::external;
    } else if (((d->storage & sc_static) != 0 && !d->is_method()) || in_anon_ns
        || (d->parent_rec != nullptr && d->parent_rec->is_lambda)) {
        fn.linkage = linkage_t::internal;
    } else if (m_tu.cpp_mode && ((d->storage & sc_inline) != 0 || (d->cxx_flags & df_in_class_defined) != 0
                                 || (d->cxx_flags & df_is_template_inst) != 0 || d->is_constexpr()
                                 || is_tmpl_mem)) {
        fn.linkage = ((m_tu.fn_cxx_flags(d) & df_explicit_inst) != 0)
                         ? linkage_t::weak_odr
                         : linkage_t::linkonce_odr;
        if (!fn.is_declaration)
            fn.comdat = name;
    } else {
        fn.linkage = linkage_t::external;
    }

    u32 fid              = m_mod.add_func(std::move(fn));
    m_func_map[orig_d]   = fid;
    m_func_map[d]        = fid;
    m_func_by_name[name] = fid;
    if (has_def && !m_lowered_funcs.contains(fid))
        m_pending_funcs.push_back(pending_func_t{d, pending_func_t::kind_t::normal});

    return fid;
}

u32 lowerer_t::ensure_global(decl_t* d) {
    auto it = m_global_map.find(d);
    if (it != m_global_map.end())
        return it->second;

    decl_t*     orig_d = d;
    std::string name   = decl_symbol_name(d);
    auto        nit    = m_global_by_name.find(name);
    if (nit != m_global_by_name.end()) {
        u32 gid = nit->second;
        if ((m_tu.decl_storage(d) & sc_extern) == 0 || m_tu.var_init(d) != nullptr
            || (m_tu.fn_cxx_flags(d) & df_is_defined) != 0) {
            m_mod.globals[gid].is_declaration = false;
            const type_t* rdt = m_tu.types.resolve_type_unqual(d->type);
            if (rdt != nullptr && rdt->size > m_mod.globals[gid].byte_size)
                m_mod.globals[gid].byte_size = rdt->size;
            if (!m_inited_globals.contains(gid))
                m_pending_globals.push_back(d);
        }
        m_global_map[orig_d] = gid;
        return gid;
    }

    auto is_decl_only_var = [&](const decl_t* v) noexcept -> bool {
        expr_t* vi   = m_tu.var_init(v);
        u16     vs   = m_tu.decl_storage(v);
        u32     vcxx = m_tu.fn_cxx_flags(v);
        bool inited_sc = (vcxx & df_static_member) != 0 && (vcxx & df_is_defined) == 0
                      && vi != nullptr
                      && ((v->type != nullptr && v->type->is_const())
                          || (v->parent_rec != nullptr && v->parent_rec->tmpl_info != nullptr));
        bool sm_decl = (vcxx & df_static_member) != 0 && (vcxx & df_is_defined) == 0
                    && (vs & sc_inline) == 0 && !inited_sc;
        return ((vs & sc_extern) != 0 && vi == nullptr) || sm_decl;
    };

    if (is_decl_only_var(d) && d->name != sym_invalid) {
        auto dit = m_defined_globals_by_sym.find(d->name);
        if (dit != m_defined_globals_by_sym.end()) {
            for (decl_t* cand : dit->second) {
                if (cand != d && decl_symbol_name(cand) == name) {
                    d = cand;
                    break;
                }
            }
        }
    }

    bool in_anon_ns = is_in_anon_ns(d->parent_ns)
                   || (d->parent_rec != nullptr && is_in_anon_ns(d->parent_rec->parent_ns));

    global_t g;
    g.name = name;
    expr_t* dvinit = m_tu.var_init(d);
    u16     dstor  = m_tu.decl_storage(d);
    u32     dcxx   = m_tu.fn_cxx_flags(d);
    bool is_inited_static_const = (dcxx & df_static_member) != 0 && (dcxx & df_is_defined) == 0
                               && dvinit != nullptr
                               && ((d->type != nullptr && d->type->is_const())
                                   || (d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr));
    bool is_tmpl_mem = d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr;
    if (((dstor & sc_static) != 0 && (dcxx & df_static_member) == 0) || in_anon_ns) {
        g.linkage = linkage_t::internal;
    } else if (m_tu.cpp_mode && ((dstor & sc_inline) != 0 || (dcxx & df_in_class_defined) != 0
                                 || (dcxx & df_is_template_inst) != 0
                                 || (d->is_constexpr() && (dcxx & df_is_defined) == 0)
                                 || is_inited_static_const || is_tmpl_mem)) {
        g.linkage = linkage_t::linkonce_odr;
        g.comdat  = name;
    } else {
        g.linkage = linkage_t::external;
    }

    bool is_static_mem_decl = (dcxx & df_static_member) != 0 && (dcxx & df_is_defined) == 0
                           && (dstor & sc_inline) == 0 && !is_inited_static_const;
    if ((dstor & sc_thread_local) != 0)
        g.tls = tls_model_t::local_exec;
    const type_t* rdt = m_tu.types.resolve_type_unqual(d->type);
    g.is_const        = d->type != nullptr && d->type->is_const() && (d->type->is_scalar() || !m_tu.cpp_mode);
    g.is_declaration  = ((dstor & sc_extern) != 0 && dvinit == nullptr) || is_static_mem_decl;
    g.byte_size       = rdt != nullptr ? std::max<u64>(1u, rdt->size) : 8u;
    g.align           = d->align_override > 0
                            ? d->align_override
                            : (rdt != nullptr ? std::max<u32>(1u, rdt->align) : 8u);

    bool is_def            = !g.is_declaration;
    u32  gid               = m_mod.add_global(std::move(g));
    m_global_map[orig_d]   = gid;
    m_global_map[d]        = gid;
    m_global_by_name[name] = gid;
    if (is_def && !m_inited_globals.contains(gid))
        m_pending_globals.push_back(d);

    return gid;
}

u32 lowerer_t::intern_string_global(sym_id_t sym) {
    auto it = m_str_globals.find(sym);
    if (it != m_str_globals.end())
        return it->second;

    std::string_view sv    = m_interner.view(sym);
    u32              unit  = str_lit_unit_bytes(sv);
    std::vector<u8>  bytes = decode_c_string(sv);

    global_t g;
    g.name         = ".xf.str." + std::to_string(m_str_counter++);
    g.linkage      = linkage_t::internal;
    g.is_const     = true;
    g.unnamed_addr = true;
    g.align        = unit;
    g.byte_size    = bytes.size();
    g.init_bytes   = std::move(bytes);

    u32 gid            = m_mod.add_global(std::move(g));
    m_str_globals[sym] = gid;

    return gid;
}

bool lowerer_t::eval_const_scalar(const expr_t* e, u64& out_u64, double& out_f64, bool& is_fp) const {
    is_fp   = false;
    out_u64 = 0u;
    out_f64 = 0.0;
    if (e == nullptr)
        return false;

    if (e->kind == expr_kind_t::float_lit) {
        is_fp   = true;
        out_f64 = e->fval;
        return true;
    }

    if (e->kind == expr_kind_t::int_lit || e->kind == expr_kind_t::char_lit
        || e->kind == expr_kind_t::offsetof_ex || e->kind == expr_kind_t::bool_lit) {
        out_u64 = e->uval;
        return true;
    }

    if (e->kind == expr_kind_t::nullptr_lit) {
        out_u64 = 0u;
        return true;
    }

    if (e->kind == expr_kind_t::decl_ref && e->ref.decl != nullptr
        && e->ref.decl->kind == decl_kind_t::enum_const_decl) {
        out_u64 = static_cast<u64>(e->ref.decl->enum_value);
        return true;
    }

    if (e->kind == expr_kind_t::sizeof_type || e->kind == expr_kind_t::sizeof_expr) {
        const type_t* st = m_tu.types.resolve_type_unqual(e->cast.target);
        out_u64 = st != nullptr ? st->size : 0u;
        return true;
    }

    if (e->kind == expr_kind_t::alignof_type) {
        const type_t* at = m_tu.types.resolve_type_unqual(e->cast.target);
        out_u64 = at != nullptr ? at->align : 1u;
        return true;
    }

    if (e->kind == expr_kind_t::unary) {
        u64    sub_u = 0;
        double sub_f = 0.0;
        bool   sub_p = false;
        if (!eval_const_scalar(e->unary.operand, sub_u, sub_f, sub_p))
            return false;

        auto op = static_cast<unary_op_t>(e->op);
        if (sub_p) {
            is_fp   = true;
            out_f64 = (op == unary_op_t::minus) ? -sub_f : sub_f;
            return true;
        }
        if (op == unary_op_t::minus)        out_u64 = static_cast<u64>(-static_cast<i64>(sub_u));
        else if (op == unary_op_t::plus)    out_u64 = sub_u;
        else if (op == unary_op_t::bit_not) out_u64 = ~sub_u;
        else if (op == unary_op_t::log_not) out_u64 = (sub_u == 0) ? 1u : 0u;
        else return false;
        return true;
    }

    if (e->kind == expr_kind_t::cast || e->kind == expr_kind_t::cxx_cast) {
        u64    sub_u = 0;
        double sub_f = 0.0;
        bool   sub_p = false;
        if (!eval_const_scalar(e->cast.operand, sub_u, sub_f, sub_p))
            return false;

        if (e->type != nullptr && e->type->is_floating()) {
            is_fp   = true;
            out_f64 = sub_p ? sub_f : (type_is_signed(e->cast.operand->type)
                                           ? static_cast<double>(static_cast<i64>(sub_u))
                                           : static_cast<double>(sub_u));
            return true;
        }
        out_u64 = sub_p ? static_cast<u64>(static_cast<i64>(sub_f)) : sub_u;
        return true;
    }

    if (e->kind == expr_kind_t::binary) {
        u64    lu = 0, ru = 0;
        double lf = 0.0, rf = 0.0;
        bool   lp = false, rp = false;
        if (!eval_const_scalar(e->binary.lhs, lu, lf, lp)
            || !eval_const_scalar(e->binary.rhs, ru, rf, rp)) {
            return false;
        }
        auto op = static_cast<binary_op_t>(e->op);
        if (lp || rp) {
            double a = lp ? lf : static_cast<double>(static_cast<i64>(lu));
            double b = rp ? rf : static_cast<double>(static_cast<i64>(ru));
            is_fp    = true;
            if (op == binary_op_t::add)      out_f64 = a + b;
            else if (op == binary_op_t::sub) out_f64 = a - b;
            else if (op == binary_op_t::mul) out_f64 = a * b;
            else if (op == binary_op_t::div) out_f64 = a / b;
            else return false;
            return true;
        }
        if (op == binary_op_t::add)          out_u64 = lu + ru;
        else if (op == binary_op_t::sub)     out_u64 = lu - ru;
        else if (op == binary_op_t::mul)     out_u64 = lu * ru;
        else if (op == binary_op_t::div && ru != 0) out_u64 = static_cast<u64>(static_cast<i64>(lu) / static_cast<i64>(ru));
        else if (op == binary_op_t::mod && ru != 0) out_u64 = static_cast<u64>(static_cast<i64>(lu) % static_cast<i64>(ru));
        else if (op == binary_op_t::shl)     out_u64 = lu << (ru & 63u);
        else if (op == binary_op_t::shr)     out_u64 = lu >> (ru & 63u);
        else if (op == binary_op_t::bit_and) out_u64 = lu & ru;
        else if (op == binary_op_t::bit_or)  out_u64 = lu | ru;
        else if (op == binary_op_t::bit_xor) out_u64 = lu ^ ru;
        else if (op == binary_op_t::eq)      out_u64 = lu == ru ? 1u : 0u;
        else if (op == binary_op_t::ne)      out_u64 = lu != ru ? 1u : 0u;
        else return false;
        return true;
    }

    if (e->kind == expr_kind_t::ternary) {
        u64    cu = 0;
        double cf = 0.0;
        bool   cp = false;
        if (!eval_const_scalar(e->ternary.cond, cu, cf, cp))
            return false;
        bool truth = cp ? (cf != 0.0) : (cu != 0u);
        return eval_const_scalar(truth ? e->ternary.then_ex : e->ternary.else_ex, out_u64, out_f64, is_fp);
    }

    if (m_tu.cpp_mode) {
        constexpr_result_t cr = eval_constexpr(e, m_tu, m_interner);
        if (cr.ok) {
            is_fp   = cr.is_float;
            out_u64 = static_cast<u64>(cr.ival);
            out_f64 = cr.fval;
            return true;
        }
    }

    return false;
}

bool lowerer_t::eval_const_reloc(const expr_t* e, bool& is_func, u32& target_id, i64& addend) {
    if (e == nullptr)
        return false;

    if (e->kind == expr_kind_t::cast || e->kind == expr_kind_t::cxx_cast)
        return eval_const_reloc(e->cast.operand, is_func, target_id, addend);

    if (e->kind == expr_kind_t::str_lit) {
        is_func   = false;
        target_id = intern_string_global(e->str_lit.sym);
        addend    = 0;
        return true;
    }

    if (e->kind == expr_kind_t::decl_ref && e->ref.decl != nullptr) {
        if (e->ref.decl->kind == decl_kind_t::func_decl) {
            is_func   = true;
            target_id = ensure_func(e->ref.decl);
            addend    = 0;
            return true;
        }
        if (e->ref.decl->kind == decl_kind_t::var_decl && e->ref.decl->type->is_array()) {
            is_func   = false;
            target_id = ensure_global(e->ref.decl);
            addend    = 0;
            return true;
        }
    }

    if (e->kind == expr_kind_t::unary && static_cast<unary_op_t>(e->op) == unary_op_t::addr_of) {
        const expr_t* op = e->unary.operand;
        if (op->kind == expr_kind_t::decl_ref && op->ref.decl != nullptr) {
            if (op->ref.decl->kind == decl_kind_t::func_decl) {
                is_func   = true;
                target_id = ensure_func(op->ref.decl);
                addend    = 0;
                return true;
            }
            if (op->ref.decl->kind == decl_kind_t::var_decl) {
                is_func   = false;
                target_id = ensure_global(op->ref.decl);
                addend    = 0;
                return true;
            }
        }
        if (op->kind == expr_kind_t::member) {
            expr_t fake_addr{};
            fake_addr.kind          = expr_kind_t::unary;
            fake_addr.op            = static_cast<u8>(unary_op_t::addr_of);
            fake_addr.unary.operand = op->member.base;
            if (eval_const_reloc(&fake_addr, is_func, target_id, addend)) {
                addend += static_cast<i64>(op->member.byte_offset);
                return true;
            }
        }
        if (op->kind == expr_kind_t::subscript) {
            u64    idx = 0;
            double f   = 0.0;
            bool   fp  = false;
            if (eval_const_reloc(op->binary.lhs, is_func, target_id, addend)
                && eval_const_scalar(op->binary.rhs, idx, f, fp) && !fp) {
                addend += static_cast<i64>(idx * op->type->size);
                return true;
            }
        }
    }

    if (e->kind == expr_kind_t::binary) {
        auto   op  = static_cast<binary_op_t>(e->op);
        u64    off = 0;
        double f   = 0.0;
        bool   fp  = false;
        if ((op == binary_op_t::add || op == binary_op_t::sub)
            && eval_const_reloc(e->binary.lhs, is_func, target_id, addend)
            && eval_const_scalar(e->binary.rhs, off, f, fp) && !fp) {
            u64 stride = (e->binary.lhs->type != nullptr && e->binary.lhs->type->is_pointer()
                          && e->binary.lhs->type->pointee->size > 0)
                             ? e->binary.lhs->type->pointee->size
                             : 1u;
            addend += (op == binary_op_t::add ? 1 : -1) * static_cast<i64>(off * stride);
            return true;
        }
    }

    return false;
}

bool lowerer_t::is_const_reloc_expr(const expr_t* e) const {
    if (e == nullptr)
        return false;

    if (e->kind == expr_kind_t::cast || e->kind == expr_kind_t::cxx_cast)
        return is_const_reloc_expr(e->cast.operand);

    if (e->kind == expr_kind_t::str_lit)
        return true;

    if (e->kind == expr_kind_t::decl_ref && e->ref.decl != nullptr) {
        if (e->ref.decl->kind == decl_kind_t::func_decl)
            return true;
        if (e->ref.decl->kind == decl_kind_t::var_decl && e->ref.decl->type != nullptr
            && e->ref.decl->type->is_array()) {
            return true;
        }
    }

    if (e->kind == expr_kind_t::unary && static_cast<unary_op_t>(e->op) == unary_op_t::addr_of) {
        const expr_t* op = e->unary.operand;
        if (op == nullptr)
            return false;
        if (op->kind == expr_kind_t::decl_ref && op->ref.decl != nullptr) {
            return op->ref.decl->kind == decl_kind_t::func_decl
                || op->ref.decl->kind == decl_kind_t::var_decl;
        }
        if (op->kind == expr_kind_t::member) {
            expr_t fake_addr{};
            fake_addr.kind          = expr_kind_t::unary;
            fake_addr.op            = static_cast<u8>(unary_op_t::addr_of);
            fake_addr.unary.operand = op->member.base;
            return is_const_reloc_expr(&fake_addr);
        }
        if (op->kind == expr_kind_t::subscript) {
            u64    idx = 0;
            double f   = 0.0;
            bool   fp  = false;
            return is_const_reloc_expr(op->binary.lhs)
                && eval_const_scalar(op->binary.rhs, idx, f, fp) && !fp;
        }
    }

    if (e->kind == expr_kind_t::binary) {
        auto   op  = static_cast<binary_op_t>(e->op);
        u64    off = 0;
        double f   = 0.0;
        bool   fp  = false;
        if ((op == binary_op_t::add || op == binary_op_t::sub)
            && is_const_reloc_expr(e->binary.lhs)
            && eval_const_scalar(e->binary.rhs, off, f, fp) && !fp) {
            return true;
        }
    }

    return false;
}

bool lowerer_t::is_const_init_expr(const type_t* ty, const expr_t* init) const {
    if (init == nullptr)
        return true;
    if (init->kind == expr_kind_t::construct_ex || init->kind == expr_kind_t::bind_temp
        || init->kind == expr_kind_t::lambda_ex || init->kind == expr_kind_t::new_ex) {
        return false;
    }
    if (init->kind == expr_kind_t::init_list || init->kind == expr_kind_t::compound_lit) {
        for (u32 i = 0; i < init->aux; ++i) {
            const expr_t* item = init->init_list.items[i];
            if (item->kind == expr_kind_t::designated_init)
                item = item->designated.value;
            if (!is_const_init_expr(nullptr, item))
                return false;
        }
        return true;
    }
    if (init->kind == expr_kind_t::str_lit)
        return true;

    if (ty != nullptr && ty->is_pointer() && is_const_reloc_expr(init))
        return true;

    u64    uv = 0;
    double fv = 0.0;
    bool   fp = false;

    return eval_const_scalar(init, uv, fv, fp);
}

void lowerer_t::write_const_at(u32 gid, u64 off, type_t* ty, const expr_t* init) {
    if (ty == nullptr || init == nullptr)
        return;

    if (m_mod.globals[gid].init_bytes.size() < m_mod.globals[gid].byte_size)
        m_mod.globals[gid].init_bytes.resize(static_cast<std::size_t>(m_mod.globals[gid].byte_size), 0u);

    if (init->kind == expr_kind_t::str_lit && ty->is_array()) {
        std::vector<u8> sbytes = decode_c_string(m_interner.view(init->str_lit.sym));
        std::size_t     n      = std::min<std::size_t>(sbytes.size(), static_cast<std::size_t>(ty->size));
        global_t&       g      = m_mod.globals[gid];
        if (off + n <= g.init_bytes.size())
            std::memcpy(g.init_bytes.data() + off, sbytes.data(), n);
        return;
    }

    if (init->kind == expr_kind_t::init_list || init->kind == expr_kind_t::compound_lit) {
        u32 count = init->aux;
        if (ty->is_vector()) {
            u64 elem_sz = ty->vec.elem->size;
            for (u32 i = 0; i < count && i < ty->vec.count; ++i)
                write_const_at(gid, off + static_cast<u64>(i) * elem_sz, ty->vec.elem, init->init_list.items[i]);
            return;
        }
        if (ty->is_array()) {
            u64 elem_sz = ty->arr.elem->size;
            u64 cur_idx = 0u;
            for (u32 i = 0; i < count; ++i) {
                const expr_t* item = init->init_list.items[i];
                if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) != 0) {
                    cur_idx = item->designated.index;
                    item    = item->designated.value;
                }
                if (cur_idx < ty->arr.count)
                    write_const_at(gid, off + cur_idx * elem_sz, ty->arr.elem, item);
                ++cur_idx;
            }
            return;
        }
        if (ty->is_record() && ty->record != nullptr) {
            record_decl_t* rec = ty->record;
            u32            fi  = 0u;
            for (u32 i = 0; i < count; ++i) {
                const expr_t* item = init->init_list.items[i];
                if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) == 0) {
                    field_lookup_t lk = m_tu.types.lookup_field(rec, item->designated.field);
                    if (lk.found()) {
                        write_const_at(gid, off + lk.byte_offset, lk.field->type, item->designated.value);
                        for (u32 k = 0; k < rec->field_count; ++k) {
                            if (&rec->fields[k] == lk.field) {
                                fi = k + 1u;
                                break;
                            }
                        }
                    }
                    continue;
                }
                while (fi < rec->field_count && rec->fields[fi].is_bitfield && rec->fields[fi].name == sym_invalid)
                    ++fi;
                if (fi >= rec->field_count)
                    break;
                const field_t& f = rec->fields[fi++];
                if (f.is_bitfield) {
                    u64       uv = 0;
                    double    fv = 0.0;
                    bool      fp = false;
                    global_t& g  = m_mod.globals[gid];
                    if (eval_const_scalar(item, uv, fv, fp) && !fp && off + f.byte_offset + f.type->size <= g.init_bytes.size()) {
                        u64 unit = 0u;
                        std::memcpy(&unit, g.init_bytes.data() + off + f.byte_offset, f.type->size);
                        u64 mask = f.bit_width >= 64u ? ~u64{0} : ((u64{1} << f.bit_width) - 1u);
                        unit     = (unit & ~(mask << f.bit_offset)) | ((uv & mask) << f.bit_offset);
                        std::memcpy(g.init_bytes.data() + off + f.byte_offset, &unit, f.type->size);
                    }
                } else if (f.type != nullptr && f.type->is_array() && f.type->arr.elem != nullptr
                           && !rec->is_union
                           && ((item->kind != expr_kind_t::init_list && item->kind != expr_kind_t::compound_lit
                                && !(item->kind == expr_kind_t::str_lit && f.type->arr.elem->is_integer()
                                     && f.type->arr.elem->size == 1u))
                               || (rec->field_count == 1u && count > 1u))) {
                    // ISO C++ [dcl.init.aggr]/16: brace elision into array member (e.g. `std::array{a, b, c, d}`).
                    u64 esz = f.type->arr.elem->size;
                    u64 ac  = f.type->arr.count;
                    u64 k   = 0u;
                    while (k < ac && i + k < count) {
                        const expr_t* sub = init->init_list.items[i + k];
                        if (k > 0u && sub->kind == expr_kind_t::designated_init)
                            break;
                        write_const_at(gid, off + f.byte_offset + k * esz, f.type->arr.elem, sub);
                        ++k;
                    }
                    if (k > 0u)
                        i += static_cast<u32>(k - 1u);
                } else {
                    write_const_at(gid, off + f.byte_offset, f.type, item);
                }
                if (rec->is_union)
                    break;
            }
            return;
        }
        if (count > 0)
            write_const_at(gid, off, ty, init->init_list.items[0]);
        return;
    }

    if (ty->is_pointer()) {
        bool is_fn = false;
        u32  tid   = invalid_id;
        i64  add   = 0;
        // NOTE: `eval_const_reloc` may append new string globals to `m_mod.globals`, reallocating the vector!
        // Always re-index `m_mod.globals[gid]` AFTER `eval_const_reloc` returns.
        if (eval_const_reloc(init, is_fn, tid, add)) {
            m_mod.globals[gid].relocs.push_back(reloc_t{off, is_fn, tid, add});
            return;
        }
    }

    u64    uv = 0u;
    double fv = 0.0;
    bool   fp = false;
    if (!eval_const_scalar(init, uv, fv, fp))
        return;

    global_t& g = m_mod.globals[gid];
    if (ty->kind == type_kind_t::float_ty) {
        float v = fp ? static_cast<float>(fv) : static_cast<float>(static_cast<i64>(uv));
        if (off + 4u <= g.init_bytes.size())
            std::memcpy(g.init_bytes.data() + off, &v, 4u);
    } else if (ty->is_floating()) {
        double v = fp ? fv : static_cast<double>(static_cast<i64>(uv));
        if (off + 8u <= g.init_bytes.size())
            std::memcpy(g.init_bytes.data() + off, &v, 8u);
    } else {
        u64 v = fp ? static_cast<u64>(static_cast<i64>(fv)) : uv;
        if (ty->is_bool())
            v = (v != 0u) ? 1u : 0u;
        std::size_t n = std::min<std::size_t>(static_cast<std::size_t>(ty->size), 8u);
        if (off + n <= g.init_bytes.size())
            std::memcpy(g.init_bytes.data() + off, &v, n);
        if (ty->size == 16u && off + 16u <= g.init_bytes.size()) {
            const expr_t* u_init = init;
            while (u_init != nullptr && u_init->kind == expr_kind_t::cast && u_init->cast.operand != nullptr)
                u_init = u_init->cast.operand;
            u64 hi = 0u;
            if (ty->is_signed() && static_cast<i64>(v) < 0) {
                hi = ~0ull;
            } else if (!ty->is_signed() && u_init != nullptr && u_init->kind == expr_kind_t::unary
                       && (static_cast<unary_op_t>(u_init->op) == unary_op_t::bit_not
                           || static_cast<unary_op_t>(u_init->op) == unary_op_t::minus)
                       && v != 0u) {
                hi = ~0ull;
            }
            std::memcpy(g.init_bytes.data() + off + 8u, &hi, 8u);
        }
    }
}

void lowerer_t::fill_global_init(u32 gid, type_t* ty, const expr_t* init) {
    m_mod.globals[gid].is_declaration = false;
    m_mod.globals[gid].init_bytes.assign(static_cast<std::size_t>(m_mod.globals[gid].byte_size), 0u);
    write_const_at(gid, 0u, ty, init);
}

bool lowerer_t::cur_bb_terminated() const noexcept {
    const block_t& b = m_mod.funcs[m_cur_fn].blocks[m_cur_bb];

    return !b.insts.empty() && is_terminator(m_mod.funcs[m_cur_fn].insts[b.insts.back()].op);
}

u32 lowerer_t::emit(inst_t ins) {
    return cur_fn().append_inst(m_cur_bb, std::move(ins));
}

u32 lowerer_t::emit_entry_alloca(u64 size, u32 align) {
    inst_t ins;
    ins.op      = op_t::alloca_op;
    ins.ty      = val_ty_t::ptr;
    ins.set_imm_u64(std::max<u64>(1u, size));
    ins.align   = std::max<u32>(1u, align);

    func_t& fn  = cur_fn();
    u32     iid = static_cast<u32>(fn.insts.size());
    ins.id       = iid;
    ins.block_id = 0u;
    fn.insts.push_back(std::move(ins));

    auto& eb = fn.blocks[0u].insts;
    if (!eb.empty() && is_terminator(fn.insts[eb.back()].op))
        eb.insert(eb.end() - 1, iid);
    else
        eb.push_back(iid);

    return iid;
}

u32 lowerer_t::emit_const_int(val_ty_t ty, u64 val) {
    inst_t ins;
    ins.op      = op_t::const_int;
    ins.ty      = ty;
    ins.set_imm_u64(val);

    return emit(std::move(ins));
}

u32 lowerer_t::emit_const_float(val_ty_t ty, double val) {
    inst_t ins;
    ins.op      = op_t::const_float;
    ins.ty      = ty;
    ins.set_imm_f64(val);

    return emit(std::move(ins));
}

u32 lowerer_t::emit_null_ptr() {
    inst_t ins;
    ins.op = op_t::const_null;
    ins.ty = val_ty_t::ptr;

    return emit(std::move(ins));
}

u32 lowerer_t::emit_unop(op_t op, val_ty_t ty, u32 a) {
    inst_t ins;
    ins.op = op;
    ins.ty = ty;
    add_op(ins, a);

    return emit(std::move(ins));
}

u32 lowerer_t::emit_binop(op_t op, val_ty_t ty, u32 a, u32 b) {
    inst_t ins;
    ins.op = op;
    ins.ty = ty;
    add_op(ins, a);
    add_op(ins, b);

    return emit(std::move(ins));
}

u32 lowerer_t::emit_load(val_ty_t ty, u32 addr, u32 align, bool is_vol) {
    inst_t ins;
    ins.op    = op_t::load;
    ins.ty    = ty;
    ins.align = std::max<u32>(1u, align);
    ins.flags = is_vol ? 1u : 0u;
    add_op(ins, addr);

    return emit(std::move(ins));
}

void lowerer_t::emit_store(u32 val, u32 addr, u32 align, bool is_vol) {
    inst_t ins;
    ins.op    = op_t::store;
    ins.ty    = val_ty_t::void_ty;
    ins.align = std::max<u32>(1u, align);
    ins.flags = is_vol ? 1u : 0u;
    add_op(ins, val);
    add_op(ins, addr);
    emit(std::move(ins));
}

u32 lowerer_t::emit_gep_bytes(u32 base_ptr, u32 byte_off_i64) {
    inst_t ins;
    ins.op = op_t::gep_bytes;
    ins.ty = val_ty_t::ptr;
    add_op(ins, base_ptr);
    add_op(ins, byte_off_i64);

    return emit(std::move(ins));
}

void lowerer_t::emit_memcpy(u32 dst_ptr, u32 src_ptr, u32 len_i64, u32 align) {
    inst_t ins;
    ins.op    = op_t::memcpy_op;
    ins.ty    = val_ty_t::void_ty;
    ins.align = std::max<u32>(1u, align);
    add_op(ins, dst_ptr);
    add_op(ins, src_ptr);
    add_op(ins, len_i64);
    emit(std::move(ins));
}

void lowerer_t::emit_memset(u32 dst_ptr, u32 byte_val_i8, u32 len_i64, u32 align) {
    inst_t ins;
    ins.op    = op_t::memset_op;
    ins.ty    = val_ty_t::void_ty;
    ins.align = std::max<u32>(1u, align);
    add_op(ins, dst_ptr);
    add_op(ins, byte_val_i8);
    add_op(ins, len_i64);
    emit(std::move(ins));
}

void lowerer_t::emit_br(u32 target_bb) {
    if (cur_bb_terminated())
        return;

    inst_t ins;
    ins.op      = op_t::br;
    ins.ty      = val_ty_t::void_ty;
    ins.set_bb_true(target_bb);
    emit(std::move(ins));
}

void lowerer_t::emit_cond_br(u32 cond_i1, u32 true_bb, u32 false_bb) {
    if (cur_bb_terminated())
        return;

    inst_t ins;
    ins.op       = op_t::cond_br;
    ins.ty       = val_ty_t::void_ty;
    ins.set_bb_true(true_bb);
    ins.set_bb_false(false_bb);
    add_op(ins, cond_i1);
    emit(std::move(ins));
}

u32 lowerer_t::emit_cast(u32 val, const type_t* from_ty, const type_t* to_ty) {
    if (to_ty == nullptr || to_ty->is_void())
        return val;

    if (to_ty->is_member_func_ptr()) {
        // nullptr / 0 -> {0, 0} member-function pointer slot, or base->derived mfp adjustment!
        if (from_ty == nullptr || !from_ty->is_member_func_ptr()) {
            u32 slot = emit_entry_alloca(16u, 8u);
            emit_memset(slot, emit_const_int(val_ty_t::i8, 0u), emit_const_int(val_ty_t::i64, 16u), 8u);
            return slot;
        }
        if (from_ty->mptr.cls != to_ty->mptr.cls) {
            base_path_t bp = m_tu.types.find_base_path(to_ty->mptr.cls, from_ty->mptr.cls);
            if (bp.found && bp.offset != 0u) {
                u32 slot = emit_entry_alloca(16u, 8u);
                u32 w0   = emit_load(val_ty_t::i64, val, 8u);
                u32 w1   = emit_load(val_ty_t::i64, emit_gep_bytes(val, emit_const_int(val_ty_t::i64, 8u)), 8u);
                i64 delta = (m_mod.target.arch == arch_t::aarch64)
                                ? (static_cast<i64>(bp.offset) << 1)
                                : static_cast<i64>(bp.offset);
                u32 nw1 = emit_binop(op_t::add, val_ty_t::i64, w1,
                                     emit_const_int(val_ty_t::i64, static_cast<u64>(delta)));
                emit_store(w0, slot, 8u);
                emit_store(nw1, emit_gep_bytes(slot, emit_const_int(val_ty_t::i64, 8u)), 8u);
                return slot;
            }
        }
        return val;
    }

    if (to_ty->is_member_data_ptr() && (from_ty == nullptr || !from_ty->is_member_data_ptr()))
        return emit_const_int(val_ty_t::i64, ~u64{0}); // -1 = null data member pointer

    val_ty_t src_vt = cur_fn().insts[val].ty;
    val_ty_t dst_vt = lower_scalar_type(to_ty);

    if (to_ty->is_bool()) {
        u32 cond = emit_to_bool(val, from_ty);
        return emit_unop(op_t::zext, val_ty_t::i8, cond);
    }

    if (src_vt == dst_vt)
        return val;

    if (is_int_ty(src_vt) && is_int_ty(dst_vt)) {
        u32 sb = int_bits(src_vt);
        u32 db = int_bits(dst_vt);
        if (db < sb)
            return emit_unop(op_t::trunc, dst_vt, val);
        bool sgn = type_is_signed(from_ty);
        return emit_unop(sgn ? op_t::sext : op_t::zext, dst_vt, val);
    }

    if (is_float_ty(src_vt) && is_float_ty(dst_vt))
        return emit_unop(dst_vt == val_ty_t::f32 ? op_t::fptrunc : op_t::fpext, dst_vt, val);

    if (is_int_ty(src_vt) && is_float_ty(dst_vt))
        return emit_unop(type_is_signed(from_ty) ? op_t::sitofp : op_t::uitofp, dst_vt, val);

    if (is_float_ty(src_vt) && is_int_ty(dst_vt))
        return emit_unop(type_is_signed(to_ty) ? op_t::fptosi : op_t::fptoui, dst_vt, val);

    if (src_vt == val_ty_t::ptr && is_int_ty(dst_vt)) {
        u32 as_i64 = emit_unop(op_t::ptrtoint, val_ty_t::i64, val);
        if (dst_vt == val_ty_t::i64)
            return as_i64;
        return emit_unop(op_t::trunc, dst_vt, as_i64);
    }

    if (is_int_ty(src_vt) && dst_vt == val_ty_t::ptr) {
        u32 as_i64 = val;
        if (src_vt != val_ty_t::i64)
            as_i64 = emit_unop(type_is_signed(from_ty) ? op_t::sext : op_t::zext, val_ty_t::i64, val);
        return emit_unop(op_t::inttoptr, val_ty_t::ptr, as_i64);
    }

    return val;
}

u32 lowerer_t::emit_to_bool(u32 val, const type_t* ty) {
    if (ty != nullptr && ty->non_ref()->is_member_func_ptr()) {
        u32 w0 = emit_load(val_ty_t::i64, val, 8u);
        u32 w1 = emit_load(val_ty_t::i64, emit_gep_bytes(val, emit_const_int(val_ty_t::i64, 8u)), 8u);
        u32 nz0 = emit_binop(op_t::icmp_ne, val_ty_t::i1, w0, emit_const_int(val_ty_t::i64, 0u));
        u32 nz1 = emit_binop(op_t::icmp_ne, val_ty_t::i1, w1, emit_const_int(val_ty_t::i64, 0u));
        return emit_binop(op_t::or_op, val_ty_t::i1, nz0, nz1);
    }
    if (ty != nullptr && ty->non_ref()->is_member_data_ptr())
        return emit_binop(op_t::icmp_ne, val_ty_t::i1, val, emit_const_int(val_ty_t::i64, ~u64{0}));

    val_ty_t vt = cur_fn().insts[val].ty;
    if (vt == val_ty_t::i1)
        return val;
    if (vt == val_ty_t::ptr)
        return emit_binop(op_t::icmp_ne, val_ty_t::i1, val, emit_null_ptr());
    if (is_float_ty(vt))
        return emit_binop(op_t::fcmp_une, val_ty_t::i1, val, emit_const_float(vt, 0.0));

    return emit_binop(op_t::icmp_ne, val_ty_t::i1, val, emit_const_int(vt, 0u));
}

u32 lowerer_t::load_lval(const lval_t& lv) {
    if (lv.type == nullptr)
        return emit_const_int(val_ty_t::i32, 0u);

    if (lv.type->is_array() || lv.type->is_func() || lv.type->is_record()
        || lv.type->is_member_func_ptr() || lv.type->kind == type_kind_t::va_list_ty) {
        return lv.addr;
    }

    if (lv.bitfield != nullptr) {
        const field_t* f      = lv.bitfield;
        val_ty_t       unit_t = int_ty_for_size(f->type->size);
        u32            raw    = emit_load(unit_t, lv.addr, f->type->align, lv.type->is_volatile());
        u32            u64v   = (unit_t == val_ty_t::i64)
                                    ? raw
                                    : emit_unop(op_t::zext, val_ty_t::i64, raw);
        u32            shl_c  = emit_const_int(val_ty_t::i64, 64u - f->bit_offset - f->bit_width);
        u32            shr_c  = emit_const_int(val_ty_t::i64, 64u - f->bit_width);
        u32            hi     = emit_binop(op_t::shl, val_ty_t::i64, u64v, shl_c);
        u32            ext    = emit_binop(type_is_signed(f->type) ? op_t::ashr : op_t::lshr,
                                           val_ty_t::i64, hi, shr_c);
        val_ty_t       dst_t  = lower_scalar_type(f->type);
        if (dst_t == val_ty_t::i64)
            return ext;
        return emit_unop(op_t::trunc, dst_t, ext);
    }

    return emit_load(lower_scalar_type(lv.type), lv.addr, lv.type->align, lv.type->is_volatile());
}

u32 lowerer_t::store_lval(const lval_t& lv, u32 val, const type_t* val_ty) {
    if (lv.type->is_record() || lv.type->is_member_func_ptr() || lv.type->kind == type_kind_t::va_list_ty) {
        if (lv.type->is_record() && lv.type->record != nullptr && lv.type->record->is_empty)
            return lv.addr;
        u32 src = lv.type->is_member_func_ptr() ? emit_cast(val, val_ty, lv.type) : val;
        emit_memcpy(lv.addr, src, emit_const_int(val_ty_t::i64, lv.type->size), lv.type->align);
        return lv.addr;
    }

    if (lv.bitfield != nullptr) {
        const field_t* f      = lv.bitfield;
        val_ty_t       unit_t = int_ty_for_size(f->type->size);
        u32            casted = emit_cast(val, val_ty, f->type);
        u32            v64    = (cur_fn().insts[casted].ty == val_ty_t::i64)
                                    ? casted
                                    : emit_unop(op_t::zext, val_ty_t::i64, casted);
        u64            mask   = f->bit_width >= 64u ? ~u64{0} : ((u64{1} << f->bit_width) - 1u);
        u32            masked = emit_binop(op_t::and_op, val_ty_t::i64, v64,
                                           emit_const_int(val_ty_t::i64, mask));
        u32            shf    = emit_binop(op_t::shl, val_ty_t::i64, masked,
                                           emit_const_int(val_ty_t::i64, f->bit_offset));

        u32 old_u = emit_load(unit_t, lv.addr, f->type->align, lv.type->is_volatile());
        u32 old64 = (unit_t == val_ty_t::i64) ? old_u : emit_unop(op_t::zext, val_ty_t::i64, old_u);
        u32 clr   = emit_binop(op_t::and_op, val_ty_t::i64, old64,
                               emit_const_int(val_ty_t::i64, ~(mask << f->bit_offset)));
        u32 comb  = emit_binop(op_t::or_op, val_ty_t::i64, clr, shf);
        u32 out_u = (unit_t == val_ty_t::i64) ? comb : emit_unop(op_t::trunc, unit_t, comb);
        emit_store(out_u, lv.addr, f->type->align, lv.type->is_volatile());
        return casted;
    }

    u32 casted = emit_cast(val, val_ty, lv.type);
    emit_store(casted, lv.addr, lv.type->align, lv.type->is_volatile());

    return casted;
}

u32 lowerer_t::lower_ref_init_addr(const expr_t* init, type_t* ref_ty) {
    if (init == nullptr)
        return emit_null_ptr();

    type_t* obj_ty = ref_ty != nullptr && ref_ty->is_reference() ? ref_ty->pointee->unq : init->type;
    if (init->is_glvalue()) {
        type_t* src_ty      = init->type != nullptr ? init->type->non_ref()->unq : nullptr;
        bool    direct_bind = (obj_ty == nullptr || src_ty == nullptr || src_ty == obj_ty
                            || m_tu.types.same_type(src_ty, obj_ty, true));
        if (!direct_bind && obj_ty->is_record() && src_ty->is_record()) {
            u32 addr = lower_lval(init).addr;
            if (src_ty->record != nullptr && obj_ty->record != nullptr && src_ty->record != obj_ty->record)
                addr = lower_derived_to_base_ptr(addr, src_ty->record, obj_ty->record, false);
            return addr;
        }
        if (!direct_bind && obj_ty->is_array() && src_ty->is_array())
            direct_bind = true;
        if (!direct_bind && obj_ty->is_func() && src_ty->is_func())
            direct_bind = true;
        if (direct_bind)
            return lower_lval(init).addr;
    }

    u32 v = lower_expr(init);
    if (obj_ty->is_record() || obj_ty->is_member_func_ptr())
        return v;

    u32 slot = emit_entry_alloca(std::max<u64>(1u, obj_ty->size), std::max<u32>(1u, obj_ty->align));
    store_lval(lval_t{slot, obj_ty, nullptr, false}, v, init->type);

    return slot;
}

lowerer_t::lval_t lowerer_t::lower_lval(const expr_t* e) {
    if (e == nullptr)
        return {};

    switch (e->kind) {
    case expr_kind_t::decl_ref: {
        decl_t* d = e->ref.decl;
        if (d == nullptr)
            return {};

        if (d->kind == decl_kind_t::func_decl) {
            inst_t ins;
            ins.op        = op_t::func_addr;
            ins.ty        = val_ty_t::ptr;
            ins.target_id = ensure_func(d);
            return lval_t{emit(std::move(ins)), d->type, nullptr, true};
        }

        auto lit = m_local_slots.find(d);
        if (lit != m_local_slots.end()) {
            if (d->type != nullptr && d->type->is_reference()) {
                u32 ref_addr = emit_load(val_ty_t::ptr, lit->second, 8u);
                return lval_t{ref_addr, d->type->pointee, nullptr, false};
            }
            return lval_t{lit->second, d->type, nullptr, false};
        }

        inst_t ins;
        ins.op        = op_t::global_addr;
        ins.ty        = val_ty_t::ptr;
        ins.target_id = ensure_global(d);
        u32 gaddr     = emit(std::move(ins));
        if (d->type != nullptr && d->type->is_reference())
            return lval_t{emit_load(val_ty_t::ptr, gaddr, 8u), d->type->pointee, nullptr, true};
        return lval_t{gaddr, d->type, nullptr, true};
    }

    case expr_kind_t::str_lit: {
        inst_t ins;
        ins.op        = op_t::global_addr;
        ins.ty        = val_ty_t::ptr;
        ins.target_id = intern_string_global(e->str_lit.sym);
        return lval_t{emit(std::move(ins)), e->type, nullptr, true};
    }

    case expr_kind_t::unary:
        if (static_cast<unary_op_t>(e->op) == unary_op_t::deref) {
            u32 p = lower_expr(e->unary.operand);
            return lval_t{p, e->type, nullptr, false};
        }
        if (static_cast<unary_op_t>(e->op) == unary_op_t::pre_inc
            || static_cast<unary_op_t>(e->op) == unary_op_t::pre_dec) {
            lower_expr(e);
            return lower_lval(e->unary.operand);
        }
        break;

    case expr_kind_t::assign:
        lower_expr(e);
        return lower_lval(e->binary.lhs);

    case expr_kind_t::subscript: {
        const expr_t* lhs     = e->binary.lhs;
        const expr_t* rhs     = e->binary.rhs;
        if (lhs->type->non_ref()->unq->is_vector()) {
            const type_t* vt = lhs->type->non_ref()->unq;
            const type_t* et = vt->vec.elem->unq;
            u32 base_p = lhs->is_glvalue()
                             ? lower_lval(lhs).addr
                             : [&]() {
                                   u32 slot = emit_entry_alloca(vt->size, vt->align);
                                   emit_store(lower_expr(lhs), slot, vt->align);
                                   return slot;
                               }();
            u32 idx_v  = lower_expr(rhs);
            u32 idx64  = emit_cast(idx_v, rhs->type, m_tu.types.long_ty());
            u32 byte_o = emit_binop(op_t::mul, val_ty_t::i64, idx64,
                                    emit_const_int(val_ty_t::i64, std::max<u64>(1u, et->size)));
            u32 elem_p = emit_gep_bytes(base_p, byte_o);
            return lval_t{elem_p, m_tu.types.resolve_type(e->type), nullptr, false};
        }
        bool          lhs_ptr = lhs->type->is_pointer() || lhs->type->is_array();
        const expr_t* ptr_e   = lhs_ptr ? lhs : rhs;
        const expr_t* idx_e   = lhs_ptr ? rhs : lhs;

        const type_t* et = m_tu.types.resolve_type_unqual(e->type);
        u32 base_p = lower_expr(ptr_e);
        u32 idx_v  = lower_expr(idx_e);
        u32 idx64  = emit_cast(idx_v, idx_e->type, m_tu.types.long_ty());
        u32 byte_o = emit_binop(op_t::mul, val_ty_t::i64, idx64,
                                emit_const_int(val_ty_t::i64, std::max<u64>(1u, et->size)));
        u32 elem_p = emit_gep_bytes(base_p, byte_o);
        return lval_t{elem_p, m_tu.types.resolve_type(e->type), nullptr, false};
    }

    case expr_kind_t::member: {
        bool is_arrow = (e->flags & ef_arrow) != 0;
        u32  base_p   = is_arrow ? lower_expr(e->member.base) : lower_lval(e->member.base).addr;
        u32  addr     = (e->member.byte_offset == 0u)
                            ? base_p
                            : emit_gep_bytes(base_p, emit_const_int(val_ty_t::i64, e->member.byte_offset));
        if (e->member.field != nullptr && e->member.field->type != nullptr
            && e->member.field->type->is_reference()) {
            addr = emit_load(val_ty_t::ptr, addr, 8u);
        }
        const field_t* bf = (e->member.field != nullptr && e->member.field->is_bitfield)
                                ? e->member.field
                                : nullptr;
        return lval_t{addr, e->type, bf, false};
    }

    case expr_kind_t::member_ptr_op: {
        bool is_arrow = (e->flags & ef_arrow) != 0;
        u32  base_p   = is_arrow ? lower_expr(e->binary.lhs) : lower_lval(e->binary.lhs).addr;
        u32  off_i64  = lower_expr(e->binary.rhs);
        u32  addr     = emit_gep_bytes(base_p, off_i64);
        return lval_t{addr, e->type, nullptr, false};
    }

    case expr_kind_t::derived_to_base: {
        u32 base_p = e->base_conv.operand->type->is_pointer()
                         ? lower_expr(e->base_conv.operand)
                         : lower_lval(e->base_conv.operand).addr;
        u32 adj_p  = lower_derived_to_base_ptr(base_p, e->base_conv.from_cls,
                                               e->base_conv.to_cls, e->op != 0u);
        return lval_t{adj_p, e->type, nullptr, false};
    }

    case expr_kind_t::base_to_derived: {
        u32 base_p = e->base_conv.operand->type->is_pointer()
                         ? lower_expr(e->base_conv.operand)
                         : lower_lval(e->base_conv.operand).addr;
        u32 adj_p  = (e->base_conv.offset == 0)
                         ? base_p
                         : emit_gep_bytes(base_p, emit_const_int(val_ty_t::i64,
                                                                 static_cast<u64>(-e->base_conv.offset)));
        return lval_t{adj_p, e->type, nullptr, false};
    }

    case expr_kind_t::cast:
        if (e->cast.target != nullptr && e->cast.target->is_reference())
            return lval_t{lower_ref_init_addr(e->cast.operand, e->cast.target), e->type, nullptr, false};
        break;

    case expr_kind_t::cxx_cast:
        if (e->cast.target != nullptr && e->cast.target->is_reference()) {
            auto k    = static_cast<cxx_cast_kind_t>(e->op);
            // ISO C++ [expr.reinterpret.cast]/11 & [expr.const.cast]: `reinterpret_cast<T&>(x)`
            // and `const_cast<T&>(x)` directly alias the glvalue `x` without materializing a temporary!
            u32  addr = (k == cxx_cast_kind_t::dynamic_c)
                            ? lower_dynamic_cast(e)
                            : ((k == cxx_cast_kind_t::reinterpret_c || k == cxx_cast_kind_t::const_c)
                                   ? lower_lval(e->cast.operand).addr
                                   : lower_ref_init_addr(e->cast.operand, e->cast.target));
            return lval_t{addr, e->type, nullptr, false};
        }
        break;

    case expr_kind_t::call:
        if (e->is_glvalue()) {
            u32 ptr = lower_call(e);
            return lval_t{ptr, e->type, nullptr, false};
        }
        break;

    case expr_kind_t::member_call:
        if (e->is_glvalue()) {
            u32 ptr = lower_member_call(e);
            return lval_t{ptr, e->type, nullptr, false};
        }
        break;

    case expr_kind_t::ternary:
        if (e->is_glvalue()) {
            u32 cond_v   = lower_expr(e->ternary.cond);
            u32 cond_i1  = emit_to_bool(cond_v, e->ternary.cond->type);
            u32 t_bb     = cur_fn().add_block("tern_lv_t");
            u32 f_bb     = cur_fn().add_block("tern_lv_f");
            u32 m_bb     = cur_fn().add_block("tern_lv_m");
            u32 ptr_slot = emit_entry_alloca(8u, 8u);
            emit_cond_br(cond_i1, t_bb, f_bb);

            auto drain_branch_temps = [&](std::size_t base_sz) {
                while (m_cleanups.size() > base_sz && m_cleanups.back().is_temp) {
                    cleanup_item_t item = m_cleanups.back();
                    m_cleanups.pop_back();
                    run_cleanup_item(item);
                }
            };

            m_cur_bb            = t_bb;
            std::size_t base_tc = m_cleanups.size();
            u32         t_addr  = lower_lval(e->ternary.then_ex).addr;
            emit_store(t_addr, ptr_slot, 8u);
            drain_branch_temps(base_tc);
            emit_br(m_bb);

            m_cur_bb            = f_bb;
            base_tc             = m_cleanups.size();
            u32         f_addr  = lower_lval(e->ternary.else_ex).addr;
            emit_store(f_addr, ptr_slot, 8u);
            drain_branch_temps(base_tc);
            emit_br(m_bb);

            m_cur_bb = m_bb;
            u32 res_addr = emit_load(val_ty_t::ptr, ptr_slot, 8u);
            return lval_t{res_addr, e->type, nullptr, false};
        }
        break;

    case expr_kind_t::typeid_ex:
        return lval_t{lower_typeid(e), e->type, nullptr, false};

    case expr_kind_t::init_list:
    case expr_kind_t::compound_lit: {
        u32 slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), e->type->align);
        lower_local_init(slot, e->type, e);
        return lval_t{slot, e->type, nullptr, false};
    }

    case expr_kind_t::bind_temp: {
        u32 addr = lower_cxx_expr(e);
        return lval_t{addr, e->type, nullptr, false};
    }

    default:
        break;
    }

    u32 v = lower_expr(e);
    if (e->type != nullptr && (e->type->is_record() || e->type->is_member_func_ptr()))
        return lval_t{v, e->type, nullptr, false};

    u32 slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), e->type->align);
    emit_store(v, slot, e->type->align);

    return lval_t{slot, e->type, nullptr, false};
}

void lowerer_t::lower_local_init(u32 dst_ptr, type_t* ty, const expr_t* init) {
    if (ty == nullptr || init == nullptr)
        return;

    ty = m_tu.types.resolve_type(ty);

    if (ty->is_reference()) {
        u32 addr = lower_ref_init_addr(init, ty);
        emit_store(addr, dst_ptr, 8u);
        return;
    }

    if (init->kind == expr_kind_t::bind_temp && init->bind_temp.operand != nullptr
        && ty->is_record() && init->bind_temp.operand->type != nullptr
        && init->bind_temp.operand->type->non_ref()->is_record()
        && m_tu.types.resolve_record(init->bind_temp.operand->type->non_ref()->record) == ty->record) {
        init = init->bind_temp.operand;
    }

    if (init->kind == expr_kind_t::construct_ex) {
        lower_construct_at(dst_ptr, init->ctor.ctor,
                           std::span<expr_t* const>(init->ctor.args, init->ctor.arg_count));
        return;
    }

    // C++17 guaranteed copy elision: materialize prvalue call results directly into dst_ptr.
    // Never write a 1-byte dummy coerce return into an empty record (`[[no_unique_address]]` / EBO
    // may share `dst_ptr` with an overlapping sibling field such as `std::__tree::__begin_node_`).
    if (m_tu.cpp_mode && ty->is_record() && ty->record != nullptr && !init->is_glvalue()
        && init->type != nullptr && init->type->non_ref()->is_record()
        && m_tu.types.resolve_record(init->type->non_ref()->record) == ty->record) {
        u32 slot = ty->record->is_empty ? invalid_id : dst_ptr;
        if (init->kind == expr_kind_t::call) {
            lower_call(init, slot);
            return;
        }
        if (init->kind == expr_kind_t::member_call) {
            lower_member_call(init, slot);
            return;
        }
    }

    if (init->kind == expr_kind_t::lambda_ex && init->lambda_ex != nullptr) {
        if (ty->is_record() && ty->record != nullptr && ty->record->is_empty)
            return;
        emit_memset(dst_ptr, emit_const_int(val_ty_t::i8, 0u),
                    emit_const_int(val_ty_t::i64, std::max<u64>(1u, ty->size)), ty->align);
        record_decl_t* crec = init->lambda_ex->closure_rec;
        u32            n    = std::min(init->lambda_ex->capture_count, crec->field_count);
        for (u32 i = 0; i < n; ++i) {
            const field_t& f  = crec->fields[i];
            u32            fp = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
            lower_local_init(fp, f.type, init->lambda_ex->capture_inits[i]);
        }
        return;
    }

    if (init->kind == expr_kind_t::str_lit && ty->is_array()) {
        std::vector<u8> bytes = decode_c_string(m_interner.view(init->str_lit.sym));
        u32             sg    = intern_string_global(init->str_lit.sym);
        inst_t          ga;
        ga.op        = op_t::global_addr;
        ga.ty        = val_ty_t::ptr;
        ga.target_id = sg;
        u32 src_p    = emit(std::move(ga));
        u64 copy_n   = std::min<u64>(bytes.size(), ty->size);

        if (copy_n < ty->size)
            emit_memset(dst_ptr, emit_const_int(val_ty_t::i8, 0u),
                        emit_const_int(val_ty_t::i64, ty->size), ty->align);
        emit_memcpy(dst_ptr, src_p, emit_const_int(val_ty_t::i64, copy_n), ty->align);
        return;
    }

    if (init->kind == expr_kind_t::init_list || init->kind == expr_kind_t::compound_lit) {
        if (ty->is_record() && ty->record != nullptr && ty->record->is_empty)
            return;
        emit_memset(dst_ptr, emit_const_int(val_ty_t::i8, 0u),
                    emit_const_int(val_ty_t::i64, std::max<u64>(1u, ty->size)), ty->align);

        u32 count = init->aux;
        if (ty->is_vector()) {
            u64 elem_sz = ty->vec.elem->size;
            for (u32 i = 0; i < count && i < ty->vec.count; ++i) {
                const expr_t* item = init->init_list.items[i];
                u32 ep = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, static_cast<u64>(i) * elem_sz));
                lower_local_init(ep, ty->vec.elem, item);
            }
            return;
        }
        if (ty->is_array()) {
            u64 elem_sz = ty->arr.elem->size;
            u64 cur_idx = 0u;
            for (u32 i = 0; i < count; ++i) {
                const expr_t* item = init->init_list.items[i];
                if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) != 0) {
                    cur_idx = item->designated.index;
                    item    = item->designated.value;
                }
                u32 ep = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, cur_idx * elem_sz));
                lower_local_init(ep, ty->arr.elem, item);
                ++cur_idx;
            }
            if (m_tu.cpp_mode && cur_idx < ty->arr.count && ty->arr.elem != nullptr
                && ty->arr.elem->is_record() && ty->arr.elem->record != nullptr
                && !ty->arr.elem->record->is_trivial && ty->arr.elem->record->default_ctor != nullptr
                && !ty->arr.elem->record->default_ctor->is_deleted()) {
                for (u64 k = cur_idx; k < ty->arr.count; ++k) {
                    u32 ep = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, k * elem_sz));
                    lower_construct_at(ep, ty->arr.elem->record->default_ctor, {});
                    emit_temp_cleanups();
                }
            }
            return;
        }

        if (ty->is_record() && ty->record != nullptr) {
            record_decl_t* rec = ty->record;
            // Special-case `std::initializer_list<E>`: allocate backing array and store `{ __begin_, __size_ }`.
            if (rec->name != sym_invalid && m_interner.view(rec->name) == "initializer_list"
                && rec->field_count == 2u && rec->fields[0].type != nullptr
                && rec->fields[0].type->is_pointer() && rec->fields[0].type->pointee != nullptr) {
                type_t* elem_ty = rec->fields[0].type->pointee->unq;
                if (count > 0u) {
                    u64 elem_sz = std::max<u64>(1u, elem_ty->size);
                    u32 arr_p   = emit_entry_alloca(count * elem_sz, std::max<u32>(1u, elem_ty->align));
                    for (u32 i = 0; i < count; ++i) {
                        u32 ep = emit_gep_bytes(arr_p, emit_const_int(val_ty_t::i64, i * elem_sz));
                        lower_local_init(ep, elem_ty, init->init_list.items[i]);
                    }
                    u32 f0_p = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, rec->fields[0].byte_offset));
                    emit_store(arr_p, f0_p, 8u);
                    u32 f1_p = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, rec->fields[1].byte_offset));
                    emit_store(emit_const_int(val_ty_t::i64, count), f1_p, 8u);
                }
                return;
            }
            std::vector<u8> field_inited(rec->field_count, 0u);
            u32             fi = 0u;
            for (u32 i = 0; i < count; ++i) {
                const expr_t* item = init->init_list.items[i];
                if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) == 0) {
                    field_lookup_t lk = m_tu.types.lookup_field(rec, item->designated.field);
                    if (lk.found()) {
                        u32 fp = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, lk.byte_offset));
                        if (lk.field->is_bitfield) {
                            u32 v = lower_expr(item->designated.value);
                            store_lval(lval_t{fp, lk.field->type, lk.field, false}, v, item->designated.value->type);
                        } else {
                            lower_local_init(fp, lk.field->type, item->designated.value);
                        }
                        for (u32 k = 0; k < rec->field_count; ++k) {
                            if (&rec->fields[k] == lk.field) {
                                field_inited[k] = 1u;
                                fi              = k + 1u;
                                break;
                            }
                        }
                    }
                    continue;
                }
                while (fi < rec->field_count && rec->fields[fi].is_bitfield && rec->fields[fi].name == sym_invalid)
                    ++fi;
                if (fi >= rec->field_count)
                    break;
                u32            fidx = fi++;
                field_inited[fidx]  = 1u;
                const field_t& f    = rec->fields[fidx];
                u32            fp   = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
                if (f.is_bitfield) {
                    u32 v = lower_expr(item);
                    store_lval(lval_t{fp, f.type, &f, false}, v, item->type);
                } else if (f.type != nullptr && f.type->is_array() && f.type->arr.elem != nullptr
                           && !rec->is_union
                           && ((item->kind != expr_kind_t::init_list && item->kind != expr_kind_t::compound_lit
                                && !(item->kind == expr_kind_t::str_lit && f.type->arr.elem->is_integer()
                                     && f.type->arr.elem->size == 1u))
                               || (rec->field_count == 1u && count > 1u))) {
                    // ISO C++ [dcl.init.aggr]/16: brace elision into array member (e.g. `std::array{a, b, c, d}`).
                    u64 esz = f.type->arr.elem->size;
                    u64 ac  = f.type->arr.count;
                    u64 k   = 0u;
                    while (k < ac && i + k < count) {
                        const expr_t* sub = init->init_list.items[i + k];
                        if (k > 0u && sub->kind == expr_kind_t::designated_init)
                            break;
                        u32 ep = (k == 0u) ? fp : emit_gep_bytes(fp, emit_const_int(val_ty_t::i64, k * esz));
                        lower_local_init(ep, f.type->arr.elem, sub);
                        ++k;
                    }
                    if (m_tu.cpp_mode && k < ac && f.type->arr.elem->is_record()
                        && f.type->arr.elem->record != nullptr && !f.type->arr.elem->record->is_trivial
                        && f.type->arr.elem->record->default_ctor != nullptr
                        && !f.type->arr.elem->record->default_ctor->is_deleted()) {
                        for (u64 tk = k; tk < ac; ++tk) {
                            u32 ep = emit_gep_bytes(fp, emit_const_int(val_ty_t::i64, tk * esz));
                            lower_construct_at(ep, f.type->arr.elem->record->default_ctor, {});
                            emit_temp_cleanups();
                        }
                    }
                    if (k > 0u)
                        i += static_cast<u32>(k - 1u);
                } else {
                    lower_local_init(fp, f.type, item);
                }
                if (rec->is_union)
                    break;
            }
            if (m_tu.cpp_mode && !rec->is_union) {
                for (u32 k = 0; k < rec->field_count; ++k) {
                    if (field_inited[k])
                        continue;
                    const field_t& f = rec->fields[k];
                    if (f.is_bitfield && f.name == sym_invalid)
                        continue;
                    if (f.default_init != nullptr) {
                        u32 fp = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
                        if (f.is_bitfield) {
                            u32 v = lower_expr(f.default_init);
                            store_lval(lval_t{fp, f.type, &f, false}, v, f.default_init->type);
                        } else {
                            lower_local_init(fp, f.type, f.default_init);
                        }
                    } else if (f.type != nullptr && f.type->is_record() && f.type->record != nullptr
                               && !f.type->record->is_trivially_copyable && f.type->record->default_ctor != nullptr) {
                        u32    fp  = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
                        u32    cid = ensure_ctor(f.type->record->default_ctor, ctor_kind_t::complete);
                        inst_t ci;
                        ci.op        = op_t::call;
                        ci.ty        = val_ty_t::void_ty;
                        ci.target_id = cid;
                        add_op(ci, fp);
                        emit_call_or_invoke(std::move(ci));
                    }
                }
            }
            return;
        }

        if (count > 0)
            lower_local_init(dst_ptr, ty, init->init_list.items[0]);
        return;
    }

    // Copy/move-construct non-trivial C++ record if initialized from another record of same type!
    if (m_tu.cpp_mode && ty->is_record() && ty->record != nullptr && !ty->record->is_trivially_copyable
        && init->type != nullptr && init->type->non_ref()->is_record()
        && init->type->non_ref()->record == ty->record) {
        bool    prefer_move = init->is_xvalue() || !init->is_lvalue();
        decl_t* chosen      = nullptr;
        if (prefer_move && ty->record->move_ctor != nullptr && !ty->record->move_ctor->is_deleted())
            chosen = ty->record->move_ctor;
        else if (ty->record->copy_ctor != nullptr && !ty->record->copy_ctor->is_deleted())
            chosen = ty->record->copy_ctor;
        else if (ty->record->move_ctor != nullptr && !ty->record->move_ctor->is_deleted())
            chosen = ty->record->move_ctor;
        if (chosen != nullptr) {
            u32    src_p = init->is_glvalue() ? lower_lval(init).addr : lower_expr(init);
            u32    cid   = ensure_ctor(chosen, ctor_kind_t::complete);
            inst_t ci;
            ci.op        = op_t::call;
            ci.ty        = val_ty_t::void_ty;
            ci.target_id = cid;
            add_op(ci, dst_ptr);
            add_op(ci, src_p);
            emit_call_or_invoke(std::move(ci));
            return;
        }
    }

    u32 v = lower_expr(init);
    store_lval(lval_t{dst_ptr, ty, nullptr, false}, v, init->type);
}

u32 lowerer_t::lower_builtin_call(std::string_view name, const expr_t* e) {
    u32      argc = e->aux;
    expr_t** args = e->call.args;

    if ((name == "__builtin_va_start" || name == "__builtin_c23_va_start") && argc >= 1u) {
        u32    ap = lower_lval(args[0]).addr;
        inst_t ins;
        ins.op = op_t::va_start;
        ins.ty = val_ty_t::void_ty;
        add_op(ins, ap);
        emit(std::move(ins));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_va_end" && argc >= 1u) {
        u32    ap = lower_lval(args[0]).addr;
        inst_t ins;
        ins.op = op_t::va_end;
        ins.ty = val_ty_t::void_ty;
        add_op(ins, ap);
        emit(std::move(ins));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_va_copy" && argc >= 2u) {
        u32    dst = lower_lval(args[0]).addr;
        u32    src = lower_lval(args[1]).addr;
        inst_t ins;
        ins.op = op_t::va_copy;
        ins.ty = val_ty_t::void_ty;
        add_op(ins, dst);
        add_op(ins, src);
        emit(std::move(ins));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_expect" && argc >= 1u)
        return emit_cast(lower_expr(args[0]), args[0]->type, m_tu.types.long_ty());

    if (name == "__builtin_unreachable") {
        inst_t ins;
        ins.op = op_t::unreachable;
        ins.ty = val_ty_t::void_ty;
        emit(std::move(ins));
        m_cur_bb = cur_fn().add_block("after_unreach");
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_trap") {
        inst_t ins;
        ins.op = op_t::trap;
        ins.ty = val_ty_t::void_ty;
        emit(std::move(ins));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_is_constant_evaluated") {
        return emit_const_int(val_ty_t::i8, 0u);
    }

    if (name == "__atomic_thread_fence" || name == "__atomic_signal_fence") {
        inst_t ins;
        ins.op    = op_t::fence;
        ins.ty    = val_ty_t::void_ty;
        ins.set_order(mem_order_t::seq_cst);
        emit(std::move(ins));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__atomic_load" && argc >= 2u) {
        type_t*  pt  = m_tu.types.decay(args[0]->type);
        type_t*  et  = pt->is_pointer() ? pt->pointee->unq : m_tu.types.llong_ty();
        val_ty_t vt  = lower_scalar_type(et);
        u32      ptr = lower_expr(args[0]);
        u32      dst = lower_expr(args[1]);
        inst_t   ins;
        ins.op    = op_t::atomic_load;
        ins.ty    = vt;
        ins.set_order(mem_order_t::seq_cst);
        ins.align = et->align;
        add_op(ins, ptr);
        u32 val = emit(std::move(ins));
        emit_store(val, dst, et->align);
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__atomic_store" && argc >= 2u) {
        type_t*  pt  = m_tu.types.decay(args[0]->type);
        type_t*  et  = pt->is_pointer() ? pt->pointee->unq : m_tu.types.llong_ty();
        val_ty_t vt  = lower_scalar_type(et);
        u32      ptr = lower_expr(args[0]);
        u32      src = lower_expr(args[1]);
        u32      val = emit_load(vt, src, et->align);
        inst_t   ins;
        ins.op    = op_t::atomic_store;
        ins.ty    = val_ty_t::void_ty;
        ins.set_order(mem_order_t::seq_cst);
        ins.align = et->align;
        add_op(ins, val);
        add_op(ins, ptr);
        emit(std::move(ins));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name.starts_with("__xf_neon_") && argc >= 1u) {
        auto lane_of = [](const type_t* el) -> simd_lane_t {
            if (el == nullptr)
                return simd_lane_t::u8;
            el = el->non_ref()->unq;
            if (el->is_floating())
                return el->size >= 8u ? simd_lane_t::f64 : simd_lane_t::f32;
            bool sg = el->is_signed();
            if (el->size == 1u) return sg ? simd_lane_t::s8 : simd_lane_t::u8;
            if (el->size == 2u) return sg ? simd_lane_t::s16 : simd_lane_t::u16;
            if (el->size == 4u) return sg ? simd_lane_t::s32 : simd_lane_t::u32;
            return sg ? simd_lane_t::s64 : simd_lane_t::u64;
        };
        auto eval_u16 = [&](const expr_t* ex) -> u16 {
            u64    uv = 0u;
            double fv = 0.0;
            bool   fp = false;
            if (eval_const_scalar(ex, uv, fv, fp) && !fp)
                return static_cast<u16>(uv);
            return 0u;
        };
        auto emit_simd_op = [&](simd_op_t sop, simd_lane_t ln, val_ty_t rty,
                                std::initializer_list<u32> ops_in, u16 imm = 0u) -> u32 {
            inst_t ins;
            ins.op = op_t::simd;
            ins.ty = rty;
            ins.set_simd(sop, ln, imm);
            for (u32 ov : ops_in)
                add_op(ins, ov);
            return emit(std::move(ins));
        };

        if (name == "__xf_neon_load64" || name == "__xf_neon_load128") {
            val_ty_t vt  = (name == "__xf_neon_load128") ? val_ty_t::v128 : val_ty_t::v64;
            u32      ptr = lower_expr(args[0]);
            return emit_load(vt, ptr, 1u);
        }
        if (name == "__xf_neon_store" && argc >= 2u) {
            u32 ptr = lower_expr(args[0]);
            u32 val = lower_expr(args[1]);
            emit_store(val, ptr, 1u);
            return emit_const_int(val_ty_t::i32, 0u);
        }
        if (name == "__xf_neon_dup64" || name == "__xf_neon_dup128") {
            val_ty_t    vt = (name == "__xf_neon_dup128") ? val_ty_t::v128 : val_ty_t::v64;
            simd_lane_t ln = lane_of(args[0]->type);
            u32         sv = lower_expr(args[0]);
            return emit_simd_op(simd_op_t::dup, ln, vt, {sv});
        }
        if (name == "__xf_neon_unary" && argc >= 2u) {
            auto        sop = static_cast<simd_op_t>(eval_u16(args[0]));
            const type_t* vt = args[1]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[1]);
            return emit_simd_op(sop, ln, lower_scalar_type(e->type), {av});
        }
        if (name == "__xf_neon_bin" && argc >= 3u) {
            auto        sop = static_cast<simd_op_t>(eval_u16(args[0]));
            const type_t* vt = args[1]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[1]);
            u32         bv  = lower_expr(args[2]);
            return emit_simd_op(sop, ln, lower_scalar_type(e->type), {av, bv});
        }
        if (name == "__xf_neon_tern" && argc >= 4u) {
            auto        sop = static_cast<simd_op_t>(eval_u16(args[0]));
            const type_t* vt = args[2]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[1]);
            u32         bv  = lower_expr(args[2]);
            u32         cv  = lower_expr(args[3]);
            return emit_simd_op(sop, ln, lower_scalar_type(e->type), {av, bv, cv});
        }
        if (name == "__xf_neon_shift" && argc >= 3u) {
            auto        sop = static_cast<simd_op_t>(eval_u16(args[0]));
            const type_t* vt = args[1]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[1]);
            u16         sh  = eval_u16(args[2]);
            return emit_simd_op(sop, ln, lower_scalar_type(e->type), {av}, sh);
        }
        if (name == "__xf_neon_ext" && argc >= 3u) {
            const type_t* vt = args[0]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[0]);
            u32         bv  = lower_expr(args[1]);
            u16         imm = eval_u16(args[2]);
            return emit_simd_op(simd_op_t::ext, ln, lower_scalar_type(e->type), {av, bv}, imm);
        }
        if (name == "__xf_neon_combine" && argc >= 2u) {
            const type_t* vt = args[0]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         lo  = lower_expr(args[0]);
            u32         hi  = lower_expr(args[1]);
            return emit_simd_op(simd_op_t::combine, ln, val_ty_t::v128, {lo, hi});
        }
        if (name == "__xf_neon_low" || name == "__xf_neon_high") {
            const type_t* vt = args[0]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[0]);
            return emit_simd_op(name == "__xf_neon_low" ? simd_op_t::get_low : simd_op_t::get_high,
                                ln, val_ty_t::v64, {av});
        }
        if (name == "__xf_neon_get_lane" && argc >= 2u) {
            const type_t* vt = args[0]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[0]);
            u16         idx = eval_u16(args[1]);
            return emit_simd_op(simd_op_t::get_lane, ln, lower_scalar_type(e->type), {av}, idx);
        }
        if (name == "__xf_neon_set_lane" && argc >= 3u) {
            const type_t* vt = args[1]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         sv  = lower_expr(args[0]);
            u32         av  = lower_expr(args[1]);
            u16         idx = eval_u16(args[2]);
            return emit_simd_op(simd_op_t::set_lane, ln, lower_scalar_type(e->type), {av, sv}, idx);
        }
        if (name == "__xf_neon_reduce" && argc >= 2u) {
            auto        sop = static_cast<simd_op_t>(eval_u16(args[0]));
            const type_t* vt = args[1]->type->non_ref()->unq;
            simd_lane_t ln  = lane_of(vt->is_vector() ? vt->vec.elem : vt);
            u32         av  = lower_expr(args[1]);
            return emit_simd_op(sop, ln, lower_scalar_type(e->type), {av});
        }
    }

    if (name == "__atomic_load_n" && argc >= 1u) {
        type_t*  pt  = m_tu.types.decay(args[0]->type);
        type_t*  et  = pt->is_pointer() ? pt->pointee->unq : m_tu.types.llong_ty();
        val_ty_t vt  = lower_scalar_type(et);
        u32      ptr = lower_expr(args[0]);
        inst_t   ins;
        ins.op    = op_t::atomic_load;
        ins.ty    = vt;
        ins.set_order(mem_order_t::seq_cst);
        ins.align = et->align;
        add_op(ins, ptr);
        return emit(std::move(ins));
    }

    if (name == "__atomic_store_n" && argc >= 2u) {
        type_t*  pt  = m_tu.types.decay(args[0]->type);
        type_t*  et  = pt->is_pointer() ? pt->pointee->unq : m_tu.types.llong_ty();
        u32      ptr = lower_expr(args[0]);
        u32      val = emit_cast(lower_expr(args[1]), args[1]->type, et);
        inst_t   ins;
        ins.op    = op_t::atomic_store;
        ins.ty    = val_ty_t::void_ty;
        ins.set_order(mem_order_t::seq_cst);
        ins.align = et->align;
        add_op(ins, val);
        add_op(ins, ptr);
        emit(std::move(ins));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if ((name == "__atomic_add_fetch" || name == "__atomic_sub_fetch"
         || name == "__atomic_and_fetch" || name == "__atomic_or_fetch" || name == "__atomic_xor_fetch"
         || name == "__atomic_fetch_add" || name == "__atomic_fetch_sub"
         || name == "__atomic_fetch_and" || name == "__atomic_fetch_or" || name == "__atomic_fetch_xor"
         || name == "__atomic_exchange_n")
        && argc >= 2u) {
        type_t*  pt  = m_tu.types.decay(args[0]->type);
        type_t*  et  = pt->is_pointer() ? pt->pointee->unq : m_tu.types.llong_ty();
        val_ty_t vt  = lower_scalar_type(et);
        u32      ptr = lower_expr(args[0]);
        u32      val = emit_cast(lower_expr(args[1]), args[1]->type, et);
        inst_t   ins;
        ins.op     = op_t::atomic_rmw;
        ins.ty     = vt;
        ins.set_order(mem_order_t::seq_cst);
        ins.align  = et->align;
        rmw_op_t rop = rmw_op_t::add;
        if (name == "__atomic_exchange_n")
            rop = rmw_op_t::xchg;
        else if (name == "__atomic_sub_fetch" || name == "__atomic_fetch_sub")
            rop = rmw_op_t::sub;
        else if (name == "__atomic_and_fetch" || name == "__atomic_fetch_and")
            rop = rmw_op_t::and_op;
        else if (name == "__atomic_or_fetch" || name == "__atomic_fetch_or")
            rop = rmw_op_t::or_op;
        else if (name == "__atomic_xor_fetch" || name == "__atomic_fetch_xor")
            rop = rmw_op_t::xor_op;
        ins.set_rmw(rop);
        add_op(ins, ptr);
        add_op(ins, val);
        u32 oldv = emit(std::move(ins));
        if (name == "__atomic_add_fetch")
            return emit_binop(op_t::add, vt, oldv, val);
        if (name == "__atomic_sub_fetch")
            return emit_binop(op_t::sub, vt, oldv, val);
        if (name == "__atomic_and_fetch")
            return emit_binop(op_t::and_op, vt, oldv, val);
        if (name == "__atomic_or_fetch")
            return emit_binop(op_t::or_op, vt, oldv, val);
        if (name == "__atomic_xor_fetch")
            return emit_binop(op_t::xor_op, vt, oldv, val);
        return oldv;
    }

    if ((name == "__atomic_compare_exchange_n" || name == "__atomic_compare_exchange") && argc >= 3u) {
        type_t*  pt   = m_tu.types.decay(args[0]->type);
        type_t*  et   = pt->is_pointer() ? pt->pointee->unq : m_tu.types.llong_ty();
        val_ty_t vt   = lower_scalar_type(et);
        u32      ptr  = lower_expr(args[0]);
        u32      expp = lower_expr(args[1]);
        u32      expv = emit_load(vt, expp, et->align);
        u32      desv = (name == "__atomic_compare_exchange")
                            ? emit_load(vt, lower_expr(args[2]), et->align)
                            : emit_cast(lower_expr(args[2]), args[2]->type, et);
        inst_t   ins;
        ins.op    = op_t::atomic_cas;
        ins.ty    = vt;
        ins.set_order(mem_order_t::seq_cst);
        ins.align = et->align;
        add_op(ins, ptr);
        add_op(ins, expv);
        add_op(ins, desv);
        u32 oldv = emit(std::move(ins));
        u32 eq   = emit_binop(op_t::icmp_eq, val_ty_t::i1, oldv, expv);
        emit_store(oldv, expp, et->align);
        return emit_unop(op_t::zext, val_ty_t::i8, eq);
    }

    if (name == "__builtin_huge_val" || name == "__builtin_huge_vall")
        return emit_const_float(val_ty_t::f64, std::numeric_limits<double>::infinity());
    if (name == "__builtin_huge_valf")
        return emit_const_float(val_ty_t::f32, std::numeric_limits<float>::infinity());

    if (name == "__builtin_constant_p") {
        return emit_const_int(val_ty_t::i32, 0u);
    }

    // Bit-counting builtins (`__builtin_ctz*`, `__builtin_clz*`, `__builtin_popcount*`):
    // lowered via portable branch-free SSA ops (identical on AArch64, x86-64, and LLVM oracle).
    if (argc >= 1u && (name == "__builtin_popcount" || name == "__builtin_popcountl"
                       || name == "__builtin_popcountll" || name == "__builtin_popcountg")) {
        u32      v   = lower_expr(args[0]);
        val_ty_t svt = lower_scalar_type(args[0]->type);
        if (svt == val_ty_t::i8 || svt == val_ty_t::i16 || svt == val_ty_t::i32)
            v = emit_unop(op_t::zext, val_ty_t::i64, v);
        else if (svt != val_ty_t::i64)
            v = emit_cast(v, args[0]->type, m_tu.types.ullong_ty());
        u32 s1  = emit_binop(op_t::lshr, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, 1u));
        u32 m1  = emit_binop(op_t::and_op, val_ty_t::i64, s1, emit_const_int(val_ty_t::i64, 0x5555555555555555ULL));
        v       = emit_binop(op_t::sub, val_ty_t::i64, v, m1);
        u32 a2  = emit_binop(op_t::and_op, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, 0x3333333333333333ULL));
        u32 b2  = emit_binop(op_t::and_op, val_ty_t::i64,
                             emit_binop(op_t::lshr, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, 2u)),
                             emit_const_int(val_ty_t::i64, 0x3333333333333333ULL));
        v       = emit_binop(op_t::add, val_ty_t::i64, a2, b2);
        u32 s4  = emit_binop(op_t::lshr, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, 4u));
        v       = emit_binop(op_t::and_op, val_ty_t::i64, emit_binop(op_t::add, val_ty_t::i64, v, s4),
                             emit_const_int(val_ty_t::i64, 0x0f0f0f0f0f0f0f0fULL));
        v       = emit_binop(op_t::mul, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, 0x0101010101010101ULL));
        v       = emit_binop(op_t::lshr, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, 56u));
        return emit_unop(op_t::trunc, val_ty_t::i32, v);
    }

    if (argc >= 1u && (name == "__builtin_ctz" || name == "__builtin_ctzl"
                       || name == "__builtin_ctzll" || name == "__builtin_ctzg")) {
        u32      v    = lower_expr(args[0]);
        val_ty_t svt  = lower_scalar_type(args[0]->type);
        u32      bits = (name == "__builtin_ctz") ? 32u : (svt == val_ty_t::i8 ? 8u : (svt == val_ty_t::i16 ? 16u : (svt == val_ty_t::i32 ? 32u : 64u)));
        if (svt == val_ty_t::i8 || svt == val_ty_t::i16 || svt == val_ty_t::i32)
            v = emit_unop(op_t::zext, val_ty_t::i64, v);
        else if (svt != val_ty_t::i64)
            v = emit_cast(v, args[0]->type, m_tu.types.ullong_ty());
        u32 orig_v = v;
        // Branch-free binary-search count trailing zeros.
        u32 n  = emit_const_int(val_ty_t::i64, 0u);
        u32 c0 = emit_const_int(val_ty_t::i64, 0u);
        auto step = [&](u32 shift, u64 mask) {
            u32 low  = emit_binop(op_t::and_op, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, mask));
            u32 isz  = emit_binop(op_t::icmp_eq, val_ty_t::i1, low, c0);
            u32 addn = emit_binop(op_t::add, val_ty_t::i64, n, emit_const_int(val_ty_t::i64, shift));
            u32 shv  = emit_binop(op_t::lshr, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, shift));
            inst_t sn;
            sn.op = op_t::select; sn.ty = val_ty_t::i64;
            add_op(sn, isz); add_op(sn, addn); add_op(sn, n);
            n = emit(std::move(sn));
            inst_t sv;
            sv.op = op_t::select; sv.ty = val_ty_t::i64;
            add_op(sv, isz); add_op(sv, shv); add_op(sv, v);
            v = emit(std::move(sv));
        };
        if (bits > 32u) step(32u, 0x00000000FFFFFFFFULL);
        if (bits > 16u) step(16u, 0x000000000000FFFFULL);
        if (bits > 8u)  step(8u,  0x00000000000000FFULL);
        step(4u, 0x0FULL);
        step(2u, 0x03ULL);
        step(1u, 0x01ULL);
        u32 res     = emit_unop(op_t::trunc, val_ty_t::i32, n);
        u32 is_zero = emit_binop(op_t::icmp_eq, val_ty_t::i1, orig_v, c0);
        u32 zval    = (argc >= 2u) ? emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.int_ty())
                                   : emit_const_int(val_ty_t::i32, bits);
        inst_t sel;
        sel.op = op_t::select;
        sel.ty = val_ty_t::i32;
        add_op(sel, is_zero);
        add_op(sel, zval);
        add_op(sel, res);
        return emit(std::move(sel));
    }

    if (argc >= 1u && (name == "__builtin_clz" || name == "__builtin_clzl"
                       || name == "__builtin_clzll" || name == "__builtin_clzg")) {
        u32      v    = lower_expr(args[0]);
        val_ty_t svt  = lower_scalar_type(args[0]->type);
        u32      bits = (name == "__builtin_clz") ? 32u : (svt == val_ty_t::i8 ? 8u : (svt == val_ty_t::i16 ? 16u : (svt == val_ty_t::i32 ? 32u : 64u)));
        if (svt == val_ty_t::i8 || svt == val_ty_t::i16 || svt == val_ty_t::i32)
            v = emit_unop(op_t::zext, val_ty_t::i64, v);
        else if (svt != val_ty_t::i64)
            v = emit_cast(v, args[0]->type, m_tu.types.ullong_ty());
        u32 orig_v = v;
        if (bits < 64u)
            v = emit_binop(op_t::shl, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, 64u - bits));
        u32 n  = emit_const_int(val_ty_t::i64, 0u);
        u32 c0 = emit_const_int(val_ty_t::i64, 0u);
        auto step = [&](u32 shift, u64 mask) {
            u32 hi   = emit_binop(op_t::and_op, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, mask));
            u32 isz  = emit_binop(op_t::icmp_eq, val_ty_t::i1, hi, c0);
            u32 addn = emit_binop(op_t::add, val_ty_t::i64, n, emit_const_int(val_ty_t::i64, shift));
            u32 shv  = emit_binop(op_t::shl, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, shift));
            inst_t sn;
            sn.op = op_t::select; sn.ty = val_ty_t::i64;
            add_op(sn, isz); add_op(sn, addn); add_op(sn, n);
            n = emit(std::move(sn));
            inst_t sv;
            sv.op = op_t::select; sv.ty = val_ty_t::i64;
            add_op(sv, isz); add_op(sv, shv); add_op(sv, v);
            v = emit(std::move(sv));
        };
        step(32u, 0xFFFFFFFF00000000ULL);
        step(16u, 0xFFFF000000000000ULL);
        step(8u,  0xFF00000000000000ULL);
        step(4u,  0xF000000000000000ULL);
        step(2u,  0xC000000000000000ULL);
        step(1u,  0x8000000000000000ULL);
        u32 res     = emit_unop(op_t::trunc, val_ty_t::i32, n);
        u32 is_zero = emit_binop(op_t::icmp_eq, val_ty_t::i1, orig_v, c0);
        u32 zval    = (argc >= 2u) ? emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.int_ty())
                                   : emit_const_int(val_ty_t::i32, bits);
        inst_t sel;
        sel.op = op_t::select;
        sel.ty = val_ty_t::i32;
        add_op(sel, is_zero);
        add_op(sel, zval);
        add_op(sel, res);
        return emit(std::move(sel));
    }

    if (argc >= 3u && (name == "__builtin_add_overflow" || name == "__builtin_sub_overflow"
                       || name == "__builtin_mul_overflow")) {
        type_t*  dst_ty = args[2]->type->non_ref()->is_pointer()
                              ? args[2]->type->non_ref()->pointee->unq
                              : m_tu.types.llong_ty();
        val_ty_t dvt    = lower_scalar_type(dst_ty);
        u32      av     = emit_cast(lower_expr(args[0]), args[0]->type, dst_ty);
        u32      bv     = emit_cast(lower_expr(args[1]), args[1]->type, dst_ty);
        u32      ptrv   = lower_expr(args[2]);
        op_t     aop    = name == "__builtin_add_overflow" ? op_t::add
                          : (name == "__builtin_sub_overflow" ? op_t::sub : op_t::mul);
        u32      rv     = emit_binop(aop, dvt, av, bv);
        emit_store(rv, ptrv, dst_ty->align);
        bool     is_uns = !dst_ty->is_signed();
        u32      zero   = emit_const_int(dvt, 0u);
        u32      ovf_i1 = emit_const_int(val_ty_t::i1, 0u);
        if (name == "__builtin_add_overflow") {
            if (is_uns) {
                ovf_i1 = emit_binop(op_t::icmp_ult, val_ty_t::i1, rv, av);
            } else {
                u32 xa = emit_binop(op_t::xor_op, dvt, av, rv);
                u32 xb = emit_binop(op_t::xor_op, dvt, bv, rv);
                u32 an = emit_binop(op_t::and_op, dvt, xa, xb);
                ovf_i1 = emit_binop(op_t::icmp_slt, val_ty_t::i1, an, zero);
            }
        } else if (name == "__builtin_sub_overflow") {
            if (is_uns) {
                ovf_i1 = emit_binop(op_t::icmp_ult, val_ty_t::i1, av, bv);
            } else {
                u32 xa = emit_binop(op_t::xor_op, dvt, av, bv);
                u32 xb = emit_binop(op_t::xor_op, dvt, av, rv);
                u32 an = emit_binop(op_t::and_op, dvt, xa, xb);
                ovf_i1 = emit_binop(op_t::icmp_slt, val_ty_t::i1, an, zero);
            }
        } else if (dst_ty->size < 8u) {
            type_t* w64 = is_uns ? m_tu.types.ullong_ty() : m_tu.types.llong_ty();
            u32     a64 = emit_cast(av, dst_ty, w64);
            u32     b64 = emit_cast(bv, dst_ty, w64);
            u32     p64 = emit_binop(op_t::mul, val_ty_t::i64, a64, b64);
            u32     r64 = emit_cast(rv, dst_ty, w64);
            ovf_i1      = emit_binop(op_t::icmp_ne, val_ty_t::i1, p64, r64);
        }
        return emit_unop(op_t::zext, val_ty_t::i8, ovf_i1);
    }

    if (name == "__builtin_assume_aligned" && argc >= 1u) {
        return lower_expr(args[0]);
    }

    if (name == "__builtin_prefetch") {
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_assume") {
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_memcpy" && argc >= 3u) {
        u32 dst = lower_expr(args[0]);
        u32 src = lower_expr(args[1]);
        u32 len = emit_cast(lower_expr(args[2]), args[2]->type, m_tu.types.ulong_ty());
        emit_memcpy(dst, src, len, 1u);
        return dst;
    }

    if (name == "__builtin_memset" && argc >= 3u) {
        u32 dst = lower_expr(args[0]);
        u32 val = emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.uchar_ty());
        u32 len = emit_cast(lower_expr(args[2]), args[2]->type, m_tu.types.ulong_ty());
        emit_memset(dst, val, len, 1u);
        return dst;
    }

    if ((name == "__builtin_addressof" || name == "__builtin_launder") && argc >= 1u) {
        if (name == "__builtin_addressof")
            return lower_lval(args[0]).addr;
        return lower_expr(args[0]);
    }

    if (name == "__builtin_isnan" && argc >= 1u) {
        u32      v  = lower_expr(args[0]);
        val_ty_t ft = cur_fn().insts[v].ty;
        if (!is_float_ty(ft))
            return emit_const_int(val_ty_t::i32, 0u);
        u32 eq = emit_binop(op_t::fcmp_oeq, val_ty_t::i1, v, v);
        u32 nn = emit_binop(op_t::xor_op, val_ty_t::i1, eq, emit_const_int(val_ty_t::i1, 1u));
        return emit_unop(op_t::zext, val_ty_t::i32, nn);
    }

    if (name == "__builtin_isfinite" && argc >= 1u) {
        u32      v  = lower_expr(args[0]);
        val_ty_t ft = cur_fn().insts[v].ty;
        if (!is_float_ty(ft))
            return emit_const_int(val_ty_t::i32, 1u);
        u32 diff = emit_binop(op_t::fsub, ft, v, v);
        u32 zero = emit_const_float(ft, 0.0);
        u32 fin  = emit_binop(op_t::fcmp_oeq, val_ty_t::i1, diff, zero);
        return emit_unop(op_t::zext, val_ty_t::i32, fin);
    }

    if (name == "__builtin_isinf" && argc >= 1u) {
        u32      v  = lower_expr(args[0]);
        val_ty_t ft = cur_fn().insts[v].ty;
        if (!is_float_ty(ft))
            return emit_const_int(val_ty_t::i32, 0u);
        u32 not_nan = emit_binop(op_t::fcmp_oeq, val_ty_t::i1, v, v);
        u32 diff    = emit_binop(op_t::fsub, ft, v, v);
        u32 zero    = emit_const_float(ft, 0.0);
        u32 fin     = emit_binop(op_t::fcmp_oeq, val_ty_t::i1, diff, zero);
        u32 not_fin = emit_binop(op_t::xor_op, val_ty_t::i1, fin, emit_const_int(val_ty_t::i1, 1u));
        u32 inf     = emit_binop(op_t::and_op, val_ty_t::i1, not_nan, not_fin);
        return emit_unop(op_t::zext, val_ty_t::i32, inf);
    }

    if (name == "__builtin_isnormal" && argc >= 1u) {
        u32      v  = lower_expr(args[0]);
        val_ty_t ft = cur_fn().insts[v].ty;
        if (!is_float_ty(ft))
            return emit_const_int(val_ty_t::i32, 0u);
        u32 diff = emit_binop(op_t::fsub, ft, v, v);
        u32 zero = emit_const_float(ft, 0.0);
        u32 fin  = emit_binop(op_t::fcmp_oeq, val_ty_t::i1, diff, zero);
        u32 nz   = emit_binop(op_t::fcmp_one, val_ty_t::i1, v, zero);
        u32 norm = emit_binop(op_t::and_op, val_ty_t::i1, fin, nz);
        return emit_unop(op_t::zext, val_ty_t::i32, norm);
    }

    if (name == "__builtin_signbit" && argc >= 1u) {
        u32      v  = lower_expr(args[0]);
        val_ty_t ft = cur_fn().insts[v].ty;
        if (ft == val_ty_t::f32) {
            u32 bits = emit_unop(op_t::bitcast, val_ty_t::i32, v);
            return emit_binop(op_t::lshr, val_ty_t::i32, bits, emit_const_int(val_ty_t::i32, 31u));
        }
        if (ft == val_ty_t::f64) {
            u32 bits = emit_unop(op_t::bitcast, val_ty_t::i64, v);
            u32 sb   = emit_binop(op_t::lshr, val_ty_t::i64, bits, emit_const_int(val_ty_t::i64, 63u));
            return emit_unop(op_t::trunc, val_ty_t::i32, sb);
        }
        u32 zero = emit_const_float(ft, 0.0);
        u32 neg  = emit_binop(op_t::fcmp_olt, val_ty_t::i1, v, zero);
        return emit_unop(op_t::zext, val_ty_t::i32, neg);
    }

    if ((name == "__builtin_fabs" || name == "__builtin_fabsf" || name == "__builtin_fabsl") && argc >= 1u) {
        u32      v    = lower_expr(args[0]);
        val_ty_t ft   = cur_fn().insts[v].ty;
        u32      zero = emit_const_float(ft, 0.0);
        u32      neg  = emit_binop(op_t::fsub, ft, zero, v);
        u32      ltz  = emit_binop(op_t::fcmp_olt, val_ty_t::i1, v, zero);
        inst_t   sel;
        sel.op = op_t::select;
        sel.ty = ft;
        add_op(sel, ltz);
        add_op(sel, neg);
        add_op(sel, v);
        return emit(std::move(sel));
    }

    auto mk_rt_sig = [](val_ty_t ret_vt, std::initializer_list<val_ty_t> params) {
        abi_sig_t s;
        if (ret_vt != val_ty_t::void_ty) {
            abi_arg_t r;
            r.kind      = abi_kind_t::direct;
            r.direct_ty = ret_vt;
            r.size      = val_ty_bytes(ret_vt);
            r.align     = std::max<u32>(1u, r.size);
            s.ret       = r;
        }
        for (val_ty_t p : params) {
            abi_arg_t a;
            a.kind      = abi_kind_t::direct;
            a.direct_ty = p;
            a.size      = val_ty_bytes(p);
            a.align     = std::max<u32>(1u, a.size);
            s.params.push_back(a);
        }
        s.fixed_params = static_cast<u32>(s.params.size());
        return s;
    };

    // Forward `__builtin_<libm>` calls (ceil, floor, sqrt, etc.) to standard libm functions.
    if (name.starts_with("__builtin_") && argc >= 1u && argc <= 3u && e->type != nullptr
        && (e->type->is_floating() || name.starts_with("__builtin_lrint") || name.starts_with("__builtin_llrint")
            || name.starts_with("__builtin_lround") || name.starts_with("__builtin_llround"))) {
        std::string_view suffix = name.substr(10u);
        std::string      libm_nm(suffix);
        if (libm_nm.size() > 1u && libm_nm.back() == 'l' && libm_nm != "ceil")
            libm_nm.pop_back(); // long double lowers as f64 on this IR target
        val_ty_t ret_vt = lower_scalar_type(e->type);
        std::vector<u32>      avals;
        std::vector<val_ty_t> atys;
        for (u32 i = 0u; i < argc; ++i) {
            u32      av = lower_expr(args[i]);
            val_ty_t at = cur_fn().insts[av].ty;
            avals.push_back(av);
            atys.push_back(at);
        }
        abi_sig_t sig;
        sig.ret.kind      = abi_kind_t::direct;
        sig.ret.direct_ty = ret_vt;
        sig.ret.size      = val_ty_bytes(ret_vt);
        sig.ret.align     = std::max<u32>(1u, sig.ret.size);
        for (val_ty_t pt : atys) {
            abi_arg_t a;
            a.kind      = abi_kind_t::direct;
            a.direct_ty = pt;
            a.size      = val_ty_bytes(pt);
            a.align     = std::max<u32>(1u, a.size);
            sig.params.push_back(a);
        }
        sig.fixed_params = static_cast<u32>(sig.params.size());
        u32    fn = ensure_rt_func(libm_nm, sig);
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = ret_vt;
        ci.target_id = fn;
        for (u32 av : avals)
            add_op(ci, av);
        return emit(std::move(ci));
    }

    if (name == "__builtin_strlen" && argc >= 1u) {
        u32    s  = lower_expr(args[0]);
        u32    fn = ensure_rt_func("strlen", mk_rt_sig(val_ty_t::i64, {val_ty_t::ptr}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::i64;
        ci.target_id = fn;
        add_op(ci, s);
        return emit(std::move(ci));
    }

    if (name == "__builtin_strcmp" && argc >= 2u) {
        u32    a  = lower_expr(args[0]);
        u32    b  = lower_expr(args[1]);
        u32    fn = ensure_rt_func("strcmp", mk_rt_sig(val_ty_t::i32, {val_ty_t::ptr, val_ty_t::ptr}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::i32;
        ci.target_id = fn;
        add_op(ci, a);
        add_op(ci, b);
        return emit(std::move(ci));
    }

    if (name == "__builtin_memcmp" && argc >= 3u) {
        u32    a  = lower_expr(args[0]);
        u32    b  = lower_expr(args[1]);
        u32    n  = emit_cast(lower_expr(args[2]), args[2]->type, m_tu.types.ulong_ty());
        u32    fn = ensure_rt_func("memcmp", mk_rt_sig(val_ty_t::i32, {val_ty_t::ptr, val_ty_t::ptr, val_ty_t::i64}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::i32;
        ci.target_id = fn;
        add_op(ci, a);
        add_op(ci, b);
        add_op(ci, n);
        return emit(std::move(ci));
    }

    if (name == "__builtin_memchr" && argc >= 3u) {
        u32    a  = lower_expr(args[0]);
        u32    c  = emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.int_ty());
        u32    n  = emit_cast(lower_expr(args[2]), args[2]->type, m_tu.types.ulong_ty());
        u32    fn = ensure_rt_func("memchr", mk_rt_sig(val_ty_t::ptr, {val_ty_t::ptr, val_ty_t::i32, val_ty_t::i64}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::ptr;
        ci.target_id = fn;
        add_op(ci, a);
        add_op(ci, c);
        add_op(ci, n);
        return emit(std::move(ci));
    }

    if (name == "__builtin_memmove" && argc >= 3u) {
        u32    dst = lower_expr(args[0]);
        u32    src = lower_expr(args[1]);
        u32    n   = emit_cast(lower_expr(args[2]), args[2]->type, m_tu.types.ulong_ty());
        u32    fn  = ensure_rt_func("memmove", mk_rt_sig(val_ty_t::ptr, {val_ty_t::ptr, val_ty_t::ptr, val_ty_t::i64}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::ptr;
        ci.target_id = fn;
        add_op(ci, dst);
        add_op(ci, src);
        add_op(ci, n);
        return emit(std::move(ci));
    }

    if (name == "__builtin_operator_new" && argc >= 1u) {
        u32 sz = emit_cast(lower_expr(args[0]), args[0]->type, m_tu.types.ulong_ty());
        if (argc >= 2u && args[1]->type != nullptr && args[1]->type->non_ref()->is_enum()) {
            u32    al = emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.ulong_ty());
            u32    fn = ensure_rt_func("_ZnwmSt11align_val_t", mk_rt_sig(val_ty_t::ptr, {val_ty_t::i64, val_ty_t::i64}));
            inst_t ci;
            ci.op        = op_t::call;
            ci.ty        = val_ty_t::ptr;
            ci.target_id = fn;
            add_op(ci, sz);
            add_op(ci, al);
            return emit_call_or_invoke(std::move(ci), true);
        }
        u32    fn = ensure_rt_func("_Znwm", mk_rt_sig(val_ty_t::ptr, {val_ty_t::i64}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::ptr;
        ci.target_id = fn;
        add_op(ci, sz);
        return emit_call_or_invoke(std::move(ci), true);
    }

    if (name == "__builtin_operator_delete" && argc >= 1u) {
        u32 p = lower_expr(args[0]);
        if (argc >= 2u && args[1]->type != nullptr && args[1]->type->non_ref()->is_enum()) {
            u32    al = emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.ulong_ty());
            u32    fn = ensure_rt_func("_ZdlPvSt11align_val_t", mk_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr, val_ty_t::i64}));
            inst_t ci;
            ci.op        = op_t::call;
            ci.ty        = val_ty_t::void_ty;
            ci.target_id = fn;
            add_op(ci, p);
            add_op(ci, al);
            emit(std::move(ci));
            return emit_const_int(val_ty_t::i32, 0u);
        }
        u32    fn = ensure_rt_func("_ZdlPv", mk_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::void_ty;
        ci.target_id = fn;
        add_op(ci, p);
        emit(std::move(ci));
        return emit_const_int(val_ty_t::i32, 0u);
    }

    if (name == "__builtin_bswap16" && argc >= 1u) {
        u32 v  = emit_cast(lower_expr(args[0]), args[0]->type, m_tu.types.ushort_ty());
        u32 lo = emit_binop(op_t::shl, val_ty_t::i16, v, emit_const_int(val_ty_t::i16, 8u));
        u32 hi = emit_binop(op_t::lshr, val_ty_t::i16, v, emit_const_int(val_ty_t::i16, 8u));
        return emit_binop(op_t::or_op, val_ty_t::i16, lo, hi);
    }

    if (name == "__builtin_bswap32" && argc >= 1u) {
        u32 v  = emit_cast(lower_expr(args[0]), args[0]->type, m_tu.types.uint_ty());
        u32 b0 = emit_binop(op_t::shl, val_ty_t::i32, emit_binop(op_t::and_op, val_ty_t::i32, v, emit_const_int(val_ty_t::i32, 0x000000ffu)), emit_const_int(val_ty_t::i32, 24u));
        u32 b1 = emit_binop(op_t::shl, val_ty_t::i32, emit_binop(op_t::and_op, val_ty_t::i32, v, emit_const_int(val_ty_t::i32, 0x0000ff00u)), emit_const_int(val_ty_t::i32, 8u));
        u32 b2 = emit_binop(op_t::lshr, val_ty_t::i32, emit_binop(op_t::and_op, val_ty_t::i32, v, emit_const_int(val_ty_t::i32, 0x00ff0000u)), emit_const_int(val_ty_t::i32, 8u));
        u32 b3 = emit_binop(op_t::lshr, val_ty_t::i32, v, emit_const_int(val_ty_t::i32, 24u));
        return emit_binop(op_t::or_op, val_ty_t::i32, emit_binop(op_t::or_op, val_ty_t::i32, b0, b1), emit_binop(op_t::or_op, val_ty_t::i32, b2, b3));
    }

    if (name == "__builtin_bswap64" && argc >= 1u) {
        u32 v = emit_cast(lower_expr(args[0]), args[0]->type, m_tu.types.ullong_ty());
        u32 r = emit_const_int(val_ty_t::i64, 0u);
        for (u64 i = 0; i < 8u; ++i) {
            u32 byte_v = emit_binop(op_t::and_op, val_ty_t::i64,
                                    emit_binop(op_t::lshr, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, i * 8u)),
                                    emit_const_int(val_ty_t::i64, 0xffu));
            u32 sh     = emit_binop(op_t::shl, val_ty_t::i64, byte_v, emit_const_int(val_ty_t::i64, (7u - i) * 8u));
            r          = emit_binop(op_t::or_op, val_ty_t::i64, r, sh);
        }
        return r;
    }

    if (name == "__builtin_clzg" && argc >= 1u) {
        type_t* at   = args[0]->type->non_ref()->unq;
        u32     bits = static_cast<u32>(at->size * 8u);
        if (bits == 0u || bits > 64u)
            bits = 64u;
        u32 v = emit_cast(lower_expr(args[0]), args[0]->type, m_tu.types.ullong_ty());
        if (bits < 64u)
            v = emit_binop(op_t::and_op, val_ty_t::i64, v, emit_const_int(val_ty_t::i64, (1ull << bits) - 1ull));
        u32 cnt = emit_const_int(val_ty_t::i32, 0u);
        u32 x   = v;
        auto mk_sel = [&](val_ty_t sty, u32 cond, u32 tv, u32 fv) {
            inst_t si;
            si.op = op_t::select;
            si.ty = sty;
            add_op(si, cond);
            add_op(si, tv);
            add_op(si, fv);
            return emit(std::move(si));
        };
        if (bits > 32u) {
            u32 hi = emit_binop(op_t::lshr, val_ty_t::i64, x, emit_const_int(val_ty_t::i64, 32u));
            u32 z  = emit_binop(op_t::icmp_eq, val_ty_t::i1, hi, emit_const_int(val_ty_t::i64, 0u));
            cnt    = mk_sel(val_ty_t::i32, z, emit_binop(op_t::add, val_ty_t::i32, cnt, emit_const_int(val_ty_t::i32, 32u)), cnt);
            x      = mk_sel(val_ty_t::i64, z, emit_binop(op_t::shl, val_ty_t::i64, x, emit_const_int(val_ty_t::i64, 32u)), x);
        } else if (bits < 64u) {
            x = emit_binop(op_t::shl, val_ty_t::i64, x, emit_const_int(val_ty_t::i64, 64u - bits));
        }
        for (u32 step : {16u, 8u, 4u, 2u, 1u}) {
            u64 mask = ~((1ull << (64u - step)) - 1ull);
            u32 hi   = emit_binop(op_t::and_op, val_ty_t::i64, x, emit_const_int(val_ty_t::i64, mask));
            u32 z    = emit_binop(op_t::icmp_eq, val_ty_t::i1, hi, emit_const_int(val_ty_t::i64, 0u));
            cnt      = mk_sel(val_ty_t::i32, z, emit_binop(op_t::add, val_ty_t::i32, cnt, emit_const_int(val_ty_t::i32, step)), cnt);
            x        = mk_sel(val_ty_t::i64, z, emit_binop(op_t::shl, val_ty_t::i64, x, emit_const_int(val_ty_t::i64, step)), x);
        }
        if (argc >= 2u) {
            u32 fb = emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.int_ty());
            u32 iz = emit_binop(op_t::icmp_eq, val_ty_t::i1, v, emit_const_int(val_ty_t::i64, 0u));
            return mk_sel(val_ty_t::i32, iz, fb, cnt);
        }
        return cnt;
    }

    return invalid_id;
}

u32 lowerer_t::lower_call(const expr_t* e, u32 ret_slot_override) {
    const expr_t* callee = e->call.callee;

    // Member-function pointer call: `(obj.*mfp)(args)` / `(ptr->*mfp)(args)`!
    if (callee->kind == expr_kind_t::member_ptr_op && callee->type->is_func()) {
        return lower_member_ptr_call(callee, std::span<expr_t* const>(e->call.args, e->aux), callee->type);
    }

    if (callee->kind == expr_kind_t::decl_ref && callee->ref.decl != nullptr
        && callee->ref.decl->name != sym_invalid
        && (callee->ref.decl->parent_ns == nullptr || callee->ref.decl->parent_ns == m_tu.global_ns)
        && callee->ref.decl->parent_rec == nullptr
        && m_tu.fn_body(callee->ref.decl) == nullptr) {
        std::string_view cname = m_interner.view(callee->ref.decl->name);
        if (cname.starts_with("__builtin_") || cname.starts_with("__atomic_")
            || cname.starts_with("__xf_neon_")) {
            u32 res = lower_builtin_call(cname, e);
            if (res != invalid_id)
                return res;
        }
    }

    type_t*   fn_ty = callee->type->is_func() ? callee->type : callee->type->pointee;
    abi_sig_t sig   = classify_func_sig(fn_ty, m_mod.target, m_tu.types.char_is_signed(), &m_tu.types);
    u32       sid   = m_mod.add_sig(sig);

    inst_t call_ins;
    call_ins.op     = op_t::call;
    call_ins.sig_id = sid;

    if (callee->kind == expr_kind_t::decl_ref && callee->ref.decl != nullptr
        && callee->ref.decl->kind == decl_kind_t::func_decl) {
        call_ins.target_id = ensure_func(callee->ref.decl);
    } else {
        call_ins.target_id = invalid_id;
        add_op(call_ins, lower_expr(callee));
    }

    u32 ret_slot = invalid_id;
    if (sig.ret.kind == abi_kind_t::sret || sig.ret.kind == abi_kind_t::coerce) {
        ret_slot    = ret_slot_override != invalid_id
                          ? ret_slot_override
                          : emit_entry_alloca(sig.ret.size, sig.ret.align);
        call_ins.ty = val_ty_t::void_ty;
        add_op(call_ins, ret_slot);
    } else if (sig.ret.kind == abi_kind_t::direct) {
        call_ins.ty = sig.ret.direct_ty;
    } else {
        call_ins.ty = val_ty_t::void_ty;
    }

    u32 argc = e->aux;
    for (u32 i = 0; i < argc; ++i) {
        const expr_t* arg = e->call.args[i];
        if (i < sig.params.size()) {
            const abi_arg_t& pa  = sig.params[i];
            type_t*          pty = fn_ty->fn.params[i];
            if (pty->is_reference()) {
                add_op(call_ins, lower_ref_init_addr(arg, pty));
            } else if (pa.kind == abi_kind_t::direct) {
                u32 v = lower_expr(arg);
                add_op(call_ins, emit_cast(v, arg->type, pty));
            } else if (pa.kind == abi_kind_t::coerce || pa.kind == abi_kind_t::byval
                       || pa.kind == abi_kind_t::indirect) {
                if (pa.kind == abi_kind_t::indirect || pa.kind == abi_kind_t::byval) {
                    u32 tmp = emit_entry_alloca(pa.size, pa.align);
                    if (m_tu.cpp_mode && pty->is_record() && pty->record != nullptr
                        && (!pty->record->is_trivially_copyable || !pty->record->is_trivially_destructible)) {
                        lower_local_init(tmp, pty, arg);
                        push_obj_cleanup(tmp, pty->record, false, true);
                    } else {
                        u32 src_p = lower_expr(arg);
                        if (pty->is_member_func_ptr())
                            src_p = emit_cast(src_p, arg->type, pty);
                        emit_memcpy(tmp, src_p, emit_const_int(val_ty_t::i64, pa.size), pa.align);
                    }
                    add_op(call_ins, tmp);
                } else {
                    u32 src_p = lower_expr(arg);
                    if (pty->is_member_func_ptr())
                        src_p = emit_cast(src_p, arg->type, pty);
                    add_op(call_ins, src_p);
                }
            }
        } else {
            u32     v   = lower_expr(arg);
            type_t* aty = m_tu.types.decay(arg->type);
            if (aty->is_integer() && aty->integer_rank() < m_tu.types.int_ty()->integer_rank())
                v = emit_cast(v, aty, m_tu.types.int_ty());
            else if (aty->kind == type_kind_t::float_ty)
                v = emit_cast(v, aty, m_tu.types.double_ty());
            add_op(call_ins, v);
        }
    }

    bool can_throw = m_tu.cpp_mode && (fn_ty->flags & tyf_noexcept) == 0;
    u32  res       = emit_call_or_invoke(std::move(call_ins), can_throw);

    return ret_slot != invalid_id ? ret_slot : res;
}

u32 lowerer_t::lower_expr(const expr_t* e) {
    if (e == nullptr)
        return emit_const_int(val_ty_t::i32, 0u);

    switch (e->kind) {
    case expr_kind_t::int_lit:
    case expr_kind_t::char_lit:
    case expr_kind_t::offsetof_ex:
        if (e->type != nullptr && e->type->is_pointer())
            return e->uval == 0u ? emit_null_ptr()
                                 : emit_unop(op_t::inttoptr, val_ty_t::ptr,
                                             emit_const_int(val_ty_t::i64, e->uval));
        return emit_const_int(lower_scalar_type(e->type), e->uval);

    case expr_kind_t::bool_lit:
    case expr_kind_t::noexcept_ex:
        return emit_const_int(val_ty_t::i8, e->uval != 0u ? 1u : 0u);

    case expr_kind_t::bit_cast_ex: {
        const type_t* dt = m_tu.types.resolve_type_unqual(e->type);
        const type_t* st = m_tu.types.resolve_type_unqual(e->cast.operand->type->non_ref());
        if (dt->is_vector() && st->is_vector() && lower_scalar_type(dt) == lower_scalar_type(st))
            return lower_expr(e->cast.operand);
        u32 aln  = std::max<u32>(8u, std::max(dt->align, st->align));
        u32 slot = emit_entry_alloca(std::max<u64>(8u, std::max(dt->size, st->size)), aln);
        u32 sv   = lower_expr(e->cast.operand);
        store_lval(lval_t{slot, e->cast.operand->type->non_ref(), nullptr, false}, sv, e->cast.operand->type);
        return load_lval(lval_t{slot, e->type, nullptr, false});
    }

    case expr_kind_t::nullptr_lit:
        return emit_null_ptr();

    case expr_kind_t::float_lit:
        return emit_const_float(lower_scalar_type(e->type), e->fval);

    case expr_kind_t::str_lit:
        return lower_lval(e).addr;

    case expr_kind_t::decl_ref:
        if (e->ref.decl != nullptr && e->ref.decl->kind == decl_kind_t::enum_const_decl)
            return emit_const_int(lower_scalar_type(e->type), static_cast<u64>(e->ref.decl->enum_value));
        if (m_tu.cpp_mode && e->ref.decl != nullptr && e->ref.decl->kind == decl_kind_t::var_decl
            && m_tu.var_init(e->ref.decl) != nullptr && e->ref.decl->type != nullptr
            && e->ref.decl->type->is_const()
            && (e->ref.decl->type->is_integer() || e->ref.decl->type->is_enum())) {
            u64    uv    = 0u;
            double fv    = 0.0;
            bool   is_fp = false;
            if (eval_const_scalar(m_tu.var_init(e->ref.decl), uv, fv, is_fp) && !is_fp)
                return emit_const_int(lower_scalar_type(e->type), uv);
        }
        return load_lval(lower_lval(e));

    case expr_kind_t::sizeof_type:
    case expr_kind_t::sizeof_expr: {
        const type_t* st = m_tu.types.resolve_type_unqual(e->cast.target);
        return emit_const_int(val_ty_t::i64, st != nullptr ? st->size : 0u);
    }

    case expr_kind_t::alignof_type: {
        const type_t* at = m_tu.types.resolve_type_unqual(e->cast.target);
        return emit_const_int(val_ty_t::i64, at != nullptr ? at->align : 1u);
    }

    case expr_kind_t::subscript:
    case expr_kind_t::member:
    case expr_kind_t::member_ptr_op:
    case expr_kind_t::init_list:
    case expr_kind_t::compound_lit:
        return load_lval(lower_lval(e));

    case expr_kind_t::cast: {
        if (e->cast.operand == nullptr)
            return invalid_id;
        if (e->cast.target != nullptr && e->cast.target->is_reference()) {
            u32 addr = lower_ref_init_addr(e->cast.operand, e->cast.target);
            if (e->type != nullptr && !e->type->is_record() && !e->type->is_array() && !e->type->is_void())
                return load_lval(lval_t{addr, e->type, nullptr, false});
            return addr;
        }
        u32 v = lower_expr(e->cast.operand);
        return emit_cast(v, e->cast.operand->type, e->type);
    }

    case expr_kind_t::va_arg: {
        u32    ap = lower_lval(e->cast.operand).addr;
        inst_t ins;
        ins.op = op_t::va_arg;
        ins.ty = lower_scalar_type(e->type);
        add_op(ins, ap);
        return emit(std::move(ins));
    }

    case expr_kind_t::call: {
        u32 r = lower_call(e);
        if (e->is_glvalue() && e->type != nullptr && !e->type->is_record() && !e->type->is_void())
            return load_lval(lval_t{r, e->type, nullptr, false});
        return r;
    }

    case expr_kind_t::member_call: {
        u32 r = lower_member_call(e);
        if (e->is_glvalue() && e->type != nullptr && !e->type->is_record() && !e->type->is_void())
            return load_lval(lval_t{r, e->type, nullptr, false});
        return r;
    }

    case expr_kind_t::this_ex:
    case expr_kind_t::construct_ex:
    case expr_kind_t::member_addr:
    case expr_kind_t::cxx_cast:
    case expr_kind_t::derived_to_base:
    case expr_kind_t::base_to_derived:
    case expr_kind_t::typeid_ex:
    case expr_kind_t::new_ex:
    case expr_kind_t::delete_ex:
    case expr_kind_t::throw_ex:
    case expr_kind_t::bind_temp:
    case expr_kind_t::lambda_ex:
        return lower_cxx_expr(e);

    case expr_kind_t::stmt_expr: {
        stmt_t* body = e->stmt_ex.body;
        if (body == nullptr || body->count == 0u)
            return emit_const_int(val_ty_t::i32, 0u);

        for (u32 i = 0; i + 1u < body->count; ++i)
            lower_stmt(body->items[i]);

        stmt_t* last = body->items[body->count - 1u];
        if (last->kind == stmt_kind_t::expr_st)
            return lower_expr(last->expr);
        lower_stmt(last);
        return emit_const_int(val_ty_t::i32, 0u);
    }

    case expr_kind_t::unary: {
        auto op = static_cast<unary_op_t>(e->op);
        if (op == unary_op_t::addr_of)
            return lower_lval(e->unary.operand).addr;
        if (op == unary_op_t::deref)
            return load_lval(lower_lval(e));

        if (op == unary_op_t::pre_inc || op == unary_op_t::pre_dec
            || op == unary_op_t::post_inc || op == unary_op_t::post_dec) {
            lval_t lv   = lower_lval(e->unary.operand);
            u32    oldv = load_lval(lv);
            bool   inc  = (op == unary_op_t::pre_inc || op == unary_op_t::post_inc);
            u32    newv = invalid_id;

            if (lv.type->is_pointer()) {
                const type_t* pt = m_tu.types.resolve_type_unqual(lv.type->pointee);
                i64 stride = static_cast<i64>(std::max<u64>(1u, pt->size));
                newv       = emit_gep_bytes(oldv, emit_const_int(val_ty_t::i64,
                                                                 static_cast<u64>(inc ? stride : -stride)));
            } else if (lv.type->is_floating()) {
                val_ty_t vt = lower_scalar_type(lv.type);
                newv        = emit_binop(inc ? op_t::fadd : op_t::fsub, vt, oldv, emit_const_float(vt, 1.0));
            } else {
                val_ty_t vt = lower_scalar_type(lv.type);
                newv        = emit_binop(inc ? op_t::add : op_t::sub, vt, oldv, emit_const_int(vt, 1u));
            }

            u32 stored = store_lval(lv, newv, lv.type);
            return (op == unary_op_t::pre_inc || op == unary_op_t::pre_dec) ? stored : oldv;
        }

        u32 v = lower_expr(e->unary.operand);
        if (e->type != nullptr && e->type->unq->is_vector()) {
            const type_t* el = e->type->unq->vec.elem->unq;
            simd_lane_t   ln = el->is_floating() ? (el->size >= 8u ? simd_lane_t::f64 : simd_lane_t::f32)
                             : (el->size == 1u ? (el->is_signed() ? simd_lane_t::s8 : simd_lane_t::u8)
                             :  el->size == 2u ? (el->is_signed() ? simd_lane_t::s16 : simd_lane_t::u16)
                             :  el->size == 4u ? (el->is_signed() ? simd_lane_t::s32 : simd_lane_t::u32)
                                               : (el->is_signed() ? simd_lane_t::s64 : simd_lane_t::u64));
            if (op == unary_op_t::plus)
                return v;
            inst_t ins;
            ins.op = op_t::simd;
            ins.ty = lower_scalar_type(e->type);
            ins.set_simd(op == unary_op_t::bit_not ? simd_op_t::not_op : simd_op_t::neg, ln);
            add_op(ins, v);
            return emit(std::move(ins));
        }
        if (op == unary_op_t::plus)
            return emit_cast(v, e->unary.operand->type, e->type);

        if (op == unary_op_t::minus) {
            u32      cv = emit_cast(v, e->unary.operand->type, e->type);
            val_ty_t vt = lower_scalar_type(e->type);
            if (is_float_ty(vt))
                return emit_unop(op_t::fneg, vt, cv);
            return emit_binop(op_t::sub, vt, emit_const_int(vt, 0u), cv);
        }

        if (op == unary_op_t::bit_not) {
            u32      cv = emit_cast(v, e->unary.operand->type, e->type);
            val_ty_t vt = lower_scalar_type(e->type);
            return emit_binop(op_t::xor_op, vt, cv, emit_const_int(vt, ~u64{0}));
        }

        if (op == unary_op_t::log_not) {
            u32      b  = emit_to_bool(v, e->unary.operand->type);
            u32      nb = emit_binop(op_t::xor_op, val_ty_t::i1, b, emit_const_int(val_ty_t::i1, 1u));
            val_ty_t rt = lower_scalar_type(e->type);
            return emit_unop(op_t::zext, rt, nb);
        }
        return v;
    }

    case expr_kind_t::assign: {
        // ISO C++17 [expr.ass]/1: RHS is sequenced before LHS in assignment expressions.
        auto aop = static_cast<assign_op_t>(e->op);
        u32  rv  = lower_expr(e->binary.rhs);
        lval_t lv = lower_lval(e->binary.lhs);

        if (aop == assign_op_t::simple)
            return store_lval(lv, rv, e->binary.rhs->type);

        u32 oldv = load_lval(lv);

        if (lv.type->is_pointer()) {
            const type_t* pt = m_tu.types.resolve_type_unqual(lv.type->pointee);
            u32 idx64  = emit_cast(rv, e->binary.rhs->type, m_tu.types.long_ty());
            u32 stride = emit_const_int(val_ty_t::i64, std::max<u64>(1u, pt->size));
            u32 bytes  = emit_binop(op_t::mul, val_ty_t::i64, idx64, stride);
            if (aop == assign_op_t::sub)
                bytes = emit_binop(op_t::sub, val_ty_t::i64, emit_const_int(val_ty_t::i64, 0u), bytes);
            u32 res = emit_gep_bytes(oldv, bytes);
            return store_lval(lv, res, lv.type);
        }

        type_t*  common = (aop == assign_op_t::shl || aop == assign_op_t::shr)
                              ? m_tu.types.integer_promote(lv.type)
                              : m_tu.types.usual_arithmetic(lv.type, e->binary.rhs->type);
        u32      lv_c   = emit_cast(oldv, lv.type, common);
        u32      rv_c   = emit_cast(rv, e->binary.rhs->type, common);
        val_ty_t vt     = lower_scalar_type(common);
        bool     sgn    = type_is_signed(common);
        op_t     irop   = op_t::add;

        switch (aop) {
        case assign_op_t::add:     irop = is_float_ty(vt) ? op_t::fadd : op_t::add; break;
        case assign_op_t::sub:     irop = is_float_ty(vt) ? op_t::fsub : op_t::sub; break;
        case assign_op_t::mul:     irop = is_float_ty(vt) ? op_t::fmul : op_t::mul; break;
        case assign_op_t::div:     irop = is_float_ty(vt) ? op_t::fdiv : (sgn ? op_t::sdiv : op_t::udiv); break;
        case assign_op_t::mod:     irop = sgn ? op_t::srem : op_t::urem; break;
        case assign_op_t::shl:     irop = op_t::shl; break;
        case assign_op_t::shr:     irop = sgn ? op_t::ashr : op_t::lshr; break;
        case assign_op_t::bit_and: irop = op_t::and_op; break;
        case assign_op_t::bit_xor: irop = op_t::xor_op; break;
        case assign_op_t::bit_or:  irop = op_t::or_op; break;
        default: break;
        }

        u32 res = emit_binop(irop, vt, lv_c, rv_c);
        return store_lval(lv, res, common);
    }

    case expr_kind_t::binary: {
        auto op = static_cast<binary_op_t>(e->op);

        if (op == binary_op_t::comma) {
            lower_expr(e->binary.lhs);
            return lower_expr(e->binary.rhs);
        }

        if (op == binary_op_t::log_and || op == binary_op_t::log_or) {
            val_ty_t rt     = lower_scalar_type(e->type);
            u32      rsz    = val_ty_bytes(rt);
            u32      slot   = emit_entry_alloca(rsz, rsz);
            u32      lv     = lower_expr(e->binary.lhs);
            u32      lbool  = emit_to_bool(lv, e->binary.lhs->type);
            u32      rhs_bb = cur_fn().add_block("sc_rhs");
            u32      end_bb = cur_fn().add_block("sc_end");

            emit_store(emit_const_int(rt, op == binary_op_t::log_or ? 1u : 0u), slot, rsz);
            if (op == binary_op_t::log_and)
                emit_cond_br(lbool, rhs_bb, end_bb);
            else
                emit_cond_br(lbool, end_bb, rhs_bb);

            m_cur_bb              = rhs_bb;
            std::size_t base_c    = m_cleanups.size();
            u32         rv        = lower_expr(e->binary.rhs);
            u32         rbool     = emit_to_bool(rv, e->binary.rhs->type);
            u32         rval      = emit_unop(op_t::zext, rt, rbool);
            emit_store(rval, slot, rsz);
            while (m_cleanups.size() > base_c && m_cleanups.back().is_temp) {
                cleanup_item_t item = m_cleanups.back();
                m_cleanups.pop_back();
                run_cleanup_item(item);
            }
            emit_br(end_bb);

            m_cur_bb = end_bb;
            return emit_load(rt, slot, rsz);
        }

        type_t* lt = m_tu.types.decay(e->binary.lhs->type);
        type_t* rt = m_tu.types.decay(e->binary.rhs->type);
        u32     lv = lower_expr(e->binary.lhs);
        u32     rv = lower_expr(e->binary.rhs);

        if (lt->is_vector() && rt->is_vector()) {
            const type_t* el = lt->vec.elem->unq;
            simd_lane_t   ln = el->is_floating() ? (el->size >= 8u ? simd_lane_t::f64 : simd_lane_t::f32)
                             : (el->size == 1u ? (el->is_signed() ? simd_lane_t::s8 : simd_lane_t::u8)
                             :  el->size == 2u ? (el->is_signed() ? simd_lane_t::s16 : simd_lane_t::u16)
                             :  el->size == 4u ? (el->is_signed() ? simd_lane_t::s32 : simd_lane_t::u32)
                                               : (el->is_signed() ? simd_lane_t::s64 : simd_lane_t::u64));
            simd_op_t sop = simd_op_t::add;
            bool      inv = false;
            switch (op) {
            case binary_op_t::add:     sop = simd_op_t::add;    break;
            case binary_op_t::sub:     sop = simd_op_t::sub;    break;
            case binary_op_t::mul:     sop = simd_op_t::mul;    break;
            case binary_op_t::div:     sop = simd_op_t::div;    break;
            case binary_op_t::bit_and: sop = simd_op_t::and_op; break;
            case binary_op_t::bit_or:  sop = simd_op_t::or_op;  break;
            case binary_op_t::bit_xor: sop = simd_op_t::xor_op; break;
            case binary_op_t::eq:      sop = simd_op_t::ceq;    break;
            case binary_op_t::ne:      sop = simd_op_t::ceq; inv = true; break;
            case binary_op_t::gt:      sop = simd_op_t::cgt;    break;
            case binary_op_t::ge:      sop = simd_op_t::cge;    break;
            case binary_op_t::lt:      sop = simd_op_t::clt;    break;
            case binary_op_t::le:      sop = simd_op_t::cle;    break;
            default:                   break;
            }
            inst_t ins;
            ins.op = op_t::simd;
            ins.ty = lower_scalar_type(e->type);
            ins.set_simd(sop, ln);
            add_op(ins, lv);
            add_op(ins, rv);
            u32 res = emit(std::move(ins));
            if (inv) {
                inst_t ni;
                ni.op = op_t::simd;
                ni.ty = lower_scalar_type(e->type);
                ni.set_simd(simd_op_t::not_op, ln);
                add_op(ni, res);
                res = emit(std::move(ni));
            }
            return res;
        }

        if (op == binary_op_t::add && (lt->is_pointer() || rt->is_pointer())) {
            bool    lp     = lt->is_pointer();
            u32     ptr_v  = lp ? lv : rv;
            u32     int_v  = lp ? rv : lv;
            type_t* ptr_ty = lp ? lt : rt;
            type_t* int_ty = lp ? rt : lt;
            const type_t* pte = m_tu.types.resolve_type_unqual(ptr_ty->pointee);
            u32     idx64  = emit_cast(int_v, int_ty, m_tu.types.long_ty());
            u32     bytes  = emit_binop(op_t::mul, val_ty_t::i64, idx64,
                                        emit_const_int(val_ty_t::i64, std::max<u64>(1u, pte->size)));
            return emit_gep_bytes(ptr_v, bytes);
        }

        if (op == binary_op_t::sub && lt->is_pointer()) {
            const type_t* lpe = m_tu.types.resolve_type_unqual(lt->pointee);
            u64 elem_sz = std::max<u64>(1u, lpe->size);
            if (rt->is_pointer()) {
                u32 li   = emit_unop(op_t::ptrtoint, val_ty_t::i64, lv);
                u32 ri   = emit_unop(op_t::ptrtoint, val_ty_t::i64, rv);
                u32 diff = emit_binop(op_t::sub, val_ty_t::i64, li, ri);
                if (elem_sz == 1u)
                    return diff;
                return emit_binop(op_t::sdiv, val_ty_t::i64, diff, emit_const_int(val_ty_t::i64, elem_sz));
            }
            u32 idx64 = emit_cast(rv, rt, m_tu.types.long_ty());
            u32 neg   = emit_binop(op_t::sub, val_ty_t::i64, emit_const_int(val_ty_t::i64, 0u), idx64);
            u32 bytes = emit_binop(op_t::mul, val_ty_t::i64, neg, emit_const_int(val_ty_t::i64, elem_sz));
            return emit_gep_bytes(lv, bytes);
        }

        if (op == binary_op_t::eq || op == binary_op_t::ne || op == binary_op_t::lt
            || op == binary_op_t::le || op == binary_op_t::gt || op == binary_op_t::ge) {
            u32 cmp_i1 = invalid_id;

            if (lt->is_member_func_ptr() || rt->is_member_func_ptr()) {
                u32 lp = lt->is_member_func_ptr() ? lv : emit_cast(lv, lt, rt);
                u32 rp = rt->is_member_func_ptr() ? rv : emit_cast(rv, rt, lt);
                u32 l0 = emit_load(val_ty_t::i64, lp, 8u);
                u32 l1 = emit_load(val_ty_t::i64, emit_gep_bytes(lp, emit_const_int(val_ty_t::i64, 8u)), 8u);
                u32 r0 = emit_load(val_ty_t::i64, rp, 8u);
                u32 r1 = emit_load(val_ty_t::i64, emit_gep_bytes(rp, emit_const_int(val_ty_t::i64, 8u)), 8u);
                u32 e0 = emit_binop(op_t::icmp_eq, val_ty_t::i1, l0, r0);
                u32 e1 = emit_binop(op_t::icmp_eq, val_ty_t::i1, l1, r1);
                u32 eq = emit_binop(op_t::and_op, val_ty_t::i1, e0, e1);
                cmp_i1 = (op == binary_op_t::eq)
                             ? eq
                             : emit_binop(op_t::xor_op, val_ty_t::i1, eq, emit_const_int(val_ty_t::i1, 1u));
            } else if (lt->is_pointer() || rt->is_pointer() || lt->is_nullptr() || rt->is_nullptr()) {
                u32  lp = (lt->is_pointer() || lt->is_nullptr()) ? lv : emit_cast(lv, lt, rt);
                u32  rp = (rt->is_pointer() || rt->is_nullptr()) ? rv : emit_cast(rv, rt, lt);
                op_t co = op_t::icmp_eq;
                switch (op) {
                case binary_op_t::eq: co = op_t::icmp_eq; break;
                case binary_op_t::ne: co = op_t::icmp_ne; break;
                case binary_op_t::lt: co = op_t::icmp_ult; break;
                case binary_op_t::le: co = op_t::icmp_ule; break;
                case binary_op_t::gt: co = op_t::icmp_ugt; break;
                case binary_op_t::ge: co = op_t::icmp_uge; break;
                default: break;
                }
                cmp_i1 = emit_binop(co, val_ty_t::i1, lp, rp);
            } else if (lt->is_member_data_ptr() || rt->is_member_data_ptr()) {
                u32 lp = lt->is_member_data_ptr() ? lv : emit_cast(lv, lt, rt);
                u32 rp = rt->is_member_data_ptr() ? rv : emit_cast(rv, rt, lt);
                cmp_i1 = emit_binop(op == binary_op_t::eq ? op_t::icmp_eq : op_t::icmp_ne,
                                    val_ty_t::i1, lp, rp);
            } else {
                type_t* common = (lt->is_enum() && rt->is_enum())
                                     ? lt
                                     : m_tu.types.usual_arithmetic(lt, rt);
                u32     lc     = emit_cast(lv, lt, common);
                u32     rc     = emit_cast(rv, rt, common);
                bool    fp     = common->is_floating();
                bool    sgn    = type_is_signed(common);
                op_t    co     = op_t::icmp_eq;
                switch (op) {
                case binary_op_t::eq: co = fp ? op_t::fcmp_oeq : op_t::icmp_eq; break;
                case binary_op_t::ne: co = fp ? op_t::fcmp_une : op_t::icmp_ne; break;
                case binary_op_t::lt: co = fp ? op_t::fcmp_olt : (sgn ? op_t::icmp_slt : op_t::icmp_ult); break;
                case binary_op_t::le: co = fp ? op_t::fcmp_ole : (sgn ? op_t::icmp_sle : op_t::icmp_ule); break;
                case binary_op_t::gt: co = fp ? op_t::fcmp_ogt : (sgn ? op_t::icmp_sgt : op_t::icmp_ugt); break;
                case binary_op_t::ge: co = fp ? op_t::fcmp_oge : (sgn ? op_t::icmp_sge : op_t::icmp_uge); break;
                default: break;
                }
                cmp_i1 = emit_binop(co, val_ty_t::i1, lc, rc);
            }

            return emit_unop(op_t::zext, lower_scalar_type(e->type), cmp_i1);
        }

        if (op == binary_op_t::spaceship) {
            type_t* common = (lt->is_enum() && rt->is_enum())
                                 ? lt
                                 : (lt->is_pointer() ? lt : m_tu.types.usual_arithmetic(lt, rt));
            u32     lc     = emit_cast(lv, lt, common);
            u32     rc     = emit_cast(rv, rt, common);
            bool    fp     = common->is_floating();
            bool    sgn    = type_is_signed(common);
            op_t    lt_op  = fp ? op_t::fcmp_olt : (common->is_pointer() || !sgn ? op_t::icmp_ult : op_t::icmp_slt);
            op_t    gt_op  = fp ? op_t::fcmp_ogt : (common->is_pointer() || !sgn ? op_t::icmp_ugt : op_t::icmp_sgt);
            u32     is_lt  = emit_binop(lt_op, val_ty_t::i1, lc, rc);
            u32     is_gt  = emit_binop(gt_op, val_ty_t::i1, lc, rc);
            u32     gt_i32 = emit_unop(op_t::zext, val_ty_t::i32, is_gt);
            u32     lt_i32 = emit_unop(op_t::zext, val_ty_t::i32, is_lt);
            u32     ord    = emit_binop(op_t::sub, val_ty_t::i32, gt_i32, lt_i32);
            if (e->type != nullptr && e->type->unq->is_record()) {
                u32 ord_i8 = emit_unop(op_t::trunc, val_ty_t::i8, ord);
                if (fp) {
                    u32 is_eq  = emit_binop(op_t::fcmp_oeq, val_ty_t::i1, lc, rc);
                    u32 is_ord = emit_binop(op_t::or_op, val_ty_t::i1,
                                            emit_binop(op_t::or_op, val_ty_t::i1, is_lt, is_gt), is_eq);
                    u32 unord  = emit_const_int(val_ty_t::i8, static_cast<u64>(static_cast<u8>(-127)));
                    inst_t sel;
                    sel.op = op_t::select;
                    sel.ty = val_ty_t::i8;
                    add_op(sel, is_ord);
                    add_op(sel, ord_i8);
                    add_op(sel, unord);
                    ord_i8 = emit(std::move(sel));
                }
                u32 slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), std::max<u32>(1u, e->type->align));
                emit_store(ord_i8, slot, 1u);
                return slot;
            }
            return ord;
        }

        type_t*  res_ty = e->type;
        u32      lc     = emit_cast(lv, lt, res_ty);
        u32      rc     = emit_cast(rv, rt, res_ty);
        val_ty_t vt     = lower_scalar_type(res_ty);
        bool     fp     = is_float_ty(vt);
        bool     sgn    = type_is_signed(res_ty);
        op_t     irop   = op_t::add;

        switch (op) {
        case binary_op_t::add:     irop = fp ? op_t::fadd : op_t::add; break;
        case binary_op_t::sub:     irop = fp ? op_t::fsub : op_t::sub; break;
        case binary_op_t::mul:     irop = fp ? op_t::fmul : op_t::mul; break;
        case binary_op_t::div:     irop = fp ? op_t::fdiv : (sgn ? op_t::sdiv : op_t::udiv); break;
        case binary_op_t::mod:     irop = sgn ? op_t::srem : op_t::urem; break;
        case binary_op_t::shl:     irop = op_t::shl; break;
        case binary_op_t::shr:     irop = sgn ? op_t::ashr : op_t::lshr; break;
        case binary_op_t::bit_and: irop = op_t::and_op; break;
        case binary_op_t::bit_xor: irop = op_t::xor_op; break;
        case binary_op_t::bit_or:  irop = op_t::or_op; break;
        default: break;
        }

        return emit_binop(irop, vt, lc, rc);
    }

    case expr_kind_t::ternary: {
        if (e->is_glvalue())
            return load_lval(lower_lval(e));
        u32 cond_v  = lower_expr(e->ternary.cond);
        u32 cond_i1 = emit_to_bool(cond_v, e->ternary.cond->type);
        u32 t_bb    = cur_fn().add_block("tern_t");
        u32 f_bb    = cur_fn().add_block("tern_f");
        u32 m_bb    = cur_fn().add_block("tern_m");

        bool is_void    = e->type == nullptr || e->type->is_void();
        bool is_cxx_rec = m_tu.cpp_mode && !is_void && e->type->is_record() && e->type->record != nullptr;
        u32  slot       = invalid_id;
        if (!is_void)
            slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), e->type->align);

        emit_cond_br(cond_i1, t_bb, f_bb);

        auto drain_branch_temps = [&](std::size_t base_sz) {
            while (m_cleanups.size() > base_sz && m_cleanups.back().is_temp) {
                cleanup_item_t item = m_cleanups.back();
                m_cleanups.pop_back();
                run_cleanup_item(item);
            }
        };

        m_cur_bb            = t_bb;
        std::size_t base_tc = m_cleanups.size();
        if (is_cxx_rec) {
            lower_local_init(slot, e->type, e->ternary.then_ex);
        } else {
            u32 tv = lower_expr(e->ternary.then_ex);
            if (!is_void)
                store_lval(lval_t{slot, e->type, nullptr, false}, tv, e->ternary.then_ex->type);
        }
        drain_branch_temps(base_tc);
        emit_br(m_bb);

        m_cur_bb            = f_bb;
        std::size_t base_fc = m_cleanups.size();
        if (is_cxx_rec) {
            lower_local_init(slot, e->type, e->ternary.else_ex);
        } else {
            u32 fv = lower_expr(e->ternary.else_ex);
            if (!is_void)
                store_lval(lval_t{slot, e->type, nullptr, false}, fv, e->ternary.else_ex->type);
        }
        drain_branch_temps(base_fc);
        emit_br(m_bb);

        m_cur_bb = m_bb;
        if (is_void)
            return emit_const_int(val_ty_t::i32, 0u);
        if (is_cxx_rec) {
            push_obj_cleanup(slot, e->type->record, false, true);
            return slot;
        }
        return load_lval(lval_t{slot, e->type, nullptr, false});
    }

    default:
        return emit_const_int(val_ty_t::i32, 0u);
    }
}

u32 lowerer_t::get_or_create_label_bb(sym_id_t lbl) {
    auto it = m_label_bbs.find(lbl);
    if (it != m_label_bbs.end())
        return it->second;

    u32 bid          = cur_fn().add_block("lbl_" + std::string(m_interner.view(lbl)));
    m_label_bbs[lbl] = bid;

    return bid;
}

void lowerer_t::lower_stmt(const stmt_t* s) {
    if (s == nullptr)
        return;

    switch (s->kind) {
    case stmt_kind_t::empty_st:
    case stmt_kind_t::asm_st:
        return;

    case stmt_kind_t::compound_st: {
        u32 prev_depth = m_scope_depth++;
        for (u32 i = 0; i < s->count; ++i)
            lower_stmt(s->items[i]);
        if (!cur_bb_terminated())
            emit_cleanups_to_depth(prev_depth, false);
        while (!m_cleanups.empty() && m_cleanups.back().scope_depth > prev_depth)
            m_cleanups.pop_back();
        m_scope_depth = prev_depth;
        return;
    }

    case stmt_kind_t::if_consteval_st: {
        // Runtime lowering: `if consteval` takes else_st; `if !consteval` takes then_st!
        bool is_neg = (s->flags & 1u) != 0u;
        lower_stmt(is_neg ? s->if_s.then_st : s->if_s.else_st);
        return;
    }

    case stmt_kind_t::expr_st:
        lower_expr(s->expr);
        emit_temp_cleanups();
        return;

    case stmt_kind_t::decl_st:
        for (u32 i = 0; i < s->count; ++i) {
            decl_t* d = s->decls[i];
            if (d == nullptr)
                continue;

            if (d->kind == decl_kind_t::structured_binding_decl && d->sbind != nullptr) {
                decl_t* bv   = d->sbind->backing_var;
                u32     bslot = emit_entry_alloca(std::max<u64>(1u, bv->type->size),
                                                  std::max<u32>(1u, bv->type->align));
                m_local_slots[bv] = bslot;
                if (bv->type->is_reference() && bv->init != nullptr && bv->init->kind == expr_kind_t::bind_temp
                    && bv->init->bind_temp.operand != nullptr) {
                    // ISO C++ [class.temporary]/6: extend temporary lifetime to the reference's scope.
                    u32 addr = lower_ref_init_addr(bv->init->bind_temp.operand, bv->type);
                    emit_store(addr, bslot, 8u);
                    emit_temp_cleanups();
                    if (bv->init->type != nullptr && bv->init->type->is_record() && bv->init->type->record != nullptr)
                        push_obj_cleanup(addr, bv->init->type->record, false, false);
                } else {
                    lower_local_init(bslot, bv->type, bv->init);
                    emit_temp_cleanups();
                    if (!bv->type->is_reference() && bv->type->is_record() && bv->type->record != nullptr)
                        push_obj_cleanup(bslot, bv->type->record);
                }

                for (u32 bi = 0; bi < d->sbind->binding_count; ++bi) {
                    decl_t* bd    = d->sbind->bindings[bi];
                    u32     slot  = emit_entry_alloca(std::max<u64>(1u, bd->type->size),
                                                      std::max<u32>(1u, bd->type->align));
                    m_local_slots[bd] = slot;
                    lower_local_init(slot, bd->type, bd->init);
                    emit_temp_cleanups();
                }
                continue;
            }

            if (d->kind != decl_kind_t::var_decl)
                continue;

            if ((d->storage & sc_extern) != 0) {
                ensure_global(d);
                continue;
            }

            if ((d->storage & sc_thread_local) != 0) {
                if (m_tu.cpp_mode) {
                    lower_local_tls_cxx(d);
                    continue;
                }
                global_t g;
                g.name      = cur_fn().name + "." + std::string(m_interner.view(d->name))
                            + "." + std::to_string(m_static_counter++);
                g.linkage   = linkage_t::internal;
                g.tls       = tls_model_t::local_exec;
                g.is_const  = d->type->is_const();
                g.byte_size = std::max<u64>(1u, d->type->size);
                g.align     = d->align_override > 0 ? d->align_override : std::max<u32>(1u, d->type->align);
                u32 gid     = m_mod.add_global(std::move(g));
                m_global_map[d] = gid;
                if (d->init != nullptr)
                    fill_global_init(gid, d->type, d->init);
                continue;
            }

            if ((d->storage & sc_static) != 0) {
                if (m_tu.cpp_mode) {
                    lower_local_static_cxx(d);
                    continue;
                }
                global_t g;
                g.name          = cur_fn().name + "." + std::string(m_interner.view(d->name))
                                + "." + std::to_string(m_static_counter++);
                g.linkage       = linkage_t::internal;
                g.is_const      = d->type->is_const();
                g.byte_size     = std::max<u64>(1u, d->type->size);
                g.align         = d->align_override > 0 ? d->align_override : std::max<u32>(1u, d->type->align);
                u32 gid         = m_mod.add_global(std::move(g));
                m_global_map[d] = gid;
                if (d->init != nullptr)
                    fill_global_init(gid, d->type, d->init);
                continue;
            }

            type_t* dty = m_tu.types.resolve_type(d->type);
            u32     aln = d->align_override > 0 ? d->align_override : std::max<u32>(1u, dty->align);
            u32     slot = emit_entry_alloca(std::max<u64>(1u, dty->size), aln);
            m_local_slots[d] = slot;

            if (d->init != nullptr) {
                if (m_tu.cpp_mode && dty->is_reference() && d->init->kind == expr_kind_t::bind_temp
                    && d->init->bind_temp.operand != nullptr) {
                    // ISO C++ [class.temporary]/6: extend temporary lifetime to the reference's scope.
                    u32 addr = lower_ref_init_addr(d->init->bind_temp.operand, dty);
                    emit_store(addr, slot, 8u);
                    emit_temp_cleanups();
                    if (d->init->type != nullptr && d->init->type->is_record() && d->init->type->record != nullptr)
                        push_obj_cleanup(addr, d->init->type->record, false, false);
                } else {
                    lower_local_init(slot, dty, d->init);
                    emit_temp_cleanups();
                }
            } else if (m_tu.cpp_mode && !dty->is_reference()) {
                if (dty->is_record() && dty->record != nullptr && !dty->record->is_trivial) {
                    if (decl_t* dc = m_tu.record_default_ctor(dty->record); dc != nullptr && !dc->is_deleted()) {
                        lower_construct_at(slot, dc, {});
                        emit_temp_cleanups();
                    }
                } else if (dty->is_array()) {
                    type_t* et    = dty;
                    u64     total = 1u;
                    while (et->is_array() && et->arr.elem != nullptr) {
                        total *= et->arr.count;
                        et     = et->arr.elem;
                    }
                    if (et->is_record() && et->record != nullptr && !et->record->is_trivial
                        && et->record->default_ctor != nullptr && !et->record->default_ctor->is_deleted()
                        && total > 0u) {
                        u64 esz = std::max<u64>(1u, et->size);
                        for (u64 k = 0u; k < total; ++k) {
                            u32 ep = (k == 0u) ? slot : emit_gep_bytes(slot, emit_const_int(val_ty_t::i64, k * esz));
                            lower_construct_at(ep, et->record->default_ctor, {});
                            emit_temp_cleanups();
                        }
                    }
                }
            }

            if (m_tu.cpp_mode && !d->type->is_reference()) {
                if (d->type->is_record() && d->type->record != nullptr) {
                    push_obj_cleanup(slot, d->type->record);
                } else if (d->type->is_array()) {
                    type_t* et    = d->type;
                    u64     total = 1u;
                    while (et->is_array() && et->arr.elem != nullptr) {
                        total *= et->arr.count;
                        et     = et->arr.elem;
                    }
                    if (et->is_record() && et->record != nullptr && !et->record->is_trivially_destructible
                        && et->record->dtor != nullptr && total > 0u) {
                        u64 esz = std::max<u64>(1u, et->size);
                        for (u64 k = 0u; k < total; ++k) {
                            u32 ep = (k == 0u) ? slot : emit_gep_bytes(slot, emit_const_int(val_ty_t::i64, k * esz));
                            push_obj_cleanup(ep, et->record);
                        }
                    }
                }
            }
        }
        return;

    case stmt_kind_t::try_st:
        lower_try_stmt(s);
        return;

    case stmt_kind_t::if_st: {
        u32 cond_v  = lower_expr(s->if_s.cond);
        u32 cond_i1 = emit_to_bool(cond_v, s->if_s.cond->type);
        emit_temp_cleanups();
        u32 then_bb = cur_fn().add_block("if_then");
        u32 end_bb  = cur_fn().add_block("if_end");
        u32 else_bb = s->if_s.else_st != nullptr ? cur_fn().add_block("if_else") : end_bb;

        emit_cond_br(cond_i1, then_bb, else_bb);

        m_cur_bb = then_bb;
        lower_stmt(s->if_s.then_st);
        emit_br(end_bb);

        if (s->if_s.else_st != nullptr) {
            m_cur_bb = else_bb;
            lower_stmt(s->if_s.else_st);
            emit_br(end_bb);
        }

        m_cur_bb = end_bb;
        return;
    }

    case stmt_kind_t::while_st: {
        u32 cond_bb = cur_fn().add_block("while_cond");
        u32 body_bb = cur_fn().add_block("while_body");
        u32 end_bb  = cur_fn().add_block("while_end");

        emit_br(cond_bb);
        m_cur_bb    = cond_bb;
        u32 cond_v  = lower_expr(s->loop_s.cond);
        u32 cond_i1 = emit_to_bool(cond_v, s->loop_s.cond->type);
        emit_temp_cleanups();
        emit_cond_br(cond_i1, body_bb, end_bb);

        m_break_stack.emplace_back(end_bb, m_scope_depth);
        m_cont_stack.emplace_back(cond_bb, m_scope_depth);
        m_cur_bb = body_bb;
        lower_stmt(s->loop_s.body);
        emit_br(cond_bb);
        m_cont_stack.pop_back();
        m_break_stack.pop_back();

        m_cur_bb = end_bb;
        return;
    }

    case stmt_kind_t::do_while_st: {
        u32 body_bb = cur_fn().add_block("do_body");
        u32 cond_bb = cur_fn().add_block("do_cond");
        u32 end_bb  = cur_fn().add_block("do_end");

        emit_br(body_bb);

        m_break_stack.emplace_back(end_bb, m_scope_depth);
        m_cont_stack.emplace_back(cond_bb, m_scope_depth);
        m_cur_bb = body_bb;
        lower_stmt(s->loop_s.body);
        emit_br(cond_bb);
        m_cont_stack.pop_back();
        m_break_stack.pop_back();

        m_cur_bb    = cond_bb;
        u32 cond_v  = lower_expr(s->loop_s.cond);
        u32 cond_i1 = emit_to_bool(cond_v, s->loop_s.cond->type);
        emit_temp_cleanups();
        emit_cond_br(cond_i1, body_bb, end_bb);

        m_cur_bb = end_bb;
        return;
    }

    case stmt_kind_t::for_st: {
        u32 prev_depth = m_scope_depth++;
        if (s->for_s.init != nullptr)
            lower_stmt(s->for_s.init);

        u32 cond_bb = cur_fn().add_block("for_cond");
        u32 body_bb = cur_fn().add_block("for_body");
        u32 step_bb = cur_fn().add_block("for_step");
        u32 end_bb  = cur_fn().add_block("for_end");

        emit_br(cond_bb);
        m_cur_bb = cond_bb;
        if (s->for_s.cond != nullptr) {
            u32 cv = lower_expr(s->for_s.cond);
            u32 ci = emit_to_bool(cv, s->for_s.cond->type);
            emit_temp_cleanups();
            emit_cond_br(ci, body_bb, end_bb);
        } else {
            emit_br(body_bb);
        }

        m_break_stack.emplace_back(end_bb, m_scope_depth);
        m_cont_stack.emplace_back(step_bb, m_scope_depth);
        m_cur_bb = body_bb;
        lower_stmt(s->for_s.body);
        emit_br(step_bb);
        m_cont_stack.pop_back();
        m_break_stack.pop_back();

        m_cur_bb = step_bb;
        if (s->for_s.step != nullptr) {
            lower_expr(s->for_s.step);
            emit_temp_cleanups();
        }
        emit_br(cond_bb);

        m_cur_bb = end_bb;
        emit_cleanups_to_depth(prev_depth, false);
        while (!m_cleanups.empty() && m_cleanups.back().scope_depth > prev_depth)
            m_cleanups.pop_back();
        m_scope_depth = prev_depth;
        return;
    }

    case stmt_kind_t::switch_st: {
        u32 val    = lower_expr(s->loop_s.cond);
        u32 val64  = emit_cast(val, s->loop_s.cond->type, m_tu.types.long_ty());
        u32 end_bb = cur_fn().add_block("sw_end");

        inst_t sw;
        sw.op      = op_t::switch_op;
        sw.ty      = val_ty_t::void_ty;
        sw.set_bb_true(end_bb);
        add_op(sw, val64);
        u32 sw_id = emit(std::move(sw));

        u32 body_bb = cur_fn().add_block("sw_body");
        m_cur_bb    = body_bb;

        m_break_stack.emplace_back(end_bb, m_scope_depth);
        m_switch_stack.push_back(switch_ctx_t{sw_id, end_bb, {}});

        lower_stmt(s->loop_s.body);
        emit_br(end_bb);

        switch_ctx_t ctx = std::move(m_switch_stack.back());
        m_switch_stack.pop_back();
        m_break_stack.pop_back();

        cur_fn().insts[ctx.switch_inst].set_bb_true(ctx.default_bb);
        cur_fn().set_switch_cases(cur_fn().insts[ctx.switch_inst], ctx.cases);

        m_cur_bb = end_bb;
        return;
    }

    case stmt_kind_t::case_st: {
        u32 cbb = cur_fn().add_block("sw_case");
        emit_br(cbb);
        m_cur_bb = cbb;

        if (!m_switch_stack.empty()) {
            for (i64 v = s->case_s.lo; v <= s->case_s.hi; ++v)
                m_switch_stack.back().cases.push_back(switch_case_t{v, cbb});
        }

        lower_stmt(s->case_s.body);
        return;
    }

    case stmt_kind_t::default_st: {
        u32 dbb = cur_fn().add_block("sw_default");
        emit_br(dbb);
        m_cur_bb = dbb;

        if (!m_switch_stack.empty())
            m_switch_stack.back().default_bb = dbb;

        lower_stmt(s->case_s.body);
        return;
    }

    case stmt_kind_t::label_st: {
        u32 lbb = get_or_create_label_bb(s->label_s.label);
        emit_br(lbb);
        m_cur_bb = lbb;
        lower_stmt(s->label_s.body);
        return;
    }

    case stmt_kind_t::goto_st: {
        if (s->label_s.label != sym_invalid)
            emit_br(get_or_create_label_bb(s->label_s.label));
        m_cur_bb = cur_fn().add_block("after_goto");
        return;
    }

    case stmt_kind_t::break_st: {
        if (!m_break_stack.empty()) {
            auto [tbb, tdepth] = m_break_stack.back();
            emit_cleanups_to_depth(tdepth, false);
            emit_br(tbb);
        }
        m_cur_bb = cur_fn().add_block("after_break");
        return;
    }

    case stmt_kind_t::continue_st: {
        if (!m_cont_stack.empty()) {
            auto [tbb, tdepth] = m_cont_stack.back();
            emit_cleanups_to_depth(tdepth, false);
            emit_br(tbb);
        }
        m_cur_bb = cur_fn().add_block("after_cont");
        return;
    }

    case stmt_kind_t::return_st: {
        const abi_arg_t ret_abi = cur_fn().sig.ret;
        u32             ret_val = invalid_id;

        if (s->expr != nullptr && ret_abi.kind != abi_kind_t::ignore) {
            if (m_cur_ret_ty != nullptr && m_cur_ret_ty->is_reference()) {
                ret_val = lower_ref_init_addr(s->expr, m_cur_ret_ty);
            } else if (ret_abi.kind == abi_kind_t::sret) {
                // ISO C++23 [class.copy.elision]/3: returning a non-volatile automatic object
                // (or rvalue reference) of the same non-const class type performs implicit move
                // construction if a non-deleted move constructor exists. Never move from an
                // lvalue reference or const object!
                bool used_implicit_move = false;
                if (m_tu.cpp_mode && m_cur_ret_ty != nullptr && m_cur_ret_ty->is_record()
                    && m_cur_ret_ty->record != nullptr && !m_cur_ret_ty->record->is_trivially_copyable
                    && m_cur_ret_ty->record->move_ctor != nullptr && !m_cur_ret_ty->record->move_ctor->is_deleted()
                    && s->expr->kind == expr_kind_t::decl_ref && s->expr->ref.decl != nullptr
                    && m_local_slots.contains(s->expr->ref.decl)
                    && (s->expr->ref.decl->storage & (sc_static | sc_extern | sc_thread_local)) == 0
                    && s->expr->ref.decl->type != nullptr
                    && (!s->expr->ref.decl->type->is_reference() || s->expr->ref.decl->type->is_rvalue_ref())
                    && !s->expr->ref.decl->type->non_ref()->is_const()
                    && !s->expr->ref.decl->type->non_ref()->is_volatile()
                    && s->expr->type != nullptr && s->expr->type->non_ref()->is_record()
                    && s->expr->type->non_ref()->record == m_cur_ret_ty->record) {
                    u32    src_p = lower_lval(s->expr).addr;
                    u32    cid   = ensure_ctor(m_cur_ret_ty->record->move_ctor, ctor_kind_t::complete);
                    inst_t ci;
                    ci.op        = op_t::call;
                    ci.ty        = val_ty_t::void_ty;
                    ci.target_id = cid;
                    add_op(ci, m_sret_param);
                    add_op(ci, src_p);
                    emit_call_or_invoke(std::move(ci));
                    used_implicit_move = true;
                }
                if (!used_implicit_move)
                    lower_local_init(m_sret_param, m_cur_ret_ty, s->expr);
            } else {
                u32 rv = lower_expr(s->expr);
                if (ret_abi.kind == abi_kind_t::direct)
                    ret_val = emit_cast(rv, s->expr->type, m_cur_ret_ty);
                else if (ret_abi.kind == abi_kind_t::coerce)
                    ret_val = m_cur_ret_ty->is_member_func_ptr() ? emit_cast(rv, s->expr->type, m_cur_ret_ty) : rv;
            }
        } else if (s->expr != nullptr) {
            // ISO C++ [stmt.return]/3: `return void_expr;` in a void function MUST still evaluate `void_expr`!
            lower_expr(s->expr);
        }

        emit_temp_cleanups();
        emit_cleanups_to_depth(0u, false);

        inst_t ret_ins;
        ret_ins.op = op_t::ret;
        ret_ins.ty = val_ty_t::void_ty;
        if (ret_val != invalid_id)
            add_op(ret_ins, ret_val);

        emit(std::move(ret_ins));
        m_cur_bb = cur_fn().add_block("after_ret");
        return;
    }
    }
}

void lowerer_t::reset_fn_state(u32 fid, type_t* ret_ty) {
    m_cur_fn      = fid;
    m_cur_ret_ty  = ret_ty;
    m_sret_param  = invalid_id;
    m_this_val    = invalid_id;
    m_vtt_val     = invalid_id;
    m_exn_slot     = invalid_id;
    m_sel_slot     = invalid_id;
    m_eh_resume_bb = invalid_id;
    m_scope_depth  = 0u;
    m_local_slots.clear();
    m_label_bbs.clear();
    m_break_stack.clear();
    m_cont_stack.clear();
    m_switch_stack.clear();
    m_cleanups.clear();
    m_eh_frames.clear();

    func_t& fn = cur_fn();
    fn.blocks.clear();
    fn.insts.clear();
    m_cur_bb = fn.add_block("entry");
}

void lowerer_t::finish_fn_blocks() {
    func_t& fn = cur_fn();

    if (!cur_bb_terminated()) {
        emit_cleanups_to_depth(0u, false);
        const abi_arg_t& ret_abi = fn.sig.ret;
        inst_t           ret_ins;
        ret_ins.op = op_t::ret;
        ret_ins.ty = val_ty_t::void_ty;

        if (ret_abi.kind == abi_kind_t::direct) {
            if (is_float_ty(ret_abi.direct_ty))
                add_op(ret_ins, emit_const_float(ret_abi.direct_ty, 0.0));
            else if (ret_abi.direct_ty == val_ty_t::ptr)
                add_op(ret_ins, emit_null_ptr());
            else
                add_op(ret_ins, emit_const_int(ret_abi.direct_ty, 0u));
        } else if (ret_abi.kind == abi_kind_t::coerce) {
            u32 z = emit_entry_alloca(ret_abi.size, ret_abi.align);
            emit_memset(z, emit_const_int(val_ty_t::i8, 0u),
                        emit_const_int(val_ty_t::i64, ret_abi.size), ret_abi.align);
            add_op(ret_ins, z);
        }

        emit(std::move(ret_ins));
    }

    for (block_t& b : fn.blocks) {
        if (b.insts.empty()) {
            inst_t u;
            u.op = op_t::unreachable;
            u.ty = val_ty_t::void_ty;
            fn.append_inst(b.id, std::move(u));
        }
    }
}

void lowerer_t::install_odr_entry(u32 fid, const odr_entry_t& ent) {
    func_t fn = odr_to_func(ent.func, fid);

    std::vector<u32> local_fns(ent.ref_funcs.size(), invalid_id);
    for (std::size_t i = 0u; i < ent.ref_funcs.size(); ++i) {
        const odr_func_ref_t& rf = ent.ref_funcs[i];
        auto                  it = m_func_by_name.find(rf.name);
        u32                   cfid;
        if (it != m_func_by_name.end()) {
            cfid = it->second;
            if (rf.is_nounwind)
                m_mod.funcs[cfid].is_nounwind = true;
            if (rf.was_odr_def && !m_lowered_funcs.contains(cfid)) {
                if (auto sub = m_odr_cache->lookup_by_sym(rf.name, m_odr_lookup_digest, m_odr_dialect_flags)) {
                    m_lowered_funcs.insert(cfid);
                    m_odr_cache->record_ir_hit();
                    install_odr_entry(cfid, *sub);
                }
            }
        } else {
            func_t stub;
            stub.name           = rf.name;
            stub.sig            = odr_to_abi_sig(rf.sig);
            stub.is_declaration = true;
            stub.is_nounwind    = rf.is_nounwind;
            stub.linkage        = linkage_t::external;
            cfid                = m_mod.add_func(std::move(stub));
            m_func_by_name[rf.name] = cfid;
            if (rf.was_odr_def) {
                if (auto sub = m_odr_cache->lookup_by_sym(rf.name, m_odr_lookup_digest, m_odr_dialect_flags)) {
                    m_lowered_funcs.insert(cfid);
                    m_odr_cache->record_ir_hit();
                    install_odr_entry(cfid, *sub);
                }
            }
        }
        local_fns[i] = cfid;
    }

    std::vector<u32> local_gls(ent.ref_globals.size(), invalid_id);
    for (std::size_t i = 0u; i < ent.ref_globals.size(); ++i) {
        const odr_global_ref_t& rg = ent.ref_globals[i];
        local_gls[i] = ensure_rt_global(rg.name, rg.is_const, rg.byte_size, rg.align, rg.visibility);
    }

    std::vector<u32> local_sigs(ent.ref_sigs.size(), invalid_id);
    for (std::size_t i = 0u; i < ent.ref_sigs.size(); ++i)
        local_sigs[i] = m_mod.add_sig(odr_to_abi_sig(ent.ref_sigs[i]));

    if (fn.personality_fn != invalid_id)
        fn.personality_fn = local_fns[fn.personality_fn];

    for (inst_t& ins : fn.insts) {
        if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
            && ins.target_id != invalid_id) {
            ins.target_id = local_fns[ins.target_id];
        } else if ((ins.op == op_t::global_addr || ins.op == op_t::eh_typeid)
                   && ins.target_id != invalid_id) {
            ins.target_id = local_gls[ins.target_id];
        } else if (ins.op == op_t::landingpad) {
            for (u32& cg : fn.catch_globals(ins))
                cg = local_gls[cg];
        }
        if ((ins.op == op_t::call || ins.op == op_t::invoke) && ins.sig_id != invalid_id)
            ins.sig_id = local_sigs[ins.sig_id];
    }

    fn.is_nounwind   = fn.is_nounwind || m_mod.funcs[fid].is_nounwind;
    m_mod.funcs[fid] = std::move(fn);
}

bool lowerer_t::try_use_odr_cache(u32 fid, const decl_t* d) {
    if (m_odr_cache == nullptr || d == nullptr || fid >= m_mod.funcs.size())
        return false;

    const func_t& cur = m_mod.funcs[fid];
    if (cur.linkage != linkage_t::linkonce_odr && cur.linkage != linkage_t::weak_odr)
        return false;

    u64 def_hash = hash_odr_decl_def(d, m_interner);
    if (def_hash == 0u)
        return false;

    odr_key_t key{def_hash, cur.name, m_odr_lookup_digest, m_odr_dialect_flags};
    auto      ent = m_odr_cache->lookup(key);
    if (ent == nullptr) {
        m_odr_cache->record_ir_miss();
        m_odr_cand_keys.emplace(fid, std::move(key));
        return false;
    }

    m_odr_cache->record_ir_hit();
#ifdef XF_VERIFY_MEMO
    m_odr_verify_targets.emplace(fid, std::move(ent));
    return false;
#else
    install_odr_entry(fid, *ent);
    return true;
#endif
}

void lowerer_t::verify_odr_cache_hits(const module_t& mod) const {
#ifdef XF_VERIFY_MEMO
    for (const auto& [fid, ent] : m_odr_verify_targets) {
        if (fid >= mod.funcs.size() || ent == nullptr)
            continue;
        std::string fresh_dump  = canonical_func_dump(mod.funcs[fid], mod);
        std::string cached_dump = canonical_entry_dump(*ent);
        if (fresh_dump != cached_dump) {
            std::fprintf(stderr, "XF_VERIFY_MEMO ODR mismatch for %s:\n--- FRESH ---\n%s\n--- CACHED ---\n%s\n",
                         mod.funcs[fid].name.c_str(), fresh_dump.c_str(), cached_dump.c_str());
        }
        assert(fresh_dump == cached_dump && "XF_VERIFY_MEMO: cross-TU ODR IR cache mismatch");
    }
#else
    (void)mod;
#endif
}

void lowerer_t::lower_func_body(decl_t* d) {
    if (d->is_ctor()) {
        lower_ctor_variant(d, ctor_kind_t::complete);
        lower_ctor_variant(d, ctor_kind_t::base);
        return;
    }
    if (d->is_dtor()) {
        lower_dtor_variant(d, dtor_kind_t::base);
        lower_dtor_variant(d, dtor_kind_t::complete);
        if (d->is_virtual())
            lower_dtor_variant(d, dtor_kind_t::deleting);
        return;
    }

    u32 fid = ensure_func(d);
    if (!m_lowered_funcs.insert(fid).second)
        return;

    if (try_use_odr_cache(fid, d))
        return;

    m_mod.funcs[fid].is_declaration = false;
    type_t* fty = m_tu.fn_type(d);
    reset_fn_state(fid, m_tu.types.resolve_type(fty->fn.ret));

    func_t& fn      = cur_fn();
    u32     p_index = 0u;
    if (fn.sig.ret.kind == abi_kind_t::sret) {
        inst_t p;
        p.op         = op_t::param;
        p.ty         = val_ty_t::ptr;
        p.target_id  = p_index++;
        m_sret_param = emit(std::move(p));
    }

    u32 sig_offset = 0u;
    if (d->is_method() && (d->cxx_flags & df_static_member) == 0 && !d->has_explicit_obj()) {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = p_index++;
        m_this_val  = emit(std::move(p));
        sig_offset  = 1u;
    }

    decl_t** fn_params      = m_tu.fn_params(d);
    u32      fn_param_count = m_tu.fn_param_count(d);
    for (u32 i = 0; i < fn_param_count; ++i) {
        decl_t* pd = fn_params[i];
        if (pd == nullptr || i + sig_offset >= fn.sig.params.size())
            continue;

        const abi_arg_t& pa = fn.sig.params[i + sig_offset];
        if (pa.kind == abi_kind_t::direct) {
            inst_t p;
            p.op        = op_t::param;
            p.ty        = pa.direct_ty;
            p.target_id = p_index++;
            u32 pv      = emit(std::move(p));

            u32 slot = emit_entry_alloca(std::max<u64>(1u, pd->type->size),
                                         std::max<u32>(1u, pd->type->align));
            emit_store(pv, slot, pd->type->align);
            m_local_slots[pd] = slot;
        } else if (pa.kind == abi_kind_t::coerce || pa.kind == abi_kind_t::byval
                   || pa.kind == abi_kind_t::indirect) {
            inst_t p;
            p.op        = op_t::param;
            p.ty        = val_ty_t::ptr;
            p.target_id = p_index++;
            u32 p_ptr   = emit(std::move(p));
            m_local_slots[pd] = p_ptr;
            if (m_tu.cpp_mode && pd->type->is_record() && pd->type->record != nullptr
                && !pd->type->record->is_trivially_destructible) {
                push_obj_cleanup(p_ptr, pd->type->record);
            }
        }
    }

    stmt_t* fn_body = m_tu.fn_body(d);
    if (fn_body == nullptr && d->is_defaulted()) {
        // Synthesize C++20 defaulted `operator==` (member or hidden friend) via field-by-field comparison.
        if (d->op_kind == cxx_op_t::eq) {
            u32            lhs_ptr = invalid_id;
            u32            rhs_ptr = invalid_id;
            record_decl_t* rec     = nullptr;
            if (d->is_method() && (d->cxx_flags & df_static_member) == 0
                && d->type != nullptr && d->type->is_func() && d->type->fn.param_count >= 1u) {
                lhs_ptr = m_this_val;
                rec     = d->parent_rec;
                if (fn_param_count >= 1u && fn_params != nullptr && fn_params[0] != nullptr) {
                    decl_t* p0 = fn_params[0];
                    auto    it = m_local_slots.find(p0);
                    if (it != m_local_slots.end())
                        rhs_ptr = p0->type->is_reference() ? emit_load(val_ty_t::ptr, it->second, 8u) : it->second;
                } else {
                    inst_t p;
                    p.op        = op_t::param;
                    p.ty        = val_ty_t::ptr;
                    p.target_id = p_index++;
                    rhs_ptr     = emit(std::move(p));
                }
            } else if (d->type != nullptr && d->type->is_func() && d->type->fn.param_count >= 2u) {
                type_t* t0 = d->type->fn.params[0]->non_ref();
                if (t0 != nullptr && t0->is_record())
                    rec = t0->record;
                if (fn_param_count >= 2u && fn_params != nullptr
                    && fn_params[0] != nullptr && fn_params[1] != nullptr) {
                    decl_t* p0 = fn_params[0];
                    decl_t* p1 = fn_params[1];
                    auto it0 = m_local_slots.find(p0);
                    auto it1 = m_local_slots.find(p1);
                    if (it0 != m_local_slots.end())
                        lhs_ptr = p0->type->is_reference() ? emit_load(val_ty_t::ptr, it0->second, 8u) : it0->second;
                    if (it1 != m_local_slots.end())
                        rhs_ptr = p1->type->is_reference() ? emit_load(val_ty_t::ptr, it1->second, 8u) : it1->second;
                } else {
                    inst_t lp;
                    lp.op        = op_t::param;
                    lp.ty        = val_ty_t::ptr;
                    lp.target_id = p_index++;
                    lhs_ptr      = emit(std::move(lp));
                    inst_t rp;
                    rp.op        = op_t::param;
                    rp.ty        = val_ty_t::ptr;
                    rp.target_id = p_index++;
                    rhs_ptr      = emit(std::move(rp));
                }
            }
            u32 all_eq = emit_const_int(val_ty_t::i8, 1u);
            if (rec != nullptr && lhs_ptr != invalid_id && rhs_ptr != invalid_id) {
                for (u32 fi = 0; fi < rec->field_count; ++fi) {
                    const field_t& f = rec->fields[fi];
                    if (f.type == nullptr || f.type->is_record() || f.type->is_array())
                        continue;
                    u32 lp = emit_gep_bytes(lhs_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
                    u32 rp = emit_gep_bytes(rhs_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
                    u32 lv = load_lval(lval_t{lp, f.type, f.is_bitfield ? &f : nullptr, false});
                    u32 rv = load_lval(lval_t{rp, f.type, f.is_bitfield ? &f : nullptr, false});
                    val_ty_t vt = cur_fn().insts[lv].ty;
                    u32 eq_i1 = is_float_ty(vt) ? emit_binop(op_t::fcmp_oeq, val_ty_t::i1, lv, rv)
                                                : emit_binop(op_t::icmp_eq, val_ty_t::i1, lv, rv);
                    u32 eq_i8 = emit_unop(op_t::zext, val_ty_t::i8, eq_i1);
                    all_eq    = emit_binop(op_t::and_op, val_ty_t::i8, all_eq, eq_i8);
                }
            }
            inst_t ri;
            ri.op = op_t::ret;
            ri.ty = val_ty_t::void_ty;
            add_op(ri, all_eq);
            emit(std::move(ri));
            finish_fn_blocks();
            return;
        }
        // Synthesize defaulted copy/move `operator=`: copy/move bases & fields and return `*this`.
        if (d->op_kind == cxx_op_t::assign && d->parent_rec != nullptr) {
            record_decl_t* rec     = d->parent_rec;
            u32            rhs_ptr = invalid_id;
            if (fn_param_count >= 1u && fn_params != nullptr && fn_params[0] != nullptr) {
                decl_t* p0 = fn_params[0];
                auto    it = m_local_slots.find(p0);
                if (it != m_local_slots.end())
                    rhs_ptr = p0->type->is_reference() ? emit_load(val_ty_t::ptr, it->second, 8u) : it->second;
            } else if (d->type != nullptr && d->type->is_func() && d->type->fn.param_count >= 1u) {
                inst_t p;
                p.op        = op_t::param;
                p.ty        = val_ty_t::ptr;
                p.target_id = p_index++;
                rhs_ptr     = emit(std::move(p));
            }
            if (rhs_ptr != invalid_id && m_this_val != invalid_id) {
                if (rec->is_empty) {
                    // Empty class has no data members; never touch *this (may overlap via EBO/[[no_unique_address]]).
                } else if (rec->is_union || rec->is_trivially_copyable) {
                    u64 copy_sz = rec->dsize > 0u ? rec->dsize : std::max<u64>(1u, rec->size);
                    emit_memcpy(m_this_val, rhs_ptr,
                                emit_const_int(val_ty_t::i64, copy_sz), rec->align);
                } else {
                    bool is_mv = (d->type != nullptr && d->type->is_func() && d->type->fn.param_count >= 1u
                                  && d->type->fn.params[0]->is_rvalue_ref());
                    auto assign_sub = [&](record_decl_t* sub, u32 dp, u32 sp_p) {
                        decl_t* op = nullptr;
                        if (!sub->is_trivially_copyable) {
                            if (is_mv && sub->move_assign != nullptr && !sub->move_assign->is_deleted())
                                op = sub->move_assign;
                            else if (sub->copy_assign != nullptr && !sub->copy_assign->is_deleted())
                                op = sub->copy_assign;
                            if (op == nullptr) {
                                sym_id_t eq_s = m_interner.intern("operator=");
                                for (u32 mi = 0; mi < sub->method_count; ++mi) {
                                    decl_t* m = sub->methods[mi];
                                    if (m != nullptr && m->name == eq_s && !m->is_deleted()
                                        && m->type != nullptr && m->type->is_func() && m->type->fn.param_count == 1u) {
                                        bool m_rref = m->type->fn.params[0]->is_rvalue_ref();
                                        if (m_rref == is_mv) { op = m; break; }
                                        if (op == nullptr) op = m;
                                    }
                                }
                            }
                        }
                        if (op != nullptr) {
                            u32    fid2 = ensure_func(op);
                            inst_t ci;
                            ci.op        = op_t::call;
                            ci.ty        = val_ty_t::ptr;
                            ci.target_id = fid2;
                            add_op(ci, dp);
                            add_op(ci, sp_p);
                            emit_call_or_invoke(std::move(ci));
                        } else if (!sub->is_empty) {
                            emit_memcpy(dp, sp_p, emit_const_int(val_ty_t::i64, std::max<u64>(1u, sub->size)), sub->align);
                        }
                    };
                    for (u32 bi = 0; bi < rec->base_count; ++bi) {
                        if (rec->bases[bi].is_virtual || rec->bases[bi].base == nullptr) continue;
                        u32 dp = emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, rec->bases[bi].offset));
                        u32 sp_p = emit_gep_bytes(rhs_ptr, emit_const_int(val_ty_t::i64, rec->bases[bi].offset));
                        assign_sub(rec->bases[bi].base, dp, sp_p);
                    }
                    for (u32 fi = 0; fi < rec->field_count; ++fi) {
                        const field_t& f = rec->fields[fi];
                        u32 dp = emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, f.byte_offset));
                        u32 sp_p = emit_gep_bytes(rhs_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
                        if (f.type != nullptr && f.type->is_record() && f.type->record != nullptr) {
                            assign_sub(f.type->record, dp, sp_p);
                        } else if (f.type != nullptr) {
                            emit_memcpy(dp, sp_p, emit_const_int(val_ty_t::i64, std::max<u64>(1u, f.type->size)), f.type->align);
                        }
                    }
                }
            }
            inst_t ri;
            ri.op = op_t::ret;
            ri.ty = val_ty_t::void_ty;
            if (d->type != nullptr && d->type->is_func() && !d->type->fn.ret->is_void())
                add_op(ri, m_this_val);
            emit(std::move(ri));
            finish_fn_blocks();
            return;
        }
    }

    lower_stmt(fn_body);
    finish_fn_blocks();
}

module_t lowerer_t::run() {
    // Pass 1: seed strict ODR roots from top-level declarations; index non-root definitions by
    // symbol ID (without mangling) so unmerged forward declarations still resolve on demand.
    for (decl_t* d : m_tu.decls) {
        if (d == nullptr)
            continue;

        if (d->kind == decl_kind_t::func_decl) {
            if (is_root_func(d)) {
                enqueue_root_func(d);
            } else if ((m_tu.fn_body(d) != nullptr || d->is_defaulted() || (m_tu.fn_cxx_flags(d) & df_odr_cached) != 0)
                       && !d->is_deleted() && !d->is_pure() && d->name != sym_invalid) {
                m_defined_funcs_by_sym[d->name].push_back(d);
            }
        } else if (d->kind == decl_kind_t::var_decl) {
            expr_t* vinit = m_tu.var_init(d);
            if (is_root_global(d)) {
                ensure_global(d);
            } else if (d->name != sym_invalid) {
                u32  dcxx      = m_tu.fn_cxx_flags(d);
                u16  dstor     = m_tu.decl_storage(d);
                bool inited_sc = (dcxx & df_static_member) != 0 && vinit != nullptr
                              && ((d->type != nullptr && d->type->is_const())
                                  || (d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr));
                bool is_def = !(((dstor & sc_extern) != 0 && vinit == nullptr)
                                || ((dcxx & df_static_member) != 0
                                    && (dcxx & df_is_defined) == 0
                                    && (dstor & sc_inline) == 0 && !inited_sc));
                if (is_def)
                    m_defined_globals_by_sym[d->name].push_back(d);
            }
        }
    }

    // Pass 2 (C++): seed out-of-line external methods and key-function-anchored polymorphic metadata.
    if (m_tu.cpp_mode)
        emit_root_record_abi();

    // Pass 3: drain reachable globals and functions until fixpoint.
    auto drain_worklists = [&]() {
        while (!m_pending_globals.empty() || !m_pending_funcs.empty()) {
            while (!m_pending_globals.empty()) {
                decl_t* gd = m_pending_globals.back();
                m_pending_globals.pop_back();
                init_global_decl(gd);
            }
            while (!m_pending_funcs.empty()) {
                pending_func_t pf = m_pending_funcs.back();
                m_pending_funcs.pop_back();
                if (pf.decl == nullptr
                    || (m_tu.fn_body(pf.decl) == nullptr && !pf.decl->is_defaulted()
                        && (m_tu.fn_cxx_flags(pf.decl) & df_odr_cached) == 0)) {
                    continue;
                }
                switch (pf.kind) {
                case pending_func_t::kind_t::normal:
                    lower_func_body(pf.decl);
                    break;
                case pending_func_t::kind_t::ctor_c1:
                    lower_ctor_variant(pf.decl, ctor_kind_t::complete);
                    break;
                case pending_func_t::kind_t::ctor_c2:
                    lower_ctor_variant(pf.decl, ctor_kind_t::base);
                    break;
                case pending_func_t::kind_t::dtor_d1:
                    lower_dtor_variant(pf.decl, dtor_kind_t::complete);
                    break;
                case pending_func_t::kind_t::dtor_d2:
                    lower_dtor_variant(pf.decl, dtor_kind_t::base);
                    break;
                case pending_func_t::kind_t::dtor_d0:
                    lower_dtor_variant(pf.decl, dtor_kind_t::deleting);
                    break;
                }
            }
        }
    };

    drain_worklists();

    // Pass 4 (C++): emit global dynamic-init thunk and drain any ctors/dtors it pulls in.
    if (m_tu.cpp_mode) {
        emit_global_ctors();
        drain_worklists();
    }

    return std::move(m_mod);
}

} // namespace xf::ir::detail

namespace xf::ir {

namespace {

u64 self_user_ns() noexcept {
    struct rusage ru {};
#ifdef RUSAGE_THREAD
    if (::getrusage(RUSAGE_THREAD, &ru) == 0) {
        return static_cast<u64>(ru.ru_utime.tv_sec) * 1'000'000'000ull
             + static_cast<u64>(ru.ru_utime.tv_usec) * 1'000ull;
    }
#endif
    if (::getrusage(RUSAGE_SELF, &ru) != 0)
        return 0u;

    return static_cast<u64>(ru.ru_utime.tv_sec) * 1'000'000'000ull
         + static_cast<u64>(ru.ru_utime.tv_usec) * 1'000ull;
}

} // namespace

module_t lower_tu(tu_t&           tu,
                  interner_t&     interner,
                  diag_engine_t&  diag,
                  lower_options_t opts) {
    using clock_t = std::chrono::steady_clock;

    clock_t::time_point t0 {};
    u64                 u0 = 0u;
    if (opts.timing != nullptr) {
        t0 = clock_t::now();
        u0 = self_user_ns();
    }

    detail::lowerer_t lowerer(tu, interner, opts.target,
                              opts.odr_cache, opts.odr_lookup_digest, opts.odr_dialect_flags);
    module_t          mod = lowerer.run();
    lowerer.verify_odr_cache_hits(mod);

    bool want_odr_publish = (opts.odr_cache != nullptr);
    if (opts.odr_readers_remaining != nullptr) {
        if (opts.odr_readers_remaining->fetch_sub(1u, std::memory_order_acq_rel) == 1u)
            want_odr_publish = false;
    }

    if (opts.release_ast_after)
        tu.release_ast();

    clock_t::time_point t1 {};
    u64                 u1 = 0u;
    if (opts.timing != nullptr) {
        t1                         = clock_t::now();
        u1                         = self_user_ns();
        opts.timing->lower_wall_ns = static_cast<u64>(
            std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count());
        opts.timing->lower_user_ns = u1 >= u0 ? (u1 - u0) : 0u;
    }

    verify_result_t vr = verify(mod);
    if (opts.timing != nullptr) {
        auto t2                     = clock_t::now();
        u64  u2                     = self_user_ns();
        opts.timing->verify_wall_ns = static_cast<u64>(
            std::chrono::duration_cast<std::chrono::nanoseconds>(t2 - t1).count());
        opts.timing->verify_user_ns = u2 >= u1 ? (u2 - u1) : 0u;
    }
    if (!vr.ok) {
        diag.fatal(span_t{}, "IR verification failed: " + vr.error);
    } else if (want_odr_publish) {
        opts.odr_cache->publish_from_module(mod, lowerer.odr_cand_keys());
    }

    return mod;
}

} // namespace xf::ir
