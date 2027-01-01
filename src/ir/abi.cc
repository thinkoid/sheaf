#include "xf/ir/abi.hh"

#include <algorithm>

namespace xf::ir {

namespace {

// Recursively check AAPCS64 Homogeneous Floating-Point Aggregate (HFA):
// 1..4 leaf fields all of identical float/double type with no padding gaps.
struct hfa_info_t {
    val_ty_t elem_ty = val_ty_t::void_ty;
    u32      count   = 0u;
    bool     valid   = true;
};

void collect_hfa(const type_t* ty, hfa_info_t& info, const type_system_t* ts) noexcept {
    if (!info.valid || ty == nullptr) {
        info.valid = false;
        return;
    }
    if (ts != nullptr)
        ty = ts->resolve_type_unqual(ty);

    switch (ty->kind) {
    case type_kind_t::float_ty:
    case type_kind_t::double_ty: {
        val_ty_t vt = (ty->kind == type_kind_t::float_ty) ? val_ty_t::f32 : val_ty_t::f64;
        if (info.elem_ty == val_ty_t::void_ty)
            info.elem_ty = vt;
        else if (info.elem_ty != vt)
            info.valid = false;
        ++info.count;
        if (info.count > 4u)
            info.valid = false;
        return;
    }

    case type_kind_t::vector_ty: {
        // AAPCS64 HVA (Homogeneous Short-Vector Aggregate): 1..4 64-bit or 128-bit SIMD vectors.
        if (ty->size != 8u && ty->size != 16u) {
            info.valid = false;
            return;
        }
        val_ty_t vt = (ty->size == 8u) ? val_ty_t::v64 : val_ty_t::v128;
        if (info.elem_ty == val_ty_t::void_ty)
            info.elem_ty = vt;
        else if (info.elem_ty != vt)
            info.valid = false;
        ++info.count;
        if (info.count > 4u)
            info.valid = false;
        return;
    }

    case type_kind_t::array_ty:
        if ((ty->flags & tyf_incomplete_array) != 0 || ty->arr.count == 0u || ty->arr.count > 4u) {
            info.valid = false;
            return;
        }
        for (u64 i = 0; i < ty->arr.count && info.valid; ++i)
            collect_hfa(ty->arr.elem, info, ts);
        return;

    case type_kind_t::record_ty: {
        const record_decl_t* rec = ts != nullptr ? ts->resolve_record(ty->record) : ty->record;
        if (rec == nullptr || !rec->is_complete || rec->is_packed || rec->is_polymorphic || rec->has_virtual_bases) {
            info.valid = false;
            return;
        }
        if (rec->field_count == 0u && rec->base_count == 0u) {
            info.valid = false;
            return;
        }
        if (rec->is_union) {
            u32 max_c = 0u;
            for (u32 i = 0; i < rec->field_count && info.valid; ++i) {
                hfa_info_t sub;
                sub.elem_ty = info.elem_ty;
                collect_hfa(rec->fields[i].type, sub, ts);
                if (!sub.valid) {
                    info.valid = false;
                    return;
                }
                info.elem_ty = sub.elem_ty;
                max_c        = std::max(max_c, sub.count);
            }
            info.count += max_c;
            if (info.count > 4u)
                info.valid = false;
            return;
        }
        for (u32 i = 0; i < rec->base_count && info.valid; ++i) {
            if (rec->bases[i].base != nullptr && !rec->bases[i].base->is_empty)
                collect_hfa(rec->bases[i].base->self_type, info, ts);
        }
        for (u32 i = 0; i < rec->field_count && info.valid; ++i) {
            if (rec->fields[i].is_bitfield) {
                info.valid = false;
                return;
            }
            collect_hfa(rec->fields[i].type, info, ts);
        }
        return;
    }

    default:
        info.valid = false;
        return;
    }
}

// System V AMD64 eightbyte classification (0 = no_class, 1 = sse, 2 = integer).
enum sysv_cls_t : u8 {
    sysv_none = 0,
    sysv_sse  = 1,
    sysv_int  = 2,
};

sysv_cls_t merge_sysv(sysv_cls_t a, sysv_cls_t b) noexcept {
    if (a == b) return a;
    if (a == sysv_none) return b;
    if (b == sysv_none) return a;

    return sysv_int;
}

void classify_sysv_eb(const type_t* ty, u64 base_off, sysv_cls_t cls[2], const type_system_t* ts) noexcept {
    if (ty == nullptr)
        return;
    if (ts != nullptr)
        ty = ts->resolve_type_unqual(ty);

    switch (ty->kind) {
    case type_kind_t::float_ty:
    case type_kind_t::double_ty: {
        u64 eb = base_off / 8u;
        if (eb < 2u)
            cls[eb] = merge_sysv(cls[eb], sysv_sse);
        return;
    }

    case type_kind_t::array_ty: {
        const type_t* elem = ts != nullptr ? ts->resolve_type_unqual(ty->arr.elem) : ty->arr.elem;
        for (u64 i = 0; i < ty->arr.count; ++i)
            classify_sysv_eb(elem, base_off + i * elem->size, cls, ts);
        return;
    }

    case type_kind_t::record_ty: {
        const record_decl_t* rec = ts != nullptr ? ts->resolve_record(ty->record) : ty->record;
        if (rec == nullptr)
            return;
        for (u32 i = 0; i < rec->base_count; ++i) {
            if (!rec->bases[i].is_virtual && rec->bases[i].base != nullptr && !rec->bases[i].base->is_empty)
                classify_sysv_eb(rec->bases[i].base->self_type, base_off + rec->bases[i].offset, cls, ts);
        }
        for (u32 i = 0; i < rec->field_count; ++i) {
            const field_t& f = rec->fields[i];
            if (f.is_bitfield) {
                u64 eb = (base_off + f.byte_offset) / 8u;
                if (eb < 2u)
                    cls[eb] = merge_sysv(cls[eb], sysv_int);
            } else {
                classify_sysv_eb(f.type, base_off + f.byte_offset, cls, ts);
            }
        }
        return;
    }

    default: {
        u64 eb = base_off / 8u;
        if (eb < 2u)
            cls[eb] = merge_sysv(cls[eb], sysv_int);
        return;
    }
    }
}

abi_arg_t classify_record_aarch64(const type_t* ty, bool is_return, const type_system_t* ts) {
    abi_arg_t a;
    a.size  = static_cast<u32>(ty->size);
    a.align = std::max<u32>(1u, ty->align);

    if (ty->size == 0u) {
        a.kind = abi_kind_t::ignore;
        return a;
    }

    // Check AAPCS64 HFA first (up to 4 floats or 4 doubles = up to 32 bytes).
    hfa_info_t hfa;
    collect_hfa(ty, hfa, ts);
    if (hfa.valid && hfa.count >= 1u && hfa.count <= 4u
        && static_cast<u64>(hfa.count) * val_ty_bytes(hfa.elem_ty) == ty->size) {
        a.kind = abi_kind_t::coerce;
        for (u32 i = 0; i < hfa.count; ++i)
            a.coerce_tys.push_back(hfa.elem_ty);
        return a;
    }

    if (ty->size <= 16u) {
        a.kind = abi_kind_t::coerce;
        a.coerce_tys.push_back(val_ty_t::i64);
        if (ty->size > 8u)
            a.coerce_tys.push_back(val_ty_t::i64);
        return a;
    }

    a.kind = is_return ? abi_kind_t::sret : abi_kind_t::indirect;

    return a;
}

abi_arg_t classify_record_x86_64(const type_t* ty, bool is_return, const type_system_t* ts) {
    abi_arg_t a;
    a.size  = static_cast<u32>(ty->size);
    a.align = std::max<u32>(1u, ty->align);

    if (ty->size == 0u) {
        a.kind = abi_kind_t::ignore;
        return a;
    }

    if (ty->size > 16u) {
        a.kind = is_return ? abi_kind_t::sret : abi_kind_t::byval;
        return a;
    }

    sysv_cls_t cls[2] = {sysv_none, sysv_none};
    classify_sysv_eb(ty, 0u, cls, ts);

    a.kind = abi_kind_t::coerce;

    auto eb_type = [&](sysv_cls_t c, u64 rem_bytes) -> val_ty_t {
        if (c == sysv_sse)
            return rem_bytes <= 4u ? val_ty_t::f32 : val_ty_t::f64;
        if (rem_bytes <= 1u) return val_ty_t::i8;
        if (rem_bytes <= 2u) return val_ty_t::i16;
        if (rem_bytes <= 4u) return val_ty_t::i32;
        return val_ty_t::i64;
    };

    a.coerce_tys.push_back(eb_type(cls[0], std::min<u64>(8u, ty->size)));
    if (ty->size > 8u)
        a.coerce_tys.push_back(eb_type(cls[1], ty->size - 8u));

    return a;
}

} // namespace

val_ty_t lower_scalar_type(const type_t* ty) noexcept {
    if (ty == nullptr)
        return val_ty_t::void_ty;

    switch (ty->kind) {
    case type_kind_t::void_ty:    return val_ty_t::void_ty;
    case type_kind_t::bool_ty:
    case type_kind_t::char_ty:
    case type_kind_t::schar_ty:
    case type_kind_t::uchar_ty:
    case type_kind_t::char8_ty:   return val_ty_t::i8;
    case type_kind_t::short_ty:
    case type_kind_t::ushort_ty:
    case type_kind_t::char16_ty:  return val_ty_t::i16;
    case type_kind_t::int_ty:
    case type_kind_t::uint_ty:
    case type_kind_t::wchar_ty:
    case type_kind_t::char32_ty:
    case type_kind_t::enum_ty:
        if (ty->kind == type_kind_t::enum_ty && ty->enm != nullptr && ty->enm->underlying != nullptr)
            return lower_scalar_type(ty->enm->underlying);
        return val_ty_t::i32;
    case type_kind_t::long_ty:
    case type_kind_t::ulong_ty:
    case type_kind_t::llong_ty:
    case type_kind_t::ullong_ty:  return val_ty_t::i64;
    case type_kind_t::int128_ty:
    case type_kind_t::uint128_ty: return val_ty_t::i128;
    case type_kind_t::float_ty:   return val_ty_t::f32;
    case type_kind_t::double_ty:
    case type_kind_t::ldouble_ty:
    case type_kind_t::float128_ty: return val_ty_t::f64;
    case type_kind_t::vector_ty:
        if (ty->size == 8u)  return val_ty_t::v64;
        if (ty->size == 16u) return val_ty_t::v128;
        if (ty->size == 32u) return val_ty_t::v256;
        return val_ty_t::v128;
    case type_kind_t::pointer_ty:
    case type_kind_t::lvalue_ref_ty:
    case type_kind_t::rvalue_ref_ty:
    case type_kind_t::nullptr_ty:
    case type_kind_t::array_ty:
    case type_kind_t::func_ty:    return val_ty_t::ptr;
    case type_kind_t::member_ptr_ty:
        return val_ty_t::i64;
    default:                      return val_ty_t::ptr;
    }
}

abi_arg_t classify_abi_type(const type_t*        ty,
                            target_spec_t        target,
                            bool                 is_return,
                            bool                 char_is_signed,
                            const type_system_t* ts) {
    abi_arg_t a;
    if (ty == nullptr || ty->is_void() || ty->is_error()) {
        a.kind = abi_kind_t::ignore;
        return a;
    }
    if (ts != nullptr)
        ty = ts->resolve_type_unqual(ty);

    if (ty->is_record()) {
        // Itanium C++ ABI §3.1.1 & §3.1.4: non-trivial records are always passed/returned indirectly.
        if (ty->record != nullptr && !ty->record->is_trivial_for_calls()) {
            a.kind  = is_return ? abi_kind_t::sret : abi_kind_t::indirect;
            a.size  = static_cast<u32>(ty->size);
            a.align = std::max<u32>(1u, ty->align);
            return a;
        }
        if (target.arch == arch_t::aarch64)
            return classify_record_aarch64(ty, is_return, ts);

        return classify_record_x86_64(ty, is_return, ts);
    }

    if (ty->is_member_func_ptr()) {
        // 16-byte Itanium member-function pointer `{ i64 ptr_or_voff, i64 adj }`.
        a.kind  = abi_kind_t::coerce;
        a.size  = 16u;
        a.align = 8u;
        a.coerce_tys.push_back(val_ty_t::i64);
        a.coerce_tys.push_back(val_ty_t::i64);
        return a;
    }

    if (ty->kind == type_kind_t::va_list_ty) {
        a.kind  = abi_kind_t::indirect;
        a.size  = static_cast<u32>(ty->size);
        a.align = static_cast<u32>(ty->align);
        return a;
    }

    a.kind      = abi_kind_t::direct;
    a.direct_ty = lower_scalar_type(ty);
    a.size      = static_cast<u32>(ty->size);
    a.align     = std::max<u32>(1u, ty->align);

    if (ty->kind == type_kind_t::bool_ty || ty->kind == type_kind_t::uchar_ty
        || ty->kind == type_kind_t::ushort_ty) {
        a.zext = true;
    } else if (ty->kind == type_kind_t::schar_ty || ty->kind == type_kind_t::short_ty) {
        a.sext = true;
    } else if (ty->kind == type_kind_t::char_ty) {
        a.sext = char_is_signed;
        a.zext = !char_is_signed;
    }

    return a;
}

abi_sig_t classify_func_sig(const type_t*        fn_ty,
                            target_spec_t        target,
                            bool                 char_is_signed,
                            const type_system_t* ts) {
    abi_sig_t sig;
    if (fn_ty == nullptr || !fn_ty->is_func())
        return sig;

    sig.ret         = classify_abi_type(fn_ty->fn.ret, target, true, char_is_signed, ts);
    sig.is_variadic = (fn_ty->flags & tyf_variadic) != 0;

    sig.params.reserve(fn_ty->fn.param_count);
    for (u32 i = 0; i < fn_ty->fn.param_count; ++i)
        sig.params.push_back(classify_abi_type(fn_ty->fn.params[i], target, false, char_is_signed, ts));

    sig.fixed_params = static_cast<u32>(sig.params.size());

    return sig;
}

u32 coerce_byte_size(const abi_arg_t& arg) noexcept {
    u32 total = 0u;
    for (val_ty_t t : arg.coerce_tys)
        total += val_ty_bytes(t);

    return total;
}

} // namespace xf::ir
