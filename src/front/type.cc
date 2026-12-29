#include "xf/front/type.hh"

#include <algorithm>
#include <cassert>
#include <cstring>

#include "xf/support/hash.hh"

namespace xf {

namespace {

u64 align_up(u64 v, u64 align) noexcept {
    if (align <= 1u)
        return v;

    return (v + align - 1u) & ~(align - 1u);
}

u32 next_pow2_u32(u32 n) noexcept {
    u32 p = 16u;
    while (p < n)
        p <<= 1u;

    return p;
}

} // namespace

bool type_t::is_integer() const noexcept {
    switch (kind) {
    case type_kind_t::bool_ty:
    case type_kind_t::char_ty:
    case type_kind_t::schar_ty:
    case type_kind_t::uchar_ty:
    case type_kind_t::short_ty:
    case type_kind_t::ushort_ty:
    case type_kind_t::int_ty:
    case type_kind_t::uint_ty:
    case type_kind_t::long_ty:
    case type_kind_t::ulong_ty:
    case type_kind_t::llong_ty:
    case type_kind_t::ullong_ty:
    case type_kind_t::int128_ty:
    case type_kind_t::uint128_ty:
    case type_kind_t::enum_ty:
        return true;
    default:
        return false;
    }
}

bool type_t::is_signed() const noexcept {
    switch (kind) {
    case type_kind_t::schar_ty:
    case type_kind_t::short_ty:
    case type_kind_t::int_ty:
    case type_kind_t::long_ty:
    case type_kind_t::llong_ty:
    case type_kind_t::int128_ty:
    case type_kind_t::enum_ty:
        return true;
    default:
        return false;
    }
}

bool type_t::is_floating() const noexcept {
    return kind == type_kind_t::float_ty
        || kind == type_kind_t::double_ty
        || kind == type_kind_t::ldouble_ty
        || kind == type_kind_t::float128_ty;
}

bool type_t::is_arithmetic() const noexcept {
    return is_integer() || is_floating();
}

bool type_t::is_scalar() const noexcept {
    return is_arithmetic() || is_pointer();
}

bool type_t::is_void_ptr() const noexcept {
    return is_pointer() && pointee != nullptr && pointee->is_void();
}

bool type_t::is_func_ptr() const noexcept {
    return is_pointer() && pointee != nullptr && pointee->is_func();
}

int type_t::integer_rank() const noexcept {
    switch (kind) {
    case type_kind_t::bool_ty:
        return 1;
    case type_kind_t::char_ty:
    case type_kind_t::schar_ty:
    case type_kind_t::uchar_ty:
        return 2;
    case type_kind_t::short_ty:
    case type_kind_t::ushort_ty:
        return 3;
    case type_kind_t::int_ty:
    case type_kind_t::uint_ty:
    case type_kind_t::enum_ty:
        return 4;
    case type_kind_t::long_ty:
    case type_kind_t::ulong_ty:
        return 5;
    case type_kind_t::llong_ty:
    case type_kind_t::ullong_ty:
        return 6;
    case type_kind_t::int128_ty:
    case type_kind_t::uint128_ty:
        return 7;
    default:
        return 0;
    }
}

type_t* type_system_t::make_builtin(type_kind_t k, u64 size, u32 align) {
    auto* t       = m_arena.make<type_t>();
    t->kind       = k;
    t->quals      = qual_none;
    t->flags      = k == type_kind_t::void_ty ? tyf_none : tyf_complete;
    t->size       = size;
    t->align      = align;
    t->unq        = t;
    t->quals_next = nullptr;
    t->ptr_cache  = nullptr;

    return t;
}

type_system_t::type_system_t(arena_t& sema_arena, bool char_is_signed)
    : m_arena(sema_arena),
      m_char_signed(char_is_signed) {
    m_error    = make_builtin(type_kind_t::error_ty, 0u, 1u);
    m_void     = make_builtin(type_kind_t::void_ty, 0u, 1u);
    m_bool     = make_builtin(type_kind_t::bool_ty, 1u, 1u);
    m_char     = make_builtin(type_kind_t::char_ty, 1u, 1u);
    m_schar    = make_builtin(type_kind_t::schar_ty, 1u, 1u);
    m_uchar    = make_builtin(type_kind_t::uchar_ty, 1u, 1u);
    m_short    = make_builtin(type_kind_t::short_ty, 2u, 2u);
    m_ushort   = make_builtin(type_kind_t::ushort_ty, 2u, 2u);
    m_int      = make_builtin(type_kind_t::int_ty, 4u, 4u);
    m_uint     = make_builtin(type_kind_t::uint_ty, 4u, 4u);
    m_long     = make_builtin(type_kind_t::long_ty, 8u, 8u);
    m_ulong    = make_builtin(type_kind_t::ulong_ty, 8u, 8u);
    m_llong    = make_builtin(type_kind_t::llong_ty, 8u, 8u);
    m_ullong   = make_builtin(type_kind_t::ullong_ty, 8u, 8u);
    m_int128   = make_builtin(type_kind_t::int128_ty, 16u, 16u);
    m_uint128  = make_builtin(type_kind_t::uint128_ty, 16u, 16u);
    m_float    = make_builtin(type_kind_t::float_ty, 4u, 4u);
    m_double   = make_builtin(type_kind_t::double_ty, 8u, 8u);
    m_ldouble  = make_builtin(type_kind_t::ldouble_ty, 16u, 16u);
    m_float128 = make_builtin(type_kind_t::float128_ty, 16u, 16u);

#if defined(__aarch64__)
    m_va_list = make_builtin(type_kind_t::va_list_ty, 32u, 8u);
#else
    m_va_list = make_builtin(type_kind_t::va_list_ty, 24u, 8u);
#endif
}

type_t* type_system_t::qual_of(type_t* base, u8 add_quals) {
    if (base == nullptr)
        return m_error;

    u8 want = static_cast<u8>(base->quals | add_quals);
    if (want == base->quals)
        return base;

    type_t* u = base->unq;
    if (want == qual_none)
        return u;

    for (type_t* q = u->quals_next; q != nullptr; q = q->quals_next) {
        if (q->quals == want)
            return q;
    }

    auto* q       = m_arena.make<type_t>(*u);
    q->quals      = want;
    q->unq        = u;
    q->ptr_cache  = nullptr;
    q->quals_next = u->quals_next;
    u->quals_next = q;

    return q;
}

type_t* type_system_t::ptr_of(type_t* pointee) {
    if (pointee == nullptr)
        pointee = m_void;

    if (pointee->ptr_cache != nullptr)
        return pointee->ptr_cache;

    auto* p       = m_arena.make<type_t>();
    p->kind       = type_kind_t::pointer_ty;
    p->quals      = qual_none;
    p->flags      = tyf_complete;
    p->size       = 8u;
    p->align      = 8u;
    p->unq        = p;
    p->quals_next = nullptr;
    p->ptr_cache  = nullptr;
    p->pointee    = pointee;

    pointee->ptr_cache = p;

    return p;
}

type_t* type_system_t::array_of(type_t* elem, u64 count, bool has_size, bool is_vla) {
    if (elem == nullptr)
        elem = m_error;

    auto* a       = m_arena.make<type_t>();
    a->kind       = type_kind_t::array_ty;
    a->quals      = qual_none;
    a->unq        = a;
    a->quals_next = nullptr;
    a->ptr_cache  = nullptr;
    a->arr.elem   = elem;
    a->arr.count  = count;
    a->align      = elem->align;

    if (is_vla) {
        a->flags = static_cast<u16>(tyf_complete | tyf_vla);
        a->size  = 0u;
    } else if (has_size) {
        a->flags = elem->is_complete() ? tyf_complete : tyf_none;
        a->size  = elem->size * count;
    } else {
        a->flags = tyf_incomplete_array;
        a->size  = 0u;
    }

    return a;
}

type_t* type_system_t::func_of(type_t*                  ret,
                               std::span<type_t* const> params,
                               bool                     is_variadic,
                               bool                     is_knr) {
    if (ret == nullptr)
        ret = m_int;

    auto* f           = m_arena.make<type_t>();
    f->kind           = type_kind_t::func_ty;
    f->quals          = qual_none;
    f->flags          = static_cast<u16>((is_variadic ? static_cast<u16>(tyf_variadic) : u16{0})
                                         | (is_knr ? static_cast<u16>(tyf_knr_func) : u16{0}));
    f->size           = 0u;
    f->align          = 1u;
    f->unq            = f;
    f->quals_next     = nullptr;
    f->ptr_cache      = nullptr;
    f->fn.ret         = ret;
    f->fn.param_count = static_cast<u32>(params.size());

    if (!params.empty()) {
        f->fn.params = m_arena.alloc_array<type_t*>(params.size());
        std::memcpy(f->fn.params, params.data(), params.size() * sizeof(type_t*));
    } else {
        f->fn.params = nullptr;
    }

    return f;
}

record_decl_t* type_system_t::make_record(sym_id_t name, bool is_union, span_t span) {
    auto* rec        = m_arena.make<record_decl_t>();
    rec->name        = name;
    rec->span        = span;
    rec->is_union    = is_union;
    rec->is_complete = false;
    rec->align       = 1u;
    rec->size        = 0u;

    auto* ty       = m_arena.make<type_t>();
    ty->kind       = type_kind_t::record_ty;
    ty->quals      = qual_none;
    ty->flags      = tyf_none;
    ty->size       = 0u;
    ty->align      = 1u;
    ty->unq        = ty;
    ty->quals_next = nullptr;
    ty->ptr_cache  = nullptr;
    ty->record     = rec;

    rec->self_type = ty;

    return rec;
}

enum_decl_t* type_system_t::make_enum(sym_id_t name, span_t span) {
    auto* e        = m_arena.make<enum_decl_t>();
    e->name        = name;
    e->span        = span;
    e->is_complete = false;
    e->underlying  = m_int;

    auto* ty       = m_arena.make<type_t>();
    ty->kind       = type_kind_t::enum_ty;
    ty->quals      = qual_none;
    ty->flags      = tyf_complete;
    ty->size       = m_int->size;
    ty->align      = m_int->align;
    ty->unq        = ty;
    ty->quals_next = nullptr;
    ty->ptr_cache  = nullptr;
    ty->enm        = e;

    e->self_type = ty;

    return e;
}

void type_system_t::sync_record_quals(record_decl_t* rec) noexcept {
    type_t* u = rec->self_type;
    u->size   = rec->size;
    u->align  = rec->align;
    if (rec->is_complete)
        u->flags |= tyf_complete;

    for (type_t* q = u->quals_next; q != nullptr; q = q->quals_next) {
        q->size  = u->size;
        q->align = u->align;
        q->flags = u->flags;
    }
}

void type_system_t::layout_record(record_decl_t*           rec,
                                  std::span<const field_t> fields,
                                  u32                      min_align) {
    rec->field_count = static_cast<u32>(fields.size());
    if (!fields.empty()) {
        rec->fields = m_arena.alloc_array<field_t>(fields.size());
        std::memcpy(rec->fields, fields.data(), fields.size() * sizeof(field_t));
    } else {
        rec->fields = nullptr;
    }

    u32 rec_align = std::max<u32>(1u, min_align);
    u64 offset    = 0u;

    if (rec->is_union) {
        u64 max_size = 0u;

        for (u32 i = 0; i < rec->field_count; ++i) {
            field_t& f     = rec->fields[i];
            u32      f_aln = rec->is_packed ? 1u : std::max<u32>(1u, f.type->align);
            u64      f_sz  = f.is_bitfield ? ((static_cast<u64>(f.bit_width) + 7u) / 8u) : f.type->size;

            f.byte_offset = 0u;
            f.bit_offset  = 0u;

            if (!f.is_bitfield || f.name != sym_invalid)
                rec_align = std::max(rec_align, f_aln);
            max_size = std::max(max_size, f_sz);
        }

        rec->align       = rec_align;
        rec->size        = align_up(max_size, rec_align);
        rec->is_complete = true;
        sync_record_quals(rec);
        return;
    }

    // LP64 struct layout (SysV AMD64 / AAPCS64 bitfield packing).
    u64 bit_cursor = 0u; // total bit offset from start of struct

    for (u32 i = 0; i < rec->field_count; ++i) {
        field_t& f     = rec->fields[i];
        u32      f_aln = rec->is_packed ? 1u : std::max<u32>(1u, f.type->align);

        if (f.is_bitfield) {
            u64 unit_bytes = std::max<u64>(1u, f.type->size);
            u64 unit_bits  = unit_bytes * 8u;
            u64 unit_aln_b = static_cast<u64>(f_aln) * 8u;

            if (f.bit_width == 0u) {
                // Zero-width bitfield aligns next field to storage-unit boundary.
                bit_cursor    = align_up(bit_cursor, unit_aln_b);
                f.byte_offset = bit_cursor / 8u;
                f.bit_offset  = 0u;
                continue;
            }

            // Named bitfields contribute their storage unit alignment to the struct.
            if (f.name != sym_invalid)
                rec_align = std::max(rec_align, f_aln);

            if (!rec->is_packed) {
                u64 rem_in_unit = unit_bits - (bit_cursor % unit_bits);
                if (f.bit_width > rem_in_unit)
                    bit_cursor = align_up(bit_cursor, unit_bits);
            }

            u64 storage_byte = (bit_cursor / unit_bits) * unit_bytes;
            if (rec->is_packed)
                storage_byte = bit_cursor / 8u;

            f.byte_offset = storage_byte;
            f.bit_offset  = static_cast<u16>(bit_cursor - storage_byte * 8u);
            bit_cursor   += f.bit_width;
        } else {
            offset        = align_up((bit_cursor + 7u) / 8u, f_aln);
            f.byte_offset = offset;
            f.bit_offset  = 0u;

            rec_align = std::max(rec_align, f_aln);
            offset   += f.type->size;
            bit_cursor = offset * 8u;
        }
    }

    u64 final_bytes  = (bit_cursor + 7u) / 8u;
    rec->align       = rec_align;
    rec->size        = align_up(final_bytes, rec_align);
    rec->is_complete = true;
    sync_record_quals(rec);
}

void type_system_t::build_field_hash(record_decl_t* rec) {
    u32  cap   = next_pow2_u32(rec->field_count * 2u);
    u32  mask  = cap - 1u;
    u32* table = m_arena.alloc_zeroed_array<u32>(cap);

    for (u32 i = 0; i < rec->field_count; ++i) {
        sym_id_t name = rec->fields[i].name;
        if (name == sym_invalid)
            continue;

        u32 pos = static_cast<u32>(hash_u64(name)) & mask;
        while (table[pos] != 0u)
            pos = (pos + 1u) & mask;
        table[pos] = i + 1u;
    }

    rec->field_hash      = table;
    rec->field_hash_mask = mask;
}

field_lookup_t type_system_t::lookup_field(record_decl_t* rec, sym_id_t name) {
    if (rec == nullptr || name == sym_invalid)
        return {};

    if (rec->field_count >= 8u) {
        if (rec->field_hash == nullptr)
            build_field_hash(rec);

        u32 mask = rec->field_hash_mask;
        u32 pos  = static_cast<u32>(hash_u64(name)) & mask;

        for (;;) {
            u32 slot = rec->field_hash[pos];
            if (slot == 0u)
                break;

            field_t& f = rec->fields[slot - 1u];
            if (f.name == name)
                return field_lookup_t{&f, f.byte_offset};

            pos = (pos + 1u) & mask;
        }
    } else {
        for (u32 i = 0; i < rec->field_count; ++i) {
            if (rec->fields[i].name == name)
                return field_lookup_t{&rec->fields[i], rec->fields[i].byte_offset};
        }
    }

    // Search anonymous nested structs/unions.
    for (u32 i = 0; i < rec->field_count; ++i) {
        field_t& f = rec->fields[i];
        if (f.is_anon_record && f.type != nullptr && f.type->is_record()) {
            field_lookup_t sub = lookup_field(f.type->record, name);
            if (sub.found())
                return field_lookup_t{sub.field, f.byte_offset + sub.byte_offset};
        }
    }

    return {};
}

type_t* type_system_t::decay(type_t* ty) {
    if (ty == nullptr)
        return m_error;

    if (ty->is_array())
        return ptr_of(ty->arr.elem);

    if (ty->is_func())
        return ptr_of(ty);

    return ty->unq;
}

type_t* type_system_t::integer_promote(type_t* ty) {
    if (ty == nullptr)
        return m_error;

    type_t* u = ty->unq;
    if (!u->is_integer())
        return u;

    if (u->kind == type_kind_t::enum_ty && u->enm != nullptr && u->enm->underlying != nullptr)
        u = u->enm->underlying;

    if (u->integer_rank() < m_int->integer_rank())
        return m_int;

    return u;
}

type_t* type_system_t::usual_arithmetic(type_t* a, type_t* b) {
    if (a == nullptr || b == nullptr)
        return m_error;

    a = a->unq;
    b = b->unq;

    if (a->is_error() || b->is_error())
        return m_error;

    if (a->kind == type_kind_t::float128_ty || b->kind == type_kind_t::float128_ty)
        return m_float128;
    if (a->kind == type_kind_t::ldouble_ty || b->kind == type_kind_t::ldouble_ty)
        return m_ldouble;
    if (a->kind == type_kind_t::double_ty || b->kind == type_kind_t::double_ty)
        return m_double;
    if (a->kind == type_kind_t::float_ty || b->kind == type_kind_t::float_ty)
        return m_float;

    a = integer_promote(a);
    b = integer_promote(b);

    if (a == b)
        return a;

    bool a_sig = a->is_signed();
    bool b_sig = b->is_signed();

    if (a_sig == b_sig)
        return a->integer_rank() >= b->integer_rank() ? a : b;

    type_t* u_ty = a_sig ? b : a;
    type_t* s_ty = a_sig ? a : b;

    if (u_ty->integer_rank() >= s_ty->integer_rank())
        return u_ty;

    if (s_ty->size > u_ty->size)
        return s_ty;

    // Same size, signed has higher rank -> unsigned version of signed type.
    if (s_ty == m_long)
        return m_ulong;
    if (s_ty == m_llong)
        return m_ullong;
    if (s_ty == m_int128)
        return m_uint128;

    return m_uint;
}

bool type_system_t::same_type(const type_t* a,
                              const type_t* b,
                              bool          ignore_top_quals) const noexcept {
    if (a == b)
        return true;
    if (a == nullptr || b == nullptr)
        return false;

    if (ignore_top_quals) {
        a = a->unq;
        b = b->unq;
        if (a == b)
            return true;
    } else if (a->quals != b->quals) {
        return false;
    }

    if (a->kind != b->kind)
        return false;

    switch (a->kind) {
    case type_kind_t::pointer_ty:
        return same_type(a->pointee, b->pointee, false);

    case type_kind_t::array_ty:
        if (!same_type(a->arr.elem, b->arr.elem, false))
            return false;
        if ((a->flags & tyf_incomplete_array) != 0 || (b->flags & tyf_incomplete_array) != 0)
            return true;
        return a->arr.count == b->arr.count;

    case type_kind_t::func_ty:
        if (!same_type(a->fn.ret, b->fn.ret, true))
            return false;
        if ((a->flags & tyf_knr_func) != 0 || (b->flags & tyf_knr_func) != 0)
            return true;
        if ((a->flags & tyf_variadic) != (b->flags & tyf_variadic))
            return false;
        if (a->fn.param_count != b->fn.param_count)
            return false;
        for (u32 i = 0; i < a->fn.param_count; ++i) {
            if (!same_type(a->fn.params[i], b->fn.params[i], true))
                return false;
        }
        return true;

    case type_kind_t::record_ty:
        return a->record == b->record;

    case type_kind_t::enum_ty:
        return a->enm == b->enm;

    default:
        return true;
    }
}

bool type_system_t::is_compatible_ptr(const type_t* dst, const type_t* src) const noexcept {
    if (!dst->is_pointer() || !src->is_pointer())
        return false;

    if (dst->is_void_ptr() || src->is_void_ptr())
        return true;

    return same_type(dst->pointee, src->pointee, true);
}

} // namespace xf
