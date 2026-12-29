#pragma once

#include <cstddef>
#include <span>
#include <type_traits>
#include <vector>

#include "xf/support/arena.hh"
#include "xf/support/source_map.hh"
#include "xf/support/types.hh"

namespace xf {

struct type_t;
struct record_decl_t;
struct enum_decl_t;

enum qual_t : u8 {
    qual_none     = 0,
    qual_const    = 1u << 0,
    qual_volatile = 1u << 1,
    qual_restrict = 1u << 2,
    qual_atomic   = 1u << 3,
};

enum class type_kind_t : u8 {
    error_ty = 0,
    void_ty,
    bool_ty,
    char_ty,
    schar_ty,
    uchar_ty,
    short_ty,
    ushort_ty,
    int_ty,
    uint_ty,
    long_ty,
    ulong_ty,
    llong_ty,
    ullong_ty,
    int128_ty,
    uint128_ty,
    float_ty,
    double_ty,
    ldouble_ty,
    float128_ty,
    va_list_ty,
    pointer_ty,
    array_ty,
    func_ty,
    record_ty,
    enum_ty,
};

enum type_flag_t : u16 {
    tyf_none             = 0,
    tyf_complete         = 1u << 0,
    tyf_variadic         = 1u << 1,
    tyf_knr_func         = 1u << 2,
    tyf_incomplete_array = 1u << 3,
    tyf_vla              = 1u << 4,
};

struct field_t {
    sym_id_t name           = sym_invalid;
    type_t*  type           = nullptr;
    u64      byte_offset    = 0;
    u16      bit_offset     = 0;
    u16      bit_width      = 0;
    bool     is_bitfield    = false;
    bool     is_anon_record = false;
    span_t   span{};
};

struct field_lookup_t {
    field_t* field       = nullptr;
    u64      byte_offset = 0;

    bool found() const noexcept { return field != nullptr; }
};

struct record_decl_t {
    sym_id_t name        = sym_invalid;
    span_t   span{};
    bool     is_union    = false;
    bool     is_complete = false;
    bool     is_packed   = false;
    u32      align       = 1u;
    u64      size        = 0;
    field_t* fields      = nullptr;
    u32      field_count = 0;
    type_t*  self_type   = nullptr;

    // Lazy open-addressing index built only for records with >= 8 fields.
    u32* field_hash      = nullptr;
    u32  field_hash_mask = 0;
};

struct enum_const_t {
    sym_id_t name  = sym_invalid;
    i64      value = 0;
    span_t   span{};
};

struct enum_decl_t {
    sym_id_t      name        = sym_invalid;
    span_t        span{};
    bool          is_complete = false;
    type_t*       underlying  = nullptr;
    type_t*       self_type   = nullptr;
    enum_const_t* items       = nullptr;
    u32           item_count  = 0;
};

struct type_t {
    type_kind_t kind  = type_kind_t::error_ty;
    u8          quals = qual_none;
    u16         flags = tyf_none;
    u32         align = 1u;
    u64         size  = 0;

    // Intrusive canonicalization chains (pointer stability via sema_arena).
    type_t* unq        = nullptr;
    type_t* quals_next = nullptr;
    type_t* ptr_cache  = nullptr;

    struct arr_data_t {
        type_t* elem;
        u64     count;
    };

    struct fn_data_t {
        type_t*  ret;
        type_t** params;
        u32      param_count;
    };

    union {
        type_t*        pointee;
        arr_data_t     arr;
        fn_data_t      fn;
        record_decl_t* record;
        enum_decl_t*   enm;
    };

    bool is_error() const noexcept { return kind == type_kind_t::error_ty; }
    bool is_void() const noexcept { return kind == type_kind_t::void_ty; }
    bool is_bool() const noexcept { return kind == type_kind_t::bool_ty; }
    bool is_pointer() const noexcept { return kind == type_kind_t::pointer_ty; }
    bool is_array() const noexcept { return kind == type_kind_t::array_ty; }
    bool is_func() const noexcept { return kind == type_kind_t::func_ty; }
    bool is_record() const noexcept { return kind == type_kind_t::record_ty; }
    bool is_enum() const noexcept { return kind == type_kind_t::enum_ty; }
    bool is_complete() const noexcept { return (flags & tyf_complete) != 0; }
    bool is_const() const noexcept { return (quals & qual_const) != 0; }
    bool is_volatile() const noexcept { return (quals & qual_volatile) != 0; }

    bool is_integer() const noexcept;
    bool is_signed() const noexcept;
    bool is_floating() const noexcept;
    bool is_arithmetic() const noexcept;
    bool is_scalar() const noexcept;
    bool is_void_ptr() const noexcept;
    bool is_func_ptr() const noexcept;
    int  integer_rank() const noexcept;
};

static_assert(std::is_trivially_destructible_v<type_t>);

class type_system_t {
public:
    explicit type_system_t(arena_t& sema_arena, bool char_is_signed = false);

    type_t* error_ty() const noexcept { return m_error; }
    type_t* void_ty() const noexcept { return m_void; }
    type_t* bool_ty() const noexcept { return m_bool; }
    type_t* char_ty() const noexcept { return m_char; }
    type_t* schar_ty() const noexcept { return m_schar; }
    type_t* uchar_ty() const noexcept { return m_uchar; }
    type_t* short_ty() const noexcept { return m_short; }
    type_t* ushort_ty() const noexcept { return m_ushort; }
    type_t* int_ty() const noexcept { return m_int; }
    type_t* uint_ty() const noexcept { return m_uint; }
    type_t* long_ty() const noexcept { return m_long; }
    type_t* ulong_ty() const noexcept { return m_ulong; }
    type_t* llong_ty() const noexcept { return m_llong; }
    type_t* ullong_ty() const noexcept { return m_ullong; }
    type_t* int128_ty() const noexcept { return m_int128; }
    type_t* uint128_ty() const noexcept { return m_uint128; }
    type_t* float_ty() const noexcept { return m_float; }
    type_t* double_ty() const noexcept { return m_double; }
    type_t* ldouble_ty() const noexcept { return m_ldouble; }
    type_t* float128_ty() const noexcept { return m_float128; }
    type_t* va_list_ty() const noexcept { return m_va_list; }
    type_t* size_ty() const noexcept { return m_ulong; }
    type_t* ptrdiff_ty() const noexcept { return m_long; }

    type_t* qual_of(type_t* base, u8 add_quals);
    type_t* unqual(type_t* ty) const noexcept { return ty != nullptr ? ty->unq : nullptr; }
    type_t* ptr_of(type_t* pointee);
    type_t* array_of(type_t* elem, u64 count, bool has_size, bool is_vla = false);
    type_t* func_of(type_t* ret, std::span<type_t* const> params,
                    bool is_variadic, bool is_knr = false);

    record_decl_t* make_record(sym_id_t name, bool is_union, span_t span);
    enum_decl_t*   make_enum(sym_id_t name, span_t span);

    void           layout_record(record_decl_t* rec, std::span<const field_t> fields, u32 min_align = 1u);
    void           sync_record_quals(record_decl_t* rec) noexcept;
    field_lookup_t lookup_field(record_decl_t* rec, sym_id_t name);

    type_t* decay(type_t* ty);
    type_t* integer_promote(type_t* ty);
    type_t* usual_arithmetic(type_t* a, type_t* b);

    bool same_type(const type_t* a, const type_t* b, bool ignore_top_quals = false) const noexcept;
    bool is_compatible_ptr(const type_t* dst, const type_t* src) const noexcept;
    bool char_is_signed() const noexcept { return m_char_signed; }

private:
    type_t* make_builtin(type_kind_t k, u64 size, u32 align);
    void    build_field_hash(record_decl_t* rec);

    arena_t& m_arena;
    bool     m_char_signed = false;

    type_t* m_error    = nullptr;
    type_t* m_void     = nullptr;
    type_t* m_bool     = nullptr;
    type_t* m_char     = nullptr;
    type_t* m_schar    = nullptr;
    type_t* m_uchar    = nullptr;
    type_t* m_short    = nullptr;
    type_t* m_ushort   = nullptr;
    type_t* m_int      = nullptr;
    type_t* m_uint     = nullptr;
    type_t* m_long     = nullptr;
    type_t* m_ulong    = nullptr;
    type_t* m_llong    = nullptr;
    type_t* m_ullong   = nullptr;
    type_t* m_int128   = nullptr;
    type_t* m_uint128  = nullptr;
    type_t* m_float    = nullptr;
    type_t* m_double   = nullptr;
    type_t* m_ldouble  = nullptr;
    type_t* m_float128 = nullptr;
    type_t* m_va_list  = nullptr;
};

} // namespace xf
