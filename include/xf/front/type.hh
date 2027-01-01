#pragma once

#include <cstddef>
#include <span>
#include <type_traits>
#include <unordered_map>
#include <vector>

#include "xf/support/arena.hh"
#include "xf/support/source_map.hh"
#include "xf/support/types.hh"

namespace xf {

struct type_t;
struct record_decl_t;
struct enum_decl_t;
struct ns_decl_t;
struct decl_t;
struct expr_t;
struct template_decl_t;
struct template_inst_info_t;
struct lazy_method_env_t;

enum class access_t : u8 {
    pub  = 0,
    prot = 1,
    priv = 2,
};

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
    wchar_ty,
    char8_ty,
    char16_ty,
    char32_ty,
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
    nullptr_ty,
    va_list_ty,
    pointer_ty,
    lvalue_ref_ty,
    rvalue_ref_ty,
    member_ptr_ty,
    array_ty,
    vector_ty,
    func_ty,
    record_ty,
    enum_ty,
    auto_ty,
};

enum type_flag_t : u16 {
    tyf_none             = 0,
    tyf_complete         = 1u << 0,
    tyf_variadic         = 1u << 1,
    tyf_knr_func         = 1u << 2,
    tyf_incomplete_array = 1u << 3,
    tyf_vla              = 1u << 4,
    tyf_const_method     = 1u << 5,
    tyf_volatile_method  = 1u << 6,
    tyf_lref_method      = 1u << 7,
    tyf_rref_method      = 1u << 8,
    tyf_noexcept         = 1u << 9,
    tyf_scoped_enum      = 1u << 10,
    tyf_decltype_auto    = 1u << 11,
    tyf_frozen           = 1u << 12,
};

struct field_t {
    sym_id_t name           = sym_invalid;
    type_t*  type           = nullptr;
    u64      byte_offset    = 0;
    u16      bit_offset     = 0;
    u16      bit_width      = 0;
    bool     is_bitfield          = false;
    bool     is_anon_record       = false;
    bool     is_mutable           = false;
    bool     is_no_unique_address = false;
    bool     has_default_init     = false;
    access_t access         = access_t::pub;
    expr_t*  default_init   = nullptr;
    span_t   span{};
};

struct field_lookup_t {
    field_t*       field       = nullptr;
    record_decl_t* owner       = nullptr;
    u64            byte_offset = 0;
    i64            vbase_slot  = 0;      // nonzero (negative byte offset in vtable) if in virtual base
    record_decl_t* vbase_cls   = nullptr;
    access_t       access      = access_t::pub;
    bool           ambiguous   = false;

    bool found() const noexcept { return field != nullptr; }
};

struct base_spec_t {
    record_decl_t* base         = nullptr;
    access_t       access       = access_t::pub;
    bool           is_virtual   = false;
    bool           is_primary   = false;
    u64            offset       = 0; // non-virtual base offset, or complete-object offset if virtual
    i64            vbase_offset = 0; // negative byte offset from vptr to vbase offset entry
};

struct vbase_entry_t {
    record_decl_t* base              = nullptr;
    u64            complete_offset   = 0;
    i64            vbase_vtable_off  = 0; // negative byte offset from primary vptr (-24, -32, ...)
    bool           is_primary        = false;
    bool           is_public_path    = true;
};

struct vslot_t {
    decl_t*        fn                = nullptr; // final overrider in this vtable
    decl_t*        orig_fn           = nullptr; // introducing virtual function
    record_decl_t* orig_cls          = nullptr;
    u32            slot_index        = 0;
    i64            this_adj          = 0;       // non-virtual this adjustment (bytes)
    i64            vcall_offset      = 0;       // negative byte offset in vtable if virtual-base thunk
    i64            ret_adj           = 0;       // covariant return pointer adjustment
    bool           is_dtor_d1        = false;
    bool           is_dtor_d0        = false;
    bool           is_pure           = false;
    bool           needs_vcall_thunk = false;
};

struct vtable_section_t {
    record_decl_t* subobj_cls         = nullptr;
    u64            subobj_offset      = 0;
    bool           is_virtual_base    = false;
    i64*           vcall_offsets      = nullptr; // emitted top-down (most negative first)
    u32            vcall_count        = 0;
    i64*           vbase_offsets      = nullptr; // emitted top-down
    u32            vbase_count        = 0;
    i64            offset_to_top      = 0;
    vslot_t*       slots              = nullptr;
    u32            slot_count         = 0;
    u32            address_point_word = 0;       // word offset of address point inside flattened _ZTV
};

struct vtable_layout_t {
    vtable_section_t* sections      = nullptr;
    u32               section_count = 0;
    u32               total_words   = 0;
    decl_t*           key_func      = nullptr;
};

struct base_path_t {
    bool           found      = false;
    bool           ambiguous  = false;
    bool           is_virtual = false;
    bool           accessible = true;
    u32            depth      = 0;
    u64            offset     = 0;     // static byte offset (or complete offset if virtual)
    i64            vbase_slot = 0;     // negative byte offset in vtable to vbase offset
    record_decl_t* vbase_cls  = nullptr;
    u64            after_vbase_off = 0; // static offset inside vbase_cls to target base
};

struct record_decl_t {
    sym_id_t       name        = sym_invalid;
    u32            anon_id     = 0;
    span_t         span{};
    ns_decl_t*     parent_ns   = nullptr;
    record_decl_t* parent_rec  = nullptr;
    decl_t*        parent_func = nullptr;

    u64 size    = 0;
    u64 dsize   = 0; // data size before tail padding
    u64 nvsize  = 0; // non-virtual subobject size (for Itanium base layout)
    u32 align   = 1u;
    u32 nvalign = 1u;
    u32 no_def_epoch = 0u;
    u16 pack_align   = 0u; // active #pragma pack(N), 0 = natural alignment

    bool is_union                  = false;
    bool is_class                  = false;
    bool is_complete               = false;
    bool is_packed                 = false;
    bool is_polymorphic            = false;
    bool is_abstract               = false;
    bool has_virtual_bases         = false;
    bool is_empty                  = false;
    bool is_final                  = false;
    bool is_lambda                 = false;
    bool is_trivially_copyable     = true;
    bool is_trivially_destructible = true;
    bool is_trivial_abi            = true;
    bool is_trivial                = true;
    bool is_standard_layout        = true;
    bool is_aggregate              = true;
    bool is_pod_for_layout         = true;
    bool has_user_ctor             = false;
    bool has_user_dtor             = false;
    bool has_user_copy_ctor        = false;
    bool has_user_move_ctor        = false;
    bool has_user_copy_assign      = false;
    bool has_user_move_assign      = false;
    bool vmi_non_diamond_repeat    = false;
    bool vmi_diamond_shaped        = false;
    bool is_frozen                 = false;
    bool is_defining               = false;

    field_t*              fields             = nullptr;
    base_spec_t*          bases              = nullptr;
    vbase_entry_t*        vbases             = nullptr;
    record_decl_t*        primary_base       = nullptr;
    decl_t**              methods            = nullptr;
    decl_t**              static_members     = nullptr;
    decl_t**              nested_decls       = nullptr;
    record_decl_t**       friend_classes     = nullptr;
    sym_id_t*             friend_class_tmpls = nullptr;
    decl_t**              friend_funcs       = nullptr;
    decl_t*               dtor               = nullptr;
    decl_t*               default_ctor       = nullptr;
    decl_t*               copy_ctor          = nullptr;
    decl_t*               move_ctor          = nullptr;
    decl_t*               copy_assign        = nullptr;
    decl_t*               move_assign        = nullptr;
    vtable_layout_t*      vtable             = nullptr;
    type_t*               self_type          = nullptr;
    decl_t*               self_decl          = nullptr;
    const record_decl_t*  frozen_orig        = nullptr;
    template_inst_info_t* tmpl_info          = nullptr;
    template_decl_t**     member_templates   = nullptr;
    u32*                  field_hash         = nullptr;
    u32*                  method_hash        = nullptr;

    // 64-bit bloom filters for O(1) negative base-hierarchy and member-name checks.
    u64 base_bloom   = 0;
    u64 member_bloom = 0;

    u32 field_count             = 0;
    u32 base_count              = 0;
    u32 vbase_count             = 0;
    u32 method_count            = 0;
    u32 static_member_count     = 0;
    u32 nested_decl_count       = 0;
    u32 friend_class_count      = 0;
    u32 friend_class_tmpl_count = 0;
    u32 friend_func_count       = 0;
    u32 member_template_count   = 0;
    u32 field_hash_mask         = 0;
    u32 method_hash_mask        = 0;

    bool is_trivial_for_calls() const noexcept {
        return is_trivial_abi && is_trivially_destructible;
    }
};

struct enum_const_t {
    sym_id_t name  = sym_invalid;
    i64      value = 0;
    span_t   span{};
};

struct enum_decl_t {
    sym_id_t       name                 = sym_invalid;
    span_t         span{};
    ns_decl_t*     parent_ns            = nullptr;
    record_decl_t* parent_rec           = nullptr;
    bool           is_complete          = false;
    bool           is_scoped            = false;
    bool           has_fixed_underlying = false;
    bool           is_frozen            = false;
    type_t*            underlying           = nullptr;
    type_t*            self_type            = nullptr;
    const enum_decl_t* frozen_orig          = nullptr;
    enum_const_t*      items                = nullptr;
    u32            item_count           = 0;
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
    type_t* lref_cache = nullptr;
    type_t* rref_cache = nullptr;

    struct arr_data_t {
        type_t* elem;
        u64     count;
    };

    struct vec_data_t {
        type_t* elem;
        u32     count;
        bool    is_neon;
    };

    struct fn_data_t {
        type_t*  ret;
        type_t** params;
        u32      param_count;
    };

    struct mptr_data_t {
        record_decl_t* cls;
        type_t*        member;
    };

    union {
        type_t*        pointee;
        arr_data_t     arr;
        vec_data_t     vec;
        fn_data_t      fn;
        mptr_data_t    mptr;
        record_decl_t* record;
        enum_decl_t*   enm;
    };

    bool is_error() const noexcept { return kind == type_kind_t::error_ty; }
    bool is_void() const noexcept { return kind == type_kind_t::void_ty; }
    bool is_bool() const noexcept { return kind == type_kind_t::bool_ty; }
    bool is_nullptr() const noexcept { return kind == type_kind_t::nullptr_ty; }
    bool is_auto() const noexcept { return kind == type_kind_t::auto_ty; }
    bool is_decltype_auto() const noexcept { return kind == type_kind_t::auto_ty && (flags & tyf_decltype_auto) != 0; }
    bool contains_auto() const noexcept {
        const type_t* t = this;
        while (t != nullptr) {
            t = t->unq;
            if (t->is_auto())
                return true;
            if (t->is_reference() || t->is_pointer())
                t = t->pointee;
            else
                return false;
        }
        return false;
    }
    bool is_pointer() const noexcept { return kind == type_kind_t::pointer_ty; }
    bool is_lvalue_ref() const noexcept { return kind == type_kind_t::lvalue_ref_ty; }
    bool is_rvalue_ref() const noexcept { return kind == type_kind_t::rvalue_ref_ty; }
    bool is_reference() const noexcept { return is_lvalue_ref() || is_rvalue_ref(); }
    bool is_member_ptr() const noexcept { return kind == type_kind_t::member_ptr_ty; }
    bool is_member_func_ptr() const noexcept { return is_member_ptr() && mptr.member != nullptr && mptr.member->is_func(); }
    bool is_member_data_ptr() const noexcept { return is_member_ptr() && mptr.member != nullptr && !mptr.member->is_func(); }
    bool is_array() const noexcept { return kind == type_kind_t::array_ty; }
    bool is_vector() const noexcept { return kind == type_kind_t::vector_ty; }
    bool is_func() const noexcept { return kind == type_kind_t::func_ty; }
    bool is_record() const noexcept { return kind == type_kind_t::record_ty; }
    bool is_enum() const noexcept { return kind == type_kind_t::enum_ty; }
    bool is_scoped_enum() const noexcept { return is_enum() && enm != nullptr && enm->is_scoped; }
    bool is_complete() const noexcept { return (flags & tyf_complete) != 0; }
    bool is_const() const noexcept { return (quals & qual_const) != 0; }
    bool is_volatile() const noexcept { return (quals & qual_volatile) != 0; }

    type_t* non_ref() noexcept { return is_reference() ? pointee : this; }
    const type_t* non_ref() const noexcept { return is_reference() ? pointee : this; }

    bool is_integer() const noexcept {
        return (kind >= type_kind_t::bool_ty && kind <= type_kind_t::uint128_ty)
            || kind == type_kind_t::enum_ty;
    }
    bool is_signed() const noexcept {
        switch (kind) {
        case type_kind_t::schar_ty:
        case type_kind_t::short_ty:
        case type_kind_t::int_ty:
        case type_kind_t::long_ty:
        case type_kind_t::llong_ty:
        case type_kind_t::int128_ty:
            return true;
        case type_kind_t::enum_ty:
            return (enm != nullptr && enm->underlying != nullptr) ? enm->underlying->is_signed() : true;
        default:
            return false;
        }
    }
    bool is_floating() const noexcept {
        return kind >= type_kind_t::float_ty && kind <= type_kind_t::float128_ty;
    }
    bool is_arithmetic() const noexcept {
        return (is_integer() && !is_scoped_enum()) || is_floating();
    }
    bool is_scalar() const noexcept {
        return is_arithmetic() || is_pointer() || is_nullptr() || is_member_ptr() || is_enum();
    }
    bool is_void_ptr() const noexcept {
        return is_pointer() && pointee != nullptr && pointee->is_void();
    }
    bool is_func_ptr() const noexcept {
        return is_pointer() && pointee != nullptr && pointee->is_func();
    }
    int integer_rank() const noexcept {
        static constexpr u8 ranks[32] = {
            0, 0, // error_ty, void_ty
            1,    // bool_ty
            2, 2, 2, // char, schar, uchar
            4,    // wchar
            2,    // char8
            3,    // char16
            4,    // char32
            3, 3, // short, ushort
            4, 4, // int, uint
            5, 5, // long, ulong
            6, 6, // llong, ullong
            7, 7, // int128, uint128
            0, 0, 0, 0, // floats
            0, 0, 0, 0, 0, 0, 0, 0,
        };
        if (kind == type_kind_t::enum_ty)
            return 4;
        u8 idx = static_cast<u8>(kind);
        return idx < 32u ? static_cast<int>(ranks[idx]) : 0;
    }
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
    type_t* wchar_ty() const noexcept { return m_wchar; }
    type_t* char8_ty() const noexcept { return m_char8; }
    type_t* char16_ty() const noexcept { return m_char16; }
    type_t* char32_ty() const noexcept { return m_char32; }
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
    type_t* nullptr_ty() const noexcept { return m_nullptr; }
    type_t* auto_ty() const noexcept { return m_auto; }
    type_t* decltype_auto_ty() const noexcept { return m_decltype_auto; }
    type_t* va_list_ty() const noexcept { return m_va_list; }
    type_t* size_ty() const noexcept { return m_ulong; }
    type_t* ptrdiff_ty() const noexcept { return m_long; }

    type_t* qual_of(type_t* base, u8 add_quals);
    type_t* unqual(type_t* ty) const noexcept { return ty != nullptr ? ty->unq : nullptr; }
    type_t* ptr_of(type_t* pointee);
    type_t* lref_of(type_t* referent);
    type_t* rref_of(type_t* referent);
    type_t* member_ptr_of(record_decl_t* cls, type_t* member_ty);
    type_t* array_of(type_t* elem, u64 count, bool has_size, bool is_vla = false);
    type_t* vector_of(type_t* elem, u32 count, bool is_neon = false);
    type_t* func_of(type_t* ret, std::span<type_t* const> params,
                    bool is_variadic, bool is_knr = false, u16 extra_flags = tyf_none);

    record_decl_t* make_record(sym_id_t name, bool is_union, span_t span, bool is_class = false);
    enum_decl_t*   make_enum(sym_id_t name, span_t span, bool is_scoped = false, type_t* underlying = nullptr);

    void           layout_record(record_decl_t* rec, std::span<const field_t> fields, u32 min_align = 1u);
    void           layout_cxx_class(record_decl_t*               rec,
                                    std::span<const base_spec_t> bases,
                                    std::span<const field_t>     fields,
                                    u32                          min_align = 1u);
    void           build_vtable_layout(record_decl_t* rec);
    void           build_method_index(record_decl_t* rec);
    void           rebuild_bloom_filters(record_decl_t* rec) noexcept;
    void           sync_record_quals(record_decl_t* rec) noexcept;

    field_lookup_t lookup_field(record_decl_t* rec, sym_id_t name);
    void           lookup_methods(record_decl_t* rec, sym_id_t name, std::vector<decl_t*>& out);
    base_path_t    find_base_path(const record_decl_t* derived, const record_decl_t* base) const noexcept;
    bool           is_derived_from(const record_decl_t* derived, const record_decl_t* base) const noexcept;

    type_t* decay(type_t* ty);
    type_t* integer_promote(type_t* ty);
    type_t* usual_arithmetic(type_t* a, type_t* b);

    bool same_type(const type_t* a, const type_t* b, bool ignore_top_quals = false) const noexcept;
    bool is_compatible_ptr(const type_t* dst, const type_t* src) const noexcept;
    bool char_is_signed() const noexcept { return m_char_signed; }
    u64  persist_epoch() const noexcept { return m_persist_epoch; }
    void mount_frozen_types(const type_system_t& snap_ts);
    void mark_all_frozen_types() noexcept;
    void mark_frozen_type(type_t* t) noexcept;
    void prebuild_record_indices(record_decl_t* rec);

    bool has_frozen_rec_defs() const noexcept {
        return !m_frozen_rec_defs.empty() || !m_frozen_enum_defs.empty();
    }

    void bind_frozen_record_def(const record_decl_t* frozen_inc, record_decl_t* mut_def) {
        if (frozen_inc != nullptr && mut_def != nullptr) {
            mut_def->frozen_orig          = frozen_inc;
            m_frozen_rec_defs[frozen_inc] = mut_def;
        }
    }

    void unbind_frozen_record_def(const record_decl_t* frozen_inc, const record_decl_t* mut_def) {
        if (frozen_inc == nullptr || m_frozen_rec_defs.empty())
            return;
        auto it = m_frozen_rec_defs.find(frozen_inc);
        if (it != m_frozen_rec_defs.end() && it->second == mut_def)
            m_frozen_rec_defs.erase(it);
    }

    void bind_frozen_enum_def(const enum_decl_t* frozen_inc, enum_decl_t* mut_def) {
        if (frozen_inc != nullptr && mut_def != nullptr) {
            mut_def->frozen_orig           = frozen_inc;
            m_frozen_enum_defs[frozen_inc] = mut_def;
        }
    }

    record_decl_t* resolve_record(record_decl_t* rec) const noexcept {
        if (rec == nullptr || !rec->is_frozen || rec->is_complete || m_frozen_rec_defs.empty())
            return rec;
        auto it = m_frozen_rec_defs.find(rec);
        return it != m_frozen_rec_defs.end() ? it->second : rec;
    }

    const record_decl_t* resolve_record(const record_decl_t* rec) const noexcept {
        if (rec == nullptr || !rec->is_frozen || rec->is_complete || m_frozen_rec_defs.empty())
            return rec;
        auto it = m_frozen_rec_defs.find(rec);
        return it != m_frozen_rec_defs.end() ? it->second : rec;
    }

    enum_decl_t* resolve_enum(enum_decl_t* enm) const noexcept {
        if (enm == nullptr || !enm->is_frozen || enm->is_complete || m_frozen_enum_defs.empty())
            return enm;
        auto it = m_frozen_enum_defs.find(enm);
        return it != m_frozen_enum_defs.end() ? it->second : enm;
    }

    const enum_decl_t* resolve_enum(const enum_decl_t* enm) const noexcept {
        if (enm == nullptr || !enm->is_frozen || enm->is_complete || m_frozen_enum_defs.empty())
            return enm;
        auto it = m_frozen_enum_defs.find(enm);
        return it != m_frozen_enum_defs.end() ? it->second : enm;
    }

    type_t* resolve_type(type_t* ty) {
        if (ty == nullptr || (m_frozen_rec_defs.empty() && m_frozen_enum_defs.empty()))
            return ty;
        if (ty->is_record() && ty->record != nullptr && ty->record->is_frozen && !ty->record->is_complete) {
            auto it = m_frozen_rec_defs.find(ty->record);
            if (it != m_frozen_rec_defs.end() && it->second != nullptr && it->second->self_type != nullptr)
                return ty->quals != qual_none ? qual_of(it->second->self_type, ty->quals) : it->second->self_type;
        } else if (ty->is_enum() && ty->enm != nullptr && ty->enm->is_frozen && !ty->enm->is_complete) {
            auto it = m_frozen_enum_defs.find(ty->enm);
            if (it != m_frozen_enum_defs.end() && it->second != nullptr && it->second->self_type != nullptr)
                return ty->quals != qual_none ? qual_of(it->second->self_type, ty->quals) : it->second->self_type;
        }
        return ty;
    }

    const type_t* resolve_type_unqual(const type_t* ty) const noexcept {
        if (ty == nullptr || (m_frozen_rec_defs.empty() && m_frozen_enum_defs.empty()))
            return ty;
        if (ty->is_record() && ty->record != nullptr && ty->record->is_frozen && !ty->record->is_complete) {
            auto it = m_frozen_rec_defs.find(ty->record);
            if (it != m_frozen_rec_defs.end() && it->second != nullptr && it->second->self_type != nullptr)
                return it->second->self_type;
        } else if (ty->is_enum() && ty->enm != nullptr && ty->enm->is_frozen && !ty->enm->is_complete) {
            auto it = m_frozen_enum_defs.find(ty->enm);
            if (it != m_frozen_enum_defs.end() && it->second != nullptr && it->second->self_type != nullptr)
                return it->second->self_type;
        }
        return ty;
    }

private:
    type_t* make_builtin(type_kind_t k, u64 size, u32 align);
    void    build_field_hash(record_decl_t* rec);

    arena_t& m_arena;
    bool     m_char_signed   = false;
    u32      m_next_anon_id  = 1u;
    u64      m_persist_epoch = 0u;
    struct func_slot_t {
        u64     hash = 0u;
        type_t* ty   = nullptr;
    };

    std::vector<func_slot_t> m_func_table;
    std::size_t          m_func_count = 0u;
    std::vector<type_t*> m_array_table;
    std::size_t          m_array_count = 0u;
    std::vector<type_t*> m_vector_table;
    std::unordered_map<const type_t*, type_t*> m_frozen_ptr_overlay;
    std::unordered_map<const type_t*, type_t*> m_frozen_lref_overlay;
    std::unordered_map<const type_t*, type_t*> m_frozen_rref_overlay;
    std::unordered_map<const type_t*, type_t*> m_frozen_qual_overlay;
    std::unordered_map<const record_decl_t*, record_decl_t*> m_frozen_rec_defs;
    std::unordered_map<const enum_decl_t*, enum_decl_t*>     m_frozen_enum_defs;

    type_t* m_error    = nullptr;
    type_t* m_void     = nullptr;
    type_t* m_bool     = nullptr;
    type_t* m_char     = nullptr;
    type_t* m_schar    = nullptr;
    type_t* m_uchar    = nullptr;
    type_t* m_wchar    = nullptr;
    type_t* m_char8    = nullptr;
    type_t* m_char16   = nullptr;
    type_t* m_char32   = nullptr;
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
    type_t* m_nullptr  = nullptr;
    type_t* m_auto          = nullptr;
    type_t* m_decltype_auto = nullptr;
    type_t* m_va_list  = nullptr;
};

} // namespace xf
