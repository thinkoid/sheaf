#include "xf/front/sema.hh"
#include "xf/front/parser.hh"

#include <cassert>
#include <cstring>
#include <string>

#include "xf/front/constexpr.hh"

namespace xf {

sema_t::sema_t(tu_t&          tu,
               interner_t&    interner,
               diag_engine_t& diag,
               undo_log_t&    undo)
    : m_tu(tu),
      m_interner(interner),
      m_diag(diag),
      m_undo(undo) {
    m_current_ns = m_tu.global_ns;
    m_scope_head_inline[0] = nullptr; // file scope (depth 0)
    m_using_ns_scopes.emplace_back();
    std::size_t init_syms = std::max<std::size_t>(interner.size() + 64u, 4096u);
    m_ord_head.ensure(init_syms, m_tu.sema_arena);
    m_tag_head.ensure(init_syms, m_tu.sema_arena);

    // Cache C11/C23/C++23/GNU extension symbol IDs once per TU instead of per sub-parser.
    m_parser_syms.s_Bool               = m_interner.intern("_Bool");
    m_parser_syms.s_Alignas            = m_interner.intern("_Alignas");
    m_parser_syms.s_Alignof            = m_interner.intern("_Alignof");
    m_parser_syms.s___alignof          = m_interner.intern("__alignof");
    m_parser_syms.s___alignof__        = m_interner.intern("__alignof__");
    m_parser_syms.s_Static_assert      = m_interner.intern("_Static_assert");
    m_parser_syms.s_Thread_local       = m_interner.intern("_Thread_local");
    m_parser_syms.s_Noreturn           = m_interner.intern("_Noreturn");
    m_parser_syms.s_Atomic             = m_interner.intern("_Atomic");
    m_parser_syms.s_Generic            = m_interner.intern("_Generic");
    m_parser_syms.s_Complex            = m_interner.intern("_Complex");
    m_parser_syms.s_Float32            = m_interner.intern("_Float32");
    m_parser_syms.s_Float64            = m_interner.intern("_Float64");
    m_parser_syms.s_Float128           = m_interner.intern("_Float128");
    m_parser_syms.s_Float32x           = m_interner.intern("_Float32x");
    m_parser_syms.s_Float64x           = m_interner.intern("_Float64x");
    m_parser_syms.s_typeof             = m_interner.intern("typeof");
    m_parser_syms.s___typeof           = m_interner.intern("__typeof");
    m_parser_syms.s___typeof__         = m_interner.intern("__typeof__");
    m_parser_syms.s___extension__      = m_interner.intern("__extension__");
    m_parser_syms.s___attribute        = m_interner.intern("__attribute");
    m_parser_syms.s___attribute__      = m_interner.intern("__attribute__");
    m_parser_syms.s___restrict         = m_interner.intern("__restrict");
    m_parser_syms.s___restrict__       = m_interner.intern("__restrict__");
    m_parser_syms.s___inline           = m_interner.intern("__inline");
    m_parser_syms.s___inline__         = m_interner.intern("__inline__");
    m_parser_syms.s___const            = m_interner.intern("__const");
    m_parser_syms.s___const__          = m_interner.intern("__const__");
    m_parser_syms.s___volatile         = m_interner.intern("__volatile");
    m_parser_syms.s___volatile__       = m_interner.intern("__volatile__");
    m_parser_syms.s___signed           = m_interner.intern("__signed");
    m_parser_syms.s___signed__         = m_interner.intern("__signed__");
    m_parser_syms.s___asm              = m_interner.intern("__asm");
    m_parser_syms.s___asm__            = m_interner.intern("__asm__");
    m_parser_syms.s___int128           = m_interner.intern("__int128");
    m_parser_syms.s___int128_t         = m_interner.intern("__int128_t");
    m_parser_syms.s___uint128_t        = m_interner.intern("__uint128_t");
    m_parser_syms.s___builtin_va_list  = m_interner.intern("__builtin_va_list");
    m_parser_syms.s___builtin_va_arg   = m_interner.intern("__builtin_va_arg");
    m_parser_syms.s___builtin_offsetof = m_interner.intern("__builtin_offsetof");
    m_parser_syms.s___builtin_bit_cast = m_interner.intern("__builtin_bit_cast");
    m_parser_syms.s___make_integer_seq = m_interner.intern("__make_integer_seq");
    m_parser_syms.s_packed             = m_interner.intern("packed");
    m_parser_syms.s___packed__         = m_interner.intern("__packed__");
    m_parser_syms.s_aligned            = m_interner.intern("aligned");
    m_parser_syms.s___aligned__        = m_interner.intern("__aligned__");
    m_parser_syms.s_vector_size        = m_interner.intern("vector_size");
    m_parser_syms.s___vector_size__    = m_interner.intern("__vector_size__");
    m_parser_syms.s_neon_vector_type   = m_interner.intern("neon_vector_type");
    m_parser_syms.s___neon_vector_type__ = m_interner.intern("__neon_vector_type__");
    m_parser_syms.s_override           = m_interner.intern("override");
    m_parser_syms.s_final              = m_interner.intern("final");
    m_parser_syms.s_std                = m_interner.intern("std");
    m_parser_syms.s_type               = m_interner.intern("type");
    m_parser_syms.s_integral_constant  = m_interner.intern("integral_constant");
    m_parser_syms.s_value              = m_interner.intern("value");
    m_parser_syms.s___this             = m_interner.intern("__this");
    m_parser_syms.s_operator_conv      = m_interner.intern("operator_conv");
    m_parser_syms.s_operator_call      = m_interner.intern("operator()");
    m_parser_syms.s_operator_sub       = m_interner.intern("operator[]");
    m_parser_syms.s_operator_arrow     = m_interner.intern("operator->");

    // Precompute single-load specifier bitmask table for parser_t hot paths.
    {
        auto add_kwf = [this](sym_id_t s, u8 f) {
            if (s == sym_invalid)
                return;
            if (s >= m_kw_flags.size())
                m_kw_flags.resize(static_cast<std::size_t>(s) + 1u, 0u);
            m_kw_flags[s] |= f;
        };

        auto add_kwf_list = [&](std::initializer_list<sym_id_t> syms, u8 f) {
            for (sym_id_t s : syms)
                add_kwf(s, f);
        };

        add_kwf_list({sym_kw_const, m_parser_syms.s___const, m_parser_syms.s___const__,
                      sym_kw_volatile, m_parser_syms.s___volatile, m_parser_syms.s___volatile__,
                      sym_kw_restrict, m_parser_syms.s___restrict, m_parser_syms.s___restrict__,
                      m_parser_syms.s_Atomic}, kwf_qual);

        add_kwf_list({sym_kw_typedef, sym_kw_extern, sym_kw_static, sym_kw_register,
                      sym_kw_inline, m_parser_syms.s___inline, m_parser_syms.s___inline__,
                      sym_kw_thread_local, m_parser_syms.s_Thread_local, m_parser_syms.s_Noreturn}, kwf_storage);
        if (!m_tu.cpp_mode) {
            add_kwf(sym_kw_auto, kwf_storage);
        } else {
            add_kwf_list({sym_kw_mutable, sym_kw_virtual, sym_kw_explicit, sym_kw_friend,
                          sym_kw_constexpr, sym_kw_consteval, sym_kw_constinit}, kwf_storage);
        }

        add_kwf_list({sym_kw_void, sym_kw_char, sym_kw_short, sym_kw_int, sym_kw_long,
                      sym_kw_signed, m_parser_syms.s___signed, m_parser_syms.s___signed__,
                      sym_kw_unsigned, sym_kw_float, sym_kw_double, sym_kw_bool,
                      m_parser_syms.s_Bool, sym_kw_struct, sym_kw_union, sym_kw_enum,
                      m_parser_syms.s_Float32, m_parser_syms.s_Float64, m_parser_syms.s_Float128,
                      m_parser_syms.s_Float32x, m_parser_syms.s_Float64x, m_parser_syms.s___int128,
                      m_parser_syms.s___int128_t, m_parser_syms.s___uint128_t,
                      m_parser_syms.s___builtin_va_list, m_parser_syms.s_typeof,
                      m_parser_syms.s___typeof, m_parser_syms.s___typeof__, m_parser_syms.s_Complex}, kwf_type_spec);
        if (m_tu.cpp_mode) {
            add_kwf_list({sym_kw_class, sym_kw_auto, sym_kw_decltype, sym_kw_typename,
                          sym_kw_wchar_t, sym_kw_char8_t, sym_kw_char16_t, sym_kw_char32_t}, kwf_type_spec);
        }

        add_kwf_list({m_parser_syms.s___extension__, m_parser_syms.s___attribute,
                      m_parser_syms.s___attribute__, sym_kw_alignas, m_parser_syms.s_Alignas,
                      sym_kw_static_assert, m_parser_syms.s_Static_assert}, kwf_decl_extra);
    }

    if (m_tu.cpp_mode) {
        init_builtin_sym_tables(m_interner, m_builtin_trait, m_builtin_xform);

        auto add_std_fast = [this](std::string_view name, std_fast_kind_t k) {
            sym_id_t s = m_interner.intern(name);
            if (s >= m_std_fast_kinds.size())
                m_std_fast_kinds.resize(static_cast<std::size_t>(s) + 1u, 0u);
            m_std_fast_kinds[s] = static_cast<u8>(k);
        };

        add_std_fast("enable_if_t", std_fast_kind_t::alias_enable_if_t);
        add_std_fast("__enable_if_t", std_fast_kind_t::alias_enable_if_t);
        add_std_fast("_EnableIf", std_fast_kind_t::alias_enable_if_t);
        add_std_fast("conditional_t", std_fast_kind_t::alias_conditional_t);
        add_std_fast("__conditional_t", std_fast_kind_t::alias_conditional_t);
        add_std_fast("_If", std_fast_kind_t::alias_conditional_t);
        add_std_fast("remove_cv_t", std_fast_kind_t::alias_remove_cv_t);
        add_std_fast("__remove_cv_t", std_fast_kind_t::alias_remove_cv_t);
        add_std_fast("remove_const_t", std_fast_kind_t::alias_remove_const_t);
        add_std_fast("__remove_const_t", std_fast_kind_t::alias_remove_const_t);
        add_std_fast("remove_volatile_t", std_fast_kind_t::alias_remove_volatile_t);
        add_std_fast("__remove_volatile_t", std_fast_kind_t::alias_remove_volatile_t);
        add_std_fast("remove_reference_t", std_fast_kind_t::alias_remove_reference_t);
        add_std_fast("__libcpp_remove_reference_t", std_fast_kind_t::alias_remove_reference_t);
        add_std_fast("remove_cvref_t", std_fast_kind_t::alias_remove_cvref_t);
        add_std_fast("__remove_cvref_t", std_fast_kind_t::alias_remove_cvref_t);
        add_std_fast("decay_t", std_fast_kind_t::alias_decay_t);
        add_std_fast("__decay_t", std_fast_kind_t::alias_decay_t);
        add_std_fast("add_lvalue_reference_t", std_fast_kind_t::alias_add_lvalue_ref_t);
        add_std_fast("__add_lvalue_reference_t", std_fast_kind_t::alias_add_lvalue_ref_t);
        add_std_fast("add_rvalue_reference_t", std_fast_kind_t::alias_add_rvalue_ref_t);
        add_std_fast("__add_rvalue_reference_t", std_fast_kind_t::alias_add_rvalue_ref_t);
        add_std_fast("add_pointer_t", std_fast_kind_t::alias_add_pointer_t);
        add_std_fast("__add_pointer_t", std_fast_kind_t::alias_add_pointer_t);
        add_std_fast("add_const_t", std_fast_kind_t::alias_add_const_t);
        add_std_fast("add_volatile_t", std_fast_kind_t::alias_add_volatile_t);
        add_std_fast("add_cv_t", std_fast_kind_t::alias_add_cv_t);
        add_std_fast("remove_pointer_t", std_fast_kind_t::alias_remove_pointer_t);
        add_std_fast("__remove_pointer_t", std_fast_kind_t::alias_remove_pointer_t);
        add_std_fast("remove_extent_t", std_fast_kind_t::alias_remove_extent_t);
        add_std_fast("__remove_extent_t", std_fast_kind_t::alias_remove_extent_t);
        add_std_fast("remove_all_extents_t", std_fast_kind_t::alias_remove_all_extents_t);
        add_std_fast("__remove_all_extents_t", std_fast_kind_t::alias_remove_all_extents_t);
        add_std_fast("underlying_type_t", std_fast_kind_t::alias_underlying_type_t);
        add_std_fast("make_signed_t", std_fast_kind_t::alias_make_signed_t);
        add_std_fast("make_unsigned_t", std_fast_kind_t::alias_make_unsigned_t);
        add_std_fast("type_identity_t", std_fast_kind_t::alias_type_identity_t);
        add_std_fast("__type_identity_t", std_fast_kind_t::alias_type_identity_t);
        add_std_fast("void_t", std_fast_kind_t::alias_void_t);
        add_std_fast("__void_t", std_fast_kind_t::alias_void_t);
        add_std_fast("_BoolConstant", std_fast_kind_t::alias_bool_constant);
        add_std_fast("_IsSame", std_fast_kind_t::alias_is_same);
        add_std_fast("_IsNotSame", std_fast_kind_t::alias_is_not_same);
        add_std_fast("_And", std_fast_kind_t::alias_and);
        add_std_fast("_Or", std_fast_kind_t::alias_or);

        add_std_fast("enable_if", std_fast_kind_t::cls_enable_if);
        add_std_fast("conditional", std_fast_kind_t::cls_conditional);
        add_std_fast("remove_cv", std_fast_kind_t::cls_remove_cv);
        add_std_fast("remove_const", std_fast_kind_t::cls_remove_const);
        add_std_fast("remove_volatile", std_fast_kind_t::cls_remove_volatile);
        add_std_fast("remove_reference", std_fast_kind_t::cls_remove_reference);
        add_std_fast("remove_cvref", std_fast_kind_t::cls_remove_cvref);
        add_std_fast("decay", std_fast_kind_t::cls_decay);
        add_std_fast("add_lvalue_reference", std_fast_kind_t::cls_add_lvalue_ref);
        add_std_fast("add_rvalue_reference", std_fast_kind_t::cls_add_rvalue_ref);
        add_std_fast("add_pointer", std_fast_kind_t::cls_add_pointer);
        add_std_fast("add_const", std_fast_kind_t::cls_add_const);
        add_std_fast("add_volatile", std_fast_kind_t::cls_add_volatile);
        add_std_fast("add_cv", std_fast_kind_t::cls_add_cv);
        add_std_fast("remove_pointer", std_fast_kind_t::cls_remove_pointer);
        add_std_fast("remove_extent", std_fast_kind_t::cls_remove_extent);
        add_std_fast("remove_all_extents", std_fast_kind_t::cls_remove_all_extents);
        add_std_fast("underlying_type", std_fast_kind_t::cls_underlying_type);
        add_std_fast("make_signed", std_fast_kind_t::cls_make_signed);
        add_std_fast("make_unsigned", std_fast_kind_t::cls_make_unsigned);
        add_std_fast("type_identity", std_fast_kind_t::cls_type_identity);
        add_std_fast("__type_identity", std_fast_kind_t::cls_type_identity);

        add_std_fast("is_same", std_fast_kind_t::cls_is_same);
        add_std_fast("is_const", std_fast_kind_t::cls_is_const);
        add_std_fast("is_volatile", std_fast_kind_t::cls_is_volatile);
        add_std_fast("is_reference", std_fast_kind_t::cls_is_reference);
        add_std_fast("is_lvalue_reference", std_fast_kind_t::cls_is_lvalue_ref);
        add_std_fast("is_rvalue_reference", std_fast_kind_t::cls_is_rvalue_ref);
        add_std_fast("is_pointer", std_fast_kind_t::cls_is_pointer);
        add_std_fast("is_void", std_fast_kind_t::cls_is_void);
        add_std_fast("is_null_pointer", std_fast_kind_t::cls_is_null_pointer);
        add_std_fast("is_integral", std_fast_kind_t::cls_is_integral);
        add_std_fast("is_floating_point", std_fast_kind_t::cls_is_floating_point);
        add_std_fast("is_arithmetic", std_fast_kind_t::cls_is_arithmetic);
        add_std_fast("is_array", std_fast_kind_t::cls_is_array);
        add_std_fast("is_bounded_array", std_fast_kind_t::cls_is_bounded_array);
        add_std_fast("is_unbounded_array", std_fast_kind_t::cls_is_unbounded_array);
        add_std_fast("is_function", std_fast_kind_t::cls_is_function);
        add_std_fast("is_class", std_fast_kind_t::cls_is_class);
        add_std_fast("is_enum", std_fast_kind_t::cls_is_enum);
        add_std_fast("is_scoped_enum", std_fast_kind_t::cls_is_scoped_enum);
        add_std_fast("is_union", std_fast_kind_t::cls_is_union);
        add_std_fast("is_scalar", std_fast_kind_t::cls_is_scalar);
        add_std_fast("is_object", std_fast_kind_t::cls_is_object);
        add_std_fast("is_fundamental", std_fast_kind_t::cls_is_fundamental);
        add_std_fast("is_compound", std_fast_kind_t::cls_is_compound);
        add_std_fast("is_member_pointer", std_fast_kind_t::cls_is_member_pointer);
        add_std_fast("is_member_function_pointer", std_fast_kind_t::cls_is_member_function_pointer);
        add_std_fast("is_member_object_pointer", std_fast_kind_t::cls_is_member_object_pointer);
        add_std_fast("is_signed", std_fast_kind_t::cls_is_signed);
        add_std_fast("is_unsigned", std_fast_kind_t::cls_is_unsigned);
        add_std_fast("is_empty", std_fast_kind_t::cls_is_empty);
        add_std_fast("is_final", std_fast_kind_t::cls_is_final);
        add_std_fast("is_abstract", std_fast_kind_t::cls_is_abstract);
        add_std_fast("is_polymorphic", std_fast_kind_t::cls_is_polymorphic);
        add_std_fast("is_trivial", std_fast_kind_t::cls_is_trivial);
        add_std_fast("is_standard_layout", std_fast_kind_t::cls_is_standard_layout);
        add_std_fast("is_aggregate", std_fast_kind_t::cls_is_aggregate);
        add_std_fast("is_trivially_copyable", std_fast_kind_t::cls_is_trivially_copyable);
        add_std_fast("is_destructible", std_fast_kind_t::cls_is_destructible);
        add_std_fast("is_trivially_destructible", std_fast_kind_t::cls_is_trivially_destructible);
        add_std_fast("is_nothrow_destructible", std_fast_kind_t::cls_is_nothrow_destructible);
        add_std_fast("has_virtual_destructor", std_fast_kind_t::cls_has_virtual_destructor);
        add_std_fast("is_base_of", std_fast_kind_t::cls_is_base_of);
        add_std_fast("is_convertible", std_fast_kind_t::cls_is_convertible);
        add_std_fast("is_nothrow_convertible", std_fast_kind_t::cls_is_nothrow_convertible);
        add_std_fast("is_constructible", std_fast_kind_t::cls_is_constructible);
        add_std_fast("is_trivially_constructible", std_fast_kind_t::cls_is_trivially_constructible);
        add_std_fast("is_nothrow_constructible", std_fast_kind_t::cls_is_nothrow_constructible);
        add_std_fast("is_default_constructible", std_fast_kind_t::cls_is_default_constructible);
        add_std_fast("is_trivially_default_constructible", std_fast_kind_t::cls_is_trivially_default_constructible);
        add_std_fast("is_nothrow_default_constructible", std_fast_kind_t::cls_is_nothrow_default_constructible);
        add_std_fast("is_copy_constructible", std_fast_kind_t::cls_is_copy_constructible);
        add_std_fast("is_trivially_copy_constructible", std_fast_kind_t::cls_is_trivially_copy_constructible);
        add_std_fast("is_nothrow_copy_constructible", std_fast_kind_t::cls_is_nothrow_copy_constructible);
        add_std_fast("is_move_constructible", std_fast_kind_t::cls_is_move_constructible);
        add_std_fast("is_trivially_move_constructible", std_fast_kind_t::cls_is_trivially_move_constructible);
        add_std_fast("is_nothrow_move_constructible", std_fast_kind_t::cls_is_nothrow_move_constructible);
        add_std_fast("is_assignable", std_fast_kind_t::cls_is_assignable);
        add_std_fast("is_trivially_assignable", std_fast_kind_t::cls_is_trivially_assignable);
        add_std_fast("is_nothrow_assignable", std_fast_kind_t::cls_is_nothrow_assignable);
        add_std_fast("is_copy_assignable", std_fast_kind_t::cls_is_copy_assignable);
        add_std_fast("is_trivially_copy_assignable", std_fast_kind_t::cls_is_trivially_copy_assignable);
        add_std_fast("is_nothrow_copy_assignable", std_fast_kind_t::cls_is_nothrow_copy_assignable);
        add_std_fast("is_move_assignable", std_fast_kind_t::cls_is_move_assignable);
        add_std_fast("is_trivially_move_assignable", std_fast_kind_t::cls_is_trivially_move_assignable);
        add_std_fast("is_nothrow_move_assignable", std_fast_kind_t::cls_is_nothrow_move_assignable);
        add_std_fast("__all", std_fast_kind_t::cls_all_bools);
        add_std_fast("_Not", std_fast_kind_t::cls_not);
        add_std_fast("negation", std_fast_kind_t::cls_not);

        add_std_fast("is_same_v", std_fast_kind_t::var_is_same_v);
        add_std_fast("is_const_v", std_fast_kind_t::var_is_const_v);
        add_std_fast("is_volatile_v", std_fast_kind_t::var_is_volatile_v);
        add_std_fast("is_reference_v", std_fast_kind_t::var_is_reference_v);
        add_std_fast("is_lvalue_reference_v", std_fast_kind_t::var_is_lvalue_ref_v);
        add_std_fast("is_rvalue_reference_v", std_fast_kind_t::var_is_rvalue_ref_v);
        add_std_fast("is_pointer_v", std_fast_kind_t::var_is_pointer_v);
        add_std_fast("is_void_v", std_fast_kind_t::var_is_void_v);
        add_std_fast("is_null_pointer_v", std_fast_kind_t::var_is_null_pointer_v);
        add_std_fast("is_integral_v", std_fast_kind_t::var_is_integral_v);
        add_std_fast("is_floating_point_v", std_fast_kind_t::var_is_floating_point_v);
        add_std_fast("is_arithmetic_v", std_fast_kind_t::var_is_arithmetic_v);
        add_std_fast("is_array_v", std_fast_kind_t::var_is_array_v);
        add_std_fast("is_bounded_array_v", std_fast_kind_t::var_is_bounded_array_v);
        add_std_fast("is_unbounded_array_v", std_fast_kind_t::var_is_unbounded_array_v);
        add_std_fast("is_function_v", std_fast_kind_t::var_is_function_v);
        add_std_fast("is_class_v", std_fast_kind_t::var_is_class_v);
        add_std_fast("is_enum_v", std_fast_kind_t::var_is_enum_v);
        add_std_fast("is_scoped_enum_v", std_fast_kind_t::var_is_scoped_enum_v);
        add_std_fast("is_union_v", std_fast_kind_t::var_is_union_v);
        add_std_fast("is_scalar_v", std_fast_kind_t::var_is_scalar_v);
        add_std_fast("is_object_v", std_fast_kind_t::var_is_object_v);
        add_std_fast("is_fundamental_v", std_fast_kind_t::var_is_fundamental_v);
        add_std_fast("is_compound_v", std_fast_kind_t::var_is_compound_v);
        add_std_fast("is_member_pointer_v", std_fast_kind_t::var_is_member_pointer_v);
        add_std_fast("is_member_function_pointer_v", std_fast_kind_t::var_is_member_function_pointer_v);
        add_std_fast("is_member_object_pointer_v", std_fast_kind_t::var_is_member_object_pointer_v);
        add_std_fast("is_signed_v", std_fast_kind_t::var_is_signed_v);
        add_std_fast("is_unsigned_v", std_fast_kind_t::var_is_unsigned_v);
        add_std_fast("is_empty_v", std_fast_kind_t::var_is_empty_v);
        add_std_fast("is_final_v", std_fast_kind_t::var_is_final_v);
        add_std_fast("is_abstract_v", std_fast_kind_t::var_is_abstract_v);
        add_std_fast("is_polymorphic_v", std_fast_kind_t::var_is_polymorphic_v);
        add_std_fast("is_trivial_v", std_fast_kind_t::var_is_trivial_v);
        add_std_fast("is_standard_layout_v", std_fast_kind_t::var_is_standard_layout_v);
        add_std_fast("is_aggregate_v", std_fast_kind_t::var_is_aggregate_v);
        add_std_fast("is_trivially_copyable_v", std_fast_kind_t::var_is_trivially_copyable_v);
        add_std_fast("is_destructible_v", std_fast_kind_t::var_is_destructible_v);
        add_std_fast("is_trivially_destructible_v", std_fast_kind_t::var_is_trivially_destructible_v);
        add_std_fast("is_nothrow_destructible_v", std_fast_kind_t::var_is_nothrow_destructible_v);
        add_std_fast("has_virtual_destructor_v", std_fast_kind_t::var_has_virtual_destructor_v);
        add_std_fast("is_base_of_v", std_fast_kind_t::var_is_base_of_v);
        add_std_fast("is_convertible_v", std_fast_kind_t::var_is_convertible_v);
        add_std_fast("is_nothrow_convertible_v", std_fast_kind_t::var_is_nothrow_convertible_v);
        add_std_fast("is_constructible_v", std_fast_kind_t::var_is_constructible_v);
        add_std_fast("is_trivially_constructible_v", std_fast_kind_t::var_is_trivially_constructible_v);
        add_std_fast("is_nothrow_constructible_v", std_fast_kind_t::var_is_nothrow_constructible_v);
        add_std_fast("is_default_constructible_v", std_fast_kind_t::var_is_default_constructible_v);
        add_std_fast("is_trivially_default_constructible_v", std_fast_kind_t::var_is_trivially_default_constructible_v);
        add_std_fast("is_nothrow_default_constructible_v", std_fast_kind_t::var_is_nothrow_default_constructible_v);
        add_std_fast("is_copy_constructible_v", std_fast_kind_t::var_is_copy_constructible_v);
        add_std_fast("is_trivially_copy_constructible_v", std_fast_kind_t::var_is_trivially_copy_constructible_v);
        add_std_fast("is_nothrow_copy_constructible_v", std_fast_kind_t::var_is_nothrow_copy_constructible_v);
        add_std_fast("is_move_constructible_v", std_fast_kind_t::var_is_move_constructible_v);
        add_std_fast("is_trivially_move_constructible_v", std_fast_kind_t::var_is_trivially_move_constructible_v);
        add_std_fast("is_nothrow_move_constructible_v", std_fast_kind_t::var_is_nothrow_move_constructible_v);
        add_std_fast("is_assignable_v", std_fast_kind_t::var_is_assignable_v);
        add_std_fast("is_trivially_assignable_v", std_fast_kind_t::var_is_trivially_assignable_v);
        add_std_fast("is_nothrow_assignable_v", std_fast_kind_t::var_is_nothrow_assignable_v);
        add_std_fast("is_copy_assignable_v", std_fast_kind_t::var_is_copy_assignable_v);
        add_std_fast("is_trivially_copy_assignable_v", std_fast_kind_t::var_is_trivially_copy_assignable_v);
        add_std_fast("is_nothrow_copy_assignable_v", std_fast_kind_t::var_is_nothrow_copy_assignable_v);
        add_std_fast("is_move_assignable_v", std_fast_kind_t::var_is_move_assignable_v);
        add_std_fast("is_trivially_move_assignable_v", std_fast_kind_t::var_is_trivially_move_assignable_v);
        add_std_fast("is_nothrow_move_assignable_v", std_fast_kind_t::var_is_nothrow_move_assignable_v);
        add_std_fast("negation_v", std_fast_kind_t::var_negation_v);
        add_std_fast("conjunction_v", std_fast_kind_t::var_conjunction_v);
        add_std_fast("disjunction_v", std_fast_kind_t::var_disjunction_v);

        add_std_fast("same_as", std_fast_kind_t::concept_same_as);
        add_std_fast("__same_as_impl", std_fast_kind_t::concept_same_as);
        add_std_fast("integral", std_fast_kind_t::concept_integral);
        add_std_fast("signed_integral", std_fast_kind_t::concept_signed_integral);
        add_std_fast("unsigned_integral", std_fast_kind_t::concept_unsigned_integral);
        add_std_fast("floating_point", std_fast_kind_t::concept_floating_point);
    }

    // Predeclare core compiler builtins used by <stdarg.h>, <type_traits>, and host stdlib headers.
    auto add_builtin_fn = [this](std::string_view name, type_t* ret, bool is_ce = false) {
        sym_id_t s   = m_interner.intern(name);
        type_t*  fty = m_tu.types.func_of(ret, {}, true, true);
        decl_t*  d   = make_decl(decl_kind_t::func_decl, s, span_t{}, fty);
        d->storage   = sc_extern;
        if (is_ce)
            d->cxx_flags |= df_constexpr;
        declare_ordinary(d);
    };

    type_t* vptr = m_tu.types.ptr_of(m_tu.types.void_ty());
    add_builtin_fn("__builtin_va_start", m_tu.types.void_ty());
    add_builtin_fn("__builtin_c23_va_start", m_tu.types.void_ty());
    add_builtin_fn("__builtin_va_end", m_tu.types.void_ty());
    add_builtin_fn("__builtin_va_copy", m_tu.types.void_ty());
    add_builtin_fn("__builtin_expect", m_tu.types.long_ty(), true);
    add_builtin_fn("__builtin_unreachable", m_tu.types.void_ty());
    add_builtin_fn("__builtin_trap", m_tu.types.void_ty());
    add_builtin_fn("__builtin_assume", m_tu.types.void_ty(), true);
    add_builtin_fn("__builtin_alloca", vptr);
    add_builtin_fn("__builtin_memcpy", vptr);
    add_builtin_fn("__builtin_memmove", vptr);
    add_builtin_fn("__builtin_memset", vptr);
    add_builtin_fn("__builtin_memcmp", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_strlen", m_tu.types.size_ty(), true);
    add_builtin_fn("__builtin_strcmp", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_strncmp", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_clz", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_clzl", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_clzll", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_clzg", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_ctz", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_ctzl", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_ctzll", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_ctzg", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_popcount", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_popcountl", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_popcountll", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_popcountg", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_bswap16", m_tu.types.ushort_ty(), true);
    add_builtin_fn("__builtin_bswap32", m_tu.types.uint_ty(), true);
    add_builtin_fn("__builtin_bswap64", m_tu.types.ulong_ty(), true);
    add_builtin_fn("__builtin_is_constant_evaluated", m_tu.types.bool_ty(), true);
    add_builtin_fn("__builtin_constant_p", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_add_overflow", m_tu.types.bool_ty(), true);
    add_builtin_fn("__builtin_sub_overflow", m_tu.types.bool_ty(), true);
    add_builtin_fn("__builtin_mul_overflow", m_tu.types.bool_ty(), true);
    add_builtin_fn("__atomic_load_n", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_load", m_tu.types.void_ty());
    add_builtin_fn("__atomic_store_n", m_tu.types.void_ty());
    add_builtin_fn("__atomic_store", m_tu.types.void_ty());
    add_builtin_fn("__atomic_add_fetch", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_sub_fetch", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_and_fetch", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_or_fetch", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_xor_fetch", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_fetch_add", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_fetch_sub", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_fetch_and", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_fetch_or", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_fetch_xor", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_exchange_n", m_tu.types.llong_ty());
    add_builtin_fn("__atomic_exchange", m_tu.types.void_ty());
    add_builtin_fn("__atomic_compare_exchange_n", m_tu.types.bool_ty());
    add_builtin_fn("__atomic_compare_exchange", m_tu.types.bool_ty());
    add_builtin_fn("__atomic_thread_fence", m_tu.types.void_ty());
    add_builtin_fn("__atomic_signal_fence", m_tu.types.void_ty());
    add_builtin_fn("__atomic_always_lock_free", m_tu.types.bool_ty(), true);
    add_builtin_fn("__atomic_is_lock_free", m_tu.types.bool_ty());
    add_builtin_fn("__xf_neon_load64", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_load128", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_store", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_dup64", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_dup128", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_unary", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_bin", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_tern", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_shift", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_ext", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_combine", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_low", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_high", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_get_lane", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_set_lane", m_tu.types.void_ty());
    add_builtin_fn("__xf_neon_reduce", m_tu.types.void_ty());

    // Predeclare AArch64 NEON/SVE builtin vector types referenced by glibc <bits/math-vector.h>.
    auto add_opaque_vec_typedef = [this](std::string_view name) {
        sym_id_t       s   = m_interner.intern(name);
        record_decl_t* rec = m_tu.types.make_record(s, false, span_t{}, true);
        rec->size          = 16u;
        rec->align         = 16u;
        rec->is_complete   = true;
        rec->self_type->size  = 16u;
        rec->self_type->align = 16u;
        decl_t* td         = make_decl(decl_kind_t::typedef_decl, s, span_t{}, rec->self_type);
        td->storage        = sc_typedef;
        declare_ordinary(td);
    };
    add_opaque_vec_typedef("__Float32x4_t");
    add_opaque_vec_typedef("__Float64x2_t");
    add_opaque_vec_typedef("__SVFloat32_t");
    add_opaque_vec_typedef("__SVFloat64_t");
    add_opaque_vec_typedef("__SVBool_t");
    add_builtin_fn("__builtin_assume_aligned", vptr, true);
    add_builtin_fn("__builtin_prefetch", m_tu.types.void_ty());
    add_builtin_fn("__builtin_addressof", vptr, true);
    add_builtin_fn("__builtin_launder", vptr, true);
    add_builtin_fn("__builtin_huge_val", m_tu.types.double_ty(), true);
    add_builtin_fn("__builtin_huge_valf", m_tu.types.float_ty(), true);
    add_builtin_fn("__builtin_huge_vall", m_tu.types.ldouble_ty(), true);
    add_builtin_fn("__builtin_inf", m_tu.types.double_ty(), true);
    add_builtin_fn("__builtin_inff", m_tu.types.float_ty(), true);
    add_builtin_fn("__builtin_infl", m_tu.types.ldouble_ty(), true);
    add_builtin_fn("__builtin_nan", m_tu.types.double_ty(), true);
    add_builtin_fn("__builtin_nanf", m_tu.types.float_ty(), true);
    add_builtin_fn("__builtin_nanl", m_tu.types.ldouble_ty(), true);
    add_builtin_fn("__builtin_fabs", m_tu.types.double_ty(), true);
    add_builtin_fn("__builtin_fabsf", m_tu.types.float_ty(), true);
    add_builtin_fn("__builtin_fabsl", m_tu.types.ldouble_ty(), true);
    auto add_math_f = [&](std::string_view stem) {
        std::string s("__builtin_");
        s.append(stem);
        add_builtin_fn(s, m_tu.types.double_ty(), true);
        add_builtin_fn(s + "f", m_tu.types.float_ty(), true);
        add_builtin_fn(s + "l", m_tu.types.ldouble_ty(), true);
    };
    for (std::string_view stem : {
             "ceil", "floor", "trunc", "round", "rint", "nearbyint",
             "sqrt", "cbrt", "copysign", "fmod", "fma", "fmax", "fmin", "fdim",
             "remainder", "nextafter", "ldexp", "frexp", "modf", "scalbn", "scalbln", "logb",
             "log", "log2", "log10", "log1p",
             "exp", "exp2", "expm1", "pow", "hypot",
             "sin", "cos", "tan", "asin", "acos", "atan", "atan2",
             "sinh", "cosh", "tanh", "asinh", "acosh", "atanh",
             "erf", "erfc", "lgamma", "tgamma"}) {
        add_math_f(stem);
    }
    add_builtin_fn("__builtin_lrint", m_tu.types.long_ty(), true);
    add_builtin_fn("__builtin_lrintf", m_tu.types.long_ty(), true);
    add_builtin_fn("__builtin_lrintl", m_tu.types.long_ty(), true);
    add_builtin_fn("__builtin_llrint", m_tu.types.llong_ty(), true);
    add_builtin_fn("__builtin_llrintf", m_tu.types.llong_ty(), true);
    add_builtin_fn("__builtin_llrintl", m_tu.types.llong_ty(), true);
    add_builtin_fn("__builtin_lround", m_tu.types.long_ty(), true);
    add_builtin_fn("__builtin_lroundf", m_tu.types.long_ty(), true);
    add_builtin_fn("__builtin_lroundl", m_tu.types.long_ty(), true);
    add_builtin_fn("__builtin_llround", m_tu.types.llong_ty(), true);
    add_builtin_fn("__builtin_llroundf", m_tu.types.llong_ty(), true);
    add_builtin_fn("__builtin_llroundl", m_tu.types.llong_ty(), true);
    add_builtin_fn("__builtin_isnan", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isinf", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isfinite", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isnormal", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_signbit", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_fpclassify", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isgreater", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isgreaterequal", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isless", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_islessequal", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_islessgreater", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isunordered", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_isfpclass", m_tu.types.bool_ty(), true);
    add_builtin_fn("__builtin_memchr", vptr, true);
    if (cpp_mode()) {
        // ISO C++ [basic.stc.dynamic]/2: global allocation/deallocation functions are implicitly declared in every TU!
        type_t* szt = m_tu.types.size_ty();
        auto add_implicit_alloc = [&](std::string_view nm, type_t* ret, std::initializer_list<type_t*> ps, u16 flags) {
            std::vector<type_t*> pv(ps);
            type_t* fty = m_tu.types.func_of(ret, pv, false, false, flags);
            decl_t* fn  = make_decl(decl_kind_t::func_decl, m_interner.intern(nm), span_t{}, fty);
            fn->storage   = sc_extern;
            fn->parent_ns = m_tu.global_ns;
            declare_ordinary(fn);
        };
        add_implicit_alloc("operator new", vptr, {szt}, tyf_none);
        add_implicit_alloc("operator new[]", vptr, {szt}, tyf_none);
        add_implicit_alloc("operator delete", m_tu.types.void_ty(), {vptr}, tyf_noexcept);
        add_implicit_alloc("operator delete[]", m_tu.types.void_ty(), {vptr}, tyf_noexcept);
        add_implicit_alloc("operator delete", m_tu.types.void_ty(), {vptr, szt}, tyf_noexcept);
        add_implicit_alloc("operator delete[]", m_tu.types.void_ty(), {vptr, szt}, tyf_noexcept);
    }
    add_builtin_fn("__builtin_strchr", m_tu.types.ptr_of(m_tu.types.char_ty()), true);
    add_builtin_fn("__builtin_wmemcmp", m_tu.types.int_ty(), true);
    add_builtin_fn("__builtin_wmemchr", vptr, true);
    add_builtin_fn("__builtin_wcslen", m_tu.types.size_ty(), true);
    add_builtin_fn("__builtin_char_memchr", m_tu.types.ptr_of(m_tu.types.char_ty()), true);
    add_builtin_fn("__builtin_operator_new", vptr);
    add_builtin_fn("__builtin_operator_delete", m_tu.types.void_ty());
    add_builtin_fn("__builtin_source_location", vptr, true);
    add_builtin_fn("__builtin_coro_frame", vptr);
    add_builtin_fn("__builtin_coro_resume", m_tu.types.void_ty());
    add_builtin_fn("__builtin_coro_destroy", m_tu.types.void_ty());
    add_builtin_fn("__builtin_coro_done", m_tu.types.bool_ty());
    add_builtin_fn("__builtin_coro_promise", vptr);

    if (m_tu.cpp_mode) {
        auto* mis      = m_tu.sema_arena.make<template_decl_t>();
        mis->kind      = tmpl_kind_t::alias_tmpl;
        mis->name      = m_interner.intern("__make_integer_seq");
        mis->parent_ns = m_tu.global_ns;
        mis->decl_seq  = 0u;
        declare_template(mis);
    }
}

void sema_t::error(span_t sp, std::string_view msg) {
    if (m_speculating) {
        m_spec_had_error = true;
        return;
    }
    m_diag.error(sp, msg);
}

void sema_t::ensure_sym_slot(sym_id_t sym) {
    if (sym >= m_ord_head.size()) {
        std::size_t n = static_cast<std::size_t>(sym) + 1u;
        m_ord_head.ensure(n, m_tu.sema_arena);
        m_tag_head.ensure(n, m_tu.sema_arena);
        bump_persist_epoch();
    }
}

sema_t::binding_t* sema_t::alloc_binding() {
    binding_t* b = nullptr;
    if (m_free_bindings != nullptr) {
        b               = m_free_bindings;
        m_free_bindings = b->prev_in_scope;
        *b              = binding_t{};
    } else {
        b = m_scratch_pool.make<binding_t>();
    }
    b->tx_depth = static_cast<u16>(m_undo.depth());

    return b;
}

void sema_t::push_scope() {
    ++m_depth;
    if (m_depth >= k_scope_inline_cap && (m_depth - k_scope_inline_cap) >= m_scope_head_overflow.size())
        m_scope_head_overflow.resize(m_depth - k_scope_inline_cap + 1u, nullptr);
    scope_head(m_depth) = nullptr;
    if (m_depth < m_using_ns_scopes.size() && !m_using_ns_scopes[m_depth].empty())
        m_using_ns_scopes[m_depth].clear();
}

void sema_t::pop_scope() noexcept {
    assert(m_depth > 0);

    const u32  cur_tx = m_undo.depth();
    binding_t* b      = scope_head(m_depth);
    while (b != nullptr) {
        binding_t* next = b->prev_in_scope;
        if (b->is_tag)
            m_tag_head[b->sym] = b->prev_sym;
        else
            m_ord_head[b->sym] = b->prev_sym;

        if (b->tx_depth >= cur_tx) {
            if (b->decl != nullptr && (b->decl->cxx_flags & df_transient_tparam) != 0
                && b->decl->next_overload == nullptr) {
                b->decl->next_overload = m_free_transient_decls;
                m_free_transient_decls = b->decl;
            }
            b->prev_in_scope = m_free_bindings;
            m_free_bindings  = b;
        }
        b = next;
    }

    scope_head(m_depth) = nullptr;
    if (m_active_using_ns_count != 0u && m_depth < m_using_ns_scopes.size()
        && !m_using_ns_scopes[m_depth].empty()) {
        m_active_using_ns_count -= static_cast<u32>(m_using_ns_scopes[m_depth].size());
        m_using_ns_scopes[m_depth].clear();
    }
    --m_depth;
}

decl_t* sema_t::lookup_ordinary(sym_id_t name) const noexcept {
    decl_t* fast = (name != sym_invalid && name < m_ord_head.size() && m_ord_head[name] != nullptr)
                       ? m_ord_head[name]->decl
                       : nullptr;

#ifdef XF_VERIFY_MEMO
    decl_t* slow = nullptr;
    for (u32 d = m_depth + 1u; d > 0 && slow == nullptr; --d) {
        for (binding_t* b = scope_head(d - 1u); b != nullptr; b = b->prev_in_scope) {
            if (!b->is_tag && b->sym == name) {
                slow = b->decl;
                break;
            }
        }
    }
    assert(fast == slow && "XF_VERIFY_MEMO: ordinary scope head mismatch");
#endif

    return fast;
}

decl_t* sema_t::lookup_unqualified(sym_id_t name) const noexcept {
    if (name == sym_invalid)
        return nullptr;

    binding_t* ord_b = (name < m_ord_head.size()) ? m_ord_head[name] : nullptr;
    if (ord_b != nullptr && (!cpp_mode() || ord_b->depth >= m_ns_scope_depth)) {
        for (decl_t* c = ord_b->decl; c != nullptr; c = c->next_overload) {
            if (visible_in_phase1(c))
                return c;
        }
    }

    if (cpp_mode()) {
        for (auto it = m_class_stack.rbegin(); it != m_class_stack.rend(); ++it) {
            if (decl_t* rm = lookup_in_record(*it, name))
                return rm;
        }
        if (m_active_using_ns_count != 0u) {
            u32 lim = std::min<u32>(m_depth + 1u, static_cast<u32>(m_using_ns_scopes.size()));
            for (u32 depth = lim; depth > 0u; --depth) {
                for (ns_decl_t* uns : m_using_ns_scopes[depth - 1u]) {
                    if (decl_t* cand = lookup_in_namespace(uns, name, true); cand != nullptr && visible_in_phase1(cand))
                        return cand;
                }
            }
        }
        const ns_decl_t* prev_ns = nullptr;
        for (ns_decl_t* ns = m_current_ns; ns != nullptr; prev_ns = ns, ns = ns->parent) {
            if (decl_t* cand = lookup_in_namespace(ns, name, true, prev_ns); cand != nullptr && visible_in_phase1(cand))
                return cand;
        }
        if (ord_b != nullptr && ord_b->depth < m_ns_scope_depth) {
            for (decl_t* c = ord_b->decl; c != nullptr; c = c->next_overload) {
                if (visible_in_phase1(c))
                    return c;
            }
        }
    }

    return nullptr;
}

decl_t* sema_t::lookup_ordinary_current(sym_id_t name) const noexcept {
    if (name == sym_invalid || name >= m_ord_head.size())
        return nullptr;

    binding_t* b = m_ord_head[name];
    if (b != nullptr && b->depth == m_depth)
        return b->decl;

    return nullptr;
}

decl_t* sema_t::lookup_tag(sym_id_t name) const noexcept {
    if (name == sym_invalid)
        return nullptr;

    binding_t* b = (name < m_tag_head.size()) ? m_tag_head[name] : nullptr;
    if (b != nullptr && (!cpp_mode() || b->depth >= m_ns_scope_depth))
        return b->decl;

    if (cpp_mode()) {
        const ns_decl_t* prev_ns = nullptr;
        for (ns_decl_t* ns = m_current_ns; ns != nullptr; prev_ns = ns, ns = ns->parent) {
            if (decl_t* t = lookup_tag_in_namespace(ns, name, true, prev_ns))
                return t;
        }
    }

    return b != nullptr ? b->decl : nullptr;
}

decl_t* sema_t::lookup_tag_current(sym_id_t name) const noexcept {
    if (name == sym_invalid)
        return nullptr;

    if (name < m_tag_head.size()) {
        binding_t* b = m_tag_head[name];
        if (b != nullptr && b->depth == m_depth)
            return b->decl;
    }

    if (cpp_mode() && m_current_func == nullptr && m_class_stack.empty()
        && m_current_ns != nullptr && !m_in_tmpl_bind_scope && m_depth == m_ns_scope_depth) {
        return lookup_tag_in_namespace(m_current_ns, name, false);
    }

    return nullptr;
}

bool sema_t::is_typedef(sym_id_t name) const noexcept {
    decl_t* d = nullptr;
    if (name != sym_invalid && name < m_ord_head.size()) {
        for (binding_t* b = m_ord_head[name]; b != nullptr; b = b->prev_sym) {
            if (m_func_scope_depth > 0u && b->depth > 0u && b->depth < m_func_scope_depth
                && b->decl != nullptr
                && (b->decl->kind == decl_kind_t::var_decl || b->decl->kind == decl_kind_t::param_decl)
                && (b->decl->storage & (sc_static | sc_extern | sc_thread_local)) == 0
                && b->decl->parent_ns == nullptr && b->decl->parent_rec == nullptr) {
                continue;
            }
            d = b->decl;
            break;
        }
    }

    return d != nullptr && d->kind == decl_kind_t::typedef_decl;
}

decl_t* sema_t::declare_ordinary(decl_t* d) {
    if (d == nullptr || d->name == sym_invalid)
        return d;

    if (d->kind == decl_kind_t::typedef_decl || d->kind == decl_kind_t::record_decl
        || d->kind == decl_kind_t::enum_decl) {
        mark_type_name(d->name);
    }

    ensure_sym_slot(d->name);

    decl_t* prev           = lookup_ordinary_current(d->name);
    bool    prev_from_ns   = false;
    if (prev == nullptr && cpp_mode()
        && m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr
        && !m_in_tmpl_bind_scope && m_depth == m_ns_scope_depth) {
        if (decl_t* nprev = lookup_in_namespace(m_current_ns, d->name, false);
            nprev != nullptr && nprev->kind != decl_kind_t::record_decl
            && nprev->kind != decl_kind_t::enum_decl) {
            prev         = nprev;
            prev_from_ns = true;
        }
    }

    if (prev != nullptr) {
        if (prev == d)
            return prev;

        // C permits compatible redeclarations of functions, externs, typedefs, and tentative file-scope vars.
        bool compatible = false;

        if (d->kind == decl_kind_t::func_decl
            && (prev->kind == decl_kind_t::func_decl
                || (cpp_mode() && prev->kind == decl_kind_t::template_decl))) {
            if (cpp_mode()) {
                // Search existing overload chain at this scope (and enclosing namespace if `prev`
                // came from a template binding, e.g. hidden friend defined alongside a template of the same name).
                decl_t* chains[2] = {prev, nullptr};
                if (!prev_from_ns && m_current_func == nullptr && m_class_stack.empty()
                    && m_current_ns != nullptr && !m_in_tmpl_bind_scope) {
                    decl_t* nprev = lookup_in_namespace(m_current_ns, d->name, false);
                    if (nprev != nullptr && nprev != prev && nprev->kind == decl_kind_t::func_decl)
                        chains[1] = nprev;
                }
                for (int ci = 0; ci < 2; ++ci)
                for (decl_t* cand = chains[ci]; cand != nullptr; cand = cand->next_overload) {
                    if (cand == d) {
                        if (prev_from_ns) {
                            auto* b          = alloc_binding();
                            b->sym           = d->name;
                            b->depth         = m_depth;
                            b->is_tag        = false;
                            b->decl          = prev;
                            b->prev_sym      = m_ord_head[d->name];
                            b->prev_in_scope = scope_head(m_depth);
                            m_undo.save(m_ord_head[d->name]);
                            m_undo.save(scope_head(m_depth));
                            m_ord_head[d->name] = b;
                            scope_head(m_depth) = b;
                        }
                        return cand;
                    }
                    if (cand->kind == decl_kind_t::func_decl
                        && cand->type != nullptr && d->type != nullptr
                        && cand->type->is_func() && d->type->is_func()
                        && cand->type->fn.param_count == d->type->fn.param_count
                        && same_param_sig(cand->type, d->type)) {
                        if (is_func_defined(cand) && is_func_defined(d)) {
                            error(d->span, "redefinition of function '" + std::string(m_interner.view(d->name)) + "'");
                            return cand;
                        }
                        if ((cand->flags & decl_flag_frozen) == 0)
                            cand->storage |= static_cast<u16>(d->storage & sc_inline);
                        if (d->fn.body != nullptr) {
                            bump_persist_epoch();
                            if ((cand->flags & decl_flag_frozen) != 0) {
                                m_tu.set_fn_body(cand, d->fn.body);
                                m_tu.set_fn_params(cand, d->fn.params, d->fn.param_count);
                                m_tu.add_fn_cxx_flags(cand, d->cxx_flags);
                            } else {
                                cand->fn.body         = d->fn.body;
                                cand->fn.params       = d->fn.params;
                                cand->fn.param_count  = d->fn.param_count;
                                cand->fn.default_args = d->fn.default_args ? d->fn.default_args : cand->fn.default_args;
                                cand->type            = d->type;
                                cand->storage        |= d->storage;
                                cand->cxx_flags      |= d->cxx_flags;
                            }
                        }
                        return cand;
                    }
                }
                // Distinct overload: prepend to overload chain at current scope / reopened namespace!
                bump_persist_epoch();
                d->next_overload = prev;
                if (prev_from_ns) {
                    auto* b          = alloc_binding();
                    b->sym           = d->name;
                    b->depth         = m_depth;
                    b->is_tag        = false;
                    b->decl          = d;
                    b->prev_sym      = m_ord_head[d->name];
                    b->prev_in_scope = scope_head(m_depth);
                    m_undo.save(m_ord_head[d->name]);
                    m_undo.save(scope_head(m_depth));
                    m_ord_head[d->name] = b;
                    scope_head(m_depth) = b;
                } else {
                    binding_t* b = m_ord_head[d->name];
                    m_undo.save(b->decl);
                    b->decl = d;
                }
                if (m_depth == 0 || (m_current_ns != nullptr && m_current_func == nullptr && m_class_stack.empty()))
                    add_ns_member(m_current_ns, d->name, d);
                return d;
            }
            if (m_tu.fn_body(prev) != nullptr && d->fn.body != nullptr) {
                error(d->span, "redefinition of function '" + std::string(m_interner.view(d->name)) + "'");
                return prev;
            }
            if (d->fn.body != nullptr) {
                if ((prev->flags & decl_flag_frozen) != 0) {
                    m_tu.set_fn_body(prev, d->fn.body);
                    m_tu.set_fn_params(prev, d->fn.params, d->fn.param_count);
                    m_tu.add_fn_cxx_flags(prev, d->cxx_flags);
                } else {
                    prev->fn.body        = d->fn.body;
                    prev->fn.params      = d->fn.params;
                    prev->fn.param_count = d->fn.param_count;
                    prev->type           = d->type;
                }
            }
            return prev;
        }

        if (prev->kind == decl_kind_t::typedef_decl && d->kind == decl_kind_t::typedef_decl) {
            compatible = m_tu.types.same_type(prev->type, d->type, false);
        } else if (prev->kind == decl_kind_t::var_decl && d->kind == decl_kind_t::var_decl) {
            bool file_or_ext = at_file_scope()
                            || (prev->storage & sc_extern) != 0
                            || (d->storage & sc_extern) != 0;
            if (file_or_ext && !(m_tu.var_init(prev) != nullptr && d->init != nullptr))
                compatible = m_tu.types.same_type(prev->type, d->type, false);
        }

        if (!compatible) {
            error(d->span, "redefinition of '" + std::string(m_interner.view(d->name)) + "'");
            return prev;
        }

        if (d->kind == decl_kind_t::var_decl) {
            if (d->init != nullptr) {
                bump_persist_epoch();
                m_tu.set_var_init(prev, d->init);
            }
            u16 st = m_tu.decl_storage(prev);
            if ((d->storage & sc_extern) == 0 || d->init != nullptr)
                st &= static_cast<u16>(~sc_extern);
            if ((d->storage & sc_static) != 0)
                st |= sc_static;
            if (st != m_tu.decl_storage(prev))
                m_tu.set_decl_storage(prev, st);
            if ((prev->flags & decl_flag_frozen) == 0) {
                if (prev->type->is_array() && (prev->type->flags & tyf_incomplete_array) != 0
                    && d->type->is_array() && (d->type->flags & tyf_incomplete_array) == 0) {
                    prev->type = d->type;
                }
                if (d->align_override > prev->align_override)
                    prev->align_override = d->align_override;
            }
        }

        return prev;
    }

    auto* b          = alloc_binding();
    b->sym           = d->name;
    b->depth         = m_depth;
    b->is_tag        = false;
    b->decl          = d;
    b->prev_sym      = m_ord_head[d->name];
    b->prev_in_scope = scope_head(m_depth);

    m_undo.save(m_ord_head[d->name]);
    m_undo.save(scope_head(m_depth));

    m_ord_head[d->name] = b;
    scope_head(m_depth) = b;

    if (cpp_mode() && m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr
        && !m_in_tmpl_bind_scope && d->kind != decl_kind_t::param_decl) {
        add_ns_member(m_current_ns, d->name, d);
    }

    return d;
}

decl_t* sema_t::declare_tag(decl_t* d) {
    if (d == nullptr || d->name == sym_invalid)
        return d;

    mark_type_name(d->name);
    ensure_sym_slot(d->name);

    auto* b          = alloc_binding();
    b->sym           = d->name;
    b->depth         = m_depth;
    b->is_tag        = true;
    b->decl          = d;
    b->prev_sym      = m_tag_head[d->name];
    b->prev_in_scope = scope_head(m_depth);

    m_undo.save(m_tag_head[d->name]);
    m_undo.save(scope_head(m_depth));

    m_tag_head[d->name] = b;
    scope_head(m_depth) = b;

    if (cpp_mode() && m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr
        && !m_in_tmpl_bind_scope) {
        add_ns_member(m_current_ns, d->name, d);
    }

    return d;
}

expr_t* sema_t::make_expr(expr_kind_t k, span_t sp, type_t* ty) {
    auto* e = static_cast<expr_t*>(m_tu.ast_arena.alloc_zeroed(sizeof(expr_t), alignof(expr_t)));
    e->kind = k;
    e->span = sp;
    e->type = ty != nullptr ? m_tu.types.resolve_type(ty) : m_tu.types.error_ty();

    return e;
}

stmt_t* sema_t::make_stmt(stmt_kind_t k, span_t sp) {
    auto* s = static_cast<stmt_t*>(m_tu.ast_arena.alloc_zeroed(sizeof(stmt_t), alignof(stmt_t)));
    s->kind = k;
    s->span = sp;

    return s;
}

decl_t* sema_t::make_decl(decl_kind_t k, sym_id_t name, span_t sp, type_t* ty) {
    auto* d     = static_cast<decl_t*>(m_tu.sema_arena.alloc_zeroed(sizeof(decl_t), alignof(decl_t)));
    d->kind     = k;
    d->name     = name;
    d->span     = sp;
    d->type     = ty != nullptr ? m_tu.types.resolve_type(ty) : m_tu.types.error_ty();
    d->decl_seq = m_decl_seq++;

    return d;
}

decl_t* sema_t::make_transient_decl(decl_kind_t k, sym_id_t name, span_t sp, type_t* ty) {
    decl_t* d = nullptr;
    if (m_free_transient_decls != nullptr) {
        d                      = m_free_transient_decls;
        m_free_transient_decls = d->next_overload;
        std::memset(static_cast<void*>(d), 0, sizeof(decl_t));
    } else {
        d = static_cast<decl_t*>(m_scratch_pool.alloc_zeroed(sizeof(decl_t), alignof(decl_t)));
    }
    d->kind      = k;
    d->name      = name;
    d->span      = sp;
    d->type      = ty != nullptr ? m_tu.types.resolve_type(ty) : m_tu.types.error_ty();
    d->decl_seq  = m_decl_seq++;
    d->cxx_flags = df_transient_tparam;

    return d;
}

expr_t* sema_t::make_int_lit(u64 val, bool is_unsigned, span_t sp, type_t* ty) {
    expr_t* e = make_expr(expr_kind_t::int_lit, sp, ty);
    e->uval   = val;
    if (is_unsigned)
        e->flags |= ef_unsigned;

    return e;
}

expr_t* sema_t::make_float_lit(double val, span_t sp, type_t* ty) {
    expr_t* e = make_expr(expr_kind_t::float_lit, sp, ty);
    e->fval   = val;

    return e;
}

expr_t* sema_t::make_str_lit(sym_id_t sym, u32 byte_len, span_t sp) {
    type_t* char_t = m_tu.types.char_ty();
    if (sym != sym_invalid) {
        std::string_view sv = m_interner.view(sym);
        if (sv.starts_with("U\"") || sv.starts_with("UR\""))
            char_t = m_tu.types.qual_of(m_tu.types.char32_ty(), qual_const);
        else if (sv.starts_with("u8\"") || sv.starts_with("u8R\""))
            char_t = m_tu.types.qual_of(m_tu.types.char8_ty(), qual_const);
        else if (sv.starts_with("u\"") || sv.starts_with("uR\""))
            char_t = m_tu.types.qual_of(m_tu.types.char16_ty(), qual_const);
        else if (sv.starts_with("L\"") || sv.starts_with("LR\""))
            char_t = m_tu.types.qual_of(m_tu.types.wchar_ty(), qual_const);
    }
    type_t* arr_ty = m_tu.types.array_of(char_t, byte_len + 1u, true);
    expr_t* e      = make_expr(expr_kind_t::str_lit, sp, arr_ty);

    e->str_lit.sym      = sym;
    e->str_lit.byte_len = byte_len;
    e->flags           |= ef_lvalue;

    return e;
}

expr_t* sema_t::make_decl_ref(sym_id_t name, span_t sp) {
    // Inside a member function, check current class fields & methods before enclosing scopes.
    if (cpp_mode() && !m_class_stack.empty()) {
        record_decl_t* cur_cls = m_class_stack.back();
        // Check local variables/params first (depth > class member depth: any non-global ordinary binding in func).
        decl_t* local = nullptr;
        if (name != sym_invalid && name < m_ord_head.size() && m_ord_head[name] != nullptr
            && m_ord_head[name]->depth >= m_func_scope_depth && m_ord_head[name]->depth > 0u
            && m_current_func != nullptr) {
            local = m_ord_head[name]->decl;
        }
        if (local == nullptr) {
            field_lookup_t flk = m_tu.types.lookup_field(cur_cls, name);
            if (flk.found() && !flk.ambiguous) {
                expr_t* this_e = make_this_expr(sp);
                return check_member(this_e, name, true, sp);
            }
            if (decl_t* rec_m = lookup_in_record(cur_cls, name))
                return make_decl_ref_direct(rec_m, sp);
            if (cur_cls->is_lambda) {
                sym_id_t ts       = m_interner.intern("__this");
                expr_t*  cur_base = make_this_expr(sp);
                record_decl_t* walk_cls = cur_cls;
                while (walk_cls != nullptr && walk_cls->is_lambda) {
                    field_lookup_t tlk = m_tu.types.lookup_field(walk_cls, ts);
                    if (!tlk.found() || tlk.field == nullptr || tlk.field->type == nullptr
                        || !tlk.field->type->non_ref()->unq->is_pointer())
                        break;
                    type_t* pt = tlk.field->type->non_ref()->unq->pointee->unq;
                    if (!pt->is_record() || pt->record == nullptr)
                        break;
                    cur_base = check_member(cur_base, ts, true, sp);
                    field_lookup_t eflk = m_tu.types.lookup_field(pt->record, name);
                    if (eflk.found() && !eflk.ambiguous)
                        return check_member(cur_base, name, true, sp);
                    if (decl_t* enc_m = lookup_in_record(pt->record, name))
                        return make_decl_ref_direct(enc_m, sp);
                    walk_cls = pt->record;
                }
            }
            for (std::size_t ci = m_class_stack.size(); ci > 1u; --ci) {
                if (decl_t* enc_m = lookup_in_record(m_class_stack[ci - 2u], name))
                    return make_decl_ref_direct(enc_m, sp);
            }
        }
    }

    decl_t* d = nullptr;
    if (name != sym_invalid && name < m_ord_head.size()) {
        for (binding_t* b = m_ord_head[name]; b != nullptr; b = b->prev_sym) {
            if (m_func_scope_depth > 0u && b->depth > 0u && b->depth < m_func_scope_depth
                && b->decl != nullptr
                && (b->decl->kind == decl_kind_t::var_decl || b->decl->kind == decl_kind_t::param_decl)
                && (b->decl->storage & (sc_static | sc_extern | sc_thread_local)) == 0
                && b->decl->parent_ns == nullptr && b->decl->parent_rec == nullptr) {
                continue;
            }
            d = b->decl;
            break;
        }
    }
    if (d != nullptr && !visible_in_phase1(d)) {
        decl_t* vis = nullptr;
        for (decl_t* c = d; c != nullptr; c = c->next_overload) {
            if (visible_in_phase1(c)) {
                vis = c;
                break;
            }
        }
        d = vis;
    }
    if (d == nullptr && cpp_mode()) {
        if (m_active_using_ns_count != 0u) {
            u32 lim = std::min<u32>(m_depth + 1u, static_cast<u32>(m_using_ns_scopes.size()));
            for (u32 depth = lim; depth > 0u && d == nullptr; --depth) {
                for (ns_decl_t* uns : m_using_ns_scopes[depth - 1u]) {
                    decl_t* cand = lookup_in_namespace(uns, name, true);
                    if (cand != nullptr && visible_in_phase1(cand)) {
                        d = cand;
                        break;
                    }
                }
            }
        }
        for (ns_decl_t* ns = m_current_ns; ns != nullptr && d == nullptr; ns = ns->parent) {
            decl_t* cand = lookup_in_namespace(ns, name, true);
            if (cand != nullptr && visible_in_phase1(cand))
                d = cand;
        }
    }

    if (d == nullptr) {
        std::string_view sv = m_interner.view(name);
        if (m_current_func != nullptr
            && (sv == "__func__" || sv == "__FUNCTION__" || sv == "__PRETTY_FUNCTION__")) {
            std::string_view fn_name = m_current_func->name != sym_invalid
                                           ? m_interner.view(m_current_func->name)
                                           : std::string_view("");
            std::string lit = "\"" + std::string(fn_name) + "\"";
            sym_id_t    ls  = m_interner.intern(lit);
            return make_str_lit(ls, static_cast<u32>(fn_name.size()), sp);
        }
        error(sp, "use of undeclared identifier '" + std::string(sv) + "'");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (d->kind == decl_kind_t::typedef_decl) {
        error(sp, "unexpected type name '" + std::string(m_interner.view(name)) + "' in expression");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    return make_decl_ref_direct(d, sp);
}

bool sema_t::is_null_ptr_const(const expr_t* e) const noexcept {
    if (e == nullptr)
        return false;

    if (e->kind == expr_kind_t::nullptr_lit || (e->type != nullptr && e->type->is_nullptr()))
        return true;

    if (e->kind == expr_kind_t::cast && e->type != nullptr && e->type->is_void_ptr()) {
        const_val_t cv = eval_const_int(e->cast.operand);
        return cv.valid && cv.val == 0;
    }

    if (e->type != nullptr && e->type->is_integer()) {
        const_val_t cv = eval_const_int(e);
        return cv.valid && cv.val == 0;
    }

    return false;
}

bool sema_t::check_assignable(type_t*          dst,
                              const expr_t*    src,
                              span_t           sp,
                              std::string_view context) {
    if (dst == nullptr || src == nullptr || dst->is_error() || src->type->is_error())
        return true;
    if (dst->contains_auto())
        return true;

    if (dst->is_reference()) {
        type_t* ref_t = dst->pointee;
        type_t* s_ty  = src->type->non_ref();
        if (m_tu.types.same_type(ref_t, s_ty, true))
            return true;
        if (ref_t->is_array() && s_ty->is_array()
            && ((ref_t->flags & tyf_incomplete_array) != 0 || ref_t->arr.count == s_ty->arr.count)
            && m_tu.types.same_type(ref_t->arr.elem, s_ty->arr.elem, true)) {
            return true;
        }
        if (ref_t->is_array() && src->kind == expr_kind_t::init_list
            && ((ref_t->flags & tyf_incomplete_array) != 0 || src->aux <= ref_t->arr.count)) {
            return true;
        }
        if (ref_t->is_record() && s_ty->is_record()
            && m_tu.types.find_base_path(s_ty->record, ref_t->record).found) {
            return true;
        }
        if (dst->is_lvalue_ref() && ref_t->is_const())
            return check_assignable(ref_t, src, sp, context);
        if (dst->is_rvalue_ref())
            return check_assignable(ref_t, src, sp, context);
    }

    type_t* d = dst->non_ref()->unq;
    type_t* s = m_tu.types.decay(src->type);

    if (d->is_arithmetic() && s->is_arithmetic())
        return true;

    if (d->is_enum() && s->is_enum() && d->enm == s->enm)
        return true;

    if (d->is_vector() && s->is_vector()
        && (m_tu.types.same_type(d, s, true) || d->size == s->size)) {
        return true;
    }

    if (d->is_bool() && s->is_scalar())
        return true;

    if (d->is_nullptr() && is_null_ptr_const(src))
        return true;

    if (d->is_pointer()) {
        if (is_null_ptr_const(src))
            return true;
        if (s->is_pointer() && m_tu.types.is_compatible_ptr(d, s))
            return true;
    }

    if (d->is_member_ptr()) {
        if (is_null_ptr_const(src))
            return true;
        if (s->is_member_ptr() && m_tu.types.same_type(d->mptr.member, s->mptr.member, true)) {
            if (d->mptr.cls == s->mptr.cls
                || m_tu.types.find_base_path(d->mptr.cls, s->mptr.cls).found) {
                return true;
            }
        }
    }

    if (d->is_record() && s->is_record()) {
        if (d->record == s->record)
            return true;
        if (m_tu.types.find_base_path(s->record, d->record).found)
            return true;
    }

    if (cpp_mode() && src->kind == expr_kind_t::init_list && src->aux == 0u
        && (d->is_scalar() || d->is_enum())) {
        return true;
    }

    if (cpp_mode() && src->kind == expr_kind_t::init_list && d->is_record() && d->record != nullptr) {
        record_decl_t* drec = ensure_record_complete(d->record, sp);
        d                   = drec->self_type;
        if (drec->name != sym_invalid && m_interner.view(drec->name) == "initializer_list"
            && drec->tmpl_info != nullptr && drec->tmpl_info->arg_count == 1u) {
            return true;
        }
        if (!drec->has_user_ctor && src->aux <= drec->field_count)
            return true;
        if (drec->has_user_ctor) {
            if (src->aux == 0u && drec->default_ctor != nullptr && !drec->default_ctor->is_deleted()
                && (drec->default_ctor->cxx_flags & df_explicit) == 0) {
                return true;
            }
            std::span<expr_t* const> items(src->init_list.items, src->aux);
            std::vector<decl_t*>     ctors;
            for (u32 i = 0; i < drec->method_count; ++i) {
                decl_t* m = drec->methods[i];
                if (m->is_ctor() && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                    ctors.push_back(m);
            }
            if (m_active_parser != nullptr && drec->member_template_count > 0u) {
                for (u32 mi = 0; mi < drec->member_template_count; ++mi) {
                    template_decl_t* mt = drec->member_templates[mi];
                    if (mt == nullptr || !mt->is_ctor)
                        continue;
                    std::vector<decl_t*> insts;
                    m_active_parser->resolve_func_template_call(mt, {}, items, drec, d, false, sp, &insts, {}, true);
                    for (decl_t* m : insts) {
                        if (m != nullptr && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                            ctors.push_back(m);
                    }
                }
            }
            if (!ctors.empty()) {
                if (resolve_overload(ctors, items).best != nullptr)
                    return true;
                expr_t* nonconst_src = const_cast<expr_t*>(src);
                expr_t* single[1]    = {nonconst_src};
                if (resolve_overload(ctors, single).best != nullptr)
                    return true;
            }
        }
    }

    if (d->kind == type_kind_t::va_list_ty && s->kind == type_kind_t::va_list_ty)
        return true;

    // Allow converting constructors or conversion operators in C++ mode.
    if (cpp_mode() && d->is_record() && d->record != nullptr) {
        record_decl_t* drec         = ensure_record_complete(d->record, sp);
        d                           = drec->self_type;
        expr_t*        nonconst_src = const_cast<expr_t*>(src);
        expr_t*        arr[1]       = {nonconst_src};
        std::vector<decl_t*> ctors;
        for (u32 i = 0; i < drec->method_count; ++i) {
            decl_t* m = drec->methods[i];
            if (m->is_ctor() && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                ctors.push_back(m);
        }
        if (m_active_parser != nullptr && drec->member_template_count > 0u) {
            for (u32 mi = 0; mi < drec->member_template_count; ++mi) {
                template_decl_t* mt = drec->member_templates[mi];
                if (mt == nullptr || !mt->is_ctor)
                    continue;
                std::vector<decl_t*> insts;
                m_active_parser->resolve_func_template_call(mt, {}, arr, drec, d, false, sp, &insts);
                for (decl_t* m : insts) {
                    if (m != nullptr && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                        ctors.push_back(m);
                }
            }
        }
        if (!ctors.empty()) {
            overload_res_t r = resolve_overload(ctors, arr);
            if (r.best != nullptr)
                return true;
        }
    }

    if (cpp_mode() && s->is_record() && s->record != nullptr) {
        record_decl_t* srec = ensure_record_complete(s->record, sp);
        s                   = srec->self_type;
        auto has_conv_op = [&](auto&& self, record_decl_t* r) -> bool {
            if (r == nullptr)
                return false;
            for (u32 i = 0; i < r->method_count; ++i) {
                decl_t* m = r->methods[i];
                if ((m->cxx_flags & df_conv_op) != 0 && !m->is_deleted()
                    && (m->cxx_flags & df_explicit) == 0
                    && m->type != nullptr && m->type->is_func() && m->type->fn.ret != nullptr) {
                    type_t* mr = m->type->fn.ret->non_ref()->unq;
                    if (m_tu.types.same_type(mr, d, true)
                        || (mr->is_arithmetic() && d->is_arithmetic())
                        || (mr->is_pointer() && d->is_pointer() && m_tu.types.is_compatible_ptr(d, mr))) {
                        return true;
                    }
                }
            }
            for (u32 bi = 0; bi < r->base_count; ++bi) {
                if (r->bases[bi].base != nullptr && self(self, r->bases[bi].base))
                    return true;
            }
            return false;
        };
        if (has_conv_op(has_conv_op, s->record))
            return true;
        if (m_active_parser != nullptr && m_active_parser->resolve_conv_op_template(s->record, d, sp) != nullptr)
            return true;
    }

    error(sp, "incompatible type in " + std::string(context));

    return false;
}

expr_t* sema_t::check_unary(unary_op_t op, expr_t* operand, span_t sp) {
    if (operand == nullptr || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cpp_mode() && op != unary_op_t::addr_of
        && (operand->type->non_ref()->is_record() || operand->type->non_ref()->is_enum())) {
        std::string_view opname;
        bool             is_post = false;
        switch (op) {
        case unary_op_t::plus:     opname = "operator+";  break;
        case unary_op_t::minus:    opname = "operator-";  break;
        case unary_op_t::bit_not:  opname = "operator~";  break;
        case unary_op_t::log_not:  opname = "operator!";  break;
        case unary_op_t::deref:    opname = "operator*";  break;
        case unary_op_t::pre_inc:  opname = "operator++"; break;
        case unary_op_t::pre_dec:  opname = "operator--"; break;
        case unary_op_t::post_inc: opname = "operator++"; is_post = true; break;
        case unary_op_t::post_dec: opname = "operator--"; is_post = true; break;
        default:                   break;
        }
        if (!opname.empty()) {
            sym_id_t             osym = m_interner.intern(opname);
            if (operand->type->non_ref()->is_record()) {
                record_decl_t* orec = ensure_record_complete(operand->type->non_ref()->record, sp);
                std::vector<decl_t*> mcands;
                m_tu.types.lookup_methods(orec, osym, mcands);
                if (!mcands.empty()) {
                    expr_t* dummy_zero = is_post ? make_int_lit(0u, false, sp, m_tu.types.int_ty()) : nullptr;
                    expr_t* a[1]       = {dummy_zero};
                    return resolve_member_call(operand, osym, false, false, nullptr,
                                               is_post ? std::span<expr_t* const>(a, 1u) : std::span<expr_t* const>{},
                                               sp);
                }
                if (m_active_parser != nullptr) {
                    if (template_decl_t* mt = lookup_template_in_record(orec, osym)) {
                        expr_t*                  dummy_zero = is_post ? make_int_lit(0u, false, sp, m_tu.types.int_ty()) : nullptr;
                        expr_t*                  a[1]       = {dummy_zero};
                        std::span<expr_t* const> aspan      = is_post ? std::span<expr_t* const>(a, 1u)
                                                                      : std::span<expr_t* const>{};
                        if (decl_t* inst = m_active_parser->resolve_func_template_call(
                                mt, {}, aspan, orec, operand->type->non_ref(), operand->is_lvalue(), sp)) {
                            ensure_lazy_defined(inst);
                            type_t* ret_ty = inst->type->fn.ret;
                            expr_t* mc     = make_expr(expr_kind_t::member_call, sp,
                                                       ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
                            if (ret_ty->is_lvalue_ref()) mc->flags |= ef_lvalue;
                            else if (ret_ty->is_rvalue_ref()) mc->flags |= ef_xvalue;
                            mc->mcall.base      = operand;
                            mc->mcall.method    = inst;
                            mc->mcall.arg_count = static_cast<u32>(aspan.size());
                            if (!aspan.empty()) {
                                mc->mcall.args = m_tu.ast_arena.alloc_array<expr_t*>(aspan.size());
                                std::memcpy(mc->mcall.args, aspan.data(), aspan.size() * sizeof(expr_t*));
                            }
                            return make_bind_temp(mc);
                        }
                    }
                }
            }
            expr_t*                       dummy_zero = is_post ? make_int_lit(0u, false, sp, m_tu.types.int_ty()) : nullptr;
            expr_t*                       a[2]       = {operand, dummy_zero};
            std::span<expr_t* const>      a_span(a, is_post ? 2u : 1u);
            std::vector<decl_t*>          free_cands;
            std::vector<template_decl_t*> free_tmpls;
            if (decl_t* free_op = lookup_unqualified(osym)) {
                for (decl_t* c = free_op; c != nullptr; c = c->next_overload) {
                    if (c->kind == decl_kind_t::func_decl
                        && std::find(free_cands.begin(), free_cands.end(), c) == free_cands.end()) {
                        free_cands.push_back(c);
                    }
                }
            }
            if (template_decl_t* ft = lookup_template(osym))
                free_tmpls.push_back(ft);
            collect_adl_candidates(osym, a_span, free_cands, free_tmpls);
            if (!free_tmpls.empty() && m_active_parser != nullptr) {
                std::vector<template_decl_t*> seen_t;
                for (template_decl_t* ft : free_tmpls) {
                    if (std::find(seen_t.begin(), seen_t.end(), ft) != seen_t.end())
                        continue;
                    seen_t.push_back(ft);
                    if (decl_t* inst = m_active_parser->resolve_func_template_call(ft, {}, a_span, nullptr, nullptr, true, sp)) {
                        if (std::find(free_cands.begin(), free_cands.end(), inst) == free_cands.end())
                            free_cands.push_back(inst);
                    }
                }
            }
            if (!free_cands.empty()) {
                overload_res_t r = resolve_overload(free_cands, a_span);
                if (r.best != nullptr)
                    return check_call(make_decl_ref_direct(r.best, sp), a_span, sp);
            }
        }
    }

    // ISO C++ [over.built]: convert class operand with unambiguous non-explicit scalar conversion op
    // (e.g. `plain_integral<uint64_t>` with `operator uint64_t() const`) for built-in unary operators.
    if (cpp_mode() && operand->type->non_ref()->is_record()
        && (op == unary_op_t::plus || op == unary_op_t::minus
            || op == unary_op_t::bit_not || op == unary_op_t::log_not)) {
        decl_t* conv = nullptr;
        auto find_sc = [&](auto&& self, record_decl_t* r) -> void {
            if (r == nullptr || conv != nullptr)
                return;
            for (u32 i = 0; i < r->method_count; ++i) {
                decl_t* m = r->methods[i];
                if ((m->cxx_flags & df_conv_op) == 0 || m->is_deleted() || (m->cxx_flags & df_explicit) != 0
                    || m->type == nullptr || !m->type->is_func() || m->type->fn.ret == nullptr) {
                    continue;
                }
                type_t* mr = m->type->fn.ret->non_ref()->unq;
                if (mr->is_arithmetic() || mr->is_enum() || (op == unary_op_t::log_not && mr->is_pointer())) {
                    conv = m;
                    return;
                }
            }
            for (u32 bi = 0; bi < r->base_count && conv == nullptr; ++bi)
                self(self, r->bases[bi].base);
        };
        find_sc(find_sc, operand->type->non_ref()->record);
        if (conv != nullptr) {
            ensure_lazy_defined(conv);
            type_t* mr          = conv->type->fn.ret;
            expr_t* mc          = make_expr(expr_kind_t::member_call, sp,
                                            mr->is_reference() ? mr->pointee : mr->unq);
            mc->mcall.base      = operand;
            mc->mcall.method    = conv;
            mc->mcall.arg_count = 0u;
            operand             = mc;
        }
    }

    type_t* res_ty = m_tu.types.error_ty();
    u8      flags  = ef_none;

    switch (op) {
    case unary_op_t::plus:
    case unary_op_t::minus:
        if (operand->type->unq->is_vector()) {
            res_ty = operand->type->unq;
            break;
        }
        if (!operand->type->is_arithmetic()) {
            error(sp, "unary +/- requires arithmetic operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = operand->type->is_integer() ? m_tu.types.integer_promote(operand->type) : operand->type->unq;
        break;

    case unary_op_t::bit_not:
        if (operand->type->unq->is_vector() && operand->type->unq->vec.elem->is_integer()) {
            res_ty = operand->type->unq;
            break;
        }
        if (!operand->type->is_integer()) {
            error(sp, "bitwise '~' requires integer operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.integer_promote(operand->type);
        break;

    case unary_op_t::log_not:
        if (cpp_mode())
            operand = contextual_to_bool(operand, sp);
        if (!m_tu.types.decay(operand->type)->is_scalar()) {
            error(sp, "logical '!' requires scalar operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = cpp_mode() ? m_tu.types.bool_ty() : m_tu.types.int_ty();
        break;

    case unary_op_t::deref: {
        type_t* d = m_tu.types.decay(operand->type);
        if (!d->is_pointer()) {
            error(sp, "indirection requires pointer operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = d->pointee;
        if (!res_ty->is_func())
            flags |= ef_lvalue;
        break;
    }

    case unary_op_t::addr_of:
        if (!operand->is_lvalue() && !operand->type->is_func() && !operand->type->is_array()) {
            error(sp, "cannot take the address of an rvalue");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        if (operand->kind == expr_kind_t::decl_ref && operand->ref.decl != nullptr)
            ensure_lazy_defined(operand->ref.decl);
        res_ty = m_tu.types.ptr_of(operand->type);
        break;

    case unary_op_t::pre_inc:
    case unary_op_t::pre_dec:
    case unary_op_t::post_inc:
    case unary_op_t::post_dec:
        if (!operand->is_lvalue() || operand->type->is_const()) {
            error(sp, "increment/decrement requires modifiable lvalue");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        if (!operand->type->is_scalar()) {
            error(sp, "increment/decrement requires scalar operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = operand->type->unq;
        if (cpp_mode() && (op == unary_op_t::pre_inc || op == unary_op_t::pre_dec))
            flags |= ef_lvalue;
        break;
    }

    expr_t* e        = make_expr(expr_kind_t::unary, sp, res_ty);
    e->op            = static_cast<u8>(op);
    e->flags        |= flags;
    e->unary.operand = operand;

    return e;
}

expr_t* sema_t::check_binary(binary_op_t op, expr_t* lhs, expr_t* rhs, span_t sp) {
    if (lhs == nullptr || rhs == nullptr || lhs->type->is_error() || rhs->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cpp_mode() && (lhs->type->non_ref()->is_record() || rhs->type->non_ref()->is_record()
                       || lhs->type->non_ref()->is_enum() || rhs->type->non_ref()->is_enum())) {
        std::string_view opname;
        switch (op) {
        case binary_op_t::mul:     opname = "operator*";  break;
        case binary_op_t::div:     opname = "operator/";  break;
        case binary_op_t::mod:     opname = "operator%";  break;
        case binary_op_t::add:     opname = "operator+";  break;
        case binary_op_t::sub:     opname = "operator-";  break;
        case binary_op_t::shl:     opname = "operator<<"; break;
        case binary_op_t::shr:     opname = "operator>>"; break;
        case binary_op_t::lt:        opname = "operator<";   break;
        case binary_op_t::le:        opname = "operator<=";  break;
        case binary_op_t::gt:        opname = "operator>";   break;
        case binary_op_t::ge:        opname = "operator>=";  break;
        case binary_op_t::spaceship: opname = "operator<=>"; break;
        case binary_op_t::eq:        opname = "operator==";  break;
        case binary_op_t::ne:        opname = "operator!=";  break;
        case binary_op_t::bit_and:   opname = "operator&";   break;
        case binary_op_t::bit_xor:   opname = "operator^";   break;
        case binary_op_t::bit_or:    opname = "operator|";   break;
        case binary_op_t::log_and:   opname = "operator&&";  break;
        case binary_op_t::log_or:    opname = "operator||";  break;
        default:                     break;
        }
        if (!opname.empty()) {
            if (lhs->type->non_ref()->is_record() && lhs->type->non_ref()->record != nullptr)
                ensure_record_complete(lhs->type->non_ref()->record, sp);
            if (rhs->type->non_ref()->is_record() && rhs->type->non_ref()->record != nullptr)
                ensure_record_complete(rhs->type->non_ref()->record, sp);

            sym_id_t             osym = m_interner.intern(opname);
            std::vector<decl_t*> mcands;
            overload_res_t       mr{};
            if (lhs->type->non_ref()->is_record()) {
                record_decl_t* lhs_rec = lhs->type->non_ref()->record;
                m_tu.types.lookup_methods(lhs_rec, osym, mcands);
                expr_t* a[1] = {rhs};
                if (m_active_parser != nullptr) {
                    if (template_decl_t* mt = lookup_template_in_record(lhs_rec, osym)) {
                        std::vector<decl_t*> mt_insts;
                        m_active_parser->resolve_func_template_call(
                            mt, {}, a, lhs_rec, lhs->type->non_ref(), lhs->is_lvalue(), sp, &mt_insts, mcands);
                        for (decl_t* fn : mt_insts) {
                            if (fn != nullptr && std::find(mcands.begin(), mcands.end(), fn) == mcands.end())
                                mcands.push_back(fn);
                        }
                    }
                }
                if (!mcands.empty())
                    mr = resolve_overload(mcands, a, lhs->type->non_ref(), lhs->is_lvalue());
            }
            std::vector<decl_t*>          free_ops;
            std::vector<template_decl_t*> free_tmpls;
            if (decl_t* fop = lookup_unqualified(osym)) {
                for (decl_t* c = fop; c != nullptr; c = c->next_overload)
                    free_ops.push_back(c);
            }
            if (template_decl_t* ft = lookup_template(osym))
                free_tmpls.push_back(ft);
            expr_t* pair_a[2] = {lhs, rhs};
            collect_adl_candidates(osym, pair_a, free_ops, free_tmpls);
            if (!free_tmpls.empty() && m_active_parser != nullptr) {
                std::vector<template_decl_t*> seen_t;
                seen_t.reserve(free_tmpls.size());
                for (template_decl_t* ft : free_tmpls) {
                    if (std::find(seen_t.begin(), seen_t.end(), ft) != seen_t.end())
                        continue;
                    seen_t.push_back(ft);
                    if (decl_t* inst = m_active_parser->resolve_func_template_call(ft, {}, pair_a, nullptr, nullptr, true, sp)) {
                        if (std::find(free_ops.begin(), free_ops.end(), inst) == free_ops.end())
                            free_ops.push_back(inst);
                    }
                }
            }
            overload_res_t fr{};
            if (!free_ops.empty())
                fr = resolve_overload(free_ops, pair_a);

            auto is_spurious_enum_record_op = [&](const decl_t* fn) -> bool {
                if (fn == nullptr || lhs->type->non_ref()->is_record() || rhs->type->non_ref()->is_record())
                    return false;
                if (fn->type == nullptr || !fn->type->is_func() || fn->type->fn.param_count != 2u)
                    return false;
                return fn->type->fn.params[0]->non_ref()->unq->is_record()
                    || fn->type->fn.params[1]->non_ref()->unq->is_record();
            };

            // Built-in enum comparison/bitwise beats an unrelated free operator reached only via user-defined conversion
            // (e.g. `ios_base::seekdir == ios_base::cur` must not call `operator==(__thread_id, __thread_id)`!).
            if (is_spurious_enum_record_op(fr.best))
                fr.best = nullptr;

            // ISO C++ [over.match.oper]/3: both member and non-member candidates compete!
            if (mr.best != nullptr && fr.best == nullptr) {
                expr_t* a[1] = {rhs};
                return resolve_member_call(lhs, osym, false, false, nullptr, a, sp);
            }
            if (fr.best != nullptr && mr.best == nullptr) {
                return check_call(make_decl_ref_direct(fr.best, sp), pair_a, sp);
            }
            if (mr.best != nullptr && fr.best != nullptr) {
                // Compare RHS parameter match quality: prefer exact or pointer-qualification match on RHS
                // (e.g. `operator<<(ostream&, const char*)` beats member `operator<<(const void*)` / `operator<<(bool)`).
                auto rhs_is_exact_or_qual = [&](type_t* pty) -> bool {
                    if (pty == nullptr)
                        return false;
                    type_t* pu   = pty->non_ref()->unq;
                    type_t* rdec = m_tu.types.decay(rhs->type->non_ref())->unq;
                    if (m_tu.types.same_type(pu, rdec, true))
                        return true;
                    if (pu->is_pointer() && rdec->is_pointer()
                        && (rdec->pointee->quals & ~pu->pointee->quals) == 0u
                        && m_tu.types.same_type(pu->pointee, rdec->pointee, true)) {
                        return true;
                    }
                    return false;
                };
                type_t* mp0  = mr.best->type->fn.param_count > 0u ? mr.best->type->fn.params[0] : nullptr;
                type_t* fp1  = fr.best->type->fn.param_count > 1u ? fr.best->type->fn.params[1] : nullptr;
                bool    m_ex = rhs_is_exact_or_qual(mp0);
                bool    f_ex = rhs_is_exact_or_qual(fp1);
                if (f_ex && !m_ex)
                    return check_call(make_decl_ref_direct(fr.best, sp), pair_a, sp);
                expr_t* a[1] = {rhs};
                return resolve_member_call(lhs, osym, false, false, nullptr, a, sp);
            }
            if (!mcands.empty() && mr.ambiguous) {
                expr_t* a[1] = {rhs};
                return resolve_member_call(lhs, osym, false, false, nullptr, a, sp);
            }

            // C++20 [over.match.oper]/3.4.3: reversed `operator==` candidates (`rhs == lhs`,
            // e.g. `std::string == std::string_view` via `operator==(string_view, type_identity_t<string_view>)`)!
            if (op == binary_op_t::eq) {
                expr_t* rev_a[2] = {rhs, lhs};
                if (rhs->type->non_ref()->is_record()) {
                    std::vector<decl_t*> rmcands;
                    m_tu.types.lookup_methods(rhs->type->non_ref()->record, osym, rmcands);
                    if (!rmcands.empty()) {
                        expr_t* a[1] = {lhs};
                        return resolve_member_call(rhs, osym, false, false, nullptr, a, sp);
                    }
                }
                if (!free_ops.empty()) {
                    overload_res_t r = resolve_overload(free_ops, rev_a);
                    if (r.best != nullptr && !is_spurious_enum_record_op(r.best))
                        return check_call(make_decl_ref_direct(r.best, sp), rev_a, sp);
                }
                if (!free_tmpls.empty() && m_active_parser != nullptr) {
                    std::vector<decl_t*>          rev_ops = free_ops;
                    std::vector<template_decl_t*> seen_t;
                    for (template_decl_t* ft : free_tmpls) {
                        if (std::find(seen_t.begin(), seen_t.end(), ft) != seen_t.end())
                            continue;
                        seen_t.push_back(ft);
                        if (decl_t* inst = m_active_parser->resolve_func_template_call(ft, {}, rev_a, nullptr, nullptr, true, sp)) {
                            if (std::find(rev_ops.begin(), rev_ops.end(), inst) == rev_ops.end())
                                rev_ops.push_back(inst);
                        }
                    }
                    if (!rev_ops.empty()) {
                        overload_res_t r = resolve_overload(rev_ops, rev_a);
                        if (r.best != nullptr && !is_spurious_enum_record_op(r.best))
                            return check_call(make_decl_ref_direct(r.best, sp), rev_a, sp);
                    }
                }
            }

            // C++20 rewritten comparison candidates: `a != b` -> `!(a == b)`.
            if (op == binary_op_t::ne) {
                sym_id_t eq_sym = m_interner.intern("operator==");
                bool     has_eq = false;
                if (lhs->type->non_ref()->is_record()) {
                    std::vector<decl_t*> mc;
                    m_tu.types.lookup_methods(lhs->type->non_ref()->record, eq_sym, mc);
                    if (!mc.empty())
                        has_eq = true;
                }
                if (!has_eq) {
                    std::vector<decl_t*>          eq_ops;
                    std::vector<template_decl_t*> eq_tmpls;
                    if (decl_t* fop = lookup_ordinary(eq_sym))
                        eq_ops.push_back(fop);
                    if (template_decl_t* ft = lookup_template(eq_sym))
                        eq_tmpls.push_back(ft);
                    collect_adl_candidates(eq_sym, pair_a, eq_ops, eq_tmpls);
                    has_eq = !eq_ops.empty() || !eq_tmpls.empty();
                }
                if (has_eq) {
                    expr_t* eq_ex = check_binary(binary_op_t::eq, lhs, rhs, sp);
                    return check_unary(unary_op_t::log_not, eq_ex, sp);
                }
            }

            // C++20 rewritten relational operators via `<=>`: `a op b` -> `(a <=> b) op 0`
            // and reversed `0 op (b <=> a)` (ISO C++20 [over.match.oper]/3.4.4)!
            if (op == binary_op_t::lt || op == binary_op_t::le
                || op == binary_op_t::gt || op == binary_op_t::ge) {
                sym_id_t sp_sym     = m_interner.intern("operator<=>");
                bool     has_direct = false;
                bool     has_rev    = false;
                if (lhs->type->non_ref()->is_record()) {
                    std::vector<decl_t*> mc;
                    m_tu.types.lookup_methods(lhs->type->non_ref()->record, sp_sym, mc);
                    if (!mc.empty())
                        has_direct = true;
                }
                if (!has_direct) {
                    std::vector<decl_t*>          sp_ops;
                    std::vector<template_decl_t*> sp_tmpls;
                    if (decl_t* fop = lookup_unqualified(sp_sym))
                        sp_ops.push_back(fop);
                    if (template_decl_t* ft = lookup_template(sp_sym))
                        sp_tmpls.push_back(ft);
                    collect_adl_candidates(sp_sym, pair_a, sp_ops, sp_tmpls);
                    has_direct = !sp_ops.empty() || !sp_tmpls.empty();
                    if (!sp_ops.empty() || !sp_tmpls.empty())
                        has_rev = true;
                }
                if (!has_rev && rhs->type->non_ref()->is_record()) {
                    std::vector<decl_t*> rmc;
                    m_tu.types.lookup_methods(rhs->type->non_ref()->record, sp_sym, rmc);
                    if (!rmc.empty())
                        has_rev = true;
                }
                if (!has_rev && lhs->type->non_ref()->is_record() && rhs->type->non_ref()->is_record()) {
                    std::vector<decl_t*>          sp_ops;
                    std::vector<template_decl_t*> sp_tmpls;
                    collect_adl_candidates(sp_sym, pair_a, sp_ops, sp_tmpls);
                    if (!sp_ops.empty() || !sp_tmpls.empty())
                        has_rev = true;
                }
                if (has_direct) {
                    if (has_rev) {
                        bool prev_spec = m_speculating;
                        bool prev_serr = m_spec_had_error;
                        auto tx        = m_undo.begin();
                        m_speculating  = true;
                        m_spec_had_error = false;
                        expr_t* cmp = check_binary(binary_op_t::spaceship, lhs, rhs, sp);
                        bool    ok  = (cmp != nullptr && !cmp->type->is_error() && !m_spec_had_error);
                        m_speculating = prev_spec;
                        if (!prev_serr)
                            m_spec_had_error = false;
                        if (ok) {
                            tx.commit();
                            if (m_tu.types.same_type(cmp->type, lhs->type, true))
                                return cmp;
                            expr_t* zero = make_int_lit(0u, false, sp, m_tu.types.int_ty());
                            return check_binary(op, cmp, zero, sp);
                        }
                        tx.rollback();
                    } else {
                        expr_t* cmp = check_binary(binary_op_t::spaceship, lhs, rhs, sp);
                        if (cmp->type->is_error() || m_tu.types.same_type(cmp->type, lhs->type, true))
                            return cmp;
                        expr_t* zero = make_int_lit(0u, false, sp, m_tu.types.int_ty());
                        return check_binary(op, cmp, zero, sp);
                    }
                }
                if (has_rev) {
                    expr_t* cmp = check_binary(binary_op_t::spaceship, rhs, lhs, sp);
                    if (cmp->type->is_error())
                        return cmp;
                    expr_t* zero = make_int_lit(0u, false, sp, m_tu.types.int_ty());
                    return check_binary(op, zero, cmp, sp);
                }
            }
        }
    }

    // ISO C++ [over.built]: convert class operand(s) with non-explicit arithmetic/enum/pointer conversion op
    // (e.g. `plain_integral<uint64_t>` in `m[0] | m[1]`) when no overloaded binary operator matched.
    // Never convert the RHS of the built-in comma operator (`decltype(expr, std::true_type())`!).
    if (cpp_mode() && op != binary_op_t::comma
        && (lhs->type->non_ref()->is_record() || rhs->type->non_ref()->is_record())) {
        auto try_conv_scalar = [&](expr_t* e) -> expr_t* {
            if (!e->type->non_ref()->is_record() || e->type->non_ref()->record == nullptr)
                return e;
            decl_t* conv = nullptr;
            auto find_sc = [&](auto&& self, record_decl_t* r) -> void {
                if (r == nullptr || conv != nullptr)
                    return;
                for (u32 i = 0; i < r->method_count; ++i) {
                    decl_t* m = r->methods[i];
                    if ((m->cxx_flags & df_conv_op) == 0 || m->is_deleted() || (m->cxx_flags & df_explicit) != 0
                        || m->type == nullptr || !m->type->is_func() || m->type->fn.ret == nullptr) {
                        continue;
                    }
                    type_t* mr = m->type->fn.ret->non_ref()->unq;
                    if (mr->is_arithmetic() || mr->is_enum() || mr->is_pointer()) {
                        conv = m;
                        return;
                    }
                }
                for (u32 bi = 0; bi < r->base_count && conv == nullptr; ++bi)
                    self(self, r->bases[bi].base);
            };
            find_sc(find_sc, e->type->non_ref()->record);
            if (conv == nullptr)
                return e;
            ensure_lazy_defined(conv);
            type_t* mr          = conv->type->fn.ret;
            expr_t* mc          = make_expr(expr_kind_t::member_call, sp,
                                            mr->is_reference() ? mr->pointee : mr->unq);
            mc->mcall.base      = e;
            mc->mcall.method    = conv;
            mc->mcall.arg_count = 0u;
            return mc;
        };
        lhs = try_conv_scalar(lhs);
        rhs = try_conv_scalar(rhs);
    }

    type_t* lt     = m_tu.types.decay(lhs->type);
    type_t* rt     = m_tu.types.decay(rhs->type);
    type_t* res_ty = m_tu.types.error_ty();

    // Vector binary operations (+, -, *, /, &, |, ^, comparisons).
    if (lt->is_vector() && rt->is_vector() && m_tu.types.same_type(lt, rt, true)) {
        bool is_cmp = (op == binary_op_t::eq || op == binary_op_t::ne
                       || op == binary_op_t::lt || op == binary_op_t::le
                       || op == binary_op_t::gt || op == binary_op_t::ge);
        if (is_cmp) {
            type_t* el = lt->vec.elem->unq;
            type_t* me = el->size == 1u ? m_tu.types.uchar_ty()
                       : el->size == 2u ? m_tu.types.ushort_ty()
                       : el->size == 4u ? m_tu.types.uint_ty()
                                        : m_tu.types.ulong_ty();
            res_ty = m_tu.types.vector_of(me, lt->vec.count, lt->vec.is_neon);
        } else {
            res_ty = lt->unq;
        }
        expr_t* e     = make_expr(expr_kind_t::binary, sp, res_ty);
        e->op         = static_cast<u8>(op);
        e->binary.lhs = lhs;
        e->binary.rhs = rhs;
        return e;
    }

    switch (op) {
    case binary_op_t::mul:
    case binary_op_t::div:
        if (!lt->is_arithmetic() || !rt->is_arithmetic()) {
            error(sp, "invalid operands to arithmetic operator");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.usual_arithmetic(lt, rt);
        break;

    case binary_op_t::mod:
    case binary_op_t::bit_and:
    case binary_op_t::bit_xor:
    case binary_op_t::bit_or:
        if (!lt->is_integer() || !rt->is_integer()) {
            error(sp, "operator requires integer operands");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.usual_arithmetic(lt, rt);
        break;

    case binary_op_t::shl:
    case binary_op_t::shr:
        if (!lt->is_integer() || !rt->is_integer()) {
            error(sp, "shift requires integer operands");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.integer_promote(lt);
        break;

    case binary_op_t::add:
        if (lt->is_arithmetic() && rt->is_arithmetic()) {
            res_ty = m_tu.types.usual_arithmetic(lt, rt);
        } else if (lt->is_pointer() && rt->is_integer()) {
            res_ty = lt;
        } else if (lt->is_integer() && rt->is_pointer()) {
            res_ty = rt;
        } else {
            error(sp, "invalid operands to binary '+'");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        break;

    case binary_op_t::sub:
        if (lt->is_arithmetic() && rt->is_arithmetic()) {
            res_ty = m_tu.types.usual_arithmetic(lt, rt);
        } else if (lt->is_pointer() && rt->is_integer()) {
            res_ty = lt;
        } else if (lt->is_pointer() && rt->is_pointer()) {
            res_ty = m_tu.types.ptrdiff_ty();
        } else {
            error(sp, "invalid operands to binary '-'");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        break;

    case binary_op_t::spaceship:
        if ((lt->is_arithmetic() && rt->is_arithmetic())
            || (lt->is_enum() && rt->is_enum() && m_tu.types.resolve_enum(lt->enm) == m_tu.types.resolve_enum(rt->enm))
            || (lt->is_pointer() && rt->is_pointer())) {
            if (cpp_mode() && lt->is_pointer() && rt->is_pointer()
                && lt->pointee->is_record() && rt->pointee->is_record()
                && lt->pointee->record != nullptr && rt->pointee->record != nullptr
                && lt->pointee->record != rt->pointee->record) {
                ensure_record_complete(lt->pointee->record, sp);
                ensure_record_complete(rt->pointee->record, sp);
                if (m_tu.types.find_base_path(lt->pointee->record, rt->pointee->record).found)
                    lhs = make_derived_to_base(lhs, lt->pointee->record, rt->pointee->record, sp);
                else if (m_tu.types.find_base_path(rt->pointee->record, lt->pointee->record).found)
                    rhs = make_derived_to_base(rhs, rt->pointee->record, lt->pointee->record, sp);
            }
            res_ty = m_tu.types.int_ty();
            if (cpp_mode() && m_tu.global_ns != nullptr) {
                if (ns_decl_t* std_ns = lookup_sub_namespace(m_tu.global_ns, m_interner.intern("std"))) {
                    bool        is_fp   = lt->is_floating() || rt->is_floating();
                    sym_id_t    ord_sym = m_interner.intern(is_fp ? "partial_ordering" : "strong_ordering");
                    if (decl_t* od = lookup_in_namespace(std_ns, ord_sym, true);
                        od != nullptr && od->kind == decl_kind_t::record_decl
                        && od->record != nullptr && od->record->is_complete) {
                        res_ty = od->record->self_type;
                    }
                }
            }
        } else {
            error(sp, "invalid operands to '<=>'");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        break;

    case binary_op_t::lt:
    case binary_op_t::le:
    case binary_op_t::gt:
    case binary_op_t::ge:
    case binary_op_t::eq:
    case binary_op_t::ne:
        if ((lt->is_arithmetic() && rt->is_arithmetic())
            || (lt->is_enum() && rt->is_enum() && m_tu.types.resolve_enum(lt->enm) == m_tu.types.resolve_enum(rt->enm))
            || (lt->is_pointer() && rt->is_pointer())
            || (lt->is_pointer() && is_null_ptr_const(rhs))
            || (rt->is_pointer() && is_null_ptr_const(lhs))
            || (lt->is_member_ptr() && rt->is_member_ptr())
            || (lt->is_member_ptr() && is_null_ptr_const(rhs))
            || (rt->is_member_ptr() && is_null_ptr_const(lhs))) {
            // ISO C++ [expr.eq]/3 & [expr.rel]/4: composite pointer conversion adjusts derived* -> base*
            // (crucial for multiple inheritance where the base subobject sits at a non-zero offset!).
            if (cpp_mode() && lt->is_pointer() && rt->is_pointer()
                && lt->pointee->is_record() && rt->pointee->is_record()
                && lt->pointee->record != nullptr && rt->pointee->record != nullptr
                && lt->pointee->record != rt->pointee->record) {
                ensure_record_complete(lt->pointee->record, sp);
                ensure_record_complete(rt->pointee->record, sp);
                if (m_tu.types.find_base_path(lt->pointee->record, rt->pointee->record).found)
                    lhs = make_derived_to_base(lhs, lt->pointee->record, rt->pointee->record, sp);
                else if (m_tu.types.find_base_path(rt->pointee->record, lt->pointee->record).found)
                    rhs = make_derived_to_base(rhs, rt->pointee->record, lt->pointee->record, sp);
            }
            res_ty = cpp_mode() ? m_tu.types.bool_ty() : m_tu.types.int_ty();
        } else {
            error(sp, "invalid operands to comparison");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        break;

    case binary_op_t::log_and:
    case binary_op_t::log_or:
        if (cpp_mode()) {
            lhs = contextual_to_bool(lhs, sp);
            rhs = contextual_to_bool(rhs, sp);
            lt  = m_tu.types.decay(lhs->type);
            rt  = m_tu.types.decay(rhs->type);
        }
        if (!lt->is_scalar() || !rt->is_scalar()) {
            error(sp, "logical operator requires scalar operands");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = cpp_mode() ? m_tu.types.bool_ty() : m_tu.types.int_ty();
        break;

    case binary_op_t::comma:
        res_ty = rhs->type;
        break;
    }

    expr_t* e     = make_expr(expr_kind_t::binary, sp, res_ty);
    e->op         = static_cast<u8>(op);
    e->binary.lhs = lhs;
    e->binary.rhs = rhs;
    if (op == binary_op_t::comma)
        e->flags |= (rhs->flags & (ef_lvalue | ef_xvalue));

    return e;
}

expr_t* sema_t::check_assign(assign_op_t op, expr_t* lhs, expr_t* rhs, span_t sp) {
    if (lhs == nullptr || rhs == nullptr || lhs->type->is_error() || rhs->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cpp_mode() && (lhs->type->non_ref()->is_record()
                       || (op != assign_op_t::simple && lhs->type->non_ref()->is_enum()))) {
        std::string_view opname;
        switch (op) {
        case assign_op_t::simple:  opname = "operator=";   break;
        case assign_op_t::mul:     opname = "operator*=";  break;
        case assign_op_t::div:     opname = "operator/=";  break;
        case assign_op_t::mod:     opname = "operator%=";  break;
        case assign_op_t::add:     opname = "operator+=";  break;
        case assign_op_t::sub:     opname = "operator-=";  break;
        case assign_op_t::shl:     opname = "operator<<="; break;
        case assign_op_t::shr:     opname = "operator>>="; break;
        case assign_op_t::bit_and: opname = "operator&=";  break;
        case assign_op_t::bit_xor: opname = "operator^=";  break;
        case assign_op_t::bit_or:  opname = "operator|=";  break;
        }
        sym_id_t osym = m_interner.intern(opname);
        if (lhs->type->non_ref()->is_record()) {
            record_decl_t*       lhs_rec = lhs->type->non_ref()->record;
            std::vector<decl_t*> mcands;
            m_tu.types.lookup_methods(lhs_rec, osym, mcands);
            bool has_mt = (m_active_parser != nullptr && lookup_template_in_record(lhs_rec, osym) != nullptr);
            if (!mcands.empty() || has_mt) {
                expr_t* a[1] = {rhs};
                if (op == assign_op_t::simple && !has_mt && !lhs_rec->has_user_copy_assign && !lhs_rec->has_user_move_assign
                    && m_tu.types.same_type(lhs_rec->self_type, rhs->type->non_ref()->unq, true)) {
                    overload_res_t mr = resolve_overload(mcands, a, lhs->type->non_ref(), lhs->is_lvalue());
                    if (mr.best != nullptr)
                        return resolve_member_call(lhs, osym, false, false, nullptr, a, sp);
                    // Fall through to implicit trivial copy-assignment when only converting `operator=(U)` exists
                    // (e.g. `std::ostreambuf_iterator<char>::operator=(char)`).
                } else {
                    return resolve_member_call(lhs, osym, false, false, nullptr, a, sp);
                }
            }
        }
        if (op != assign_op_t::simple) {
            expr_t*                       pair_a[2] = {lhs, rhs};
            std::vector<decl_t*>          free_ops;
            std::vector<template_decl_t*> free_tmpls;
            if (decl_t* fop = lookup_unqualified(osym)) {
                for (decl_t* c = fop; c != nullptr; c = c->next_overload) {
                    if (c->kind == decl_kind_t::func_decl)
                        free_ops.push_back(c);
                }
            }
            if (template_decl_t* ft = lookup_template(osym))
                free_tmpls.push_back(ft);
            collect_adl_candidates(osym, pair_a, free_ops, free_tmpls);
            if (m_active_parser != nullptr && !free_tmpls.empty()) {
                for (template_decl_t* ft : free_tmpls) {
                    if (decl_t* inst = m_active_parser->resolve_func_template_call(ft, {}, pair_a, nullptr, nullptr, true, sp)) {
                        if (std::find(free_ops.begin(), free_ops.end(), inst) == free_ops.end())
                            free_ops.push_back(inst);
                    }
                }
            }
            if (!free_ops.empty()) {
                overload_res_t fr = resolve_overload(free_ops, pair_a);
                if (fr.best != nullptr)
                    return check_call(make_decl_ref_direct(fr.best, sp), pair_a, sp);
            }
        }
    }

    if (!lhs->is_lvalue()) {
        error(sp, "expression is not assignable");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (lhs->type->is_const() || lhs->type->is_array()) {
        error(sp, "cannot assign to non-modifiable lvalue");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (op == assign_op_t::simple) {
        if (!check_assignable(lhs->type, rhs, sp, "assignment"))
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        if (cpp_mode())
            rhs = implicit_convert(rhs, lhs->type, sp);
    } else {
        type_t* lt = lhs->type->unq;
        type_t* rt = m_tu.types.decay(rhs->type);
        bool    ok = (lt->is_arithmetic() && rt->is_arithmetic())
                  || ((op == assign_op_t::add || op == assign_op_t::sub)
                      && lt->is_pointer() && rt->is_integer());
        if (!ok) {
            error(sp, "invalid operands to compound assignment");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
    }

    expr_t* e     = make_expr(expr_kind_t::assign, sp, lhs->type->unq);
    e->op         = static_cast<u8>(op);
    e->binary.lhs = lhs;
    e->binary.rhs = rhs;
    if (cpp_mode())
        e->flags |= ef_lvalue;

    return e;
}

expr_t* sema_t::check_ternary(expr_t* cond, expr_t* then_ex, expr_t* else_ex, span_t sp) {
    if (cond == nullptr || then_ex == nullptr || else_ex == nullptr)
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cond->type->is_error() || then_ex->type->is_error() || else_ex->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cpp_mode())
        cond = contextual_to_bool(cond, sp);

    if (!m_tu.types.decay(cond->type)->is_scalar()) {
        error(sp, "ternary condition must be scalar");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    type_t* tt  = m_tu.types.decay(then_ex->type);
    type_t* et  = m_tu.types.decay(else_ex->type);
    type_t* res = m_tu.types.error_ty();

    bool res_lvalue = false;
    if (tt->is_void() && et->is_void()) {
        res = m_tu.types.void_ty();
    } else if (tt->is_arithmetic() && et->is_arithmetic()) {
        // ISO C++ [expr.cond]/7: identical arithmetic types (e.g. `char ? char : char`) do not undergo integer promotion.
        if (cpp_mode() && m_tu.types.same_type(tt, et, true))
            res = tt->unq;
        else
            res = m_tu.types.usual_arithmetic(tt, et);
    } else if (tt->is_enum() && et->is_enum() && tt->enm == et->enm) {
        res = tt->unq;
    } else if (tt->is_pointer() && is_null_ptr_const(else_ex)) {
        res = tt->unq;
    } else if (et->is_pointer() && is_null_ptr_const(then_ex)) {
        res = et->unq;
    } else if (tt->is_pointer() && et->is_pointer()) {
        u8 cq = static_cast<u8>(tt->pointee->quals | et->pointee->quals);
        if (tt->is_void_ptr() || et->is_void_ptr()) {
            res = m_tu.types.ptr_of(m_tu.types.qual_of(m_tu.types.void_ty(), cq));
        } else if (cpp_mode() && tt->pointee->is_record() && et->pointee->is_record()
                   && tt->pointee->record != et->pointee->record) {
            if (m_tu.types.find_base_path(tt->pointee->record, et->pointee->record).found) {
                then_ex = make_derived_to_base(then_ex, tt->pointee->record, et->pointee->record, sp);
                res     = m_tu.types.ptr_of(m_tu.types.qual_of(et->pointee->unq, cq));
            } else if (m_tu.types.find_base_path(et->pointee->record, tt->pointee->record).found) {
                else_ex = make_derived_to_base(else_ex, et->pointee->record, tt->pointee->record, sp);
                res     = m_tu.types.ptr_of(m_tu.types.qual_of(tt->pointee->unq, cq));
            } else {
                res = m_tu.types.ptr_of(m_tu.types.qual_of(tt->pointee->unq, cq));
            }
        } else {
            res = m_tu.types.ptr_of(m_tu.types.qual_of(tt->pointee->unq, cq));
        }
    } else if (tt->is_record() && et->is_record() && tt->record == et->record) {
        u8 cq = static_cast<u8>(tt->quals | et->quals);
        res = (then_ex->is_lvalue() && else_ex->is_lvalue())
                  ? m_tu.types.qual_of(tt->unq, cq)
                  : tt->unq;
        res_lvalue = then_ex->is_lvalue() && else_ex->is_lvalue();
    } else if (cpp_mode() && tt->is_record() && et->is_record()
               && tt->record != nullptr && et->record != nullptr
               && (m_tu.types.find_base_path(et->record, tt->record).found
                   || m_tu.types.find_base_path(tt->record, et->record).found)) {
        u8 cq = static_cast<u8>(tt->quals | et->quals);
        if (m_tu.types.find_base_path(et->record, tt->record).found) {
            else_ex = make_derived_to_base(else_ex, et->record, tt->record, sp);
            res     = m_tu.types.qual_of(tt->unq, cq);
        } else {
            then_ex = make_derived_to_base(then_ex, tt->record, et->record, sp);
            res     = m_tu.types.qual_of(et->unq, cq);
        }
        res_lvalue = then_ex->is_lvalue() && else_ex->is_lvalue();
    } else if (cpp_mode() && (tt->is_record() || et->is_record())) {
        auto try_conv_branch = [&](expr_t* src, type_t* dst_ty) -> bool {
            bool prev_spec   = m_speculating;
            bool prev_serr   = m_spec_had_error;
            auto tx          = m_undo.begin();
            m_speculating    = true;
            m_spec_had_error = false;
            expr_t* conv     = implicit_convert(src, dst_ty, sp);
            bool    ok       = !m_spec_had_error && conv != nullptr && !conv->type->is_error()
                            && m_tu.types.same_type(conv->type->non_ref()->unq, dst_ty, true);
            m_speculating    = prev_spec;
            m_spec_had_error = prev_serr;
            tx.rollback();
            return ok;
        };
        bool e_to_t = tt->is_record() && try_conv_branch(else_ex, tt->unq);
        bool t_to_e = et->is_record() && try_conv_branch(then_ex, et->unq);
        if (e_to_t && !t_to_e) {
            else_ex = implicit_convert(else_ex, tt->unq, sp);
            res     = tt->unq;
        } else if (t_to_e && !e_to_t) {
            then_ex = implicit_convert(then_ex, et->unq, sp);
            res     = et->unq;
        } else {
            error(sp, "incompatible operand types in conditional expression");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
    } else {
        error(sp, "incompatible operand types in conditional expression");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    expr_t* e          = make_expr(expr_kind_t::ternary, sp, res);
    e->ternary.cond    = cond;
    e->ternary.then_ex = then_ex;
    e->ternary.else_ex = else_ex;
    if (res_lvalue)
        e->flags |= ef_lvalue;

    // ISO C++ [expr.cond]/4-5: if both operands are lvalues (or xvalues) of the same type
    // (ignoring cv-qualifiers), the conditional expression preserves glvalue category!
    if (cpp_mode() && !res->is_void() && then_ex->type != nullptr && else_ex->type != nullptr) {
        type_t* t_nr = then_ex->type->non_ref();
        type_t* e_nr = else_ex->type->non_ref();
        if (m_tu.types.same_type(t_nr->unq, e_nr->unq, true)) {
            if (then_ex->is_lvalue() && else_ex->is_lvalue()) {
                e->flags |= ef_lvalue;
                e->type   = m_tu.types.qual_of(t_nr->unq, static_cast<u8>(t_nr->quals | e_nr->quals));
            } else if (then_ex->is_xvalue() && else_ex->is_xvalue()) {
                e->flags |= ef_xvalue;
                e->type   = m_tu.types.qual_of(t_nr->unq, static_cast<u8>(t_nr->quals | e_nr->quals));
            }
        }
    }

    return e;
}

expr_t* sema_t::check_call(expr_t* callee, std::span<expr_t* const> args, span_t sp,
                           bool phase1_adl_only) {
    if (callee == nullptr || callee->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    // C++: calling a functor / lambda object via operator().
    if (cpp_mode() && callee->type->non_ref()->is_record()) {
        sym_id_t op_call_sym = m_interner.intern("operator()");
        return resolve_member_call(callee, op_call_sym, false, false, nullptr, args, sp);
    }

    // C++: calling an overloaded free function (with ADL!) or implicit member function.
    if (cpp_mode() && callee->kind == expr_kind_t::decl_ref && callee->ref.decl != nullptr
        && callee->ref.decl->kind == decl_kind_t::func_decl) {
        decl_t* head = callee->ref.decl;
        if (head->is_method() && (head->cxx_flags & df_static_member) == 0 && !m_class_stack.empty()) {
            const bool is_qual = (callee->flags & ef_qualified) != 0;
            expr_t*    this_e  = make_this_expr(sp);
            if (record_decl_t* cur_cls = m_class_stack.back(); cur_cls != nullptr && cur_cls->is_lambda
                && head->parent_rec != cur_cls) {
                sym_id_t ts = m_interner.intern("__this");
                if (m_tu.types.lookup_field(cur_cls, ts).found())
                    this_e = check_member(this_e, ts, true, sp);
            }
            record_decl_t* this_rec = nullptr;
            if (this_e->type != nullptr && this_e->type->is_pointer()
                && this_e->type->pointee->non_ref()->unq->is_record()) {
                this_rec = this_e->type->pointee->non_ref()->unq->record;
            }
            const bool valid_this = (!is_qual
                                     || (this_rec != nullptr && head->parent_rec != nullptr
                                         && (this_rec == head->parent_rec
                                             || m_tu.types.is_derived_from(this_rec, head->parent_rec))));
            if (valid_this) {
                if ((head->cxx_flags & df_explicit_obj) != 0 && head->type != nullptr && head->type->is_func()) {
                    ensure_lazy_defined(head);
                    type_t*              fn_ty = head->type;
                    std::vector<expr_t*> full_args;
                    full_args.reserve(args.size() + 1u);
                    full_args.push_back(check_unary(unary_op_t::deref, this_e, sp));
                    full_args.insert(full_args.end(), args.begin(), args.end());
                    while (full_args.size() < fn_ty->fn.param_count && head->fn.default_args != nullptr) {
                        expr_t* def = head->fn.default_args[full_args.size()];
                        if (def == nullptr)
                            break;
                        full_args.push_back(def);
                    }
                    u32 conv_n = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
                    for (u32 i = 0; i < conv_n; ++i)
                        full_args[i] = implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);
                    type_t* ret_ty = fn_ty->fn.ret;
                    expr_t* e      = make_expr(expr_kind_t::call, sp,
                                               ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
                    if (ret_ty->is_lvalue_ref())      e->flags |= ef_lvalue;
                    else if (ret_ty->is_rvalue_ref()) e->flags |= ef_xvalue;
                    e->aux         = static_cast<u32>(full_args.size());
                    e->call.callee = make_decl_ref_direct(head, callee->span);
                    e->call.args   = m_tu.ast_arena.alloc_array<expr_t*>(full_args.size());
                    std::memcpy(e->call.args, full_args.data(), full_args.size() * sizeof(expr_t*));
                    return make_bind_temp(e);
                }
                if ((is_qual || (head->cxx_flags & df_is_template_inst) != 0)
                    && head->type != nullptr && head->type->is_func()) {
                    // Already-resolved member function (qualified base call or member function template):
                    // bind `this` (adjusted to `head->parent_rec`) directly!
                    ensure_lazy_defined(head);
                    if (this_rec != nullptr && head->parent_rec != nullptr && head->parent_rec != this_rec) {
                        u8 orig_q    = this_e->type->pointee->quals;
                        this_e       = make_derived_to_base(this_e, this_rec, head->parent_rec, sp);
                        this_e->type = m_tu.types.ptr_of(m_tu.types.qual_of(head->parent_rec->self_type, orig_q));
                    }
                    type_t*              fn_ty = head->type;
                    std::vector<expr_t*> full_args(args.begin(), args.end());
                    while (full_args.size() < fn_ty->fn.param_count && head->fn.default_args != nullptr) {
                        expr_t* def = head->fn.default_args[full_args.size()];
                        if (def == nullptr)
                            break;
                        full_args.push_back(def);
                    }
                    u32 conv_n = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
                    for (u32 i = 0; i < conv_n; ++i)
                        full_args[i] = implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);
                    type_t* ret_ty = fn_ty->fn.ret;
                    expr_t* e      = make_expr(expr_kind_t::member_call, sp,
                                               ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
                    if (ret_ty->is_lvalue_ref())      e->flags |= ef_lvalue;
                    else if (ret_ty->is_rvalue_ref()) e->flags |= ef_xvalue;
                    e->flags |= ef_arrow;
                    if (is_qual)
                        e->flags |= ef_qualified;
                    e->mcall.base      = this_e;
                    e->mcall.method    = head;
                    e->mcall.arg_count = static_cast<u32>(full_args.size());
                    if (!full_args.empty()) {
                        e->mcall.args = m_tu.ast_arena.alloc_array<expr_t*>(full_args.size());
                        std::memcpy(e->mcall.args, full_args.data(), full_args.size() * sizeof(expr_t*));
                    }
                    return make_bind_temp(e);
                }
                return resolve_member_call(this_e, head->name, true, false, nullptr, args, sp);
            }
        }
        if (head->is_method() && (head->cxx_flags & df_static_member) != 0 && head->parent_rec != nullptr) {
            std::vector<decl_t*> scands;
            m_tu.types.lookup_methods(head->parent_rec, head->name, scands);
            if (scands.size() > 1u) {
                overload_res_t r = resolve_overload(scands, args, nullptr, true);
                if (r.best != nullptr) {
                    callee = make_decl_ref_direct(r.best, callee->span);
                    head   = r.best;
                }
            }
        }

        if (head->name != sym_invalid) {
            std::string_view sv = m_interner.view(head->name);
            if (sv == "__builtin_addressof" && args.size() == 1u) {
                expr_t* e        = make_expr(expr_kind_t::unary, sp, m_tu.types.ptr_of(args[0]->type->non_ref()));
                e->op            = static_cast<u8>(unary_op_t::addr_of);
                e->unary.operand = args[0];
                return e;
            }
            if (sv == "__builtin_launder" && args.size() == 1u)
                return args[0];
            if (sv.starts_with("__xf_neon_") && !args.empty()) {
                type_t* rt = m_tu.types.void_ty();
                auto vec_for_bytes = [&](type_t* elem, u32 total_bytes, bool is_neon) -> type_t* {
                    if (elem == nullptr || elem->size == 0u || (total_bytes % elem->size) != 0u)
                        return m_tu.types.error_ty();
                    return m_tu.types.vector_of(elem->unq, static_cast<u32>(total_bytes / elem->size), is_neon);
                };
                if (sv == "__xf_neon_load64" || sv == "__xf_neon_load128") {
                    type_t* pt = m_tu.types.decay(args[0]->type);
                    type_t* el = pt->is_pointer() ? pt->pointee->unq : m_tu.types.uchar_ty();
                    rt = vec_for_bytes(el, sv == "__xf_neon_load128" ? 16u : 8u, true);
                } else if (sv == "__xf_neon_store") {
                    rt = m_tu.types.void_ty();
                } else if (sv == "__xf_neon_dup64" || sv == "__xf_neon_dup128") {
                    type_t* el = args[0]->type->non_ref()->unq;
                    rt = vec_for_bytes(el, sv == "__xf_neon_dup128" ? 16u : 8u, true);
                } else if (sv == "__xf_neon_unary" && args.size() >= 2u) {
                    type_t* vt  = args[1]->type->non_ref()->unq;
                    auto    sop = eval_const_int(args[0]);
                    if (vt->is_vector() && sop.valid && sop.val == 45 /* simd_op_t::paddl */) {
                        type_t* el = vt->vec.elem->unq;
                        type_t* we = el->size == 1u ? (el->is_signed() ? m_tu.types.short_ty() : m_tu.types.ushort_ty())
                                   : el->size == 2u ? (el->is_signed() ? m_tu.types.int_ty() : m_tu.types.uint_ty())
                                                    : (el->is_signed() ? m_tu.types.long_ty() : m_tu.types.ulong_ty());
                        rt = m_tu.types.vector_of(we, vt->vec.count / 2u, vt->vec.is_neon);
                    } else {
                        rt = vt;
                    }
                } else if (sv == "__xf_neon_bin" && args.size() >= 3u) {
                    type_t* vt  = args[1]->type->non_ref()->unq;
                    auto    sop = eval_const_int(args[0]);
                    bool    is_cmp = sop.valid && sop.val >= 11 && sop.val <= 16; // ceq..tst
                    if (vt->is_vector() && is_cmp) {
                        type_t* el = vt->vec.elem->unq;
                        type_t* ue = el->size == 1u ? m_tu.types.uchar_ty()
                                   : el->size == 2u ? m_tu.types.ushort_ty()
                                   : el->size == 4u ? m_tu.types.uint_ty()
                                                    : m_tu.types.ulong_ty();
                        rt = m_tu.types.vector_of(ue, vt->vec.count, vt->vec.is_neon);
                    } else {
                        rt = vt;
                    }
                } else if (sv == "__xf_neon_tern" && args.size() >= 4u) {
                    rt = args[2]->type->non_ref()->unq;
                } else if (sv == "__xf_neon_shift" && args.size() >= 3u) {
                    type_t* vt  = args[1]->type->non_ref()->unq;
                    auto    sop = eval_const_int(args[0]);
                    if (vt->is_vector() && sop.valid && sop.val == 25 /* simd_op_t::shrn_n */) {
                        type_t* el = vt->vec.elem->unq;
                        type_t* ne = el->size == 2u ? (el->is_signed() ? m_tu.types.schar_ty() : m_tu.types.uchar_ty())
                                   : el->size == 4u ? (el->is_signed() ? m_tu.types.short_ty() : m_tu.types.ushort_ty())
                                                    : (el->is_signed() ? m_tu.types.int_ty() : m_tu.types.uint_ty());
                        rt = m_tu.types.vector_of(ne, vt->vec.count, vt->vec.is_neon);
                    } else {
                        rt = vt;
                    }
                } else if (sv == "__xf_neon_ext" && args.size() >= 3u) {
                    rt = args[0]->type->non_ref()->unq;
                } else if (sv == "__xf_neon_combine" && args.size() >= 2u) {
                    type_t* vt = args[0]->type->non_ref()->unq;
                    rt = vt->is_vector() ? m_tu.types.vector_of(vt->vec.elem, vt->vec.count * 2u, vt->vec.is_neon) : vt;
                } else if ((sv == "__xf_neon_low" || sv == "__xf_neon_high") && args.size() >= 1u) {
                    type_t* vt = args[0]->type->non_ref()->unq;
                    rt = vt->is_vector() ? m_tu.types.vector_of(vt->vec.elem, vt->vec.count / 2u, vt->vec.is_neon) : vt;
                } else if (sv == "__xf_neon_get_lane" && args.size() >= 2u) {
                    type_t* vt = args[0]->type->non_ref()->unq;
                    rt = vt->is_vector() ? vt->vec.elem : m_tu.types.ulong_ty();
                } else if (sv == "__xf_neon_set_lane" && args.size() >= 3u) {
                    rt = args[1]->type->non_ref()->unq;
                } else if (sv == "__xf_neon_reduce" && args.size() >= 2u) {
                    type_t* vt = args[1]->type->non_ref()->unq;
                    rt = vt->is_vector() ? vt->vec.elem : m_tu.types.uint_ty();
                }
                expr_t* e      = make_expr(expr_kind_t::call, sp, rt);
                e->aux         = static_cast<u32>(args.size());
                e->call.callee = callee;
                e->call.args   = m_tu.ast_arena.alloc_array<expr_t*>(args.size());
                std::memcpy(e->call.args, args.data(), args.size() * sizeof(expr_t*));
                return e;
            }
            if ((sv == "__atomic_load_n" || sv == "__atomic_add_fetch" || sv == "__atomic_sub_fetch"
                 || sv == "__atomic_and_fetch" || sv == "__atomic_or_fetch" || sv == "__atomic_xor_fetch"
                 || sv == "__atomic_fetch_add" || sv == "__atomic_fetch_sub"
                 || sv == "__atomic_fetch_and" || sv == "__atomic_fetch_or" || sv == "__atomic_fetch_xor"
                 || sv == "__atomic_exchange_n")
                && !args.empty()) {
                type_t* pt = m_tu.types.decay(args[0]->type);
                type_t* rt = pt->is_pointer() ? pt->pointee->unq : m_tu.types.llong_ty();
                expr_t* e  = make_expr(expr_kind_t::call, sp, rt);
                e->aux     = static_cast<u32>(args.size());
                e->call.callee = callee;
                e->call.args   = m_tu.ast_arena.alloc_array<expr_t*>(args.size());
                std::memcpy(e->call.args, args.data(), args.size() * sizeof(expr_t*));
                return e;
            }
        }

        std::vector<decl_t*>          cands;
        std::vector<template_decl_t*> adl_tmpls;
        for (decl_t* c = head; c != nullptr; c = c->next_overload) {
            if (c->kind == decl_kind_t::func_decl)
                cands.push_back(c);
        }
        if ((callee->flags & ef_qualified) == 0 && head->name != sym_invalid)
            collect_adl_candidates(head->name, args, cands, adl_tmpls, phase1_adl_only);

        if (cands.size() > 1u || (cands.size() == 1u && cands[0]->fn.default_args != nullptr)) {
            overload_res_t r = resolve_overload(cands, args);
            if (r.ambiguous) {
                error(sp, "call to '" + std::string(m_interner.view(head->name)) + "' is ambiguous");
                return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
            }
            if (r.best == nullptr) {
                error(sp, "no matching function for call to '" + std::string(m_interner.view(head->name)) + "'");
                return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
            }
            if (r.best->is_deleted()) {
                error(sp, "call to deleted function '" + std::string(m_interner.view(head->name)) + "'");
                return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
            }
            callee->ref.decl = r.best;
            callee->type     = r.best->type;

            if (r.best != nullptr)
                ensure_lazy_defined(r.best);

            // Append default arguments if fewer args were passed than param_count.
            type_t*              fn_ty = r.best->type;
            std::vector<expr_t*> full_args(args.begin(), args.end());
            while (full_args.size() < fn_ty->fn.param_count && r.best->fn.default_args != nullptr) {
                expr_t* def = r.best->fn.default_args[full_args.size()];
                if (def == nullptr)
                    break;
                full_args.push_back(def);
            }

            // Apply implicit conversions (e.g. derived-to-base) on arguments.
            u32 conv_n = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
            for (u32 i = 0; i < conv_n; ++i)
                full_args[i] = implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);

            type_t* ret_ty = fn_ty->fn.ret;
            expr_t* e      = make_expr(expr_kind_t::call, sp, ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
            if (ret_ty->is_lvalue_ref())
                e->flags |= ef_lvalue;
            else if (ret_ty->is_rvalue_ref())
                e->flags |= ef_xvalue;
            e->aux         = static_cast<u32>(full_args.size());
            e->call.callee = callee;
            if (!full_args.empty()) {
                e->call.args = m_tu.ast_arena.alloc_array<expr_t*>(full_args.size());
                std::memcpy(e->call.args, full_args.data(), full_args.size() * sizeof(expr_t*));
            }
            return make_bind_temp(e);
        }
    }

    if (callee->kind == expr_kind_t::decl_ref && callee->ref.decl != nullptr) {
        if (callee->ref.decl->is_deleted()) {
            error(sp, "call to deleted function '" + std::string(m_interner.view(callee->ref.decl->name)) + "'");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        ensure_lazy_defined(callee->ref.decl);
        callee->type = callee->ref.decl->type;
    }

    type_t* ct = m_tu.types.decay(callee->type);
    if (!ct->is_func_ptr()) {
        error(sp, "called object is not a function or function pointer");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    type_t* fn_ty = ct->pointee;
    bool    knr   = (fn_ty->flags & tyf_knr_func) != 0;
    bool    var   = (fn_ty->flags & tyf_variadic) != 0;

    std::vector<expr_t*> final_args(args.begin(), args.end());

    if (!knr) {
        if (final_args.size() < fn_ty->fn.param_count) {
            error(sp, "too few arguments in function call");
        } else if (!var && final_args.size() > fn_ty->fn.param_count) {
            error(sp, "too many arguments in function call");
        }

        u32 check_n = std::min<u32>(static_cast<u32>(final_args.size()), fn_ty->fn.param_count);
        for (u32 i = 0; i < check_n; ++i) {
            if (cpp_mode())
                final_args[i] = implicit_convert(final_args[i], fn_ty->fn.params[i], final_args[i]->span);
            check_assignable(fn_ty->fn.params[i], final_args[i], final_args[i]->span, "function argument");
        }
    }

    type_t* ret_ty = fn_ty->fn.ret;
    expr_t* e      = make_expr(expr_kind_t::call, sp,
                               ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
    if (ret_ty->is_lvalue_ref())
        e->flags |= ef_lvalue;
    else if (ret_ty->is_rvalue_ref())
        e->flags |= ef_xvalue;
    e->aux         = static_cast<u32>(final_args.size());
    e->call.callee = callee;

    if (!final_args.empty()) {
        e->call.args = m_tu.ast_arena.alloc_array<expr_t*>(final_args.size());
        std::memcpy(e->call.args, final_args.data(), final_args.size() * sizeof(expr_t*));
    }

    return cpp_mode() ? make_bind_temp(e) : e;
}

expr_t* sema_t::check_subscript(expr_t* base, expr_t* index, span_t sp) {
    if (base == nullptr || index == nullptr || base->type->is_error() || index->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cpp_mode() && base->type->non_ref()->is_record()) {
        sym_id_t osym = m_interner.intern("operator[]");
        expr_t*  a[1] = {index};
        return resolve_member_call(base, osym, false, false, nullptr, a, sp);
    }

    type_t* bt = m_tu.types.decay(base->type);
    type_t* it = m_tu.types.decay(index->type);

    type_t* elem_ty = nullptr;
    if (bt->is_vector() && it->is_integer()) {
        elem_ty = bt->vec.elem;
    } else if (bt->is_pointer() && it->is_integer()) {
        elem_ty = bt->pointee;
    } else if (it->is_pointer() && bt->is_integer()) {
        elem_ty = it->pointee;
    } else {
        error(sp, "subscripted value is neither array nor pointer");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    expr_t* e     = make_expr(expr_kind_t::subscript, sp, elem_ty);
    e->flags     |= ef_lvalue;
    e->binary.lhs = base;
    e->binary.rhs = index;

    return e;
}

expr_t* sema_t::check_member(expr_t* base, sym_id_t field_name, bool is_arrow, span_t sp) {
    if (base == nullptr || base->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    // C++: overloaded operator-> on class objects.
    if (cpp_mode() && is_arrow && base->type->non_ref()->is_record()) {
        sym_id_t op_arrow = m_interner.intern("operator->");
        expr_t*  res      = resolve_member_call(base, op_arrow, false, false, nullptr, {}, sp);
        if (res->kind == expr_kind_t::error_ex)
            return res;
        return check_member(res, field_name, true, sp);
    }

    type_t* rec_ty = is_arrow ? m_tu.types.decay(base->type) : base->type->non_ref();
    if (is_arrow) {
        if (!rec_ty->is_pointer()) {
            error(sp, "member reference type is not a pointer");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        rec_ty = m_tu.types.resolve_type(rec_ty->pointee);
    }

    if (!rec_ty->is_record()) {
        error(sp, "member reference base type is not a structure or union");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    record_decl_t* rec = ensure_record_complete(rec_ty->record, sp);
    if (!rec->is_complete) {
        error(sp, "incomplete definition of record type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    field_lookup_t lk = m_tu.types.lookup_field(rec, field_name);
    if (!lk.found()) {
        // Check static data members in C++ mode.
        if (cpp_mode()) {
            if (decl_t* sm = lookup_in_record(rec, field_name)) {
                check_access(sm->parent_rec, sm->access, sp, m_interner.view(field_name));
                return make_decl_ref_direct(sm, sp);
            }
        }
        error(sp, "no member named '" + std::string(m_interner.view(field_name)) + "'");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (lk.ambiguous) {
        error(sp, "member '" + std::string(m_interner.view(field_name)) + "' is ambiguous");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (cpp_mode()) {
        access_t eff_acc = lk.access;
        record_decl_t* eff_owner = lk.owner != nullptr ? lk.owner : rec;
        if (lookup_using_field_access(rec, field_name, eff_acc))
            eff_owner = rec;
        check_access(eff_owner, eff_acc, sp, m_interner.view(field_name));
    }

    // If field lives in a virtual base, insert an explicit derived_to_base adjustment on base!
    if (lk.vbase_cls != nullptr) {
        base = make_derived_to_base(base, rec, lk.vbase_cls, sp);
        if (is_arrow) {
            base->type = m_tu.types.ptr_of(m_tu.types.qual_of(lk.vbase_cls->self_type, rec_ty->quals));
        } else {
            base->type = m_tu.types.qual_of(lk.vbase_cls->self_type, rec_ty->quals);
        }
    }

    u8      add_q    = lk.field->is_mutable ? static_cast<u8>(rec_ty->quals & ~qual_const) : rec_ty->quals;
    type_t* field_ty = lk.field->type->is_reference()
                           ? lk.field->type->pointee
                           : m_tu.types.qual_of(lk.field->type, add_q);
    expr_t* e        = make_expr(expr_kind_t::member, sp, field_ty);

    if (is_arrow || base->is_lvalue() || lk.field->type->is_reference())
        e->flags |= ef_lvalue;
    else if (cpp_mode())
        e->flags |= ef_xvalue;
    if (is_arrow)
        e->flags |= ef_arrow;

    e->member.base        = base;
    e->member.field       = lk.field;
    e->member.name        = field_name;
    e->member.byte_offset = static_cast<u32>(lk.byte_offset);

    return e;
}

expr_t* sema_t::check_cast(type_t* target, expr_t* operand, span_t sp) {
    if (target == nullptr || operand == nullptr || target->is_error() || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cpp_mode() && target->is_reference()) {
        expr_t* e = make_expr(expr_kind_t::cast, sp, target->pointee);
        if (target->is_lvalue_ref())
            e->flags |= ef_lvalue;
        else if (target->is_rvalue_ref())
            e->flags |= ef_xvalue;
        e->cast.operand = operand;
        e->cast.target  = target;
        return e;
    }

    if (cpp_mode() && target->is_record() && target->record != nullptr
        && !m_tu.types.same_type(target, operand->type->non_ref(), true)) {
        expr_t* a[1] = {operand};
        return make_bind_temp(make_construct_expr(target->record, a, sp, true));
    }

    if (cpp_mode() && !target->is_record() && !target->is_void()
        && operand->type->non_ref()->is_record() && operand->type->non_ref()->record != nullptr) {
        record_decl_t* srec = ensure_record_complete(operand->type->non_ref()->record, sp);
        decl_t* best_conv  = nullptr;
        bool    exact_conv = false;
        auto scan_cast_conv = [&](auto&& self, record_decl_t* r) -> void {
            if (r == nullptr || exact_conv)
                return;
            for (u32 i = 0u; i < r->method_count; ++i) {
                decl_t* m = r->methods[i];
                if ((m->cxx_flags & df_conv_op) == 0 || m->is_deleted() || m->type == nullptr
                    || !m->type->is_func() || m->type->fn.ret == nullptr) {
                    continue;
                }
                type_t* rty = m->type->fn.ret->non_ref()->unq;
                if (m_tu.types.same_type(rty, target->unq, true)) {
                    best_conv  = m;
                    exact_conv = true;
                    return;
                }
                if (best_conv == nullptr
                    && ((target->is_arithmetic() && (rty->is_arithmetic() || rty->is_enum()))
                        || (target->is_bool() && rty->is_scalar())
                        || (target->is_pointer() && rty->is_pointer()))) {
                    best_conv = m;
                }
            }
            for (u32 bi = 0u; bi < r->base_count && !exact_conv; ++bi) {
                if (r->bases[bi].base != nullptr)
                    self(self, r->bases[bi].base);
            }
        };
        scan_cast_conv(scan_cast_conv, srec);
        if (best_conv == nullptr && m_active_parser != nullptr)
            best_conv = m_active_parser->resolve_conv_op_template(srec, target->unq, sp);
        if (best_conv != nullptr) {
            ensure_lazy_defined(best_conv);
            type_t* ret_ty      = best_conv->type->fn.ret;
            expr_t* mc          = make_expr(expr_kind_t::member_call, sp,
                                            ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
            mc->mcall.base      = operand;
            mc->mcall.method    = best_conv;
            mc->mcall.arg_count = 0u;
            if (m_tu.types.same_type(mc->type->non_ref()->unq, target->unq, true))
                return mc;
            operand = mc;
        }
    }

    if (!target->is_void() && !target->is_scalar() && !m_tu.types.same_type(target, operand->type, true)) {
        error(sp, "cannot cast to non-scalar type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (cpp_mode() && target->is_pointer() && operand->type->non_ref()->is_pointer()
        && target->pointee->is_record() && operand->type->non_ref()->pointee->is_record()
        && target->pointee->record != operand->type->non_ref()->pointee->record) {
        record_decl_t* srec = operand->type->non_ref()->pointee->record;
        record_decl_t* drec = target->pointee->record;
        if (m_tu.types.find_base_path(srec, drec).found)
            return make_derived_to_base(operand, srec, drec, sp);
    }

    expr_t* e       = make_expr(expr_kind_t::cast, sp, target->unq);
    e->cast.operand = operand;
    e->cast.target  = target;

    return e;
}

expr_t* sema_t::check_sizeof_type(type_t* target, span_t sp) {
    if (target == nullptr || target->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());

    if (target->is_record() && target->record != nullptr)
        ensure_record_complete(target->record, sp);
    target = m_tu.types.resolve_type(target);

    if (!target->is_complete() && !target->is_void()) {
        error(sp, "invalid application of 'sizeof' to an incomplete type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());
    }

    expr_t* e      = make_expr(expr_kind_t::sizeof_type, sp, m_tu.types.size_ty());
    e->cast.target = target;

    return e;
}

expr_t* sema_t::check_sizeof_expr(expr_t* operand, span_t sp) {
    if (operand == nullptr || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());

    expr_t* e       = make_expr(expr_kind_t::sizeof_expr, sp, m_tu.types.size_ty());
    e->cast.operand = operand;
    e->cast.target  = operand->type;

    return e;
}

expr_t* sema_t::check_alignof_type(type_t* target, span_t sp) {
    if (target == nullptr || target->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());

    if (target->is_record() && target->record != nullptr)
        ensure_record_complete(target->record, sp);
    target = m_tu.types.resolve_type(target);

    if (!target->is_complete() && !target->is_void()) {
        error(sp, "invalid application of '_Alignof' to an incomplete type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());
    }

    expr_t* e      = make_expr(expr_kind_t::alignof_type, sp, m_tu.types.size_ty());
    e->cast.target = target;

    return e;
}

expr_t* sema_t::check_return(expr_t* value, span_t sp) {
    type_t* cur_fn_ty = m_tu.fn_type(m_current_func);
    if (m_current_func == nullptr || cur_fn_ty == nullptr || !cur_fn_ty->is_func())
        return value;

    type_t* ret_ty = m_tu.types.resolve_type(cur_fn_ty->fn.ret);
    if (ret_ty->contains_auto()) {
        // ISO C++ [dcl.spec.auto]/10: deduce `auto`/`decltype(auto)` return type on the first
        // non-dependent/non-auto `return` statement so subsequent recursive calls see the deduced type!
        if (value == nullptr || (value->type != nullptr && !value->type->is_error() && !value->type->contains_auto())) {
            type_t* deduced = (value != nullptr) ? deduce_auto_type(ret_ty, value, sp) : m_tu.types.void_ty();
            if (deduced != nullptr && !deduced->is_error() && !deduced->contains_auto()) {
                type_t*              ft = cur_fn_ty;
                std::vector<type_t*> ptypes(ft->fn.params, ft->fn.params + ft->fn.param_count);
                type_t*              nt = m_tu.types.func_of(deduced, ptypes,
                                                             (ft->flags & tyf_variadic) != 0,
                                                             false, ft->flags);
                m_tu.set_fn_type(m_current_func, nt);
                ret_ty = deduced;
            } else {
                return value;
            }
        } else {
            return value;
        }
    }
    if (ret_ty->is_void()) {
        if (value != nullptr && !value->type->is_void() && !value->type->is_error())
            error(sp, "void function should not return a value");
        return value;
    }

    if (value != nullptr) {
        if (cpp_mode()) {
            // ISO C++23 [class.copy.elision]/3: implicit move on returning a local non-volatile
            // automatic object or rvalue-reference variable/param (never lvalue references or const).
            if (!ret_ty->is_lvalue_ref() && value->kind == expr_kind_t::decl_ref
                && value->ref.decl != nullptr
                && (value->ref.decl->kind == decl_kind_t::var_decl
                    || value->ref.decl->kind == decl_kind_t::param_decl)
                && (value->ref.decl->storage & (sc_static | sc_extern | sc_thread_local)) == 0
                && value->ref.decl->type != nullptr
                && (!value->ref.decl->type->is_reference() || value->ref.decl->type->is_rvalue_ref())
                && !value->ref.decl->type->non_ref()->is_const()
                && !value->ref.decl->type->non_ref()->is_volatile()) {
                value->flags = static_cast<u16>((value->flags & ~ef_lvalue) | ef_xvalue);
            }
            value = implicit_convert(value, ret_ty, sp);
            if (ret_ty->is_record() && ret_ty->record != nullptr) {
                bool has_mv = (ret_ty->record->move_ctor != nullptr && !ret_ty->record->move_ctor->is_deleted());
                if (!value->is_lvalue() && has_mv)
                    ensure_lazy_defined(ret_ty->record->move_ctor);
                else if (ret_ty->record->copy_ctor != nullptr && !ret_ty->record->copy_ctor->is_deleted())
                    ensure_lazy_defined(ret_ty->record->copy_ctor);
            }
        }
        check_assignable(ret_ty, value, sp, "return statement");
    }

    return value;
}

const_val_t sema_t::eval_const_int(const expr_t* e) const noexcept {
    if (e == nullptr)
        return {};

    switch (e->kind) {
    case expr_kind_t::int_lit:
    case expr_kind_t::char_lit:
    case expr_kind_t::offsetof_ex:
        return const_val_t{static_cast<i64>(e->uval), e->is_unsigned_lit(), true};

    case expr_kind_t::bool_lit:
    case expr_kind_t::noexcept_ex:
        return const_val_t{static_cast<i64>(e->uval != 0u ? 1 : 0), false, true};

    case expr_kind_t::cxx_cast:
        return eval_const_int(e->cast.operand);

    case expr_kind_t::decl_ref:
        if (e->ref.decl != nullptr && e->ref.decl->kind == decl_kind_t::enum_const_decl)
            return const_val_t{e->ref.decl->enum_value, false, true};
        if (e->ref.decl != nullptr && e->ref.decl->kind == decl_kind_t::var_decl
            && m_tu.var_init(e->ref.decl) != nullptr
            && (e->ref.decl->is_constexpr()
                || (e->ref.decl->type != nullptr && e->ref.decl->type->is_const()
                    && e->ref.decl->type->is_integer()))) {
            return eval_const_int(m_tu.var_init(e->ref.decl));
        }
        return {};

    case expr_kind_t::sizeof_type:
    case expr_kind_t::sizeof_expr: {
        const type_t* t = m_tu.types.resolve_type_unqual(e->cast.target);
        if (t == nullptr || (!t->is_complete() && !t->is_void()))
            return {};
        u64 sz = t->is_void() ? 1u : t->size;
        return const_val_t{static_cast<i64>(sz), true, true};
    }

    case expr_kind_t::alignof_type: {
        type_t* t = e->cast.target;
        if (t == nullptr || (!t->is_complete() && !t->is_void()))
            return {};
        return const_val_t{static_cast<i64>(t->align), true, true};
    }

    case expr_kind_t::cast: {
        const_val_t sub = eval_const_int(e->cast.operand);
        if (!sub.valid)
            return {};

        type_t* dst = e->cast.target;
        if (dst == nullptr || !dst->is_scalar())
            return {};

        if (dst->is_bool())
            return const_val_t{sub.val != 0 ? 1 : 0, false, true};

        u64 v = static_cast<u64>(sub.val);
        if (dst->size == 1u)
            v = dst->is_signed() ? static_cast<u64>(static_cast<i64>(static_cast<i8>(v))) : (v & 0xffu);
        else if (dst->size == 2u)
            v = dst->is_signed() ? static_cast<u64>(static_cast<i64>(static_cast<i16>(v))) : (v & 0xffffu);
        else if (dst->size == 4u)
            v = dst->is_signed() ? static_cast<u64>(static_cast<i64>(static_cast<i32>(v))) : (v & 0xffffffffu);

        return const_val_t{static_cast<i64>(v), !dst->is_signed(), true};
    }

    case expr_kind_t::unary: {
        const_val_t sub = eval_const_int(e->unary.operand);
        if (!sub.valid)
            return {};

        switch (static_cast<unary_op_t>(e->op)) {
        case unary_op_t::plus:    return sub;
        case unary_op_t::minus:   return const_val_t{static_cast<i64>(-static_cast<u64>(sub.val)), sub.is_unsigned, true};
        case unary_op_t::bit_not: return const_val_t{static_cast<i64>(~static_cast<u64>(sub.val)), sub.is_unsigned, true};
        case unary_op_t::log_not: return const_val_t{sub.val == 0 ? 1 : 0, false, true};
        default:                  return {};
        }
    }

    case expr_kind_t::ternary: {
        const_val_t c = eval_const_int(e->ternary.cond);
        if (!c.valid)
            return {};

        return eval_const_int(c.val != 0 ? e->ternary.then_ex : e->ternary.else_ex);
    }

    case expr_kind_t::binary: {
        auto op = static_cast<binary_op_t>(e->op);
        if (op == binary_op_t::comma)
            return eval_const_int(e->binary.rhs);

        const_val_t l = eval_const_int(e->binary.lhs);
        if (!l.valid)
            return {};

        if (op == binary_op_t::log_and) {
            if (l.val == 0)
                return const_val_t{0, false, true};
            const_val_t r = eval_const_int(e->binary.rhs);
            return r.valid ? const_val_t{r.val != 0 ? 1 : 0, false, true} : const_val_t{};
        }

        if (op == binary_op_t::log_or) {
            if (l.val != 0)
                return const_val_t{1, false, true};
            const_val_t r = eval_const_int(e->binary.rhs);
            return r.valid ? const_val_t{r.val != 0 ? 1 : 0, false, true} : const_val_t{};
        }

        const_val_t r = eval_const_int(e->binary.rhs);
        if (!r.valid)
            return {};

        bool uns = l.is_unsigned || r.is_unsigned;
        u64  lu  = static_cast<u64>(l.val);
        u64  ru  = static_cast<u64>(r.val);

        switch (op) {
        case binary_op_t::mul:     return const_val_t{static_cast<i64>(lu * ru), uns, true};
        case binary_op_t::div:
            if (ru == 0)
                return {};
            if (uns)
                return const_val_t{static_cast<i64>(lu / ru), true, true};
            return const_val_t{(l.val == INT64_MIN && r.val == -1) ? INT64_MIN : l.val / r.val, false, true};
        case binary_op_t::mod:
            if (ru == 0)
                return {};
            if (uns)
                return const_val_t{static_cast<i64>(lu % ru), true, true};
            return const_val_t{(l.val == INT64_MIN && r.val == -1) ? 0 : l.val % r.val, false, true};
        case binary_op_t::add:     return const_val_t{static_cast<i64>(lu + ru), uns, true};
        case binary_op_t::sub:     return const_val_t{static_cast<i64>(lu - ru), uns, true};
        case binary_op_t::shl:     return const_val_t{static_cast<i64>(lu << (ru & 63u)), l.is_unsigned, true};
        case binary_op_t::shr:
            return const_val_t{
                l.is_unsigned ? static_cast<i64>(lu >> (ru & 63u)) : (l.val >> (ru & 63u)),
                l.is_unsigned,
                true,
            };
        case binary_op_t::bit_and: return const_val_t{static_cast<i64>(lu & ru), uns, true};
        case binary_op_t::bit_xor: return const_val_t{static_cast<i64>(lu ^ ru), uns, true};
        case binary_op_t::bit_or:  return const_val_t{static_cast<i64>(lu | ru), uns, true};
        case binary_op_t::lt:        return const_val_t{(uns ? (lu < ru) : (l.val < r.val)) ? 1 : 0, false, true};
        case binary_op_t::le:        return const_val_t{(uns ? (lu <= ru) : (l.val <= r.val)) ? 1 : 0, false, true};
        case binary_op_t::gt:        return const_val_t{(uns ? (lu > ru) : (l.val > r.val)) ? 1 : 0, false, true};
        case binary_op_t::ge:        return const_val_t{(uns ? (lu >= ru) : (l.val >= r.val)) ? 1 : 0, false, true};
        case binary_op_t::spaceship: {
            bool less = uns ? (lu < ru) : (l.val < r.val);
            bool eq   = (lu == ru);
            return const_val_t{less ? -1 : (eq ? 0 : 1), false, true};
        }
        case binary_op_t::eq:        return const_val_t{(lu == ru) ? 1 : 0, false, true};
        case binary_op_t::ne:      return const_val_t{(lu != ru) ? 1 : 0, false, true};
        case binary_op_t::comma:   return r;
        default:                   return {};
        }
    }

    default:
        if (cpp_mode()) {
            constexpr_result_t r = eval_constexpr(e, m_tu, m_interner, const_cast<sema_t*>(this));
            if (r.ok && !r.is_float)
                return const_val_t{r.ival, r.is_unsigned, true};
        }
        return {};
    }
}

} // namespace xf
