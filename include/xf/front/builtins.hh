#pragma once

#include <span>
#include <string_view>
#include <vector>

#include "xf/front/ast.hh"
#include "xf/support/interner.hh"
#include "xf/support/types.hh"

namespace xf {

class sema_t;

enum class builtin_trait_kind_t : u8 {
    none = 0,

    // Unary type predicates -> bool
    is_void,
    is_null_pointer,
    is_integral,
    is_floating_point,
    is_array,
    is_bounded_array,
    is_unbounded_array,
    is_pointer,
    is_lvalue_reference,
    is_rvalue_reference,
    is_reference,
    is_member_object_pointer,
    is_member_function_pointer,
    is_member_pointer,
    is_enum,
    is_scoped_enum,
    is_union,
    is_class,
    is_function,
    is_fundamental,
    is_arithmetic,
    is_scalar,
    is_object,
    is_compound,
    is_const,
    is_volatile,
    is_trivial,
    is_trivially_copyable,
    is_standard_layout,
    is_pod,
    is_literal_type,
    is_empty,
    is_polymorphic,
    is_abstract,
    is_final,
    is_aggregate,
    is_signed,
    is_unsigned,
    has_virtual_destructor,
    has_unique_object_representations,
    is_destructible,
    is_trivially_destructible,
    is_nothrow_destructible,
    is_trivially_relocatable,
    is_trivially_equality_comparable,
    is_implicit_lifetime,
    has_trivial_constructor,
    has_trivial_copy,
    has_trivial_assign,
    has_trivial_destructor,
    has_nothrow_constructor,
    has_nothrow_copy,
    has_nothrow_assign,

    // Binary / N-ary type predicates -> bool
    is_same,
    is_base_of,
    is_virtual_base_of,
    is_convertible,
    is_nothrow_convertible,
    is_assignable,
    is_trivially_assignable,
    is_nothrow_assignable,
    is_constructible,
    is_trivially_constructible,
    is_nothrow_constructible,
    is_layout_compatible,
    is_pointer_interconvertible_base_of,
    reference_binds_to_temporary,
    is_invocable,
    is_nothrow_invocable,

    // Numeric type queries -> size_t
    array_rank,
    array_extent,
    datasizeof,
};

enum class builtin_type_xform_t : u8 {
    none = 0,
    remove_cv,
    remove_const,
    remove_volatile,
    remove_reference,
    remove_cvref,
    remove_pointer,
    remove_extent,
    remove_all_extents,
    add_pointer,
    add_lvalue_reference,
    add_rvalue_reference,
    decay,
    make_signed,
    make_unsigned,
    underlying_type,
    type_pack_element,
};

// Classify a compiler builtin identifier name (returns ::none if unrecognized).
builtin_trait_kind_t classify_builtin_trait(std::string_view name) noexcept;
builtin_type_xform_t classify_builtin_type_xform(std::string_view name) noexcept;

// Populate sym_id_t-indexed O(1) lookup tables for builtin traits and type transforms.
void init_builtin_sym_tables(interner_t&      interner,
                             std::vector<u8>& out_traits,
                             std::vector<u8>& out_xforms);

// Returns true if `name` is supported by `__has_builtin(name)`.
bool has_compiler_builtin(std::string_view name) noexcept;
bool has_compiler_feature(std::string_view name) noexcept;
bool has_compiler_attribute(std::string_view name) noexcept;

// Evaluate a type-trait predicate or numeric query over concrete types (and optional extent dim).
u64 eval_builtin_trait(builtin_trait_kind_t kind,
                       std::span<type_t* const> type_args,
                       u64 extra_dim,
                       sema_t& sema);

// Evaluate a type-transforming builtin (`__remove_cv(T)`, `__decay(T)`, `__underlying_type(E)`, etc.).
type_t* eval_builtin_type_xform(builtin_type_xform_t kind,
                                std::span<type_t* const> type_args,
                                u64 extra_idx,
                                sema_t& sema);

} // namespace xf
