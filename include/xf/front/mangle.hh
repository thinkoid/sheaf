#pragma once

#include <string>

#include "xf/front/ast.hh"
#include "xf/support/interner.hh"

namespace xf {

enum class ctor_kind_t : u8 {
    complete = 1, // C1
    base     = 2, // C2
};

enum class dtor_kind_t : u8 {
    deleting = 0, // D0
    complete = 1, // D1
    base     = 2, // D2
};

// Itanium C++ ABI §5.1 name mangling.
std::string mangle_decl(const decl_t* d, const interner_t& interner);
std::string mangle_ctor(const decl_t* d, ctor_kind_t kind, const interner_t& interner);
std::string mangle_dtor(const decl_t* d, dtor_kind_t kind, const interner_t& interner);
std::string mangle_type(const type_t* ty, const interner_t& interner);
std::string mangle_record_name(const record_decl_t* rec, const interner_t& interner);

// Itanium special ABI symbols.
std::string mangle_vtable(const record_decl_t* rec, const interner_t& interner);
std::string mangle_vtt(const record_decl_t* rec, const interner_t& interner);
std::string mangle_ctor_vtable(const record_decl_t* derived, u64 offset, const record_decl_t* base,
                               const interner_t& interner);
std::string mangle_rtti(const type_t* ty, const interner_t& interner);
std::string mangle_rtti_name(const type_t* ty, const interner_t& interner);
std::string mangle_rtti_name_string(const type_t* ty, const interner_t& interner);
std::string mangle_guard(const decl_t* var, const interner_t& interner);

// Non-virtual & virtual this-adjusting thunks (and covariant return thunks).
std::string mangle_nv_thunk(const decl_t* fn, i64 this_adj, i64 ret_adj,
                            bool is_dtor, dtor_kind_t dk, const interner_t& interner);
std::string mangle_v_thunk(const decl_t* fn, i64 vcall_off, i64 ret_adj,
                           bool is_dtor, dtor_kind_t dk, const interner_t& interner);

} // namespace xf
