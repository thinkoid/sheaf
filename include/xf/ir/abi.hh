#pragma once

#include "xf/front/type.hh"
#include "xf/ir/ir.hh"

namespace xf::ir {

// Map a scalar C/C++ front-end type to its flat xf::ir value type.
val_ty_t lower_scalar_type(const type_t* ty) noexcept;

// Classify a single C/C++ return or parameter type according to AAPCS64 or SysV AMD64.
abi_arg_t classify_abi_type(const type_t*        ty,
                            target_spec_t        target,
                            bool                 is_return,
                            bool                 char_is_signed,
                            const type_system_t* ts = nullptr);

// Classify a full C/C++ function type into a target-specific abi_sig_t.
abi_sig_t classify_func_sig(const type_t*        fn_ty,
                            target_spec_t        target,
                            bool                 char_is_signed,
                            const type_system_t* ts = nullptr);

// Compute total byte size of a coerced ABI representation.
u32 coerce_byte_size(const abi_arg_t& arg) noexcept;

} // namespace xf::ir
