#pragma once

#include <string>

#include "xf/ir/ir.hh"

namespace xf::backend {

// Emit LLVM 17..23 opaque-pointer textual IR (.ll) for a verified xf::ir::module_t.
std::string emit_llvm_ir(const ir::module_t& mod);

} // namespace xf::backend
