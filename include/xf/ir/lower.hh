#pragma once

#include "xf/front/ast.hh"
#include "xf/ir/ir.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"

namespace xf::ir {

struct lower_options_t {
    target_spec_t target;
    bool          release_ast_after = false;
};

// Lower a type-checked translation unit into a verified xf::ir::module_t.
module_t lower_tu(tu_t&          tu,
                  interner_t&    interner,
                  diag_engine_t& diag,
                  lower_options_t opts = {});

} // namespace xf::ir
