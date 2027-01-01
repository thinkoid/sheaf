#pragma once

#include <atomic>

#include "xf/front/ast.hh"
#include "xf/ir/ir.hh"
#include "xf/ir/odr_cache.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"

namespace xf::ir {

struct lower_timing_t {
    u64 lower_wall_ns  = 0u;
    u64 lower_user_ns  = 0u;
    u64 verify_wall_ns = 0u;
    u64 verify_user_ns = 0u;
};

struct lower_options_t {
    target_spec_t              target;
    bool                       release_ast_after     = false;
    lower_timing_t*            timing                = nullptr;
    odr_cache_t*               odr_cache             = nullptr;
    u64                        odr_lookup_digest     = 0u;
    u64                        odr_dialect_flags     = 0u;
    std::atomic<std::size_t>*  odr_readers_remaining = nullptr;
};

// Lower a type-checked translation unit into a verified xf::ir::module_t.
module_t lower_tu(tu_t&          tu,
                  interner_t&    interner,
                  diag_engine_t& diag,
                  lower_options_t opts = {});

} // namespace xf::ir
