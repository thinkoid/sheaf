#pragma once

#include "xf/ir/ir.hh"
#include "xf/support/types.hh"

namespace xf::ir {

struct opt_options_t {
    u32  opt_level     = 0u; // 0 = none, 1 = fast SSA, 2+ = full SSA + LICM + inline
    u32  threads       = 0u; // 0 = auto, 1 = single-threaded
    bool verify_passes = false;
};

struct opt_stats_t {
    u32 sroa_splits      = 0u;
    u32 promoted_allocas = 0u;
    u32 folded_insts     = 0u;
    u32 gvn_elim         = 0u;
    u32 dse_elim         = 0u;
    u32 dce_elim         = 0u;
    u32 licm_hoisted     = 0u;
    u32 inlined_calls    = 0u;
    u32 cfg_merges       = 0u;
};

// Run the parallel per-function SSA optimization pipeline on a verified module.
opt_stats_t optimize_module(module_t& mod, const opt_options_t& opts);

// Compact unreachable blocks and dead instructions in a single function.
void compact_func(func_t& fn);

// Split critical CFG edges targeting blocks that contain SSA phi nodes.
void split_critical_edges(func_t& fn);

// Lower target-specific va_arg instructions into standard SSA memory operations.
void lower_va_arg_func(func_t& fn, arch_t arch);

} // namespace xf::ir
