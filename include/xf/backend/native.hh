#pragma once

#include <atomic>
#include <string>
#include <vector>

#include "xf/ir/ir.hh"
#include "xf/ir/odr_cache.hh"
#include "xf/ir/opt.hh"
#include "xf/support/types.hh"

namespace xf::backend {

struct native_options_t {
    u32                       opt_level             = 0u;
    bool                      pic                   = false;
    bool                      debug_info            = false;
    u32                       threads               = 0u;
    bool                      emit_asm              = false;
    ir::odr_cache_t*          odr_cache             = nullptr;
    std::atomic<std::size_t>* odr_readers_remaining = nullptr;
};

struct native_result_t {
    bool            ok = true;
    std::string     error;
    std::vector<u8> elf_bytes;
    std::string     asm_text;
    u64             opt_wall_ns     = 0u;
    u64             codegen_wall_ns = 0u;
    u64             elf_wall_ns     = 0u;
    ir::opt_stats_t opt_stats;
};

// Optimize and compile a verified xf::ir::module_t directly to an ELF64 .o (and optional .s).
native_result_t compile_native(ir::module_t& mod, const native_options_t& opts);

} // namespace xf::backend
