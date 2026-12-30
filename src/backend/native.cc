#include "xf/backend/native.hh"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <sstream>
#include <thread>
#include <vector>

#include "native_common.hh"
#include "xf/ir/opt.hh"

namespace xf::backend {

native_result_t compile_native(ir::module_t& mod, const native_options_t& opts) {
    using clock_t = std::chrono::steady_clock;

    native_result_t res;

    // 1. Pre-codegen IR lowering (va_arg) + parallel SSA optimization pipeline.
    auto t_opt0 = clock_t::now();

    for (ir::func_t& fn : mod.funcs) {
        if (!fn.is_declaration && !fn.blocks.empty())
            ir::lower_va_arg_func(fn, mod.target.arch);
    }

    if (opts.opt_level > 0u) {
        ir::opt_options_t oopts;
        oopts.opt_level = opts.opt_level;
        oopts.threads   = opts.threads;
        res.opt_stats   = ir::optimize_module(mod, oopts);
    }

    for (ir::func_t& fn : mod.funcs) {
        if (!fn.is_declaration && !fn.blocks.empty())
            ir::split_critical_edges(fn);
    }

    auto t_opt1     = clock_t::now();
    res.opt_wall_ns = static_cast<u64>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t_opt1 - t_opt0).count());

    // 2. Parallel per-function instruction selection, linear-scan regalloc, and machine encoding.
    auto t_cg0 = clock_t::now();

    std::vector<u32> def_fids;
    def_fids.reserve(mod.funcs.size());
    for (u32 fid = 0u; fid < mod.funcs.size(); ++fid) {
        if (!mod.funcs[fid].is_declaration && !mod.funcs[fid].blocks.empty())
            def_fids.push_back(fid);
    }

    std::vector<detail::compiled_func_t> compiled(def_fids.size());

    u32 n_threads = opts.threads;
    if (n_threads == 0u) {
        unsigned hc = std::thread::hardware_concurrency();
        n_threads   = hc > 0u ? hc : 1u;
    }

    auto compile_fn = [&](std::size_t idx) {
        const ir::func_t& fn = mod.funcs[def_fids[idx]];
        if (mod.target.arch == ir::arch_t::aarch64)
            compiled[idx] = detail::codegen_aarch64(mod, fn, opts.opt_level, opts.emit_asm);
        else
            compiled[idx] = detail::codegen_x86_64(mod, fn, opts.opt_level, opts.emit_asm);
    };

    if (n_threads <= 1u || def_fids.size() < 8u) {
        for (std::size_t i = 0u; i < def_fids.size(); ++i)
            compile_fn(i);
    } else {
        u32                      workers = std::min<u32>(n_threads, static_cast<u32>(def_fids.size()));
        std::atomic<std::size_t> next_i{0u};
        std::vector<std::thread> pool;
        pool.reserve(workers);
        for (u32 w = 0u; w < workers; ++w) {
            pool.emplace_back([&]() {
                for (;;) {
                    std::size_t idx = next_i.fetch_add(1u, std::memory_order_relaxed);
                    if (idx >= def_fids.size())
                        break;
                    compile_fn(idx);
                }
            });
        }
        for (std::thread& th : pool)
            th.join();
    }

    auto t_cg1          = clock_t::now();
    res.codegen_wall_ns = static_cast<u64>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t_cg1 - t_cg0).count());

    // 3. Emit direct ELF64 relocatable object (and optional .s assembly output).
    auto t_elf0 = clock_t::now();

    if (opts.emit_asm) {
        std::ostringstream os;
        for (const detail::compiled_func_t& cf : compiled)
            os << cf.asm_text;
        res.asm_text = os.str();
    } else {
        res.elf_bytes = detail::emit_elf_object(mod, compiled, opts.debug_info);
    }

    auto t_elf1     = clock_t::now();
    res.elf_wall_ns = static_cast<u64>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t_elf1 - t_elf0).count());

    return res;
}

} // namespace xf::backend
