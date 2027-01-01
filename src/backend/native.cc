#include "xf/backend/native.hh"

#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstring>
#include <memory>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

#include "native_common.hh"
#include "xf/ir/opt.hh"
#include "xf/support/hash.hh"
#include "xf/support/small_vec.hh"
#include "xf/support/thread_pool.hh"

namespace xf::backend {

namespace {

void mix_abi_arg(u64& h1, u64& h2, const ir::abi_arg_t& a) noexcept {
    u64 v = static_cast<u64>(a.kind)
          | (static_cast<u64>(a.direct_ty) << 8)
          | (static_cast<u64>(a.zext ? 1u : 0u) << 16)
          | (static_cast<u64>(a.sext ? 1u : 0u) << 17)
          | (static_cast<u64>(a.size) << 20);
    h1 = hash_u64(h1 ^ v);
    h2 = hash_u64(h2 ^ ((static_cast<u64>(a.align) << 32) | a.coerce_tys.size()));
    for (ir::val_ty_t vt : a.coerce_tys) {
        h1 = hash_u64(h1 ^ static_cast<u64>(vt));
        h2 = hash_u64((h2 * 0x9e3779b97f4a7c15ULL) ^ static_cast<u64>(vt));
    }
}

void mix_abi_sig(u64& h1, u64& h2, const ir::abi_sig_t& s) noexcept {
    mix_abi_arg(h1, h2, s.ret);
    h1 = hash_u64(h1 ^ (static_cast<u64>(s.params.size()) | (static_cast<u64>(s.is_variadic ? 1u : 0u) << 32)));
    h2 = hash_u64(h2 ^ static_cast<u64>(s.fixed_params));
    for (const ir::abi_arg_t& p : s.params)
        mix_abi_arg(h1, h2, p);
}

void mix_str(u64& h1, u64& h2, std::string_view sv) noexcept {
    u64 sh = hash_str(sv);
    h1     = hash_u64(h1 ^ sh);
    h2     = hash_u64(h2 ^ (sh * 0xbf58476d1ce4e5b9ULL ^ sv.size()));
}

// Compute a 128-bit module-independent content hash of `fn`'s IR.
// Returns false if `fn` is not a self-contained LinkOnceOdr/WeakOdr function (e.g. touches internal symbols).
bool hash_func_ir_for_cache(const ir::func_t& fn, const ir::module_t& mod, u64& out_lo, u64& out_hi) noexcept {
    if (fn.is_declaration || fn.blocks.empty())
        return false;
    if (fn.linkage != ir::linkage_t::linkonce_odr && fn.linkage != ir::linkage_t::weak_odr)
        return false;

    u64 h1 = 0x243f6a8885a308d3ULL;
    u64 h2 = 0x13198a2e03707344ULL;

    h1 = hash_u64(h1 ^ (static_cast<u64>(fn.linkage) | (static_cast<u64>(fn.visibility) << 8)
                        | (static_cast<u64>(fn.dso_local ? 1u : 0u) << 16)));
    mix_str(h1, h2, fn.comdat);
    mix_str(h1, h2, fn.section);
    mix_abi_sig(h1, h2, fn.sig);

    if (fn.personality_fn != ir::invalid_id) {
        if (fn.personality_fn >= mod.funcs.size()
            || mod.funcs[fn.personality_fn].linkage == ir::linkage_t::internal) {
            return false;
        }
        mix_str(h1, h2, mod.funcs[fn.personality_fn].name);
    }

    h1 = hash_u64(h1 ^ fn.blocks.size());
    h2 = hash_u64(h2 ^ fn.insts.size());

    for (const ir::block_t& bb : fn.blocks) {
        h1 = hash_u64(h1 ^ (static_cast<u64>(bb.id) | (static_cast<u64>(bb.insts.size()) << 32)));
        for (u32 iid : bb.insts) {
            const ir::inst_t& ins = fn.insts[iid];
            u64 hdr = static_cast<u64>(ins.id)
                    | (static_cast<u64>(ins.op) << 24)
                    | (static_cast<u64>(ins.ty) << 32)
                    | (static_cast<u64>(ins.flags) << 40);
            h1 = hash_u64(h1 ^ hdr);
            h2 = hash_u64(h2 ^ ((static_cast<u64>(ins.align) << 32) | (ins.payload & 0xFFFFu)));
            for (u32 opv : fn.inst_ops(ins)) {
                h1 = hash_u64(h1 ^ opv);
                h2 = hash_u64((h2 * 0x9e3779b97f4a7c15ULL) ^ opv);
            }
            if (ins.op == ir::op_t::const_int || ins.op == ir::op_t::alloca_op) {
                h1 = hash_u64(h1 ^ ins.imm_u64());
                h2 = hash_u64(h2 ^ (ins.imm_u64() + 0x517cc1b727220a95ULL));
            } else if (ins.op == ir::op_t::const_float) {
                h1 = hash_u64(h1 ^ ins.payload);
                h2 = hash_u64(h2 ^ ~ins.payload);
            } else if (ins.op == ir::op_t::param) {
                h1 = hash_u64(h1 ^ ins.target_id);
            } else if ((ins.op == ir::op_t::call || ins.op == ir::op_t::invoke || ins.op == ir::op_t::func_addr)
                       && ins.target_id != ir::invalid_id) {
                if (ins.target_id >= mod.funcs.size()
                    || mod.funcs[ins.target_id].linkage == ir::linkage_t::internal) {
                    return false;
                }
                mix_str(h1, h2, mod.funcs[ins.target_id].name);
            } else if ((ins.op == ir::op_t::global_addr || ins.op == ir::op_t::eh_typeid)
                       && ins.target_id != ir::invalid_id) {
                if (ins.target_id >= mod.globals.size()
                    || mod.globals[ins.target_id].linkage == ir::linkage_t::internal
                    || mod.globals[ins.target_id].tls != ir::tls_model_t::none) {
                    return false;
                }
                mix_str(h1, h2, mod.globals[ins.target_id].name);
            } else if (ins.op == ir::op_t::landingpad) {
                for (u32 cg : fn.catch_globals(ins)) {
                    if (cg >= mod.globals.size()
                        || mod.globals[cg].linkage == ir::linkage_t::internal) {
                        return false;
                    }
                    mix_str(h1, h2, mod.globals[cg].name);
                }
            }
            if ((ins.op == ir::op_t::call || ins.op == ir::op_t::invoke)
                && ins.sig_id != ir::invalid_id && ins.sig_id < mod.sigs.size()) {
                mix_abi_sig(h1, h2, mod.sigs[ins.sig_id]);
            }
            if (ins.op == ir::op_t::br || ins.op == ir::op_t::cond_br
                || ins.op == ir::op_t::invoke || ins.op == ir::op_t::switch_op) {
                h1 = hash_u64(h1 ^ ins.payload);
            }
            if (ins.op == ir::op_t::phi) {
                for (const ir::phi_incoming_t& pi : fn.phi_in(ins))
                    h1 = hash_u64(h1 ^ (static_cast<u64>(pi.block_id) | (static_cast<u64>(pi.val_id) << 32)));
            }
            if (ins.op == ir::op_t::switch_op) {
                for (const ir::switch_case_t& sc : fn.switch_cases(ins)) {
                    h1 = hash_u64(h1 ^ static_cast<u64>(sc.value));
                    h2 = hash_u64(h2 ^ sc.block_id);
                }
            }
        }
    }

    out_lo = h1;
    out_hi = h2;

    return true;
}

ir::odr_abi_arg_t to_odr_abi_arg(const ir::abi_arg_t& a) {
    ir::odr_abi_arg_t r;
    r.kind      = a.kind;
    r.direct_ty = a.direct_ty;
    r.coerce_tys.assign(a.coerce_tys.begin(), a.coerce_tys.end());
    r.size      = a.size;
    r.align     = a.align;
    r.zext      = a.zext;
    r.sext      = a.sext;

    return r;
}

ir::odr_abi_sig_t to_odr_abi_sig(const ir::abi_sig_t& s) {
    ir::odr_abi_sig_t r;
    r.ret          = to_odr_abi_arg(s.ret);
    r.is_variadic  = s.is_variadic;
    r.fixed_params = s.fixed_params;
    r.params.reserve(s.params.size());
    for (const ir::abi_arg_t& p : s.params)
        r.params.push_back(to_odr_abi_arg(p));

    return r;
}

std::shared_ptr<ir::odr_compiled_entry_t> build_compiled_entry(const ir::odr_compiled_key_t& key,
                                                               const detail::compiled_func_t& cf,
                                                               const ir::module_t&            mod) {
    auto                         ent = std::make_shared<ir::odr_compiled_entry_t>();
    ent->key                         = key;
    ent->code                        = cf.code;
    ent->asm_text                    = cf.asm_text;

    struct cg_id_pair_t {
        u32 old_id = 0u;
        u32 new_id = 0u;
    };
    small_vec_t<cg_id_pair_t, 16> fn_remap;
    small_vec_t<cg_id_pair_t, 16> gl_remap;

    auto map_fn = [&](u32 old_fid) -> u32 {
        if (old_fid >= mod.funcs.size() || mod.funcs[old_fid].linkage == ir::linkage_t::internal)
            return ir::invalid_id;
        for (const cg_id_pair_t& kv : fn_remap) {
            if (kv.old_id == old_fid)
                return kv.new_id;
        }
        u32               nid = static_cast<u32>(ent->ref_funcs.size());
        const ir::func_t& f   = mod.funcs[old_fid];
        ent->ref_funcs.push_back(ir::odr_func_ref_t{f.name, to_odr_abi_sig(f.sig), !f.is_declaration});
        fn_remap.push_back(cg_id_pair_t{old_fid, nid});
        return nid;
    };

    auto map_gl = [&](u32 old_gid) -> u32 {
        if (old_gid >= mod.globals.size() || mod.globals[old_gid].linkage == ir::linkage_t::internal)
            return ir::invalid_id;
        for (const cg_id_pair_t& kv : gl_remap) {
            if (kv.old_id == old_gid)
                return kv.new_id;
        }
        u32                 nid = static_cast<u32>(ent->ref_globals.size());
        const ir::global_t& g   = mod.globals[old_gid];
        ent->ref_globals.push_back(ir::odr_global_ref_t{g.name, g.is_const, g.byte_size, g.align, g.visibility});
        gl_remap.push_back(cg_id_pair_t{old_gid, nid});
        return nid;
    };

    ent->relocs.reserve(cf.relocs.size());
    for (const detail::obj_reloc_t& rel : cf.relocs) {
        ir::odr_compiled_reloc_t r;
        r.offset   = rel.offset;
        r.kind     = static_cast<u8>(rel.kind);
        r.sym_kind = static_cast<u8>(rel.sym_kind);
        r.ext_name = rel.ext_name;
        r.addend   = rel.addend;
        if (rel.sym_kind == detail::sym_ref_kind_t::func) {
            r.sym_id = map_fn(rel.sym_id);
            if (r.sym_id == ir::invalid_id)
                return nullptr;
        } else if (rel.sym_kind == detail::sym_ref_kind_t::global) {
            r.sym_id = map_gl(rel.sym_id);
            if (r.sym_id == ir::invalid_id)
                return nullptr;
        } else {
            r.sym_id = rel.sym_id;
        }
        ent->relocs.push_back(std::move(r));
    }

    ent->cfi.reserve(cf.cfi.size());
    for (const detail::cfi_event_t& c : cf.cfi) {
        ent->cfi.push_back(ir::odr_compiled_cfi_t{c.code_off, static_cast<u8>(c.op), c.reg, c.offset});
    }

    ent->call_sites.reserve(cf.call_sites.size());
    for (const detail::eh_call_site_t& cs : cf.call_sites) {
        ir::odr_compiled_eh_site_t ocs;
        ocs.start_off   = cs.start_off;
        ocs.length      = cs.length;
        ocs.lpad_off    = cs.lpad_off;
        ocs.has_cleanup = cs.has_cleanup;
        ocs.catch_globals.reserve(cs.catch_globals.size());
        for (u32 cg : cs.catch_globals) {
            u32 mg = map_gl(cg);
            if (mg == ir::invalid_id)
                return nullptr;
            ocs.catch_globals.push_back(mg);
        }
        ent->call_sites.push_back(std::move(ocs));
    }

    ent->eh_type_table.reserve(cf.eh_type_table.size());
    for (u32 tg : cf.eh_type_table) {
        if (tg == ir::invalid_id) {
            ent->eh_type_table.push_back(ir::invalid_id);
        } else {
            u32 mg = map_gl(tg);
            if (mg == ir::invalid_id)
                return nullptr;
            ent->eh_type_table.push_back(mg);
        }
    }

    ent->const_pool.reserve(cf.const_pool.size());
    for (const detail::rodata_const_t& rc : cf.const_pool) {
        ent->const_pool.push_back(ir::odr_compiled_rodata_t{rc.align, rc.bytes});
    }

    return ent;
}

detail::compiled_func_t materialize_compiled_entry(u32                                 fid,
                                                   const ir::odr_compiled_entry_t&     ent,
                                                   ir::module_t&                       mod,
                                                   std::unordered_map<std::string, u32>& fn_map,
                                                   std::unordered_map<std::string, u32>& gl_map) {
    detail::compiled_func_t cf;
    cf.func_id  = fid;
    cf.code     = ent.code;
    cf.asm_text = ent.asm_text;

    std::vector<u32> local_fns(ent.ref_funcs.size(), ir::invalid_id);
    for (std::size_t i = 0u; i < ent.ref_funcs.size(); ++i) {
        const ir::odr_func_ref_t& rf = ent.ref_funcs[i];
        auto                      it = fn_map.find(rf.name);
        if (it != fn_map.end()) {
            local_fns[i] = it->second;
        } else {
            ir::func_t stub;
            stub.name           = rf.name;
            stub.sig            = ir::odr_to_abi_sig(rf.sig);
            stub.is_declaration = true;
            stub.linkage        = ir::linkage_t::external;
            u32 nfid            = mod.add_func(std::move(stub));
            fn_map[rf.name]     = nfid;
            local_fns[i]        = nfid;
        }
    }

    std::vector<u32> local_gls(ent.ref_globals.size(), ir::invalid_id);
    for (std::size_t i = 0u; i < ent.ref_globals.size(); ++i) {
        const ir::odr_global_ref_t& rg = ent.ref_globals[i];
        auto                        it = gl_map.find(rg.name);
        if (it != gl_map.end()) {
            local_gls[i] = it->second;
        } else {
            ir::global_t g;
            g.name           = rg.name;
            g.is_declaration = true;
            g.is_const       = rg.is_const;
            g.byte_size      = rg.byte_size;
            g.align          = rg.align;
            g.visibility     = rg.visibility;
            g.linkage        = ir::linkage_t::external;
            u32 ngid         = mod.add_global(std::move(g));
            gl_map[rg.name]  = ngid;
            local_gls[i]     = ngid;
        }
    }

    cf.relocs.reserve(ent.relocs.size());
    for (const ir::odr_compiled_reloc_t& r : ent.relocs) {
        detail::obj_reloc_t rel;
        rel.offset   = r.offset;
        rel.kind     = static_cast<detail::reloc_kind_t>(r.kind);
        rel.sym_kind = static_cast<detail::sym_ref_kind_t>(r.sym_kind);
        rel.ext_name = r.ext_name;
        rel.addend   = r.addend;
        if (rel.sym_kind == detail::sym_ref_kind_t::func)
            rel.sym_id = local_fns[r.sym_id];
        else if (rel.sym_kind == detail::sym_ref_kind_t::global)
            rel.sym_id = local_gls[r.sym_id];
        else
            rel.sym_id = r.sym_id;
        cf.relocs.push_back(std::move(rel));
    }

    cf.cfi.reserve(ent.cfi.size());
    for (const ir::odr_compiled_cfi_t& c : ent.cfi) {
        cf.cfi.push_back(detail::cfi_event_t{c.code_off, static_cast<detail::cfi_op_t>(c.op), c.reg, c.offset});
    }

    cf.call_sites.reserve(ent.call_sites.size());
    for (const ir::odr_compiled_eh_site_t& ocs : ent.call_sites) {
        detail::eh_call_site_t cs;
        cs.start_off   = ocs.start_off;
        cs.length      = ocs.length;
        cs.lpad_off    = ocs.lpad_off;
        cs.has_cleanup = ocs.has_cleanup;
        cs.catch_globals.reserve(ocs.catch_globals.size());
        for (u32 mg : ocs.catch_globals)
            cs.catch_globals.push_back(local_gls[mg]);
        cf.call_sites.push_back(std::move(cs));
    }

    cf.eh_type_table.reserve(ent.eh_type_table.size());
    for (u32 tg : ent.eh_type_table) {
        cf.eh_type_table.push_back(tg == ir::invalid_id ? ir::invalid_id : local_gls[tg]);
    }

    cf.const_pool.reserve(ent.const_pool.size());
    for (const ir::odr_compiled_rodata_t& rc : ent.const_pool) {
        cf.const_pool.push_back(detail::rodata_const_t{rc.align, rc.bytes});
    }

    return cf;
}

#ifdef XF_VERIFY_MEMO
void verify_compiled_match(const detail::compiled_func_t& fresh,
                           const detail::compiled_func_t& cached,
                           const ir::module_t&            mod) {
    assert(fresh.code == cached.code && "XF_VERIFY_MEMO: compiled ODR cache code mismatch");
    assert(fresh.relocs.size() == cached.relocs.size() && "XF_VERIFY_MEMO: compiled ODR cache reloc count mismatch");
    for (std::size_t i = 0u; i < fresh.relocs.size(); ++i) {
        const auto& a = fresh.relocs[i];
        const auto& b = cached.relocs[i];
        assert(a.offset == b.offset && a.kind == b.kind && a.sym_kind == b.sym_kind && a.addend == b.addend
               && "XF_VERIFY_MEMO: compiled ODR cache reloc field mismatch");
        if (a.sym_kind == detail::sym_ref_kind_t::func)
            assert(mod.funcs[a.sym_id].name == mod.funcs[b.sym_id].name);
        else if (a.sym_kind == detail::sym_ref_kind_t::global)
            assert(mod.globals[a.sym_id].name == mod.globals[b.sym_id].name);
        else if (a.sym_kind == detail::sym_ref_kind_t::external_rt)
            assert(a.ext_name == b.ext_name);
        else
            assert(a.sym_id == b.sym_id);
    }
    assert(fresh.cfi.size() == cached.cfi.size() && "XF_VERIFY_MEMO: compiled ODR cache CFI count mismatch");
    assert(fresh.const_pool.size() == cached.const_pool.size() && "XF_VERIFY_MEMO: compiled ODR cache const_pool mismatch");
    for (std::size_t i = 0u; i < fresh.const_pool.size(); ++i)
        assert(fresh.const_pool[i].align == cached.const_pool[i].align
               && fresh.const_pool[i].bytes == cached.const_pool[i].bytes);
    assert(fresh.call_sites.size() == cached.call_sites.size());
    assert(fresh.eh_type_table.size() == cached.eh_type_table.size());
}
#endif

} // namespace

native_result_t compile_native(ir::module_t& mod, const native_options_t& opts) {
    using clock_t = std::chrono::steady_clock;

    native_result_t res;

    // 1. Pre-codegen IR lowering (va_arg) + module-level targeted inlining and dead stripping (-O2+).
    auto t_opt0 = clock_t::now();

    for (ir::func_t& fn : mod.funcs) {
        if (!fn.is_declaration && !fn.blocks.empty())
            ir::lower_va_arg_func(fn, mod.target.arch);
    }

    u32 n_threads = opts.threads;
    if (n_threads == 0u) {
        unsigned hc = std::thread::hardware_concurrency();
        n_threads   = hc > 0u ? hc : 1u;
    }

    std::vector<u8> pre_cleaned;
    if (opts.opt_level >= 2u)
        res.opt_stats.inlined_calls = ir::run_module_inline_and_strip(mod, n_threads, &pre_cleaned);

    // 2. Collect surviving defined functions and probe compiled-code ODR cache BEFORE per-function opt/codegen.
    std::vector<u32> def_fids;
    def_fids.reserve(mod.funcs.size());
    for (u32 fid = 0u; fid < mod.funcs.size(); ++fid) {
        if (!mod.funcs[fid].is_declaration && !mod.funcs[fid].blocks.empty())
            def_fids.push_back(fid);
    }

    std::vector<detail::compiled_func_t>                         compiled(def_fids.size());
    std::vector<std::shared_ptr<const ir::odr_compiled_entry_t>> hit_entries(def_fids.size());
    std::vector<std::shared_ptr<ir::odr_compiled_entry_t>>       built_entries(def_fids.size());
    std::vector<ir::opt_stats_t>                                 per_fn_stats(def_fids.size());

    const bool use_cg_cache = (opts.odr_cache != nullptr && !def_fids.empty());
    const u32  cg_flags     = static_cast<u32>(mod.target.arch)
                            | (opts.opt_level << 8)
                            | (static_cast<u32>(opts.pic ? 1u : 0u) << 16)
                            | (static_cast<u32>(opts.emit_asm ? 1u : 0u) << 17);

    auto t_cg0 = clock_t::now();
    res.opt_wall_ns = static_cast<u64>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t_cg0 - t_opt0).count());

    // 3. Fully parallel per-function cache-probe + SSA opt + critical-edge split + regalloc + codegen!
    auto run_one = [&](std::size_t idx) {
        ir::func_t&            fn = mod.funcs[def_fids[idx]];
        ir::odr_compiled_key_t miss_key;
        bool                   want_publish = false;

        // Only probe/cache non-trivial functions (>= 20 insts) where opt+codegen outweighs hash+copy.
        if (use_cg_cache && fn.insts.size() >= 20u) {
            u64 hlo = 0u;
            u64 hhi = 0u;
            if (hash_func_ir_for_cache(fn, mod, hlo, hhi)) {
                ir::odr_compiled_key_t key{fn.name, hlo, hhi, cg_flags};
                if (auto ent = opts.odr_cache->lookup_compiled(key)) {
                    opts.odr_cache->record_cg_hit();
                    hit_entries[idx] = std::move(ent);
#ifndef XF_VERIFY_MEMO
                    return;
#endif
                } else {
                    opts.odr_cache->record_cg_miss();
                    if (opts.odr_readers_remaining == nullptr
                        || opts.odr_readers_remaining->load(std::memory_order_acquire) > 1u) {
                        miss_key     = std::move(key);
                        want_publish = true;
                    }
                }
            }
        }

        if (opts.opt_level > 0u) {
            u32  fid     = def_fids[idx];
            bool cleaned = (fid < pre_cleaned.size() && pre_cleaned[fid] != 0u);
            per_fn_stats[idx] = ir::optimize_func(fn, opts.opt_level, cleaned);
        }
        ir::split_critical_edges(fn);
        if (mod.target.arch == ir::arch_t::aarch64)
            compiled[idx] = detail::codegen_aarch64(mod, fn, opts.opt_level, opts.emit_asm);
        else
            compiled[idx] = detail::codegen_x86_64(mod, fn, opts.opt_level, opts.emit_asm);

        if (want_publish)
            built_entries[idx] = build_compiled_entry(miss_key, compiled[idx], mod);
    };

    // Dispatch largest functions first (LPT) while keeping `compiled[idx]` in original `def_fids` order.
    std::vector<std::size_t> work_order(def_fids.size());
    for (std::size_t i = 0u; i < def_fids.size(); ++i)
        work_order[i] = i;
    if (def_fids.size() >= 8u && n_threads > 1u) {
        std::sort(work_order.begin(), work_order.end(), [&](std::size_t a, std::size_t b) {
            return mod.funcs[def_fids[a]].insts.size() > mod.funcs[def_fids[b]].insts.size();
        });
    }

    thread_pool_t::global().parallel_for(work_order.size(), n_threads, [&](std::size_t wi) {
        run_one(work_order[wi]);
    });

    for (const ir::opt_stats_t& s : per_fn_stats) {
        res.opt_stats.sroa_splits      += s.sroa_splits;
        res.opt_stats.promoted_allocas += s.promoted_allocas;
        res.opt_stats.folded_insts     += s.folded_insts;
        res.opt_stats.gvn_elim         += s.gvn_elim;
        res.opt_stats.dse_elim         += s.dse_elim;
        res.opt_stats.dce_elim         += s.dce_elim;
        res.opt_stats.licm_hoisted     += s.licm_hoisted;
        res.opt_stats.cfg_merges       += s.cfg_merges;
    }

    if (use_cg_cache) {
        bool any_hit = false;
        for (const auto& h : hit_entries) {
            if (h != nullptr) {
                any_hit = true;
                break;
            }
        }
        if (any_hit) {
            std::unordered_map<std::string, u32> fn_map;
            std::unordered_map<std::string, u32> gl_map;
            fn_map.reserve(mod.funcs.size() * 2u);
            for (u32 fi = 0u; fi < mod.funcs.size(); ++fi)
                fn_map.emplace(mod.funcs[fi].name, fi);
            gl_map.reserve(mod.globals.size() * 2u);
            for (u32 gi = 0u; gi < mod.globals.size(); ++gi)
                gl_map.emplace(mod.globals[gi].name, gi);

            for (std::size_t idx = 0u; idx < def_fids.size(); ++idx) {
                if (hit_entries[idx] == nullptr)
                    continue;
                detail::compiled_func_t mat =
                    materialize_compiled_entry(def_fids[idx], *hit_entries[idx], mod, fn_map, gl_map);
#ifdef XF_VERIFY_MEMO
                verify_compiled_match(compiled[idx], mat, mod);
#else
                compiled[idx] = std::move(mat);
#endif
            }
        }

        bool want_cg_publish = true;
        if (opts.odr_readers_remaining != nullptr) {
            if (opts.odr_readers_remaining->fetch_sub(1u, std::memory_order_acq_rel) == 1u)
                want_cg_publish = false;
        }
        if (want_cg_publish) {
            std::vector<std::shared_ptr<ir::odr_compiled_entry_t>> to_publish;
            for (auto& bp : built_entries) {
                if (bp != nullptr)
                    to_publish.push_back(std::move(bp));
            }
            if (!to_publish.empty())
                opts.odr_cache->publish_compiled(std::move(to_publish));
        }
    }

    auto t_cg1          = clock_t::now();
    res.codegen_wall_ns = static_cast<u64>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t_cg1 - t_cg0).count());

    // 4. Emit direct ELF64 relocatable object (and optional .s assembly output).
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
