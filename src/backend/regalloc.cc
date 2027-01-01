#include "native_common.hh"

#include <algorithm>
#include <limits>
#include <unordered_map>
#include <vector>

namespace xf::backend::detail {

namespace {

template <typename Fn>
void for_each_succ(const func_t& fn, u32 bid, Fn&& cb) {
    const block_t& b = fn.blocks[bid];
    if (b.insts.empty())
        return;

    const inst_t& term = fn.insts[b.insts.back()];
    switch (term.op) {
    case op_t::br:
        cb(term.bb_true());
        break;
    case op_t::cond_br:
    case op_t::invoke:
        cb(term.bb_true());
        if (term.bb_false() != term.bb_true())
            cb(term.bb_false());
        break;
    case op_t::switch_op: {
        u32 def_bb = term.bb_true();
        cb(def_bb);
        auto cases = fn.switch_cases(term);
        for (std::size_t i = 0u; i < cases.size(); ++i) {
            u32 tgt = cases[i].block_id;
            if (tgt == def_bb)
                continue;
            bool dup = false;
            for (std::size_t j = 0u; j < i; ++j) {
                if (cases[j].block_id == tgt) {
                    dup = true;
                    break;
                }
            }
            if (!dup)
                cb(tgt);
        }
        break;
    }
    default:
        break;
    }
}

bool is_remat_inst(const inst_t& ins) noexcept {
    switch (ins.op) {
    case op_t::const_int:
    case op_t::const_null:
    case op_t::undef:
    case op_t::alloca_op:
    case op_t::eh_typeid:
        return true;
    default:
        return false;
    }
}

bool is_wide_ty(val_ty_t ty) noexcept {
    return ty == val_ty_t::i128 || ty == val_ty_t::v128 || ty == val_ty_t::v256;
}

bool is_call_clobber_inst(const inst_t& ins) noexcept {
    switch (ins.op) {
    case op_t::call:
    case op_t::invoke:
    case op_t::memcpy_op:
    case op_t::memset_op:
    case op_t::resume:
        return true;
    case op_t::sdiv:
    case op_t::udiv:
    case op_t::srem:
    case op_t::urem:
        return ins.ty == val_ty_t::i128; // Calls compiler-rt helper.
    default:
        return false;
    }
}

struct interval_t {
    u32         vreg          = invalid_id;
    reg_class_t rclass        = reg_class_t::none;
    u32         start         = 0u;
    u32         end           = 0u;
    bool        crosses_call  = false;
    u8          hint_reg      = 255u; // Preferred physical reg (255 = none)
    u32         coal_partner  = invalid_id;
    u32         use_count     = 0u;
    u64         weight        = 1u;   // Loop-nesting-weighted def+use frequency
};

// Bitset helper for backward dataflow liveness.
struct bitset_t {
    std::vector<u64> words;

    explicit bitset_t(std::size_t nbits = 0u)
        : words((nbits + 63u) / 64u, 0u) {}

    void set(u32 bit) noexcept { words[bit >> 6] |= (u64{1} << (bit & 63u)); }
    void clear(u32 bit) noexcept { words[bit >> 6] &= ~(u64{1} << (bit & 63u)); }
    bool test(u32 bit) const noexcept { return (words[bit >> 6] & (u64{1} << (bit & 63u))) != 0u; }

    bool or_with(const bitset_t& o) noexcept {
        bool changed = false;
        for (std::size_t i = 0u; i < words.size(); ++i) {
            u64 nw = words[i] | o.words[i];
            if (nw != words[i]) {
                words[i] = nw;
                changed  = true;
            }
        }
        return changed;
    }

    bool assign_union_diff(const bitset_t& use, const bitset_t& out, const bitset_t& def) noexcept {
        bool changed = false;
        for (std::size_t i = 0u; i < words.size(); ++i) {
            u64 nw = use.words[i] | (out.words[i] & ~def.words[i]);
            if (nw != words[i]) {
                words[i] = nw;
                changed  = true;
            }
        }
        return changed;
    }
};

} // namespace

std::vector<u32> build_eh_type_table(const func_t& fn) {
    std::vector<u32> table;
    auto             add_unique = [&](u32 gid) {
        if (std::find(table.begin(), table.end(), gid) == table.end())
            table.push_back(gid);
    };

    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            if (ins.op == op_t::landingpad) {
                for (u32 cg : fn.catch_globals(ins))
                    add_unique(cg);
            } else if (ins.op == op_t::eh_typeid) {
                add_unique(ins.target_id);
            }
        }
    }

    return table;
}

u32 eh_typeid_for_global(const std::vector<u32>& table, u32 global_id) noexcept {
    for (std::size_t i = 0u; i < table.size(); ++i) {
        if (table[i] == global_id)
            return static_cast<u32>(i + 1u);
    }

    return 0u;
}

regalloc_result_t run_linear_scan(const func_t& fn, const reg_bank_config_t& cfg, bool enable_opt) {
    regalloc_result_t res;
    u32               nb = static_cast<u32>(fn.blocks.size());
    u32               ni = static_cast<u32>(fn.insts.size());
    res.locs.resize(ni);

    if (nb == 0u)
        return res;

    // 1. Compute RPO block layout, keeping landingpads at the end for cold-path locality.
    if (nb == 1u) {
        res.block_order.push_back(0u);
    } else {
        std::vector<u32> postorder;
        postorder.reserve(nb);
        std::vector<u8> vis(nb, 0u);
        auto            dfs = [&](auto&& self, u32 b) -> void {
            vis[b] = 1u;
            // For cond_br, visit bb_false before bb_true in postorder so RPO places bb_true
            // (typically the hot loop body or likely branch) immediately after b as fallthrough.
            const block_t& blk = fn.blocks[b];
            if (!blk.insts.empty() && fn.insts[blk.insts.back()].op == op_t::cond_br) {
                const inst_t& term = fn.insts[blk.insts.back()];
                u32           bf   = term.bb_false();
                u32           bt   = term.bb_true();
                if (bf < nb && !vis[bf])
                    self(self, bf);
                if (bt < nb && !vis[bt])
                    self(self, bt);
            } else {
                for_each_succ(fn, b, [&](u32 s) {
                    if (s < nb && !vis[s])
                        self(self, s);
                });
            }
            postorder.push_back(b);
        };
        dfs(dfs, 0u);

        std::vector<u32> rpo(postorder.rbegin(), postorder.rend());
        // Stable-partition landingpad blocks after regular blocks while keeping b0 first.
        std::vector<u32> hot_blocks;
        std::vector<u32> cold_blocks;
        hot_blocks.reserve(rpo.size());
        for (u32 b : rpo) {
            bool is_lp = (b != 0u && !fn.blocks[b].insts.empty()
                          && fn.insts[fn.blocks[b].insts.front()].op == op_t::landingpad);
            if (is_lp)
                cold_blocks.push_back(b);
            else
                hot_blocks.push_back(b);
        }
        res.block_order = std::move(hot_blocks);
        res.block_order.insert(res.block_order.end(), cold_blocks.begin(), cold_blocks.end());
    }

    // 2. Compute loop nesting depth per block (for loop-weighted spill heuristics) and use counts.
    std::vector<u8> loop_depth(nb, 0u);
    if (nb > 1u && enable_opt) {
        std::vector<u32>              rpo_pos(nb, invalid_id);
        std::vector<std::vector<u32>> preds(nb);
        for (u32 i = 0u; i < res.block_order.size(); ++i)
            rpo_pos[res.block_order[i]] = i;
        for (u32 b : res.block_order) {
            for_each_succ(fn, b, [&](u32 s) {
                if (s < nb && rpo_pos[s] != invalid_id)
                    preds[s].push_back(b);
            });
        }
        std::vector<u32> in_loop_stamp(nb, 0u);
        std::vector<u32> work;
        u32              stamp = 0u;
        for (u32 b : res.block_order) {
            for_each_succ(fn, b, [&](u32 h) {
                if (h < nb && rpo_pos[h] != invalid_id && rpo_pos[h] <= rpo_pos[b]) {
                    ++stamp;
                    in_loop_stamp[h] = stamp;
                    if (loop_depth[h] < 4u)
                        ++loop_depth[h];
                    work.clear();
                    if (b != h) {
                        in_loop_stamp[b] = stamp;
                        if (loop_depth[b] < 4u)
                            ++loop_depth[b];
                        work.push_back(b);
                    }
                    while (!work.empty()) {
                        u32 cur = work.back();
                        work.pop_back();
                        for (u32 p : preds[cur]) {
                            if (in_loop_stamp[p] != stamp && rpo_pos[p] > rpo_pos[h]) {
                                in_loop_stamp[p] = stamp;
                                if (loop_depth[p] < 4u)
                                    ++loop_depth[p];
                                work.push_back(p);
                            }
                        }
                    }
                }
            });
        }
    }

    static constexpr u64 k_depth_weight[5] = {1u, 10u, 100u, 1000u, 10000u};

    std::vector<u8>  needs_alloc(ni, 0u);
    std::vector<u32> use_counts(ni, 0u);
    std::vector<u64> use_weights(ni, 0u);

    for (u32 b : res.block_order) {
        u64 bw = k_depth_weight[loop_depth[b]];
        for (u32 iid : fn.blocks[b].insts) {
            const inst_t& ins = fn.insts[iid];
            use_weights[iid] += bw;
            for (u32 op : fn.inst_ops(ins)) {
                if (op < ni) {
                    ++use_counts[op];
                    use_weights[op] += bw;
                }
            }
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                    if (inc.val_id < ni) {
                        ++use_counts[inc.val_id];
                        use_weights[inc.val_id] += bw;
                    }
                }
            }
        }
    }

    u32 stack_cursor = 0u;
    auto alloc_stack_bytes = [&](u32 bytes, u32 align) -> u32 {
        stack_cursor = (stack_cursor + align - 1u) & ~(align - 1u);
        u32 off      = stack_cursor;
        stack_cursor += bytes;
        return off;
    };

    for (u32 b : res.block_order) {
        for (u32 iid : fn.blocks[b].insts) {
            const inst_t& ins = fn.insts[iid];
            if (ins.ty == val_ty_t::void_ty) {
                res.locs[iid].kind = alloc_kind_t::none;
                continue;
            }
            if (is_remat_inst(ins)) {
                res.locs[iid].kind = alloc_kind_t::remat;
                continue;
            }
            if (is_wide_ty(ins.ty)) {
                u32 sz                  = val_ty_bytes(ins.ty);
                res.locs[iid].kind      = alloc_kind_t::mem_wide;
                res.locs[iid].stack_off = alloc_stack_bytes(sz, 16u);
                continue;
            }
            if (use_counts[iid] == 0u && ins.op != op_t::call && ins.op != op_t::invoke
                && ins.op != op_t::landingpad && ins.op != op_t::eh_selector) {
                res.locs[iid].kind = alloc_kind_t::none;
                continue;
            }

            reg_class_t rc       = (is_float_ty(ins.ty) || ins.ty == val_ty_t::v64)
                                       ? reg_class_t::fp : reg_class_t::gp;
            res.locs[iid].rclass = rc;
            needs_alloc[iid]     = 1u;
        }
    }

    // 3. Assign linear program points to blocks and instructions, and collect call positions.
    std::vector<u32> block_start(nb, 0u);
    std::vector<u32> block_end(nb, 0u);
    std::vector<u32> inst_pos(ni, 0u);
    std::vector<u32> call_positions;

    u32 cur_pos = 0u;
    for (u32 b : res.block_order) {
        block_start[b] = cur_pos;
        cur_pos += 2u;
        for (u32 iid : fn.blocks[b].insts) {
            inst_pos[iid] = cur_pos;
            if (is_call_clobber_inst(fn.insts[iid]))
                call_positions.push_back(cur_pos);
            cur_pos += 2u;
        }
        block_end[b] = cur_pos;
        cur_pos += 2u;
    }

    // 4. Backward dataflow liveness analysis on allocatable vregs.
    std::vector<u32> inst_to_var(ni, invalid_id);
    std::vector<u32> var_to_inst;
    for (u32 iid = 0u; iid < ni; ++iid) {
        if (needs_alloc[iid]) {
            inst_to_var[iid] = static_cast<u32>(var_to_inst.size());
            var_to_inst.push_back(iid);
        }
    }
    u32 nvars = static_cast<u32>(var_to_inst.size());
    if (nvars == 0u) {
        res.spill_bytes = (stack_cursor + 15u) & ~15u;
        return res;
    }

    // 4. Build live intervals (fast path for single-block functions; backward dataflow for multi-block).
    std::vector<interval_t> ivs(nvars);
    for (u32 v = 0u; v < nvars; ++v) {
        u32 iid          = var_to_inst[v];
        ivs[v].vreg      = iid;
        ivs[v].rclass    = res.locs[iid].rclass;
        ivs[v].start     = inst_pos[iid];
        ivs[v].end       = inst_pos[iid] + 1u;
        ivs[v].use_count = use_counts[iid];
        ivs[v].weight    = std::max<u64>(1u, use_weights[iid]);
        if (fn.insts[iid].op == op_t::phi || fn.insts[iid].op == op_t::eh_selector)
            ivs[v].start = block_start[fn.insts[iid].block_id];
        else if (fn.insts[iid].op == op_t::param)
            ivs[v].start = 0u;
    }

    if (nb == 1u) {
        for (u32 iid : fn.blocks[0u].insts) {
            const inst_t& ins = fn.insts[iid];
            u32           p   = inst_pos[iid];
            for (u32 op : fn.inst_ops(ins)) {
                if (op < ni && inst_to_var[op] != invalid_id) {
                    u32 v      = inst_to_var[op];
                    ivs[v].end = std::max(ivs[v].end, p);
                }
            }
        }
    } else {
        std::vector<bitset_t> use_set(nb, bitset_t(nvars));
        std::vector<bitset_t> def_set(nb, bitset_t(nvars));
        std::vector<bitset_t> phi_out(nb, bitset_t(nvars)); // Phi incoming values live at exit of pred.
        std::vector<bitset_t> live_in(nb, bitset_t(nvars));
        std::vector<bitset_t> live_out(nb, bitset_t(nvars));

        for (u32 b : res.block_order) {
            for (u32 iid : fn.blocks[b].insts) {
                const inst_t& ins = fn.insts[iid];
                if (ins.op == op_t::phi) {
                    if (inst_to_var[iid] != invalid_id)
                        def_set[b].set(inst_to_var[iid]);
                    for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                        if (inc.block_id < nb && inc.val_id < ni && inst_to_var[inc.val_id] != invalid_id)
                            phi_out[inc.block_id].set(inst_to_var[inc.val_id]);
                    }
                    continue;
                }
                for (u32 op : fn.inst_ops(ins)) {
                    if (op < ni && inst_to_var[op] != invalid_id) {
                        u32 v = inst_to_var[op];
                        if (!def_set[b].test(v))
                            use_set[b].set(v);
                    }
                }
                if (inst_to_var[iid] != invalid_id)
                    def_set[b].set(inst_to_var[iid]);
            }
        }

        bool changed = true;
        while (changed) {
            changed = false;
            for (auto it = res.block_order.rbegin(); it != res.block_order.rend(); ++it) {
                u32 b = *it;
                if (live_out[b].or_with(phi_out[b]))
                    changed = true;
                for_each_succ(fn, b, [&](u32 s) {
                    if (s < nb && live_out[b].or_with(live_in[s]))
                        changed = true;
                });
                if (live_in[b].assign_union_diff(use_set[b], live_out[b], def_set[b]))
                    changed = true;
            }
        }

        // Extend intervals over all uses and live_in / live_out blocks.
        for (u32 b : res.block_order) {
            for (u32 iid : fn.blocks[b].insts) {
                const inst_t& ins = fn.insts[iid];
                if (ins.op == op_t::phi) {
                    for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                        if (inc.val_id < ni && inst_to_var[inc.val_id] != invalid_id) {
                            u32 v      = inst_to_var[inc.val_id];
                            ivs[v].end = std::max(ivs[v].end, block_end[inc.block_id]);
                            if (inst_to_var[iid] != invalid_id) {
                                u32 pv = inst_to_var[iid];
                                if (ivs[pv].coal_partner == invalid_id)
                                    ivs[pv].coal_partner = v;
                                if (ivs[v].coal_partner == invalid_id)
                                    ivs[v].coal_partner = pv;
                            }
                        }
                    }
                    continue;
                }
                u32 p = inst_pos[iid];
                for (u32 op : fn.inst_ops(ins)) {
                    if (op < ni && inst_to_var[op] != invalid_id) {
                        u32 v      = inst_to_var[op];
                        ivs[v].end = std::max(ivs[v].end, p);
                    }
                }
            }

            // Extend by live_in / live_out across every block (covers all loop back-edges).
            for (u32 w = 0u; w < live_in[b].words.size(); ++w) {
                u64 bits = live_in[b].words[w] | live_out[b].words[w];
                while (bits != 0u) {
                    u32 bit = static_cast<u32>(__builtin_ctzll(bits));
                    bits &= bits - 1u;
                    u32 v = (w << 6) + bit;
                    if (v < nvars) {
                        if (live_in[b].test(v))
                            ivs[v].start = std::min(ivs[v].start, block_start[b]);
                        if (live_out[b].test(v))
                            ivs[v].end = std::max(ivs[v].end, block_end[b]);
                    }
                }
            }
        }
        // Exact per-call liveness: mark a variable `crosses_call` ONLY if it is actually live
        // across a call instruction (eliminates false callee-save pressure from cold calls in
        // disjoint branches or post-loop cleanups that happen to sit inside [start, end) in RPO).
        if (!call_positions.empty()) {
            bitset_t live(nvars);
            for (u32 b : res.block_order) {
                const block_t& blk      = fn.blocks[b];
                bool           has_call = false;
                for (u32 iid : blk.insts) {
                    if (is_call_clobber_inst(fn.insts[iid])) {
                        has_call = true;
                        break;
                    }
                }
                if (!has_call)
                    continue;
                live = live_out[b];
                for (auto it = blk.insts.rbegin(); it != blk.insts.rend(); ++it) {
                    u32           iid = *it;
                    const inst_t& ins = fn.insts[iid];
                    if (ins.op == op_t::phi)
                        break;
                    if (inst_to_var[iid] != invalid_id)
                        live.clear(inst_to_var[iid]);
                    if (is_call_clobber_inst(ins)) {
                        for (u32 w = 0u; w < live.words.size(); ++w) {
                            u64 bits = live.words[w];
                            while (bits != 0u) {
                                u32 bit = static_cast<u32>(__builtin_ctzll(bits));
                                bits &= bits - 1u;
                                u32 v = (w << 6) + bit;
                                if (v < nvars)
                                    ivs[v].crosses_call = true;
                            }
                        }
                    }
                    for (u32 op : fn.inst_ops(ins)) {
                        if (op < ni && inst_to_var[op] != invalid_id)
                            live.set(inst_to_var[op]);
                    }
                }
            }
        }
    }

    // For single-block functions, linear [start, end) check against call_positions is exact.
    if (nb == 1u && !call_positions.empty()) {
        for (interval_t& iv : ivs) {
            auto it = std::upper_bound(call_positions.begin(), call_positions.end(), iv.start);
            if (it != call_positions.end() && *it < iv.end)
                iv.crosses_call = true;
        }
    }

    // Populate ABI preferred register hints for coalescing.
    {
        // Map param target_id -> ABI physical register.
        u32 gp_i = 0u;
        u32 fp_i = 0u;
        u32 pidx = 0u;
        std::unordered_map<u32, u8> param_hint;
        if (fn.sig.ret.kind == abi_kind_t::sret) {
            if (cfg.sret_uses_gp0 && gp_i < cfg.gp_param_regs.size())
                param_hint[pidx] = cfg.gp_param_regs[gp_i++];
            ++pidx;
        }
        for (const abi_arg_t& pa : fn.sig.params) {
            if (pa.kind == abi_kind_t::ignore)
                continue;
            if (pa.kind == abi_kind_t::direct && pa.direct_ty != val_ty_t::i128) {
                if (pa.direct_ty == val_ty_t::v128) {
                    ++fp_i;
                } else if (is_float_ty(pa.direct_ty) || pa.direct_ty == val_ty_t::v64) {
                    if (fp_i < cfg.fp_param_regs.size())
                        param_hint[pidx] = cfg.fp_param_regs[fp_i++];
                } else {
                    if (gp_i < cfg.gp_param_regs.size())
                        param_hint[pidx] = cfg.gp_param_regs[gp_i++];
                }
            } else if (pa.kind == abi_kind_t::indirect) {
                if (gp_i < cfg.gp_param_regs.size())
                    param_hint[pidx] = cfg.gp_param_regs[gp_i++];
            } else if (pa.kind == abi_kind_t::coerce) {
                for (val_ty_t ct : pa.coerce_tys) {
                    if (is_float_ty(ct) || ct == val_ty_t::v64 || ct == val_ty_t::v128) ++fp_i;
                    else ++gp_i;
                }
            }
            ++pidx;
        }

        for (interval_t& iv : ivs) {
            const inst_t& ins = fn.insts[iv.vreg];
            if (ins.op == op_t::param) {
                auto it = param_hint.find(ins.target_id);
                if (it != param_hint.end() && !iv.crosses_call)
                    iv.hint_reg = it->second;
            } else if ((ins.op == op_t::call || ins.op == op_t::invoke) && !iv.crosses_call) {
                iv.hint_reg = (iv.rclass == reg_class_t::fp) ? cfg.fp_ret0 : cfg.gp_ret0;
            } else if (ins.op == op_t::landingpad && !iv.crosses_call) {
                iv.hint_reg = cfg.eh_exn_reg;
            } else if (ins.op == op_t::eh_selector && !iv.crosses_call) {
                iv.hint_reg = cfg.eh_sel_reg;
            }
        }

        // Return operand hint.
        for (u32 b : res.block_order) {
            if (fn.blocks[b].insts.empty())
                continue;
            const inst_t& term = fn.insts[fn.blocks[b].insts.back()];
            if (term.op == op_t::ret && term.op_count() > 0u) {
                u32 rv = fn.inst_op(term, 0u);
                if (rv < ni && inst_to_var[rv] != invalid_id) {
                    interval_t& iv = ivs[inst_to_var[rv]];
                    if (iv.hint_reg == 255u && !iv.crosses_call)
                        iv.hint_reg = (iv.rclass == reg_class_t::fp) ? cfg.fp_ret0 : cfg.gp_ret0;
                }
            }
        }
    }

    // 6. Linear-scan allocation separately for GP and FP banks with coalescing and spill-slot reuse.
    // Note: At -O0 we still run fast linear scan (gives fast code and tiny frames!).
    (void)enable_opt;

    auto allocate_bank = [&](reg_class_t rclass,
                             const std::vector<u8>& caller_regs,
                             const std::vector<u8>& callee_regs,
                             u32&                   used_callee_mask) {
        std::vector<u32> order;
        for (u32 v = 0u; v < nvars; ++v) {
            if (ivs[v].rclass == rclass)
                order.push_back(v);
        }
        std::sort(order.begin(), order.end(), [&](u32 a, u32 b) {
            if (ivs[a].start != ivs[b].start)
                return ivs[a].start < ivs[b].start;
            return ivs[a].end < ivs[b].end;
        });

        // Build fast lookup for callee-saved membership.
        u32 callee_bitmask = 0u;
        for (u8 r : callee_regs)
            callee_bitmask |= (1u << r);

        struct active_t {
            u32 var_idx = 0u;
            u32 end     = 0u;
            u8  reg     = 0u;
        };

        struct spill_slot_t {
            u32 stack_off = 0u;
            u32 free_at   = 0u;
        };

        std::vector<active_t>     active;
        std::vector<spill_slot_t> spill_slots;
        u32                       busy_mask = 0u;

        auto alloc_spill = [&](u32 start, u32 end) -> u32 {
            for (spill_slot_t& sl : spill_slots) {
                if (sl.free_at <= start) {
                    sl.free_at = end;
                    return sl.stack_off;
                }
            }
            u32 off = alloc_stack_bytes(8u, 8u);
            spill_slots.push_back(spill_slot_t{off, end});
            return off;
        };

        auto is_in_bank = [&](u8 r, bool crosses_call) -> bool {
            if (crosses_call)
                return (callee_bitmask & (1u << r)) != 0u;
            for (u8 cr : caller_regs) {
                if (cr == r) return true;
            }
            return (callee_bitmask & (1u << r)) != 0u;
        };

        for (u32 v : order) {
            const interval_t& cur = ivs[v];

            // Expire finished intervals.
            std::size_t write = 0u;
            for (std::size_t i = 0u; i < active.size(); ++i) {
                if (active[i].end <= cur.start) {
                    busy_mask &= ~(1u << active[i].reg);
                } else {
                    active[write++] = active[i];
                }
            }
            active.resize(write);

            // Pick physical register: try coalescing partner or ABI hint first.
            u8 chosen = 255u;

            u8 pref = cur.hint_reg;
            if (pref == 255u && cur.coal_partner != invalid_id) {
                u32 piid = var_to_inst[cur.coal_partner];
                if (res.locs[piid].kind == alloc_kind_t::phys_reg)
                    pref = res.locs[piid].reg;
            }
            if (pref != 255u && is_in_bank(pref, cur.crosses_call) && (busy_mask & (1u << pref)) == 0u) {
                chosen = pref;
                ++res.coalesced_count;
            }

            if (chosen == 255u) {
                if (cur.crosses_call) {
                    // Must use a callee-saved register to survive across calls.
                    for (u8 r : callee_regs) {
                        if ((busy_mask & (1u << r)) == 0u) {
                            chosen = r;
                            break;
                        }
                    }
                } else {
                    // Prefer caller-saved first so leaf/short functions avoid saving callee regs.
                    for (u8 r : caller_regs) {
                        if ((busy_mask & (1u << r)) == 0u) {
                            chosen = r;
                            break;
                        }
                    }
                    if (chosen == 255u) {
                        for (u8 r : callee_regs) {
                            if ((busy_mask & (1u << r)) == 0u) {
                                chosen = r;
                                break;
                            }
                        }
                    }
                }
            }

            if (chosen != 255u) {
                busy_mask |= (1u << chosen);
                if ((callee_bitmask & (1u << chosen)) != 0u)
                    used_callee_mask |= (1u << chosen);
                res.locs[cur.vreg].kind = alloc_kind_t::phys_reg;
                res.locs[cur.vreg].reg  = chosen;
                active.push_back(active_t{v, cur.end, chosen});
            } else {
                // Evict the lowest loop-weighted eligible active interval (tie-break by longest remaining).
                std::size_t victim = active.size();
                for (std::size_t i = 0u; i < active.size(); ++i) {
                    if (cur.crosses_call && (callee_bitmask & (1u << active[i].reg)) == 0u)
                        continue;
                    u64 vw = ivs[active[i].var_idx].weight;
                    if (vw < cur.weight || (vw == cur.weight && active[i].end > cur.end)) {
                        if (victim == active.size()) {
                            victim = i;
                        } else {
                            u64 bw = ivs[active[victim].var_idx].weight;
                            if (vw < bw || (vw == bw && active[i].end > active[victim].end))
                                victim = i;
                        }
                    }
                }

                if (victim < active.size()) {
                    u8  stolen_reg          = active[victim].reg;
                    u32 vic_var             = active[victim].var_idx;
                    u32 vic_iid             = ivs[vic_var].vreg;
                    u32 soff                = alloc_spill(ivs[vic_var].start, ivs[vic_var].end);
                    res.locs[vic_iid].kind      = alloc_kind_t::spill;
                    res.locs[vic_iid].stack_off = soff;
                    ++res.spill_count;

                    active[victim]          = active_t{v, cur.end, stolen_reg};
                    res.locs[cur.vreg].kind = alloc_kind_t::phys_reg;
                    res.locs[cur.vreg].reg  = stolen_reg;
                } else {
                    u32 soff                    = alloc_spill(cur.start, cur.end);
                    res.locs[cur.vreg].kind      = alloc_kind_t::spill;
                    res.locs[cur.vreg].stack_off = soff;
                    ++res.spill_count;
                }
            }
        }
    };

    allocate_bank(reg_class_t::gp, cfg.gp_caller, cfg.gp_callee, res.used_callee_gp_mask);
    allocate_bank(reg_class_t::fp, cfg.fp_caller, cfg.fp_callee, res.used_callee_fp_mask);

    res.spill_bytes = (stack_cursor + 15u) & ~15u;

    return res;
}

} // namespace xf::backend::detail
