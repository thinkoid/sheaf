#include "xf/ir/opt.hh"

#include <algorithm>
#include <atomic>
#include <bit>
#include <cmath>
#include <cstdint>
#include <limits>
#include <queue>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/support/hash.hh"
#include "xf/support/small_vec.hh"
#include "xf/support/thread_pool.hh"

namespace xf::ir {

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

struct cfg_dom_t {
    u32                           nb = 0u;
    std::vector<u8>               reachable;
    std::vector<u32>              rpo;
    std::vector<u32>              rpo_num;
    std::vector<u32>              idom;
    std::vector<std::vector<u32>> preds;
    std::vector<std::vector<u32>> succs;
    std::vector<std::vector<u32>> dom_children;

    bool dominates(u32 a, u32 b) const noexcept {
        if (a == b)
            return true;
        if (b >= nb || !reachable[b])
            return false;

        u32 cur = b;
        while (cur != invalid_id && cur != 0u) {
            cur = idom[cur];
            if (cur == a)
                return true;
        }

        return a == 0u && cur == 0u;
    }
};

cfg_dom_t build_cfg_dom(const func_t& fn) {
    cfg_dom_t d;
    d.nb = static_cast<u32>(fn.blocks.size());
    if (d.nb == 0u)
        return d;

    if (d.nb == 1u) {
        d.reachable.assign(1u, 1u);
        d.rpo.push_back(0u);
        d.rpo_num.assign(1u, 0u);
        d.idom.assign(1u, 0u);
        d.preds.resize(1u);
        d.succs.resize(1u);
        d.dom_children.resize(1u);
        for_each_succ(fn, 0u, [&](u32 s) {
            d.succs[0u].push_back(s);
            if (s == 0u)
                d.preds[0u].push_back(0u);
        });
        return d;
    }

    d.reachable.assign(d.nb, 0u);
    d.rpo_num.assign(d.nb, invalid_id);
    d.idom.assign(d.nb, invalid_id);
    d.preds.resize(d.nb);
    d.succs.resize(d.nb);
    d.dom_children.resize(d.nb);

    for (u32 bi = 0u; bi < d.nb; ++bi) {
        for_each_succ(fn, bi, [&](u32 s) { d.succs[bi].push_back(s); });
    }

    std::vector<u32> postorder;
    postorder.reserve(d.nb);
    std::vector<u8> visited(d.nb, 0u);
    auto            dfs = [&](auto&& self, u32 b) -> void {
        visited[b]     = 1u;
        d.reachable[b] = 1u;
        for (u32 s : d.succs[b]) {
            if (s < d.nb) {
                d.preds[s].push_back(b);
                if (!visited[s])
                    self(self, s);
            }
        }
        postorder.push_back(b);
    };
    dfs(dfs, 0u);

    d.rpo.assign(postorder.rbegin(), postorder.rend());
    for (u32 i = 0u; i < d.rpo.size(); ++i)
        d.rpo_num[d.rpo[i]] = i;

    auto intersect = [&](u32 b1, u32 b2) -> u32 {
        while (b1 != b2) {
            while (d.rpo_num[b1] > d.rpo_num[b2])
                b1 = d.idom[b1];
            while (d.rpo_num[b2] > d.rpo_num[b1])
                b2 = d.idom[b2];
        }

        return b1;
    };

    d.idom[0u]   = 0u;
    bool changed = true;
    while (changed) {
        changed = false;
        for (u32 b : d.rpo) {
            if (b == 0u)
                continue;

            u32 new_idom = invalid_id;
            for (u32 p : d.preds[b]) {
                if (d.idom[p] == invalid_id)
                    continue;
                if (new_idom == invalid_id)
                    new_idom = p;
                else
                    new_idom = intersect(p, new_idom);
            }

            if (new_idom != invalid_id && d.idom[b] != new_idom) {
                d.idom[b] = new_idom;
                changed   = true;
            }
        }
    }

    for (u32 b : d.rpo) {
        if (b != 0u && d.idom[b] != invalid_id)
            d.dom_children[d.idom[b]].push_back(b);
    }

    return d;
}

u32 resolve_rep(std::vector<u32>& rep, u32 id) noexcept {
    u32 cur = id;
    while (cur < rep.size() && rep[cur] != cur)
        cur = rep[cur];

    u32 p = id;
    while (p < rep.size() && rep[p] != cur) {
        u32 nxt = rep[p];
        rep[p]  = cur;
        p       = nxt;
    }

    return cur;
}

void apply_replacements(func_t& fn, std::vector<u32>& rep) {
    for (block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            inst_t& ins = fn.insts[iid];
            for (u32& op : fn.inst_ops(ins))
                op = resolve_rep(rep, op);
            if (ins.op == op_t::phi) {
                for (phi_incoming_t& inc : fn.phi_in(ins))
                    inc.val_id = resolve_rep(rep, inc.val_id);
            }
        }
    }
}

void sweep_dead_insts(func_t& fn, const std::vector<u8>& dead) {
    for (block_t& b : fn.blocks) {
        std::size_t w = 0u;
        for (std::size_t i = 0u; i < b.insts.size(); ++i) {
            u32 iid = b.insts[i];
            if (iid < dead.size() && !dead[iid])
                b.insts[w++] = iid;
        }
        b.insts.resize(w);
    }
}

u32 int_bit_width(val_ty_t ty) noexcept {
    switch (ty) {
    case val_ty_t::i1:  return 1u;
    case val_ty_t::i8:  return 8u;
    case val_ty_t::i16: return 16u;
    case val_ty_t::i32: return 32u;
    case val_ty_t::i64: return 64u;
    default:            return 0u;
    }
}

u64 mask_int(u64 v, val_ty_t ty) noexcept {
    u32 w = int_bit_width(ty);
    if (w == 0u || w >= 64u)
        return v;

    return v & ((u64{1} << w) - 1u);
}

i64 sext_int(u64 v, val_ty_t ty) noexcept {
    u32 w = int_bit_width(ty);
    if (w == 0u || w >= 64u)
        return static_cast<i64>(v);

    u32 shift = 64u - w;

    return static_cast<i64>(v << shift) >> shift;
}

bool is_side_effecting(const inst_t& ins) noexcept {
    switch (ins.op) {
    case op_t::store:
    case op_t::call:
    case op_t::invoke:
    case op_t::memcpy_op:
    case op_t::memset_op:
    case op_t::atomic_load:
    case op_t::atomic_store:
    case op_t::atomic_rmw:
    case op_t::atomic_cas:
    case op_t::fence:
    case op_t::trap:
    case op_t::va_start:
    case op_t::va_copy:
    case op_t::va_end:
    case op_t::va_arg:
    case op_t::landingpad:
    case op_t::eh_selector:
    case op_t::resume:
    case op_t::br:
    case op_t::cond_br:
    case op_t::switch_op:
    case op_t::ret:
    case op_t::unreachable:
        return true;
    case op_t::load:
        return ins.is_volatile();
    default:
        return false;
    }
}

bool is_pure_licm_op(op_t op) noexcept {
    switch (op) {
    case op_t::const_int:
    case op_t::const_float:
    case op_t::const_null:
    case op_t::undef:
    case op_t::global_addr:
    case op_t::func_addr:
    case op_t::add:
    case op_t::sub:
    case op_t::mul:
    case op_t::shl:
    case op_t::lshr:
    case op_t::ashr:
    case op_t::and_op:
    case op_t::or_op:
    case op_t::xor_op:
    case op_t::fadd:
    case op_t::fsub:
    case op_t::fmul:
    case op_t::fneg:
    case op_t::simd:
    case op_t::icmp_eq:
    case op_t::icmp_ne:
    case op_t::icmp_slt:
    case op_t::icmp_sle:
    case op_t::icmp_sgt:
    case op_t::icmp_sge:
    case op_t::icmp_ult:
    case op_t::icmp_ule:
    case op_t::icmp_ugt:
    case op_t::icmp_uge:
    case op_t::fcmp_oeq:
    case op_t::fcmp_one:
    case op_t::fcmp_une:
    case op_t::fcmp_olt:
    case op_t::fcmp_ole:
    case op_t::fcmp_ogt:
    case op_t::fcmp_oge:
    case op_t::trunc:
    case op_t::zext:
    case op_t::sext:
    case op_t::fptrunc:
    case op_t::fpext:
    case op_t::sitofp:
    case op_t::uitofp:
    case op_t::ptrtoint:
    case op_t::inttoptr:
    case op_t::bitcast:
    case op_t::gep_bytes:
    case op_t::select:
        return true;
    default:
        return false;
    }
}

bool is_gvn_eligible(op_t op) noexcept {
    if (is_pure_licm_op(op))
        return true;

    return op == op_t::fdiv || op == op_t::fptosi || op == op_t::fptoui || op == op_t::eh_typeid;
}

bool is_commutative_op(op_t op) noexcept {
    switch (op) {
    case op_t::add:
    case op_t::mul:
    case op_t::and_op:
    case op_t::or_op:
    case op_t::xor_op:
    case op_t::icmp_eq:
    case op_t::icmp_ne:
    case op_t::fadd:
    case op_t::fmul:
    case op_t::fcmp_oeq:
    case op_t::fcmp_one:
    case op_t::fcmp_une:
        return true;
    default:
        return false;
    }
}

u32 insert_inst_before(func_t& fn, u32 bid, std::size_t pos, inst_t ins) {
    u32 iid      = static_cast<u32>(fn.insts.size());
    ins.id       = iid;
    ins.block_id = bid;
    fn.insts.push_back(ins);
    fn.blocks[bid].insts.insert(fn.blocks[bid].insts.begin() + static_cast<std::ptrdiff_t>(pos), iid);

    return iid;
}

u32 alloc_detached_inst(func_t& fn, u32 bid, inst_t ins) {
    u32 iid      = static_cast<u32>(fn.insts.size());
    ins.id       = iid;
    ins.block_id = bid;
    fn.insts.push_back(ins);
    return iid;
}

void prepend_block_insts(block_t& b, const std::vector<u32>& prefix) {
    if (prefix.empty())
        return;
    b.insts.insert(b.insts.begin(), prefix.begin(), prefix.end());
}

u32 alloc_entry_const_int(func_t& fn, std::vector<u32>& entry_prefix, val_ty_t ty, u64 val) {
    inst_t c;
    c.op = op_t::const_int;
    c.ty = ty;
    c.set_imm_u64(mask_int(val, ty));
    u32 cid = alloc_detached_inst(fn, 0u, c);
    entry_prefix.push_back(cid);
    return cid;
}

// ---------------------------------------------------------------------------
// Pass 1: Scalar SROA (split non-escaping aggregate allocas into scalar slots)
// ---------------------------------------------------------------------------

u32 run_sroa(func_t& fn) {
    if (fn.blocks.empty())
        return 0u;

    // Collect entry-block allocas first so we skip building use lists when none exist.
    std::vector<u32> entry_allocas;
    for (u32 iid : fn.blocks[0u].insts) {
        const inst_t& ins = fn.insts[iid];
        if (ins.op == op_t::alloca_op && ins.imm_u64() > 0u && ins.imm_u64() <= 64u)
            entry_allocas.push_back(iid);
    }
    if (entry_allocas.empty())
        return 0u;

    u32 ni = static_cast<u32>(fn.insts.size());

    // Fast pre-scan: SROA can only split an entry alloca that is targeted by at least one
    // `gep_bytes` instruction; bail out with zero heap use-list allocations otherwise!
    std::vector<u32> inst_to_uidx(ni, invalid_id);
    std::vector<u32> tracked_ids;
    tracked_ids.reserve(entry_allocas.size() * 2u);
    for (u32 aid : entry_allocas) {
        inst_to_uidx[aid] = static_cast<u32>(tracked_ids.size());
        tracked_ids.push_back(aid);
    }

    bool any_alloca_gep = false;
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            if (ins.op == op_t::gep_bytes && ins.op_count() == 2u) {
                u32 base = fn.inst_op(ins, 0u);
                if (base < ni && inst_to_uidx[base] != invalid_id) {
                    any_alloca_gep = true;
                    if (inst_to_uidx[iid] == invalid_id) {
                        inst_to_uidx[iid] = static_cast<u32>(tracked_ids.size());
                        tracked_ids.push_back(iid);
                    }
                }
            }
        }
    }
    if (!any_alloca_gep)
        return 0u;

    // Build use lists ONLY for candidate allocas and their direct GEPs (instead of all `ni` insts).
    std::vector<small_vec_t<u32, 4>> users(tracked_ids.size());
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            for (u32 op : fn.inst_ops(ins)) {
                u32 ui = (op < ni) ? inst_to_uidx[op] : invalid_id;
                if (ui != invalid_id)
                    users[ui].push_back(iid);
            }
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                    u32 ui = (inc.val_id < ni) ? inst_to_uidx[inc.val_id] : invalid_id;
                    if (ui != invalid_id)
                        users[ui].push_back(iid);
                }
            }
        }
    }

    struct slice_acc_t {
        u32      inst_id = invalid_id;
        u64      offset  = 0u;
        val_ty_t ty      = val_ty_t::void_ty;
        bool     is_load = false;
    };

    u32              splits = 0u;
    std::vector<u8>  dead(ni, 0u);
    std::vector<u32> entry_prefix;

    for (u32 aid : entry_allocas) {
        u64                      total_sz = fn.insts[aid].imm_u64();
        bool                     ok       = true;
        std::vector<slice_acc_t> accesses;
        std::vector<u32>         geps_to_kill;

        auto inspect_ptr_users = [&](u32 ptr_id, u64 base_off, bool allow_gep) -> bool {
            for (u32 uid : users[inst_to_uidx[ptr_id]]) {
                const inst_t& u    = fn.insts[uid];
                auto          uops = fn.inst_ops(u);
                if (u.op == op_t::load && !u.is_volatile() && uops.size() == 1u && uops[0] == ptr_id) {
                    if (u.ty == val_ty_t::void_ty || u.ty == val_ty_t::v128 || u.ty == val_ty_t::v256)
                        return false;
                    accesses.push_back(slice_acc_t{uid, base_off, u.ty, true});
                } else if (u.op == op_t::store && !u.is_volatile() && uops.size() == 2u
                           && uops[1] == ptr_id && uops[0] != ptr_id) {
                    val_ty_t vty = fn.insts[uops[0]].ty;
                    if (vty == val_ty_t::void_ty || vty == val_ty_t::v128 || vty == val_ty_t::v256)
                        return false;
                    accesses.push_back(slice_acc_t{uid, base_off, vty, false});
                } else if (allow_gep && u.op == op_t::gep_bytes && uops.size() == 2u && uops[0] == ptr_id) {
                    const inst_t& off_ins = fn.insts[uops[1]];
                    if (off_ins.op != op_t::const_int)
                        return false;
                    i64 off_signed = sext_int(off_ins.imm_u64(), off_ins.ty);
                    if (off_signed < 0 || static_cast<u64>(off_signed) >= total_sz)
                        return false;
                    u64 sub_off = base_off + static_cast<u64>(off_signed);
                    geps_to_kill.push_back(uid);
                    for (u32 gu : users[inst_to_uidx[uid]]) {
                        const inst_t& gu_ins = fn.insts[gu];
                        auto          gu_ops = fn.inst_ops(gu_ins);
                        if (gu_ins.op == op_t::load && !gu_ins.is_volatile()
                            && gu_ops.size() == 1u && gu_ops[0] == uid) {
                            if (gu_ins.ty == val_ty_t::void_ty || gu_ins.ty == val_ty_t::v128
                                || gu_ins.ty == val_ty_t::v256) {
                                return false;
                            }
                            accesses.push_back(slice_acc_t{gu, sub_off, gu_ins.ty, true});
                        } else if (gu_ins.op == op_t::store && !gu_ins.is_volatile()
                                   && gu_ops.size() == 2u && gu_ops[1] == uid && gu_ops[0] != uid) {
                            val_ty_t vty = fn.insts[gu_ops[0]].ty;
                            if (vty == val_ty_t::void_ty || vty == val_ty_t::v128 || vty == val_ty_t::v256)
                                return false;
                            accesses.push_back(slice_acc_t{gu, sub_off, vty, false});
                        } else {
                            return false;
                        }
                    }
                } else {
                    return false;
                }
            }

            return true;
        };

        ok = inspect_ptr_users(aid, 0u, true);
        if (!ok || accesses.empty())
            continue;

        // Require at least one gep or multiple slices so we only split aggregates/sub-slices.
        std::unordered_map<u64, val_ty_t> slice_tys;
        for (const slice_acc_t& acc : accesses) {
            u32 sz = val_ty_bytes(acc.ty);
            if (sz == 0u || acc.offset + sz > total_sz) {
                ok = false;
                break;
            }
            auto it = slice_tys.find(acc.offset);
            if (it == slice_tys.end()) {
                slice_tys.emplace(acc.offset, acc.ty);
            } else if (it->second != acc.ty) {
                ok = false;
                break;
            }
        }
        if (!ok)
            continue;

        if (slice_tys.size() == 1u && geps_to_kill.empty())
            continue; // Already a plain scalar alloca for mem2reg.

        // Verify slices do not overlap.
        std::vector<std::pair<u64, val_ty_t>> sorted_slices(slice_tys.begin(), slice_tys.end());
        std::sort(sorted_slices.begin(), sorted_slices.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        for (std::size_t i = 1u; i < sorted_slices.size(); ++i) {
            u64 prev_end = sorted_slices[i - 1u].first + val_ty_bytes(sorted_slices[i - 1u].second);
            if (prev_end > sorted_slices[i].first) {
                ok = false;
                break;
            }
        }
        if (!ok)
            continue;

        // Create one scalar alloca per slice in entry block (batched prefix splice).
        std::unordered_map<u64, u32> slice_alloca;
        for (const auto& [off, sty] : sorted_slices) {
            inst_t sa;
            sa.op = op_t::alloca_op;
            sa.ty = val_ty_t::ptr;
            sa.set_imm_u64(val_ty_bytes(sty));
            sa.align = val_ty_bytes(sty);
            u32 sid  = alloc_detached_inst(fn, 0u, sa);
            entry_prefix.push_back(sid);
            slice_alloca[off] = sid;
        }

        for (const slice_acc_t& acc : accesses) {
            inst_t& ins = fn.insts[acc.inst_id];
            u32     sa  = slice_alloca[acc.offset];
            auto    ops = fn.inst_ops(ins);
            if (acc.is_load)
                ops[0] = sa;
            else
                ops[1] = sa;
        }

        dead.resize(fn.insts.size(), 0u);
        dead[aid] = 1u;
        for (u32 gid : geps_to_kill)
            dead[gid] = 1u;
        ++splits;
    }

    if (splits > 0u) {
        prepend_block_insts(fn.blocks[0u], entry_prefix);
        sweep_dead_insts(fn, dead);
    }

    return splits;
}

// ---------------------------------------------------------------------------
// Pass 2: mem2reg (SSA promotion of scalar entry allocas via dominator IDF)
// ---------------------------------------------------------------------------

u32 run_mem2reg(func_t& fn) {
    if (fn.blocks.empty())
        return 0u;

    // Identify promotable entry-block allocas (fast-exit before allocating ni-sized tables).
    std::vector<u32> alloca_ids;
    for (u32 iid : fn.blocks[0u].insts) {
        if (fn.insts[iid].op == op_t::alloca_op)
            alloca_ids.push_back(iid);
    }

    u32 na = static_cast<u32>(alloca_ids.size());
    if (na == 0u)
        return 0u;

    u32                   ni = static_cast<u32>(fn.insts.size());
    std::vector<val_ty_t> alloca_tys(na, val_ty_t::void_ty);
    std::vector<u32>      inst_to_aidx(ni, invalid_id);
    for (u32 ai = 0u; ai < na; ++ai)
        inst_to_aidx[alloca_ids[ai]] = ai;

    std::vector<u8>               promotable(na, 1u);
    std::vector<std::vector<u32>> def_blocks(na);

    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            auto          ops = fn.inst_ops(ins);

            if (ins.op == op_t::load && !ins.is_volatile() && ops.size() == 1u) {
                u32 p  = ops[0];
                u32 ai = p < ni ? inst_to_aidx[p] : invalid_id;
                if (ai != invalid_id) {
                    if (ins.ty == val_ty_t::void_ty || ins.ty == val_ty_t::v128 || ins.ty == val_ty_t::v256
                        || fn.insts[alloca_ids[ai]].imm_u64() < val_ty_bytes(ins.ty)) {
                        promotable[ai] = 0u;
                    } else if (alloca_tys[ai] == val_ty_t::void_ty) {
                        alloca_tys[ai] = ins.ty;
                    } else if (alloca_tys[ai] != ins.ty) {
                        promotable[ai] = 0u;
                    }
                    continue;
                }
            }

            if (ins.op == op_t::store && !ins.is_volatile() && ops.size() == 2u) {
                u32 v = ops[0];
                u32 p = ops[1];
                if (v < ni && inst_to_aidx[v] != invalid_id)
                    promotable[inst_to_aidx[v]] = 0u; // Escapes as stored value.
                u32 ai = p < ni ? inst_to_aidx[p] : invalid_id;
                if (ai != invalid_id) {
                    val_ty_t vty = fn.insts[v].ty;
                    if (vty == val_ty_t::void_ty || vty == val_ty_t::v128 || vty == val_ty_t::v256
                        || fn.insts[alloca_ids[ai]].imm_u64() < val_ty_bytes(vty)) {
                        promotable[ai] = 0u;
                    } else if (alloca_tys[ai] == val_ty_t::void_ty) {
                        alloca_tys[ai] = vty;
                    } else if (alloca_tys[ai] != vty) {
                        promotable[ai] = 0u;
                    }
                    def_blocks[ai].push_back(b.id);
                    continue;
                }
            }

            // Any other instruction referencing an alloca disqualifies it.
            for (u32 op : ops) {
                if (op < ni && inst_to_aidx[op] != invalid_id)
                    promotable[inst_to_aidx[op]] = 0u;
            }
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                    if (inc.val_id < ni && inst_to_aidx[inc.val_id] != invalid_id)
                        promotable[inst_to_aidx[inc.val_id]] = 0u;
                }
            }
        }
    }

    u32 promoted_count = 0u;
    for (u32 ai = 0u; ai < na; ++ai) {
        if (promotable[ai] && alloca_tys[ai] != val_ty_t::void_ty)
            ++promoted_count;
        else
            promotable[ai] = 0u;
    }
    if (promoted_count == 0u)
        return 0u;

    // Single-block fast path: no dominator tree, no dominance frontiers, no phis.
    if (fn.blocks.size() == 1u) {
        u32              undef_by_ty[16];
        std::fill_n(undef_by_ty, 16u, invalid_id);
        std::vector<u32> entry_undefs;
        std::vector<u32> cur_val(na, invalid_id);
        std::vector<u8>  dead(ni, 0u);
        for (u32 ai = 0u; ai < na; ++ai) {
            if (!promotable[ai])
                continue;
            u8 tk = static_cast<u8>(alloca_tys[ai]);
            if (undef_by_ty[tk] == invalid_id) {
                inst_t u;
                u.op            = op_t::undef;
                u.ty            = alloca_tys[ai];
                u32 uid         = alloc_detached_inst(fn, 0u, u);
                undef_by_ty[tk] = uid;
                entry_undefs.push_back(uid);
            }
            cur_val[ai]          = undef_by_ty[tk];
            dead[alloca_ids[ai]] = 1u;
        }
        prepend_block_insts(fn.blocks[0u], entry_undefs);

        u32              new_ni = static_cast<u32>(fn.insts.size());
        std::vector<u32> rep(new_ni);
        for (u32 i = 0u; i < new_ni; ++i)
            rep[i] = i;
        dead.resize(new_ni, 0u);

        for (u32 iid : fn.blocks[0u].insts) {
            if (iid >= ni)
                continue;
            const inst_t& ins = fn.insts[iid];
            auto          ops = fn.inst_ops(ins);
            if (ins.op == op_t::load && !ins.is_volatile() && ops.size() == 1u) {
                u32 p  = ops[0];
                u32 ai = p < ni ? inst_to_aidx[p] : invalid_id;
                if (ai != invalid_id && promotable[ai]) {
                    rep[iid]  = resolve_rep(rep, cur_val[ai]);
                    dead[iid] = 1u;
                }
            } else if (ins.op == op_t::store && !ins.is_volatile() && ops.size() == 2u) {
                u32 p  = ops[1];
                u32 ai = p < ni ? inst_to_aidx[p] : invalid_id;
                if (ai != invalid_id && promotable[ai]) {
                    cur_val[ai] = resolve_rep(rep, ops[0]);
                    dead[iid]   = 1u;
                }
            }
        }

        apply_replacements(fn, rep);
        sweep_dead_insts(fn, dead);
        return promoted_count;
    }

    // Compute dominators and dominance frontiers.
    cfg_dom_t                     dom = build_cfg_dom(fn);
    std::vector<std::vector<u32>> df(dom.nb);
    if (dom.nb > 1u) {
        for (u32 b : dom.rpo) {
            if (dom.preds[b].size() < 2u)
                continue;
            for (u32 p : dom.preds[b]) {
                u32 runner = p;
                while (runner != invalid_id && runner != dom.idom[b]) {
                    if (df[runner].empty() || df[runner].back() != b)
                        df[runner].push_back(b);
                    if (runner == 0u)
                        break;
                    runner = dom.idom[runner];
                }
            }
        }
    }

    // Insert phi nodes at iterated dominance frontiers (batched per block).
    std::vector<u32>              phi_to_aidx;
    std::vector<std::vector<u32>> block_new_phis(dom.nb);
    if (dom.nb > 1u) {
        std::vector<u32> has_phi(dom.nb, 0u);
        std::vector<u32> in_work(dom.nb, 0u);
        u32              stamp = 0u;

        for (u32 ai = 0u; ai < na; ++ai) {
            if (!promotable[ai])
                continue;

            ++stamp;
            std::vector<u32> work;
            for (u32 db : def_blocks[ai]) {
                if (dom.reachable[db] && in_work[db] != stamp) {
                    in_work[db] = stamp;
                    work.push_back(db);
                }
            }

            while (!work.empty()) {
                u32 b = work.back();
                work.pop_back();
                for (u32 f : df[b]) {
                    if (has_phi[f] == stamp)
                        continue;
                    has_phi[f] = stamp;

                    inst_t phi;
                    phi.op  = op_t::phi;
                    phi.ty  = alloca_tys[ai];
                    u32 pid = alloc_detached_inst(fn, f, phi);
                    u32 off = pid - ni;
                    if (off >= phi_to_aidx.size())
                        phi_to_aidx.resize(off + 1u, invalid_id);
                    phi_to_aidx[off] = ai;
                    block_new_phis[f].push_back(pid);

                    if (in_work[f] != stamp) {
                        in_work[f] = stamp;
                        work.push_back(f);
                    }
                }
            }
        }
        std::size_t extra_phi_in = 0u;
        for (u32 f = 0u; f < dom.nb; ++f) {
            if (!block_new_phis[f].empty()) {
                prepend_block_insts(fn.blocks[f], block_new_phis[f]);
                extra_phi_in += block_new_phis[f].size() * dom.preds[f].size();
            }
        }
        if (extra_phi_in > 0u) {
            u32 base_off = static_cast<u32>(fn.phi_pool.size());
            fn.phi_pool.resize(base_off + extra_phi_in);
            for (u32 f = 0u; f < dom.nb; ++f) {
                u32 np = static_cast<u32>(dom.preds[f].size());
                if (np == 0u || block_new_phis[f].empty())
                    continue;
                for (u32 pid : block_new_phis[f]) {
                    fn.insts[pid].set_extra(base_off, 0u);
                    base_off += np;
                }
            }
        }
    }

    // Materialize one undef value per type in entry block for uninitialized reads (batched prefix).
    u32              undef_by_ty[16];
    std::fill_n(undef_by_ty, 16u, invalid_id);
    std::vector<u32> entry_undefs;
    for (u32 ai = 0u; ai < na; ++ai) {
        if (!promotable[ai])
            continue;
        u8 tk = static_cast<u8>(alloca_tys[ai]);
        if (undef_by_ty[tk] == invalid_id) {
            inst_t u;
            u.op            = op_t::undef;
            u.ty            = alloca_tys[ai];
            u32 uid         = alloc_detached_inst(fn, 0u, u);
            undef_by_ty[tk] = uid;
            entry_undefs.push_back(uid);
        }
    }
    prepend_block_insts(fn.blocks[0u], entry_undefs);

    u32              new_ni = static_cast<u32>(fn.insts.size());
    std::vector<u32> rep(new_ni);
    for (u32 i = 0u; i < new_ni; ++i)
        rep[i] = i;
    std::vector<u8> dead(new_ni, 0u);

    std::vector<std::vector<u32>> val_stack(na);
    for (u32 ai = 0u; ai < na; ++ai) {
        if (promotable[ai]) {
            val_stack[ai].push_back(undef_by_ty[static_cast<u8>(alloca_tys[ai])]);
            dead[alloca_ids[ai]] = 1u;
        }
    }

    // Dominator-tree DFS rename pass (shared pushed stack + O(1) pre-allocated phi_pool fill).
    std::vector<u32> pushed;
    pushed.reserve(na * 2u);
    auto rename = [&](auto&& self, u32 b) -> void {
        const std::size_t mark = pushed.size();

        for (u32 iid : fn.blocks[b].insts) {
            const inst_t& ins = fn.insts[iid];
            auto          ops = fn.inst_ops(ins);

            if (ins.op == op_t::phi) {
                if (iid >= ni && (iid - ni) < phi_to_aidx.size() && phi_to_aidx[iid - ni] != invalid_id) {
                    u32 ai = phi_to_aidx[iid - ni];
                    val_stack[ai].push_back(iid);
                    pushed.push_back(ai);
                }
            } else if (ins.op == op_t::load && !ins.is_volatile() && ops.size() == 1u) {
                u32 p  = ops[0];
                u32 ai = p < ni ? inst_to_aidx[p] : invalid_id;
                if (ai != invalid_id && promotable[ai]) {
                    rep[iid]  = resolve_rep(rep, val_stack[ai].back());
                    dead[iid] = 1u;
                }
            } else if (ins.op == op_t::store && !ins.is_volatile() && ops.size() == 2u) {
                u32 p  = ops[1];
                u32 ai = p < ni ? inst_to_aidx[p] : invalid_id;
                if (ai != invalid_id && promotable[ai]) {
                    u32 v = resolve_rep(rep, ops[0]);
                    val_stack[ai].push_back(v);
                    pushed.push_back(ai);
                    dead[iid] = 1u;
                }
            }
        }

        for (u32 s : dom.succs[b]) {
            if (s >= dom.nb)
                continue;
            for (u32 pid : block_new_phis[s]) {
                u32     ai  = phi_to_aidx[pid - ni];
                inst_t& ins = fn.insts[pid];
                fn.phi_pool[ins.extra_off() + ins.extra_len] =
                    phi_incoming_t{b, resolve_rep(rep, val_stack[ai].back())};
                ins.extra_len += 1u;
            }
        }

        for (u32 child : dom.dom_children[b])
            self(self, child);

        for (std::size_t k = pushed.size(); k > mark; --k)
            val_stack[pushed[k - 1u]].pop_back();
        pushed.resize(mark);
    };

    rename(rename, 0u);

    // Eliminate any unreachable loads/stores to promoted allocas as well.
    for (u32 bi = 0u; bi < dom.nb; ++bi) {
        if (dom.reachable[bi])
            continue;
        for (u32 iid : fn.blocks[bi].insts) {
            const inst_t& ins = fn.insts[iid];
            auto          ops = fn.inst_ops(ins);
            if (ins.op == op_t::load && ops.size() == 1u && ops[0] < ni) {
                u32 ai = inst_to_aidx[ops[0]];
                if (ai != invalid_id && promotable[ai]) {
                    rep[iid]  = undef_by_ty[static_cast<u8>(alloca_tys[ai])];
                    dead[iid] = 1u;
                }
            } else if (ins.op == op_t::store && ops.size() == 2u && ops[1] < ni) {
                u32 ai = inst_to_aidx[ops[1]];
                if (ai != invalid_id && promotable[ai])
                    dead[iid] = 1u;
            }
        }
    }

    apply_replacements(fn, rep);
    sweep_dead_insts(fn, dead);

    return promoted_count;
}

// ---------------------------------------------------------------------------
// Pass 3: Simplify CFG & Trivial Phi Elimination
// ---------------------------------------------------------------------------

u32 fold_trivial_phis(func_t& fn) {
    if (fn.phi_pool.empty())
        return 0u;

    bool any_phi = false;
    for (const block_t& b : fn.blocks) {
        if (!b.insts.empty() && fn.insts[b.insts.front()].op == op_t::phi) {
            any_phi = true;
            break;
        }
    }
    if (!any_phi)
        return 0u;

    u32              ni = static_cast<u32>(fn.insts.size());
    std::vector<u32> rep(ni);
    for (u32 i = 0u; i < ni; ++i)
        rep[i] = i;
    std::vector<u8> dead(ni, 0u);

    u32  folded  = 0u;
    bool changed = true;
    while (changed) {
        changed = false;
        for (const block_t& b : fn.blocks) {
            for (u32 iid : b.insts) {
                if (dead[iid])
                    continue;
                inst_t& ins = fn.insts[iid];
                if (ins.op != op_t::phi)
                    break;

                u32  unique_val = invalid_id;
                bool trivial    = true;
                for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                    u32 v = resolve_rep(rep, inc.val_id);
                    if (v == iid)
                        continue;
                    if (unique_val == invalid_id) {
                        unique_val = v;
                    } else if (unique_val != v) {
                        trivial = false;
                        break;
                    }
                }
                if (trivial && unique_val != invalid_id) {
                    rep[iid]  = unique_val;
                    dead[iid] = 1u;
                    ++folded;
                    changed = true;
                }
            }
        }
    }

    if (folded > 0u) {
        apply_replacements(fn, rep);
        sweep_dead_insts(fn, dead);
    }

    return folded;
}

u32 run_simplify_cfg(func_t& fn) {
    if (fn.blocks.size() <= 1u)
        return 0u;

    u32  changes      = 0u;
    bool again        = true;
    bool need_compact = false;

    while (again) {
        again            = false;
        bool folded_term = false;

        // 1. Fold constant cond_br / switch_op and identical-target cond_br.
        for (block_t& b : fn.blocks) {
            if (b.insts.empty())
                continue;
            inst_t& term = fn.insts[b.insts.back()];
            if (term.op == op_t::cond_br) {
                if (term.bb_true() == term.bb_false()) {
                    u32 dst = term.bb_true();
                    term.op = op_t::br;
                    term.set_bbs(dst, invalid_id);
                    term.clear_ops();
                    ++changes;
                    folded_term = true;
                    again       = true;
                } else if (fn.insts[fn.inst_op(term, 0u)].op == op_t::const_int) {
                    u64 c   = fn.insts[fn.inst_op(term, 0u)].imm_u64() & 1u;
                    u32 dst = c != 0u ? term.bb_true() : term.bb_false();
                    term.op = op_t::br;
                    term.set_bbs(dst, invalid_id);
                    term.clear_ops();
                    ++changes;
                    folded_term = true;
                    again       = true;
                }
            } else if (term.op == op_t::switch_op && fn.insts[fn.inst_op(term, 0u)].op == op_t::const_int) {
                const inst_t& cond = fn.insts[fn.inst_op(term, 0u)];
                i64           val  = sext_int(cond.imm_u64(), cond.ty);
                u32           dst  = term.bb_true();
                for (const switch_case_t& sc : fn.switch_cases(term)) {
                    if (sc.value == val) {
                        dst = sc.block_id;
                        break;
                    }
                }
                term.op = op_t::br;
                term.set_bbs(dst, invalid_id);
                term.clear_ops();
                fn.clear_switch_cases(term);
                ++changes;
                folded_term = true;
                again       = true;
            }
        }

        // 2. Prune unreachable blocks and clean stale phi incomings (only if CFG changed or dead blocks exist).
        if (folded_term) {
            compact_func(fn);
            need_compact = false;
        } else if (!need_compact) {
            // Fast BFS reachability check to see if any block is unreachable.
            u32              nb = static_cast<u32>(fn.blocks.size());
            std::vector<u8>  reach(nb, 0u);
            std::vector<u32> q;
            q.reserve(nb);
            reach[0u] = 1u;
            q.push_back(0u);
            for (std::size_t qi = 0u; qi < q.size(); ++qi) {
                for_each_succ(fn, q[qi], [&](u32 s) {
                    if (s < nb && !reach[s]) {
                        reach[s] = 1u;
                        q.push_back(s);
                    }
                });
            }
            if (q.size() < nb)
                compact_func(fn);
        }

        // 3. Fold trivial phis.
        if (fold_trivial_phis(fn) > 0u) {
            ++changes;
            again = true;
        }

        // 4. Merge linear block chains A -> B where A ends in br B and B has unique pred A.
        u32              nb = static_cast<u32>(fn.blocks.size());
        std::vector<u32> pred_count(nb, 0u);
        for (u32 bi = 0u; bi < nb; ++bi) {
            if (fn.blocks[bi].insts.empty())
                continue;
            for_each_succ(fn, bi, [&](u32 s) {
                if (s < nb)
                    ++pred_count[s];
            });
        }

        for (u32 bi = 0u; bi < nb; ++bi) {
            block_t& a = fn.blocks[bi];
            if (a.insts.empty())
                continue;

            while (!a.insts.empty()) {
                const inst_t& aterm = fn.insts[a.insts.back()];
                if (aterm.op != op_t::br)
                    break;

                u32 target = aterm.bb_true();
                if (target == 0u || target == bi || pred_count[target] != 1u)
                    break;

                block_t& b = fn.blocks[target];
                if (b.insts.empty())
                    break;
                if (fn.insts[b.insts.front()].op == op_t::phi
                    || fn.insts[b.insts.front()].op == op_t::landingpad) {
                    break;
                }

                // Splice B into A.
                a.insts.pop_back();
                for (u32 iid : b.insts) {
                    fn.insts[iid].block_id = bi;
                    a.insts.push_back(iid);
                }
                b.insts.clear();

                // Rewrite any phi incomings referencing target -> bi.
                for_each_succ(fn, bi, [&](u32 s) {
                    for (u32 iid : fn.blocks[s].insts) {
                        inst_t& ins = fn.insts[iid];
                        if (ins.op != op_t::phi)
                            break;
                        for (phi_incoming_t& inc : fn.phi_in(ins)) {
                            if (inc.block_id == target)
                                inc.block_id = bi;
                        }
                    }
                });

                pred_count[target] = 0u;
                ++changes;
                need_compact = true;
                again        = true;
            }
        }
    }

    if (need_compact)
        compact_func(fn);

    return changes;
}

// ---------------------------------------------------------------------------
// Pass 4: Constant Folding, Algebraic Simplification, and Strength Reduction
// ---------------------------------------------------------------------------

u32 run_const_and_copy_prop(func_t& fn) {
    std::vector<u32> rep;
    bool             any_rep = false;

    u32              folded  = 0u;
    bool             changed = true;
    std::vector<u32> entry_consts;

    auto set_rep = [&](u32 old_id, u32 new_id) {
        if (!any_rep) {
            u32 ni = static_cast<u32>(fn.insts.size());
            rep.resize(ni);
            for (u32 i = 0u; i < ni; ++i)
                rep[i] = i;
            any_rep = true;
        } else if (rep.size() < fn.insts.size()) {
            u32 old_sz = static_cast<u32>(rep.size());
            rep.resize(fn.insts.size());
            for (u32 i = old_sz; i < rep.size(); ++i)
                rep[i] = i;
        }
        rep[old_id] = new_id;
        ++folded;
        changed = true;
    };

    auto make_const_int_inplace = [&](inst_t& ins, u64 v) {
        ins.op = op_t::const_int;
        ins.set_imm_u64(mask_int(v, ins.ty));
        ins.clear_ops();
        ++folded;
        changed = true;
    };

    auto make_const_fp_inplace = [&](inst_t& ins, double v) {
        ins.op = op_t::const_float;
        ins.set_imm_f64((ins.ty == val_ty_t::f32) ? static_cast<double>(static_cast<float>(v)) : v);
        ins.clear_ops();
        ++folded;
        changed = true;
    };

    while (changed) {
        changed = false;
        if (any_rep && rep.size() < fn.insts.size()) {
            u32 old_sz = static_cast<u32>(rep.size());
            rep.resize(fn.insts.size());
            for (u32 i = old_sz; i < rep.size(); ++i)
                rep[i] = i;
        }

        for (u32 bi = 0u; bi < fn.blocks.size(); ++bi) {
            for (u32 iid : fn.blocks[bi].insts) {
                if (any_rep) {
                    if (resolve_rep(rep, iid) != iid)
                        continue;
                    for (u32& op : fn.inst_ops(fn.insts[iid]))
                        op = resolve_rep(rep, op);
                }

                // Constant folding for 1..64-bit integer binary ops.
                if (fn.insts[iid].op_count() == 2u && is_int_ty(fn.insts[iid].ty)
                    && fn.insts[iid].ty != val_ty_t::i128) {
                    const op_t     iop     = fn.insts[iid].op;
                    const val_ty_t ity     = fn.insts[iid].ty;
                    const u32      op0     = fn.inst_op(fn.insts[iid], 0u);
                    const u32      op1     = fn.inst_op(fn.insts[iid], 1u);
                    const inst_t&  a       = fn.insts[op0];
                    const inst_t&  c       = fn.insts[op1];
                    bool           a_const = (a.op == op_t::const_int);
                    bool           c_const = (c.op == op_t::const_int);
                    u64            av      = a_const ? mask_int(a.imm_u64(), a.ty) : 0u;
                    u64            cv      = c_const ? mask_int(c.imm_u64(), c.ty) : 0u;

                    if (a_const && c_const) {
                        u32 w = int_bit_width(ity);
                        switch (iop) {
                        case op_t::add:    make_const_int_inplace(fn.insts[iid], av + cv); continue;
                        case op_t::sub:    make_const_int_inplace(fn.insts[iid], av - cv); continue;
                        case op_t::mul:    make_const_int_inplace(fn.insts[iid], av * cv); continue;
                        case op_t::and_op: make_const_int_inplace(fn.insts[iid], av & cv); continue;
                        case op_t::or_op:  make_const_int_inplace(fn.insts[iid], av | cv); continue;
                        case op_t::xor_op: make_const_int_inplace(fn.insts[iid], av ^ cv); continue;
                        case op_t::shl:
                            if (cv < w) { make_const_int_inplace(fn.insts[iid], av << cv); continue; }
                            break;
                        case op_t::lshr:
                            if (cv < w) { make_const_int_inplace(fn.insts[iid], av >> cv); continue; }
                            break;
                        case op_t::ashr:
                            if (cv < w) {
                                make_const_int_inplace(fn.insts[iid], static_cast<u64>(sext_int(av, ity) >> cv));
                                continue;
                            }
                            break;
                        case op_t::udiv:
                            if (cv != 0u) { make_const_int_inplace(fn.insts[iid], av / cv); continue; }
                            break;
                        case op_t::urem:
                            if (cv != 0u) { make_const_int_inplace(fn.insts[iid], av % cv); continue; }
                            break;
                        case op_t::sdiv: {
                            i64 sa = sext_int(av, ity);
                            i64 sc = sext_int(cv, ity);
                            i64 mn = (w == 64u) ? std::numeric_limits<i64>::min() : -(i64{1} << (w - 1u));
                            if (sc != 0 && !(sa == mn && sc == -1)) {
                                make_const_int_inplace(fn.insts[iid], static_cast<u64>(sa / sc));
                                continue;
                            }
                            break;
                        }
                        case op_t::srem: {
                            i64 sa = sext_int(av, ity);
                            i64 sc = sext_int(cv, ity);
                            i64 mn = (w == 64u) ? std::numeric_limits<i64>::min() : -(i64{1} << (w - 1u));
                            if (sc != 0 && !(sa == mn && sc == -1)) {
                                make_const_int_inplace(fn.insts[iid], static_cast<u64>(sa % sc));
                                continue;
                            }
                            break;
                        }
                        case op_t::icmp_eq:
                        case op_t::icmp_ne:
                        case op_t::icmp_slt:
                        case op_t::icmp_sle:
                        case op_t::icmp_sgt:
                        case op_t::icmp_sge:
                        case op_t::icmp_ult:
                        case op_t::icmp_ule:
                        case op_t::icmp_ugt:
                        case op_t::icmp_uge: {
                            if (a.ty == val_ty_t::i128 || a.ty == val_ty_t::ptr)
                                break;
                            i64  sa = sext_int(av, a.ty);
                            i64  sc = sext_int(cv, c.ty);
                            bool r  = false;
                            switch (iop) {
                            case op_t::icmp_eq:  r = (av == cv); break;
                            case op_t::icmp_ne:  r = (av != cv); break;
                            case op_t::icmp_slt: r = (sa < sc); break;
                            case op_t::icmp_sle: r = (sa <= sc); break;
                            case op_t::icmp_sgt: r = (sa > sc); break;
                            case op_t::icmp_sge: r = (sa >= sc); break;
                            case op_t::icmp_ult: r = (av < cv); break;
                            case op_t::icmp_ule: r = (av <= cv); break;
                            case op_t::icmp_ugt: r = (av > cv); break;
                            case op_t::icmp_uge: r = (av >= cv); break;
                            default: break;
                            }
                            make_const_int_inplace(fn.insts[iid], r ? 1u : 0u);
                            continue;
                        }
                        default:
                            break;
                        }
                    }

                    // Boolean comparison simplifications (eliminates frontend zext(i1)->icmp_ne/eq(0) and xor(icmp, 1) chains).
                    auto invert_icmp_op = [](op_t op) noexcept -> op_t {
                        switch (op) {
                        case op_t::icmp_eq:  return op_t::icmp_ne;
                        case op_t::icmp_ne:  return op_t::icmp_eq;
                        case op_t::icmp_slt: return op_t::icmp_sge;
                        case op_t::icmp_sle: return op_t::icmp_sgt;
                        case op_t::icmp_sgt: return op_t::icmp_sle;
                        case op_t::icmp_sge: return op_t::icmp_slt;
                        case op_t::icmp_ult: return op_t::icmp_uge;
                        case op_t::icmp_ule: return op_t::icmp_ugt;
                        case op_t::icmp_ugt: return op_t::icmp_ule;
                        case op_t::icmp_uge: return op_t::icmp_ult;
                        default:             return op_t::undef;
                        }
                    };
                    auto unwrap_bool_i1 = [&](u32 vid) noexcept -> u32 {
                        const inst_t& vi = fn.insts[vid];
                        if (vi.ty == val_ty_t::i1)
                            return vid;
                        if (vi.op == op_t::zext && vi.op_count() == 1u
                            && fn.insts[fn.inst_op(vi, 0u)].ty == val_ty_t::i1) {
                            return fn.inst_op(vi, 0u);
                        }
                        return invalid_id;
                    };
                    if ((iop == op_t::icmp_ne && c_const && cv == 0u)
                        || (iop == op_t::icmp_eq && c_const && cv == 1u)) {
                        u32 b1 = unwrap_bool_i1(op0);
                        if (b1 != invalid_id) {
                            set_rep(iid, b1);
                            continue;
                        }
                    } else if ((iop == op_t::icmp_eq && c_const && cv == 0u)
                               || (iop == op_t::icmp_ne && c_const && cv == 1u)) {
                        u32 b1 = unwrap_bool_i1(op0);
                        if (b1 != invalid_id) {
                            op_t inv = invert_icmp_op(fn.insts[b1].op);
                            if (inv != op_t::undef && fn.insts[b1].op_count() == 2u) {
                                u32 lhs = fn.inst_op(fn.insts[b1], 0u);
                                u32 rhs = fn.inst_op(fn.insts[b1], 1u);
                                fn.insts[iid].op = inv;
                                fn.insts[iid].set_inline_ops(lhs, rhs);
                                ++folded;
                                changed = true;
                                continue;
                            }
                        }
                    } else if (iop == op_t::xor_op && ity == val_ty_t::i1
                               && ((c_const && cv == 1u) || (a_const && av == 1u))) {
                        u32  src_id = (c_const && cv == 1u) ? op0 : op1;
                        op_t inv    = invert_icmp_op(fn.insts[src_id].op);
                        if (inv != op_t::undef && fn.insts[src_id].op_count() == 2u) {
                            u32 lhs = fn.inst_op(fn.insts[src_id], 0u);
                            u32 rhs = fn.inst_op(fn.insts[src_id], 1u);
                            fn.insts[iid].op = inv;
                            fn.insts[iid].set_inline_ops(lhs, rhs);
                            ++folded;
                            changed = true;
                            continue;
                        }
                    }

                    // Algebraic identities & strength reduction.
                    if (iop == op_t::add) {
                        if (c_const && cv == 0u) { set_rep(iid, op0); continue; }
                        if (a_const && av == 0u) { set_rep(iid, op1); continue; }
                    } else if (iop == op_t::sub) {
                        if (c_const && cv == 0u) { set_rep(iid, op0); continue; }
                        if (op0 == op1) { make_const_int_inplace(fn.insts[iid], 0u); continue; }
                    } else if (iop == op_t::mul) {
                        if ((c_const && cv == 0u) || (a_const && av == 0u)) {
                            make_const_int_inplace(fn.insts[iid], 0u);
                            continue;
                        }
                        if (c_const && cv == 1u) { set_rep(iid, op0); continue; }
                        if (a_const && av == 1u) { set_rep(iid, op1); continue; }
                        if (c_const && cv > 1u && std::has_single_bit(cv)) {
                            u32 sh           = static_cast<u32>(std::countr_zero(cv));
                            u32 cid          = alloc_entry_const_int(fn, entry_consts, ity, sh);
                            fn.insts[iid].op = op_t::shl;
                            fn.inst_ops(fn.insts[iid])[1] = cid;
                            ++folded;
                            changed = true;
                            continue;
                        }
                        if (a_const && av > 1u && std::has_single_bit(av)) {
                            u32 sh           = static_cast<u32>(std::countr_zero(av));
                            u32 cid          = alloc_entry_const_int(fn, entry_consts, ity, sh);
                            fn.insts[iid].op = op_t::shl;
                            fn.insts[iid].set_inline_ops(op1, cid);
                            ++folded;
                            changed = true;
                            continue;
                        }
                    } else if (iop == op_t::udiv && c_const && cv > 0u && std::has_single_bit(cv)) {
                        if (cv == 1u) { set_rep(iid, op0); continue; }
                        u32 sh           = static_cast<u32>(std::countr_zero(cv));
                        u32 cid          = alloc_entry_const_int(fn, entry_consts, ity, sh);
                        fn.insts[iid].op = op_t::lshr;
                        fn.inst_ops(fn.insts[iid])[1] = cid;
                        ++folded;
                        changed = true;
                        continue;
                    } else if (iop == op_t::urem && c_const && cv > 0u && std::has_single_bit(cv)) {
                        if (cv == 1u) { make_const_int_inplace(fn.insts[iid], 0u); continue; }
                        u32 cid          = alloc_entry_const_int(fn, entry_consts, ity, cv - 1u);
                        fn.insts[iid].op = op_t::and_op;
                        fn.inst_ops(fn.insts[iid])[1] = cid;
                        ++folded;
                        changed = true;
                        continue;
                    } else if (iop == op_t::and_op) {
                        if ((c_const && cv == 0u) || (a_const && av == 0u)) {
                            make_const_int_inplace(fn.insts[iid], 0u);
                            continue;
                        }
                        if (op0 == op1) { set_rep(iid, op0); continue; }
                    } else if (iop == op_t::or_op) {
                        if (c_const && cv == 0u) { set_rep(iid, op0); continue; }
                        if (a_const && av == 0u) { set_rep(iid, op1); continue; }
                        if (op0 == op1) { set_rep(iid, op0); continue; }
                    } else if (iop == op_t::xor_op) {
                        if (c_const && cv == 0u) { set_rep(iid, op0); continue; }
                        if (a_const && av == 0u) { set_rep(iid, op1); continue; }
                        if (op0 == op1) { make_const_int_inplace(fn.insts[iid], 0u); continue; }
                    } else if ((iop == op_t::shl || iop == op_t::lshr || iop == op_t::ashr)
                               && c_const && cv == 0u) {
                        set_rep(iid, op0);
                        continue;
                    } else if (op0 == op1) {
                        if (iop == op_t::icmp_eq || iop == op_t::icmp_sle
                            || iop == op_t::icmp_sge || iop == op_t::icmp_ule
                            || iop == op_t::icmp_uge) {
                            make_const_int_inplace(fn.insts[iid], 1u);
                            continue;
                        }
                        if (iop == op_t::icmp_ne || iop == op_t::icmp_slt
                            || iop == op_t::icmp_sgt || iop == op_t::icmp_ult
                            || iop == op_t::icmp_ugt) {
                            make_const_int_inplace(fn.insts[iid], 0u);
                            continue;
                        }
                    }
                }

                // Floating-point constant folding.
                if (is_float_ty(fn.insts[iid].ty)) {
                    inst_t& ins = fn.insts[iid];
                    auto    ops = fn.inst_ops(ins);
                    if (ins.op == op_t::fneg && fn.insts[ops[0]].op == op_t::const_float) {
                        make_const_fp_inplace(ins, -fn.insts[ops[0]].imm_f64());
                        continue;
                    }
                    if (ops.size() == 2u
                        && fn.insts[ops[0]].op == op_t::const_float
                        && fn.insts[ops[1]].op == op_t::const_float) {
                        double av = fn.insts[ops[0]].imm_f64();
                        double bv = fn.insts[ops[1]].imm_f64();
                        switch (ins.op) {
                        case op_t::fadd: make_const_fp_inplace(ins, av + bv); continue;
                        case op_t::fsub: make_const_fp_inplace(ins, av - bv); continue;
                        case op_t::fmul: make_const_fp_inplace(ins, av * bv); continue;
                        case op_t::fdiv:
                            if (bv != 0.0) { make_const_fp_inplace(ins, av / bv); continue; }
                            break;
                        default: break;
                        }
                    }
                }

                // Conversions & casts.
                if (fn.insts[iid].op_count() == 1u) {
                    inst_t&       ins = fn.insts[iid];
                    u32           s0  = fn.inst_op(ins, 0u);
                    const inst_t& src = fn.insts[s0];
                    if ((ins.op == op_t::trunc || ins.op == op_t::zext || ins.op == op_t::sext
                         || ins.op == op_t::bitcast || ins.op == op_t::fptrunc || ins.op == op_t::fpext)
                        && src.ty == ins.ty) {
                        set_rep(iid, s0);
                        continue;
                    }
                    if (src.op == op_t::const_int && src.ty != val_ty_t::i128
                        && ins.ty != val_ty_t::i128) {
                        if ((ins.op == op_t::trunc || ins.op == op_t::zext) && is_int_ty(ins.ty)) {
                            make_const_int_inplace(ins, mask_int(src.imm_u64(), src.ty));
                            continue;
                        }
                        if (ins.op == op_t::sext && is_int_ty(ins.ty)) {
                            make_const_int_inplace(ins, static_cast<u64>(sext_int(src.imm_u64(), src.ty)));
                            continue;
                        }
                        if (ins.op == op_t::sitofp && is_float_ty(ins.ty)) {
                            make_const_fp_inplace(ins, static_cast<double>(sext_int(src.imm_u64(), src.ty)));
                            continue;
                        }
                        if (ins.op == op_t::uitofp && is_float_ty(ins.ty)) {
                            make_const_fp_inplace(ins, static_cast<double>(mask_int(src.imm_u64(), src.ty)));
                            continue;
                        }
                    }
                }

                // Select simplification.
                if (fn.insts[iid].op == op_t::select) {
                    inst_t& ins = fn.insts[iid];
                    auto    ops = fn.inst_ops(ins);
                    if (ops[1] == ops[2]) {
                        set_rep(iid, ops[1]);
                        continue;
                    }
                    if (fn.insts[ops[0]].op == op_t::const_int) {
                        set_rep(iid, (fn.insts[ops[0]].imm_u64() & 1u) != 0u ? ops[1] : ops[2]);
                        continue;
                    }
                }

                // GEP simplification & reassociation.
                if (fn.insts[iid].op == op_t::gep_bytes) {
                    u32           base_id = fn.inst_op(fn.insts[iid], 0u);
                    u32           off_id  = fn.inst_op(fn.insts[iid], 1u);
                    const inst_t& off     = fn.insts[off_id];
                    if (off.op == op_t::const_int && mask_int(off.imm_u64(), off.ty) == 0u) {
                        set_rep(iid, base_id);
                        continue;
                    }
                    const inst_t& base = fn.insts[base_id];
                    if (off.op == op_t::const_int && base.op == op_t::gep_bytes
                        && fn.insts[fn.inst_op(base, 1u)].op == op_t::const_int) {
                        u32           root_base = fn.inst_op(base, 0u);
                        const inst_t& boff      = fn.insts[fn.inst_op(base, 1u)];
                        i64           o1        = sext_int(boff.imm_u64(), boff.ty);
                        i64           o2        = sext_int(off.imm_u64(), off.ty);
                        u32           cid       = alloc_entry_const_int(fn, entry_consts, val_ty_t::i64,
                                                                        static_cast<u64>(o1 + o2));
                        fn.insts[iid].set_inline_ops(root_base, cid);
                        ++folded;
                        changed = true;
                        continue;
                    }
                }
            }
        }
    }

    if (!entry_consts.empty())
        prepend_block_insts(fn.blocks[0u], entry_consts);

    if (any_rep) {
        if (rep.size() < fn.insts.size()) {
            u32 old_sz = static_cast<u32>(rep.size());
            rep.resize(fn.insts.size());
            for (u32 i = old_sz; i < rep.size(); ++i)
                rep[i] = i;
        }
        apply_replacements(fn, rep);
    }

    return folded;
}

// ---------------------------------------------------------------------------
// Pass 5: Scoped Dominator-Tree GVN / LVN
// ---------------------------------------------------------------------------

struct gvn_key_t {
    op_t     op     = op_t::unreachable;
    val_ty_t ty     = val_ty_t::void_ty;
    u32      op0    = invalid_id;
    u32      op1    = invalid_id;
    u32      op2    = invalid_id;
    u64      imm    = 0u;
    u32      target = invalid_id;

    bool operator==(const gvn_key_t& o) const noexcept = default;
};

struct gvn_key_hash_t {
    std::size_t operator()(const gvn_key_t& k) const noexcept {
        u64 h = static_cast<u64>(k.op) | (static_cast<u64>(k.ty) << 8);
        h     = hash_u64(h ^ (static_cast<u64>(k.op0) << 16) ^ k.op1);
        h     = hash_u64(h ^ (static_cast<u64>(k.op2) << 32) ^ k.target);
        h     = hash_u64(h ^ k.imm);

        return static_cast<std::size_t>(h);
    }
};

bool is_cheap_remat_const(const inst_t& ins) noexcept {
    if (ins.op == op_t::const_null || ins.op == op_t::undef)
        return true;
    if (ins.op == op_t::const_int) {
        i64 sv = sext_int(ins.imm_u64(), ins.ty);
        return sv >= -4095 && sv <= 4095;
    }
    return false;
}

bool is_cheap_addr_or_imm_alu(const func_t& fn, const inst_t& ins) noexcept {
    if (ins.op == op_t::gep_bytes && ins.op_count() == 2u) {
        const inst_t& off = fn.insts[fn.inst_op(ins, 1u)];
        if (off.op == op_t::const_int) {
            i64 sv = sext_int(off.imm_u64(), off.ty);
            return sv >= 0 && sv <= 4095;
        }
    }
    if ((ins.op == op_t::add || ins.op == op_t::sub) && ins.op_count() == 2u) {
        const inst_t& rhs = fn.insts[fn.inst_op(ins, 1u)];
        if (rhs.op == op_t::const_int) {
            i64 sv = sext_int(rhs.imm_u64(), rhs.ty);
            return sv >= -4095 && sv <= 4095;
        }
    }
    return false;
}

u32 run_gvn(func_t& fn) {
    if (fn.blocks.empty() || fn.insts.size() <= 3u)
        return 0u;

    u32              ni = static_cast<u32>(fn.insts.size());
    std::vector<u32> rep(ni);
    for (u32 i = 0u; i < ni; ++i)
        rep[i] = i;
    std::vector<u8> dead(ni, 0u);

    // Flat power-of-two open-addressing scoped GVN table (zero per-node heap allocs).
    // Tracks defining block and call-epoch so cheap rematerializable constants and small
    // offset address ops are not extended across calls or distant blocks into stack spills.
    struct gvn_slot_t {
        gvn_key_t key{};
        u32       val      = invalid_id; // invalid_id = empty, invalid_id - 1u = tombstone
        u32       def_bb   = invalid_id;
        u32       call_seq = 0u;
    };
    struct gvn_undo_t {
        u32 slot     = 0u;
        u32 prev_val = invalid_id;
        u32 prev_bb  = invalid_id;
        u32 prev_cs  = 0u;
    };
    static constexpr u32 k_gvn_tomb = invalid_id - 1u;
    std::size_t          cap        = 64u;
    while (cap < static_cast<std::size_t>(ni) * 2u)
        cap <<= 1u;
    std::vector<gvn_slot_t> table(cap);
    const std::size_t       mask = cap - 1u;
    gvn_key_hash_t          hasher;
    u32                     elim = 0u;

    auto process_inst = [&](u32 cur_bb, u32& call_seq, u32 iid, std::vector<gvn_undo_t>* undo_stack) {
        inst_t& ins = fn.insts[iid];
        auto    ops = fn.inst_ops(ins);
        for (u32& op : ops)
            op = resolve_rep(rep, op);

        if (ins.op == op_t::call || ins.op == op_t::invoke) {
            ++call_seq;
            return;
        }

        if (!is_gvn_eligible(ins.op) || ops.size() > 3u)
            return;

        bool cheap_const = is_cheap_remat_const(ins);
        bool cheap_addr  = !cheap_const && is_cheap_addr_or_imm_alu(fn, ins);

        gvn_key_t k;
        k.op     = ins.op;
        k.ty     = ins.ty;
        k.target = ins.target_id;
        if (ins.op == op_t::const_int || ins.op == op_t::const_float || ins.op == op_t::simd)
            k.imm = ins.payload;
        if (ops.size() >= 1u) k.op0 = ops[0];
        if (ops.size() >= 2u) k.op1 = ops[1];
        if (ops.size() >= 3u) k.op2 = ops[2];
        if (ops.size() == 2u && is_commutative_op(ins.op) && k.op0 > k.op1)
            std::swap(k.op0, k.op1);

        std::size_t idx        = hasher(k) & mask;
        std::size_t first_tomb = cap;
        for (;;) {
            gvn_slot_t& sl = table[idx];
            if (sl.val == invalid_id) {
                std::size_t dst = (first_tomb < cap) ? first_tomb : idx;
                if (undo_stack != nullptr)
                    undo_stack->push_back(gvn_undo_t{static_cast<u32>(dst), k_gvn_tomb, invalid_id, 0u});
                table[dst].key      = k;
                table[dst].val      = iid;
                table[dst].def_bb   = cur_bb;
                table[dst].call_seq = call_seq;
                return;
            }
            if (sl.val == k_gvn_tomb) {
                if (first_tomb == cap)
                    first_tomb = idx;
            } else if (sl.key == k) {
                // Register-pressure guard: never stretch cheap small constants across blocks or
                // calls, and never stretch cheap 1-cycle address/imm ALU ops across calls.
                bool allow_cse = true;
                if (cheap_const && (sl.def_bb != cur_bb || sl.call_seq != call_seq))
                    allow_cse = false;
                else if (cheap_addr && sl.call_seq != call_seq)
                    allow_cse = false;

                if (allow_cse) {
                    rep[iid]  = sl.val;
                    dead[iid] = 1u;
                    ++elim;
                    return;
                }
                if (undo_stack != nullptr)
                    undo_stack->push_back(gvn_undo_t{static_cast<u32>(idx), sl.val, sl.def_bb, sl.call_seq});
                sl.val      = iid;
                sl.def_bb   = cur_bb;
                sl.call_seq = call_seq;
                return;
            }
            idx = (idx + 1u) & mask;
        }
    };

    if (fn.blocks.size() == 1u) {
        u32 call_seq = 0u;
        for (u32 iid : fn.blocks[0u].insts)
            process_inst(0u, call_seq, iid, nullptr);
    } else {
        cfg_dom_t               dom = build_cfg_dom(fn);
        std::vector<gvn_undo_t> undo_stack;
        undo_stack.reserve(ni);
        auto visit = [&](auto&& self, u32 b, u32 in_call_seq) -> void {
            std::size_t mark     = undo_stack.size();
            u32         call_seq = in_call_seq;
            for (u32 iid : fn.blocks[b].insts)
                process_inst(b, call_seq, iid, &undo_stack);

            for (u32 child : dom.dom_children[b])
                self(self, child, call_seq);

            while (undo_stack.size() > mark) {
                gvn_undo_t u = undo_stack.back();
                undo_stack.pop_back();
                table[u.slot].val      = u.prev_val;
                table[u.slot].def_bb   = u.prev_bb;
                table[u.slot].call_seq = u.prev_cs;
            }
        };
        visit(visit, 0u, 0u);
    }

    if (elim > 0u) {
        apply_replacements(fn, rep);
        sweep_dead_insts(fn, dead);
    }

    return elim;
}

// ---------------------------------------------------------------------------
// Pass 6: Local Dead Store Elimination & Redundant Load Forwarding
// ---------------------------------------------------------------------------

struct mem_loc_t {
    u32      base = invalid_id;
    i64      off  = 0;
    u32      size = 0u;
    val_ty_t ty   = val_ty_t::void_ty;
};

mem_loc_t decompose_ptr(const func_t& fn, u32 ptr_id, val_ty_t ty) noexcept {
    mem_loc_t loc;
    loc.base = ptr_id;
    loc.off  = 0;
    loc.size = val_ty_bytes(ty);
    loc.ty   = ty;

    for (int depth = 0; depth < 4; ++depth) {
        const inst_t& p = fn.insts[loc.base];
        if (p.op == op_t::gep_bytes && p.op_count() == 2u
            && fn.insts[fn.inst_op(p, 1u)].op == op_t::const_int) {
            const inst_t& oins = fn.insts[fn.inst_op(p, 1u)];
            loc.off += sext_int(oins.imm_u64(), oins.ty);
            loc.base = fn.inst_op(p, 0u);
        } else {
            break;
        }
    }

    return loc;
}

bool may_alias(const func_t& fn, const mem_loc_t& a, const mem_loc_t& b) noexcept {
    if (a.base == b.base) {
        i64 a_end = a.off + static_cast<i64>(a.size);
        i64 b_end = b.off + static_cast<i64>(b.size);
        return !(a_end <= b.off || b_end <= a.off);
    }

    const inst_t& ba = fn.insts[a.base];
    const inst_t& bb = fn.insts[b.base];

    bool a_obj = (ba.op == op_t::alloca_op || ba.op == op_t::global_addr);
    bool b_obj = (bb.op == op_t::alloca_op || bb.op == op_t::global_addr);
    if (a_obj && b_obj) {
        if (ba.op != bb.op)
            return false;
        if (ba.op == op_t::alloca_op)
            return false; // Different alloca_id.
        if (ba.op == op_t::global_addr)
            return ba.target_id == bb.target_id;
    }

    return true;
}

u32 run_dse_and_load_fwd(func_t& fn) {
    u32 mem_ops = 0u;
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            op_t op = fn.insts[iid].op;
            if (op == op_t::load || op == op_t::store) {
                if (++mem_ops >= 2u)
                    break;
            }
        }
        if (mem_ops >= 2u)
            break;
    }
    if (mem_ops < 2u)
        return 0u;

    u32              ni = static_cast<u32>(fn.insts.size());
    std::vector<u32> rep(ni);
    for (u32 i = 0u; i < ni; ++i)
        rep[i] = i;
    std::vector<u8> dead(ni, 0u);
    u32             elim = 0u;

    struct tracked_t {
        mem_loc_t loc;
        u32       val_id     = invalid_id;
        u32       store_inst = invalid_id; // Still unread store that may be overwritten.
    };

    std::vector<tracked_t> state;
    state.reserve(32u);

    for (const block_t& b : fn.blocks) {
        state.clear();

        for (u32 iid : b.insts) {
            inst_t& ins = fn.insts[iid];
            auto    ops = fn.inst_ops(ins);
            for (u32& op : ops)
                op = resolve_rep(rep, op);

            if (ins.op == op_t::load && !ins.is_volatile()) {
                mem_loc_t loc = decompose_ptr(fn, ops[0], ins.ty);
                bool      hit = false;
                for (tracked_t& tr : state) {
                    if (tr.loc.base == loc.base && tr.loc.off == loc.off && tr.loc.ty == loc.ty) {
                        rep[iid]      = tr.val_id;
                        dead[iid]     = 1u;
                        tr.store_inst = invalid_id; // Observed.
                        ++elim;
                        hit = true;
                        break;
                    }
                    if (may_alias(fn, tr.loc, loc))
                        tr.store_inst = invalid_id; // Observed via alias.
                }
                if (!hit && state.size() < 32u)
                    state.push_back(tracked_t{loc, iid, invalid_id});
            } else if (ins.op == op_t::store && !ins.is_volatile()) {
                val_ty_t  vty = fn.insts[ops[0]].ty;
                mem_loc_t loc = decompose_ptr(fn, ops[1], vty);

                std::size_t w = 0u;
                for (std::size_t i = 0u; i < state.size(); ++i) {
                    const tracked_t& tr = state[i];
                    if (tr.loc.base == loc.base && tr.loc.off == loc.off && tr.loc.size == loc.size) {
                        if (tr.store_inst != invalid_id) {
                            dead[tr.store_inst] = 1u;
                            ++elim;
                        }
                        continue; // Replaced by new store.
                    }
                    if (!may_alias(fn, tr.loc, loc))
                        state[w++] = tr;
                }
                state.resize(w);
                if (state.size() < 32u)
                    state.push_back(tracked_t{loc, ops[0], iid});
            } else if (is_side_effecting(ins)) {
                state.clear();
            }
        }
    }

    if (elim > 0u) {
        apply_replacements(fn, rep);
        sweep_dead_insts(fn, dead);
    }

    return elim;
}

// ---------------------------------------------------------------------------
// Pass 7: Dead Code Elimination
// ---------------------------------------------------------------------------

u32 run_dce(func_t& fn) {
    u32              ni = static_cast<u32>(fn.insts.size());
    std::vector<u8>  live(ni, 0u);
    std::vector<u32> work;
    work.reserve(ni);

    auto mark = [&](u32 id) {
        if (id < ni && !live[id]) {
            live[id] = 1u;
            work.push_back(id);
        }
    };

    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            if (is_side_effecting(fn.insts[iid]))
                mark(iid);
        }
    }

    while (!work.empty()) {
        u32           iid = work.back();
        const inst_t& ins = fn.insts[iid];
        work.pop_back();

        for (u32 op : fn.inst_ops(ins))
            mark(op);
        if (ins.op == op_t::phi) {
            for (const phi_incoming_t& inc : fn.phi_in(ins))
                mark(inc.val_id);
        }
    }

    u32 elim = 0u;
    for (block_t& b : fn.blocks) {
        std::size_t w = 0u;
        for (std::size_t i = 0u; i < b.insts.size(); ++i) {
            u32 iid = b.insts[i];
            if (live[iid])
                b.insts[w++] = iid;
            else
                ++elim;
        }
        b.insts.resize(w);
    }

    return elim;
}

// ---------------------------------------------------------------------------
// Pass 8: Loop-Invariant Code Motion (pure non-trapping ops to preheader)
// ---------------------------------------------------------------------------

struct ptr_origin_t {
    u32  base       = invalid_id;
    i64  const_off  = 0;
    bool has_offset = true;
};

ptr_origin_t trace_ptr_origin(const func_t& fn, u32 pid) noexcept {
    ptr_origin_t r;
    u32          cur = pid;
    for (int depth = 0; depth < 12 && cur < fn.insts.size(); ++depth) {
        const inst_t& ins = fn.insts[cur];
        if (ins.op == op_t::gep_bytes && ins.op_count() == 2u) {
            const inst_t& oins = fn.insts[fn.inst_op(ins, 1u)];
            if (oins.op == op_t::const_int) {
                i64 delta = (oins.ty == val_ty_t::i32)
                                ? static_cast<i64>(static_cast<i32>(oins.imm_u64()))
                                : static_cast<i64>(oins.imm_u64());
                r.const_off += delta;
            } else {
                r.has_offset = false;
            }
            cur = fn.inst_op(ins, 0u);
            continue;
        }
        if (ins.op == op_t::bitcast && ins.op_count() == 1u && fn.insts[fn.inst_op(ins, 0u)].ty == val_ty_t::ptr) {
            cur = fn.inst_op(ins, 0u);
            continue;
        }
        break;
    }
    r.base = cur;
    return r;
}

std::vector<u8> compute_alloca_escaped(const func_t& fn) {
    u32             ni = static_cast<u32>(fn.insts.size());
    std::vector<u8> esc(ni, 0u);
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            if (ins.op == op_t::gep_bytes || ins.op == op_t::bitcast || ins.op == op_t::load)
                continue;
            auto ops = fn.inst_ops(ins);
            for (std::size_t oi = 0u; oi < ops.size(); ++oi) {
                if (ins.op == op_t::store && oi == 1u)
                    continue; // store destination address does not escape the object
                u32 op = ops[oi];
                if (op >= ni || fn.insts[op].ty != val_ty_t::ptr)
                    continue;
                ptr_origin_t orig = trace_ptr_origin(fn, op);
                if (orig.base < ni && fn.insts[orig.base].op == op_t::alloca_op)
                    esc[orig.base] = 1u;
            }
        }
    }
    return esc;
}

bool ptrs_may_alias(const func_t&          fn,
                    const std::vector<u8>& alloca_esc,
                    const ptr_origin_t&    a,
                    u32                    a_bytes,
                    const ptr_origin_t&    b,
                    u32                    b_bytes) noexcept {
    if (a.base == b.base) {
        if (a.has_offset && b.has_offset) {
            i64 a_end = a.const_off + static_cast<i64>(a_bytes);
            i64 b_end = b.const_off + static_cast<i64>(b_bytes);
            if (a_end <= b.const_off || b_end <= a.const_off)
                return false;
        }
        return true;
    }

    if (a.base >= fn.insts.size() || b.base >= fn.insts.size())
        return true;

    const inst_t& ba = fn.insts[a.base];
    const inst_t& bb = fn.insts[b.base];

    bool a_ident = (ba.op == op_t::alloca_op || ba.op == op_t::global_addr);
    bool b_ident = (bb.op == op_t::alloca_op || bb.op == op_t::global_addr);
    if (a_ident && b_ident) {
        if (ba.op == op_t::global_addr && bb.op == op_t::global_addr && ba.target_id == bb.target_id)
            return true;
        return false; // Distinct allocas or distinct globals or alloca vs global never alias!
    }

    // A non-escaping local alloca can never alias any pointer derived from another base.
    if (ba.op == op_t::alloca_op && !alloca_esc[a.base])
        return false;
    if (bb.op == op_t::alloca_op && !alloca_esc[b.base])
        return false;

    return true;
}

u32 run_licm(func_t& fn, bool* out_has_loops = nullptr) {
    if (out_has_loops != nullptr)
        *out_has_loops = false;
    if (fn.blocks.size() < 2u)
        return 0u;

    cfg_dom_t dom = build_cfg_dom(fn);

    // Group back-edges by header.
    std::unordered_map<u32, std::vector<u32>> header_latches;
    for (u32 b : dom.rpo) {
        for (u32 s : dom.succs[b]) {
            if (dom.dominates(s, b))
                header_latches[s].push_back(b);
        }
    }
    if (header_latches.empty())
        return 0u;
    if (out_has_loops != nullptr)
        *out_has_loops = true;

    std::vector<u8> alloca_esc = compute_alloca_escaped(fn);
    u32             hoisted    = 0u;

    for (const auto& [header, latches] : header_latches) {
        if (header == 0u)
            continue;

        // Collect natural loop blocks via reverse walk from latches to header.
        std::vector<u8>  in_loop(dom.nb, 0u);
        std::vector<u32> loop_blocks;
        std::vector<u32> work;
        in_loop[header] = 1u;
        loop_blocks.push_back(header);
        for (u32 l : latches) {
            if (!in_loop[l]) {
                in_loop[l] = 1u;
                loop_blocks.push_back(l);
                work.push_back(l);
            }
        }
        while (!work.empty()) {
            u32 cur = work.back();
            work.pop_back();
            for (u32 p : dom.preds[cur]) {
                if (!in_loop[p]) {
                    in_loop[p] = 1u;
                    loop_blocks.push_back(p);
                    work.push_back(p);
                }
            }
        }

        // Find unique outside preheader ending in unconditional br header.
        u32  preheader = invalid_id;
        bool valid_ph  = true;
        for (u32 p : dom.preds[header]) {
            if (in_loop[p])
                continue;
            if (preheader != invalid_id) {
                valid_ph = false;
                break;
            }
            preheader = p;
        }
        if (!valid_ph || preheader == invalid_id)
            continue;

        const block_t& ph_blk = fn.blocks[preheader];
        if (ph_blk.insts.empty() || fn.insts[ph_blk.insts.back()].op != op_t::br
            || fn.insts[ph_blk.insts.back()].bb_true() != header) {
            continue;
        }

        std::sort(loop_blocks.begin(), loop_blocks.end(), [&](u32 a, u32 b) {
            return dom.rpo_num[a] < dom.rpo_num[b];
        });

        // Estimate loop register pressure (live-ins + header phis + call presence) and collect
        // loop memory writes for sound alias-aware invariant load hoisting.
        bool loop_has_call         = false;
        bool loop_has_opaque_write = false;
        u32  cur_gp                = 0u;
        u32  cur_fp                = 0u;
        struct loop_store_t {
            ptr_origin_t orig;
            u32          bytes = 1u;
        };
        std::vector<loop_store_t> loop_stores;
        std::unordered_set<u32>   seen_live_in;
        std::unordered_set<u32>   non_mem_gep_use;
        for (u32 b : loop_blocks) {
            for (u32 iid : fn.blocks[b].insts) {
                const inst_t& ins = fn.insts[iid];
                if (ins.op == op_t::call || ins.op == op_t::invoke) {
                    loop_has_call         = true;
                    loop_has_opaque_write = true;
                } else if (ins.op == op_t::memcpy_op || ins.op == op_t::memset_op
                           || ins.op == op_t::atomic_store || ins.op == op_t::atomic_rmw
                           || ins.op == op_t::atomic_cas || ins.op == op_t::fence
                           || ins.op == op_t::va_arg || ins.op == op_t::va_start
                           || ins.op == op_t::va_copy) {
                    loop_has_opaque_write = true;
                } else if (ins.op == op_t::store && ins.op_count() >= 2u) {
                    u32 vbytes = std::max<u32>(1u, val_ty_bytes(fn.insts[fn.inst_op(ins, 0u)].ty));
                    loop_stores.push_back(loop_store_t{trace_ptr_origin(fn, fn.inst_op(ins, 1u)), vbytes});
                }
                if (b == header && ins.op == op_t::phi) {
                    if (is_float_ty(ins.ty))
                        ++cur_fp;
                    else if (ins.ty != val_ty_t::void_ty)
                        ++cur_gp;
                }
                auto ops = fn.inst_ops(ins);
                for (std::size_t oi = 0u; oi < ops.size(); ++oi) {
                    u32           op   = ops[oi];
                    const inst_t& dins = fn.insts[op];
                    if (!in_loop[dins.block_id] && !is_cheap_remat_const(dins)
                        && seen_live_in.insert(op).second) {
                        if (is_float_ty(dins.ty))
                            ++cur_fp;
                        else if (dins.ty != val_ty_t::void_ty)
                            ++cur_gp;
                    }
                    bool is_mem_ptr = (ins.op == op_t::load && oi == 0u)
                                   || (ins.op == op_t::store && oi == 1u);
                    if (!is_mem_ptr && dins.op == op_t::gep_bytes)
                        non_mem_gep_use.insert(op);
                }
            }
        }
        const u32 max_gp = loop_has_call ? 8u : 14u;
        const u32 max_fp = loop_has_call ? 6u : 12u;

        // Collect pointers already dereferenced in blocks dominating `preheader` (guaranteed non-faulting).
        std::unordered_set<u32> deref_before_loop;
        for (u32 db = preheader; db != invalid_id; db = (db == 0u ? invalid_id : dom.idom[db])) {
            for (u32 iid : fn.blocks[db].insts) {
                const inst_t& ins = fn.insts[iid];
                if (ins.op == op_t::load && ins.op_count() >= 1u)
                    deref_before_loop.insert(fn.inst_op(ins, 0u));
                else if (ins.op == op_t::store && ins.op_count() >= 2u)
                    deref_before_loop.insert(fn.inst_op(ins, 1u));
            }
        }

        auto can_hoist_load = [&](u32 blk_id, const inst_t& ins) -> bool {
            if (ins.op != op_t::load || ins.is_volatile() || ins.op_count() < 1u)
                return false;
            if (ins.ty == val_ty_t::void_ty || ins.ty == val_ty_t::i128
                || ins.ty == val_ty_t::v128 || ins.ty == val_ty_t::v256) {
                return false;
            }
            u32           pid  = fn.inst_op(ins, 0u);
            const inst_t& pins = fn.insts[pid];
            if (in_loop[pins.block_id] || !dom.dominates(pins.block_id, preheader))
                return false;

            u32          lbytes = std::max<u32>(1u, val_ty_bytes(ins.ty));
            ptr_origin_t lorig  = trace_ptr_origin(fn, pid);

            // Speculative-load safety: must never fault if loop runs 0 times.
            bool safe_spec = (blk_id == header) || deref_before_loop.contains(pid);
            if (!safe_spec && lorig.base < fn.insts.size() && lorig.has_offset && lorig.const_off >= 0) {
                const inst_t& base_ins = fn.insts[lorig.base];
                if (base_ins.op == op_t::alloca_op
                    && static_cast<u64>(lorig.const_off) + lbytes <= base_ins.imm_u64()) {
                    safe_spec = true;
                }
            }
            if (!safe_spec)
                return false;

            // Alias check against all writes in the loop.
            if (loop_has_opaque_write) {
                if (lorig.base >= fn.insts.size() || fn.insts[lorig.base].op != op_t::alloca_op
                    || alloca_esc[lorig.base]) {
                    return false;
                }
            }
            for (const loop_store_t& st : loop_stores) {
                if (ptrs_may_alias(fn, alloca_esc, lorig, lbytes, st.orig, st.bytes))
                    return false;
            }
            return true;
        };

        // Hoist pure non-trapping ops and alias-free loop-invariant loads in RPO order until fixed point.
        std::vector<u32> hoisted_ids;
        bool             changed = true;
        while (changed) {
            changed = false;
            for (u32 b : loop_blocks) {
                block_t&    blk = fn.blocks[b];
                std::size_t w   = 0u;

                for (std::size_t i = 0u; i < blk.insts.size(); ++i) {
                    u32     iid = blk.insts[i];
                    inst_t& ins = fn.insts[iid];
                    bool    over_cap = is_float_ty(ins.ty) ? (cur_fp >= max_fp)
                                                           : (ins.ty != val_ty_t::void_ty && cur_gp >= max_gp);
                    if (!over_cap && can_hoist_load(b, ins)) {
                        fn.insts[iid].block_id = preheader;
                        hoisted_ids.push_back(iid);
                        if (is_float_ty(fn.insts[iid].ty))
                            ++cur_fp;
                        else if (fn.insts[iid].ty != val_ty_t::void_ty)
                            ++cur_gp;
                        ++hoisted;
                        changed = true;
                        continue;
                    }
                    if (is_pure_licm_op(ins.op) && !is_cheap_remat_const(ins)) {
                        // Do not hoist small-offset `gep_bytes` that folds directly into load/store addressing.
                        bool skip_addr = (ins.op == op_t::gep_bytes && ins.op_count() == 2u
                                          && !non_mem_gep_use.contains(iid)
                                          && is_cheap_addr_or_imm_alu(fn, ins));
                        if (!skip_addr && !over_cap) {
                            bool inv = true;
                            for (u32 op : fn.inst_ops(ins)) {
                                const inst_t& oins = fn.insts[op];
                                if (in_loop[oins.block_id] && is_cheap_remat_const(oins))
                                    continue; // Clone into preheader on demand below.
                                if (in_loop[oins.block_id] || !dom.dominates(oins.block_id, preheader)) {
                                    inv = false;
                                    break;
                                }
                            }
                            if (inv) {
                                // Clone any small loop-local constant operands into preheader so
                                // hoisting `ins` preserves SSA dominance without moving constants
                                // used by non-invariant loop ops.
                                auto ops = fn.inst_ops(ins);
                                std::vector<u32> new_ops;
                                bool             cloned_any = false;
                                for (std::size_t oi = 0u; oi < ops.size(); ++oi) {
                                    u32 op = ops[oi];
                                    if (in_loop[fn.insts[op].block_id] && is_cheap_remat_const(fn.insts[op])) {
                                        if (!cloned_any) {
                                            new_ops.assign(ops.begin(), ops.end());
                                            cloned_any = true;
                                        }
                                        inst_t ccopy = fn.insts[op];
                                        ccopy.clear_ops();
                                        u32 cid = alloc_detached_inst(fn, preheader, ccopy);
                                        hoisted_ids.push_back(cid);
                                        new_ops[oi] = cid;
                                    }
                                }
                                if (cloned_any)
                                    fn.set_ops(fn.insts[iid], new_ops);
                                fn.insts[iid].block_id = preheader;
                                hoisted_ids.push_back(iid);
                                if (is_float_ty(fn.insts[iid].ty))
                                    ++cur_fp;
                                else if (fn.insts[iid].ty != val_ty_t::void_ty)
                                    ++cur_gp;
                                ++hoisted;
                                changed = true;
                                continue;
                            }
                        }
                    }
                    blk.insts[w++] = iid;
                }
                blk.insts.resize(w);
            }
        }
        if (!hoisted_ids.empty()) {
            block_t& ph = fn.blocks[preheader];
            ph.insts.insert(ph.insts.end() - 1, hoisted_ids.begin(), hoisted_ids.end());
        }
    }

    return hoisted;
}

// ---------------------------------------------------------------------------
// Pass 8c: Loop-Strength Reduction (Pointer IV for non-foldable struct strides)
// ---------------------------------------------------------------------------

u32 run_lsr(func_t& fn) {
    if (fn.blocks.size() < 2u)
        return 0u;

    cfg_dom_t dom = build_cfg_dom(fn);
    std::unordered_map<u32, std::vector<u32>> header_latches;
    for (u32 b : dom.rpo) {
        for (u32 s : dom.succs[b]) {
            if (dom.dominates(s, b))
                header_latches[s].push_back(b);
        }
    }
    if (header_latches.empty())
        return 0u;

    u32 reduced = 0u;

    for (const auto& [header, latches] : header_latches) {
        if (header == 0u || latches.size() != 1u)
            continue;
        u32 latch = latches[0u];

        // Collect natural loop blocks.
        std::vector<u8>  in_loop(dom.nb, 0u);
        std::vector<u32> loop_blocks;
        std::vector<u32> work;
        in_loop[header] = 1u;
        loop_blocks.push_back(header);
        if (!in_loop[latch]) {
            in_loop[latch] = 1u;
            loop_blocks.push_back(latch);
            work.push_back(latch);
        }
        while (!work.empty()) {
            u32 cur = work.back();
            work.pop_back();
            for (u32 p : dom.preds[cur]) {
                if (!in_loop[p]) {
                    in_loop[p] = 1u;
                    loop_blocks.push_back(p);
                    work.push_back(p);
                }
            }
        }

        // Unique outside preheader ending in unconditional `br header`.
        u32  preheader = invalid_id;
        bool valid_ph  = true;
        for (u32 p : dom.preds[header]) {
            if (in_loop[p])
                continue;
            if (preheader != invalid_id) {
                valid_ph = false;
                break;
            }
            preheader = p;
        }
        if (!valid_ph || preheader == invalid_id)
            continue;
        const block_t& ph_blk = fn.blocks[preheader];
        if (ph_blk.insts.empty() || fn.insts[ph_blk.insts.back()].op != op_t::br
            || fn.insts[ph_blk.insts.back()].bb_true() != header) {
            continue;
        }

        // Skip loops with calls or high GP pressure to avoid introducing callee-saved spills.
        bool loop_has_call = false;
        u32  header_phis   = 0u;
        for (u32 b : loop_blocks) {
            for (u32 iid : fn.blocks[b].insts) {
                const inst_t& ins = fn.insts[iid];
                if (ins.op == op_t::call || ins.op == op_t::invoke)
                    loop_has_call = true;
                if (b == header && ins.op == op_t::phi)
                    ++header_phis;
            }
        }
        if (loop_has_call || header_phis >= 8u)
            continue;

        // Identify basic integer induction variables in `header`.
        struct biv_t {
            u32      phi_id   = invalid_id;
            u32      init_val = invalid_id;
            val_ty_t ty       = val_ty_t::i64;
            i64      step     = 0;
            bool     u32_ult1 = false; // u32 iv with step == +1 bounded by icmp_ult in header
        };
        std::unordered_map<u32, biv_t> bivs;

        // Check header exit icmp_ult(iv, bound) for sound zext(u32) LSR.
        u32 header_ult_lhs = invalid_id;
        if (!fn.blocks[header].insts.empty()) {
            const inst_t& hterm = fn.insts[fn.blocks[header].insts.back()];
            if (hterm.op == op_t::cond_br && hterm.op_count() == 1u) {
                const inst_t& hcmp = fn.insts[fn.inst_op(hterm, 0u)];
                if (hcmp.op == op_t::icmp_ult && hcmp.op_count() == 2u)
                    header_ult_lhs = fn.inst_op(hcmp, 0u);
            }
        }

        for (u32 iid : fn.blocks[header].insts) {
            const inst_t& ins = fn.insts[iid];
            if (ins.op != op_t::phi)
                break;
            if (ins.ty != val_ty_t::i64 && ins.ty != val_ty_t::i32)
                continue;
            u32  init_v  = invalid_id;
            u32  latch_v = invalid_id;
            bool ok      = true;
            for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                if (inc.block_id == preheader)
                    init_v = inc.val_id;
                else if (inc.block_id == latch)
                    latch_v = inc.val_id;
                else
                    ok = false;
            }
            if (!ok || init_v == invalid_id || latch_v == invalid_id)
                continue;
            const inst_t& lins = fn.insts[latch_v];
            if ((lins.op != op_t::add && lins.op != op_t::sub) || lins.op_count() != 2u)
                continue;
            u32 lop0 = fn.inst_op(lins, 0u);
            u32 lop1 = fn.inst_op(lins, 1u);
            i64 step = 0;
            if (lop0 == iid && fn.insts[lop1].op == op_t::const_int) {
                step = sext_int(fn.insts[lop1].imm_u64(), lins.ty);
                if (lins.op == op_t::sub) step = -step;
            } else if (lins.op == op_t::add && lop1 == iid && fn.insts[lop0].op == op_t::const_int) {
                step = sext_int(fn.insts[lop0].imm_u64(), lins.ty);
            } else {
                continue;
            }
            if (step == 0)
                continue;
            biv_t b;
            b.phi_id   = iid;
            b.init_val = init_v;
            b.ty       = ins.ty;
            b.step     = step;
            b.u32_ult1 = (ins.ty == val_ty_t::i32 && step == 1 && iid == header_ult_lhs);
            bivs.emplace(iid, b);
        }
        if (bivs.empty())
            continue;

        // Deduplicate pointer IVs by (base, biv, stride) and cap at 3 per loop.
        struct piv_key_t {
            u32 base   = invalid_id;
            u32 biv_id = invalid_id;
            i64 stride = 0;
            bool operator==(const piv_key_t& o) const noexcept = default;
        };
        struct piv_entry_t {
            piv_key_t key;
            u32       phi_id = invalid_id;
        };
        std::vector<piv_entry_t> created_pivs;
        std::vector<u32>         rep(fn.insts.size());
        for (u32 i = 0u; i < rep.size(); ++i)
            rep[i] = i;
        std::vector<u8> dead(fn.insts.size(), 0u);
        u32             loop_reduced = 0u;

        for (u32 b : loop_blocks) {
            std::vector<u32> b_insts = fn.blocks[b].insts;
            for (u32 iid : b_insts) {
                const inst_t& ins = fn.insts[iid];
                if (ins.op != op_t::gep_bytes || ins.op_count() != 2u)
                    continue;
                u32 base_id = fn.inst_op(ins, 0u);
                u32 off_id  = fn.inst_op(ins, 1u);
                if (in_loop[fn.insts[base_id].block_id]
                    || !dom.dominates(fn.insts[base_id].block_id, preheader)) {
                    continue;
                }

                // Match `mul(idx, C)` or `shl(idx, K)` where stride cannot fold into AArch64 `[base, idx, lsl #0..3]`.
                const inst_t& oins   = fn.insts[off_id];
                u32           idx_id = invalid_id;
                i64           stride = 0;
                if (oins.op == op_t::mul && oins.ty == val_ty_t::i64 && oins.op_count() == 2u) {
                    u32 m0 = fn.inst_op(oins, 0u);
                    u32 m1 = fn.inst_op(oins, 1u);
                    if (fn.insts[m1].op == op_t::const_int) {
                        idx_id = m0;
                        stride = static_cast<i64>(fn.insts[m1].imm_u64());
                    } else if (fn.insts[m0].op == op_t::const_int) {
                        idx_id = m1;
                        stride = static_cast<i64>(fn.insts[m0].imm_u64());
                    }
                } else if (oins.op == op_t::shl && oins.ty == val_ty_t::i64 && oins.op_count() == 2u) {
                    u32 s1 = fn.inst_op(oins, 1u);
                    if (fn.insts[s1].op == op_t::const_int) {
                        u64 sh = fn.insts[s1].imm_u64();
                        if (sh >= 4u && sh <= 12u) {
                            idx_id = fn.inst_op(oins, 0u);
                            stride = i64{1} << sh;
                        }
                    }
                }
                if (idx_id == invalid_id || stride == 0)
                    continue;
                // Only strength-reduce strides that do NOT fold into AArch64 scaled addressing (1, 2, 4, 8).
                if (stride == 1 || stride == 2 || stride == 4 || stride == 8)
                    continue;

                // Unwrap `sext(i32->i64)` or bounded `zext(u32->i64)` to find a BIV.
                u32  biv_id   = idx_id;
                bool is_zext  = false;
                bool is_sext  = false;
                if (fn.insts[idx_id].op == op_t::sext && fn.insts[idx_id].op_count() == 1u) {
                    biv_id  = fn.inst_op(fn.insts[idx_id], 0u);
                    is_sext = true;
                } else if (fn.insts[idx_id].op == op_t::zext && fn.insts[idx_id].op_count() == 1u) {
                    biv_id  = fn.inst_op(fn.insts[idx_id], 0u);
                    is_zext = true;
                }
                auto bit = bivs.find(biv_id);
                if (bit == bivs.end())
                    continue;
                const biv_t& bv = bit->second;
                if (is_zext && !bv.u32_ult1)
                    continue;
                if (!is_zext && !is_sext && bv.ty != val_ty_t::i64)
                    continue;

                piv_key_t key{base_id, biv_id, stride};
                u32       piv_phi = invalid_id;
                for (const piv_entry_t& pe : created_pivs) {
                    if (pe.key == key) {
                        piv_phi = pe.phi_id;
                        break;
                    }
                }
                if (piv_phi == invalid_id) {
                    if (created_pivs.size() >= 3u)
                        continue;
                    // Build initial pointer in `preheader`: base + init_val * stride (skip mul if init_val == 0).
                    u32 init_ptr = base_id;
                    const inst_t& init_ins = fn.insts[bv.init_val];
                    if (!(init_ins.op == op_t::const_int && init_ins.imm_u64() == 0u)) {
                        u32 init64 = bv.init_val;
                        if (bv.ty != val_ty_t::i64) {
                            inst_t ex;
                            ex.op = is_zext ? op_t::zext : op_t::sext;
                            ex.ty = val_ty_t::i64;
                            ex.set_inline_ops(bv.init_val);
                            init64 = alloc_detached_inst(fn, preheader, ex);
                            fn.blocks[preheader].insts.insert(fn.blocks[preheader].insts.end() - 1, init64);
                        }
                        inst_t sc;
                        sc.op = op_t::const_int;
                        sc.ty = val_ty_t::i64;
                        sc.set_imm_u64(static_cast<u64>(stride));
                        u32 sc_id = alloc_detached_inst(fn, preheader, sc);
                        fn.blocks[preheader].insts.insert(fn.blocks[preheader].insts.end() - 1, sc_id);

                        inst_t ml;
                        ml.op = op_t::mul;
                        ml.ty = val_ty_t::i64;
                        ml.set_inline_ops(init64, sc_id);
                        u32 ml_id = alloc_detached_inst(fn, preheader, ml);
                        fn.blocks[preheader].insts.insert(fn.blocks[preheader].insts.end() - 1, ml_id);

                        inst_t gp;
                        gp.op = op_t::gep_bytes;
                        gp.ty = val_ty_t::ptr;
                        gp.set_inline_ops(base_id, ml_id);
                        init_ptr = alloc_detached_inst(fn, preheader, gp);
                        fn.blocks[preheader].insts.insert(fn.blocks[preheader].insts.end() - 1, init_ptr);
                    }

                    // Create pointer phi in `header` and step gep_bytes(phi, step * stride) in `latch`.
                    inst_t phi;
                    phi.op = op_t::phi;
                    phi.ty = val_ty_t::ptr;
                    piv_phi = alloc_detached_inst(fn, header, phi);
                    fn.blocks[header].insts.insert(fn.blocks[header].insts.begin(), piv_phi);

                    inst_t step_c;
                    step_c.op = op_t::const_int;
                    step_c.ty = val_ty_t::i64;
                    step_c.set_imm_u64(static_cast<u64>(bv.step * stride));
                    u32 step_cid = alloc_detached_inst(fn, latch, step_c);
                    fn.blocks[latch].insts.insert(fn.blocks[latch].insts.end() - 1, step_cid);

                    inst_t next_p;
                    next_p.op = op_t::gep_bytes;
                    next_p.ty = val_ty_t::ptr;
                    next_p.set_inline_ops(piv_phi, step_cid);
                    u32 next_pid = alloc_detached_inst(fn, latch, next_p);
                    fn.blocks[latch].insts.insert(fn.blocks[latch].insts.end() - 1, next_pid);

                    fn.add_phi_in(fn.insts[piv_phi], phi_incoming_t{preheader, init_ptr});
                    fn.add_phi_in(fn.insts[piv_phi], phi_incoming_t{latch, next_pid});
                    created_pivs.push_back(piv_entry_t{key, piv_phi});
                }

                if (iid < rep.size()) {
                    rep[iid]  = piv_phi;
                    dead[iid] = 1u;
                    ++loop_reduced;
                    ++reduced;
                }
            }
        }

        if (loop_reduced > 0u) {
            // Resize rep/dead to include newly allocated instructions (identity for new insts).
            std::size_t old_sz = rep.size();
            rep.resize(fn.insts.size());
            dead.resize(fn.insts.size(), 0u);
            for (std::size_t i = old_sz; i < rep.size(); ++i)
                rep[i] = static_cast<u32>(i);
            apply_replacements(fn, rep);
            sweep_dead_insts(fn, dead);
        }
    }

    return reduced;
}

// ---------------------------------------------------------------------------
// Pass 8d: Bottom-Tested Loop Rotation (2 branches/iter -> 1 branch/iter)
// ---------------------------------------------------------------------------

u32 run_loop_rotate(func_t& fn) {
    if (fn.blocks.size() < 3u)
        return 0u;

    u32 total_rotated = 0u;

    for (int iter = 0; iter < 6; ++iter) {
        cfg_dom_t dom = build_cfg_dom(fn);
        std::unordered_map<u32, std::vector<u32>> header_latches;
        for (u32 b : dom.rpo) {
            for (u32 s : dom.succs[b]) {
                if (dom.dominates(s, b))
                    header_latches[s].push_back(b);
            }
        }
        if (header_latches.empty())
            break;

        bool rotated_one = false;

        for (const auto& [header, latches] : header_latches) {
            if (header == 0u || latches.size() != 1u)
                continue;
            u32 latch = latches[0u];
            if (latch == header)
                continue;

            // Collect natural loop blocks.
            std::vector<u8>  in_loop(dom.nb, 0u);
            std::vector<u32> loop_blocks;
            std::vector<u32> work;
            in_loop[header] = 1u;
            loop_blocks.push_back(header);
            in_loop[latch] = 1u;
            loop_blocks.push_back(latch);
            work.push_back(latch);
            while (!work.empty()) {
                u32 cur = work.back();
                work.pop_back();
                for (u32 p : dom.preds[cur]) {
                    if (!in_loop[p]) {
                        in_loop[p] = 1u;
                        loop_blocks.push_back(p);
                        work.push_back(p);
                    }
                }
            }

            // Require unique outside preheader ending in unconditional `br header`, and `latch` ending in `br header`.
            u32  preheader = invalid_id;
            bool valid_ph  = true;
            for (u32 p : dom.preds[header]) {
                if (in_loop[p])
                    continue;
                if (preheader != invalid_id) {
                    valid_ph = false;
                    break;
                }
                preheader = p;
            }
            if (!valid_ph || preheader == invalid_id)
                continue;
            if (fn.blocks[preheader].insts.empty()
                || fn.insts[fn.blocks[preheader].insts.back()].op != op_t::br
                || fn.insts[fn.blocks[preheader].insts.back()].bb_true() != header) {
                continue;
            }
            if (fn.blocks[latch].insts.empty()
                || fn.insts[fn.blocks[latch].insts.back()].op != op_t::br
                || fn.insts[fn.blocks[latch].insts.back()].bb_true() != header) {
                continue;
            }

            // Require `header` ends in `cond_br(cond, body, exit)` (or flipped) where `body` is inside
            // the loop (with unique pred = header and no phis) and `exit` is outside the loop.
            const block_t& hblk = fn.blocks[header];
            if (hblk.insts.empty())
                continue;
            const inst_t& hterm = fn.insts[hblk.insts.back()];
            if (hterm.op != op_t::cond_br || hterm.op_count() != 1u)
                continue;
            u32  orig_cond  = fn.inst_op(hterm, 0u);
            u32  bt         = hterm.bb_true();
            u32  bf         = hterm.bb_false();
            bool true_in    = (bt < dom.nb && in_loop[bt] && bt != header);
            bool false_in   = (bf < dom.nb && in_loop[bf] && bf != header);
            if (true_in == false_in)
                continue;
            u32 body = true_in ? bt : bf;
            u32 exit = true_in ? bf : bt;
            if (exit == header || in_loop[exit])
                continue;
            if (dom.preds[body].size() != 1u || dom.preds[body][0u] != header)
                continue;
            if (!fn.blocks[body].insts.empty() && fn.insts[fn.blocks[body].insts.front()].op == op_t::phi)
                continue;

            // Collect header phis and small pure condition instructions (<= 6 insts).
            std::vector<u32>                      h_phis;
            std::vector<u32>                      h_conds;
            std::unordered_map<u32, u32>          phi_pre_val;
            std::unordered_map<u32, u32>          phi_latch_val;
            std::unordered_set<u32>               h_cond_set;
            bool                                  ok = true;

            for (std::size_t i = 0u; i + 1u < hblk.insts.size(); ++i) {
                u32           iid = hblk.insts[i];
                const inst_t& ins = fn.insts[iid];
                if (ins.op == op_t::phi) {
                    u32 pv = invalid_id;
                    u32 lv = invalid_id;
                    for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                        if (inc.block_id == preheader) pv = inc.val_id;
                        else if (inc.block_id == latch) lv = inc.val_id;
                        else ok = false;
                    }
                    if (!ok || pv == invalid_id || lv == invalid_id) {
                        ok = false;
                        break;
                    }
                    h_phis.push_back(iid);
                    phi_pre_val[iid]   = pv;
                    phi_latch_val[iid] = lv;
                } else {
                    if (!is_pure_licm_op(ins.op) || h_conds.size() >= 6u) {
                        ok = false;
                        break;
                    }
                    h_conds.push_back(iid);
                    h_cond_set.insert(iid);
                }
            }
            if (!ok)
                continue;

            // Verify no non-phi header inst is used outside header, and classify header phi uses outside the loop.
            // A use in block `use_bb` dominated by `exit` needs a merge phi in `exit`; a use dominated by `body`
            // (e.g. an early-return/break block) remains dominated by the moved phi in `body`; any other outside use
            // (e.g. a merge reachable from both `exit` and an early exit) prevents rotation.
            std::unordered_set<u32> outside_used_phis;
            for (u32 b : dom.rpo) {
                if (b == header)
                    continue;
                for (u32 iid : fn.blocks[b].insts) {
                    const inst_t& ins = fn.insts[iid];
                    auto check_use = [&](u32 u, u32 use_bb) {
                        if (h_cond_set.contains(u)) {
                            ok = false;
                            return;
                        }
                        if (!in_loop[use_bb] && phi_pre_val.contains(u)) {
                            if (dom.dominates(exit, use_bb)) {
                                outside_used_phis.insert(u);
                            } else if (dom.dominates(body, use_bb)) {
                                // Still dominated by `body` after header phis move to `body`.
                            } else {
                                ok = false;
                            }
                        }
                    };
                    if (ins.op == op_t::phi) {
                        for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                            if (b == exit && inc.block_id == header) {
                                // Handled by updating exit phis directly below; make sure non-phi header conds aren't used.
                                if (h_cond_set.contains(inc.val_id))
                                    ok = false;
                            } else if (inc.block_id == header) {
                                ok = false;
                            } else {
                                check_use(inc.val_id, inc.block_id);
                            }
                        }
                    } else {
                        for (u32 op : fn.inst_ops(ins))
                            check_use(op, b);
                    }
                }
                if (!ok)
                    break;
            }
            if (!ok)
                continue;

            // If any header phi is used directly outside the loop (or exit has phis), require exit's sole pred == header
            // so we can cleanly insert/update merge phis in `exit` with predecessors {preheader, latch}.
            bool exit_has_phis = (!fn.blocks[exit].insts.empty() && fn.insts[fn.blocks[exit].insts.front()].op == op_t::phi);
            if ((!outside_used_phis.empty() || exit_has_phis)
                && (dom.preds[exit].size() != 1u || dom.preds[exit][0u] != header)) {
                continue;
            }

            // Helper to clone header condition instructions into target block, remapping header phis via `val_map`.
            auto emit_cond_clone = [&](u32 dst_bb, const std::unordered_map<u32, u32>& phi_map) -> u32 {
                std::unordered_map<u32, u32> cmap = phi_map;
                for (u32 cid : h_conds) {
                    inst_t copy = fn.insts[cid];
                    auto   ops  = fn.inst_ops(fn.insts[cid]);
                    std::vector<u32> nops(ops.begin(), ops.end());
                    for (u32& op : nops) {
                        auto it = cmap.find(op);
                        if (it != cmap.end())
                            op = it->second;
                    }
                    copy.clear_ops();
                    u32 nid = alloc_detached_inst(fn, dst_bb, copy);
                    fn.set_ops(fn.insts[nid], nops);
                    fn.blocks[dst_bb].insts.insert(fn.blocks[dst_bb].insts.end() - 1, nid);
                    cmap[cid] = nid;
                }
                auto it       = cmap.find(orig_cond);
                return it != cmap.end() ? it->second : orig_cond;
            };

            // 1. Update preheader terminator: br header -> cond_br(pre_cond, body/exit).
            u32 pre_cond = emit_cond_clone(preheader, phi_pre_val);
            {
                u32     term_id = fn.blocks[preheader].insts.back();
                inst_t& pterm   = fn.insts[term_id];
                pterm.op        = op_t::cond_br;
                pterm.set_inline_ops(pre_cond);
                pterm.set_bbs(true_in ? body : exit, true_in ? exit : body);
            }

            // 2. Update latch terminator: br header -> cond_br(latch_cond, body/exit).
            u32 latch_cond = emit_cond_clone(latch, phi_latch_val);
            {
                u32     term_id = fn.blocks[latch].insts.back();
                inst_t& lterm   = fn.insts[term_id];
                lterm.op        = op_t::cond_br;
                lterm.set_inline_ops(latch_cond);
                lterm.set_bbs(true_in ? body : exit, true_in ? exit : body);
            }

            // 3. Move header phis into `body` (their incoming blocks are already {preheader, latch}!).
            for (u32 pid : h_phis)
                fn.insts[pid].block_id = body;
            fn.blocks[body].insts.insert(fn.blocks[body].insts.begin(), h_phis.begin(), h_phis.end());

            // 4. Update existing `exit` phis that had incoming `header` -> {preheader, latch}.
            for (u32 iid : fn.blocks[exit].insts) {
                inst_t& ins = fn.insts[iid];
                if (ins.op != op_t::phi)
                    break;
                std::vector<phi_incoming_t> new_in;
                for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                    if (inc.block_id == header) {
                        auto pit = phi_pre_val.find(inc.val_id);
                        if (pit != phi_pre_val.end()) {
                            new_in.push_back(phi_incoming_t{preheader, pit->second});
                            new_in.push_back(phi_incoming_t{latch, phi_latch_val[inc.val_id]});
                        } else {
                            new_in.push_back(phi_incoming_t{preheader, inc.val_id});
                            new_in.push_back(phi_incoming_t{latch, inc.val_id});
                        }
                    } else {
                        new_in.push_back(inc);
                    }
                }
                fn.set_phi_in(ins, new_in);
            }

            // 5. Insert exit merge phis for any header phi used directly outside the loop.
            if (!outside_used_phis.empty()) {
                std::unordered_map<u32, u32> exit_phi_map;
                for (u32 pid : h_phis) {
                    if (!outside_used_phis.contains(pid))
                        continue;
                    inst_t ep;
                    ep.op  = op_t::phi;
                    ep.ty  = fn.insts[pid].ty;
                    u32 eid = alloc_detached_inst(fn, exit, ep);
                    fn.add_phi_in(fn.insts[eid], phi_incoming_t{preheader, phi_pre_val[pid]});
                    fn.add_phi_in(fn.insts[eid], phi_incoming_t{latch, phi_latch_val[pid]});
                    fn.blocks[exit].insts.insert(fn.blocks[exit].insts.begin(), eid);
                    exit_phi_map[pid] = eid;
                }
                for (u32 b : dom.rpo) {
                    if (b == header || in_loop[b])
                        continue;
                    bool exit_dom_b = dom.dominates(exit, b);
                    for (u32 iid : fn.blocks[b].insts) {
                        inst_t& ins = fn.insts[iid];
                        if (ins.op == op_t::phi) {
                            if (b == exit)
                                continue;
                            for (phi_incoming_t& inc : fn.phi_in(ins)) {
                                if (!dom.dominates(exit, inc.block_id))
                                    continue;
                                auto it = exit_phi_map.find(inc.val_id);
                                if (it != exit_phi_map.end())
                                    inc.val_id = it->second;
                            }
                        } else if (exit_dom_b) {
                            for (u32& op : fn.inst_ops(ins)) {
                                auto it = exit_phi_map.find(op);
                                if (it != exit_phi_map.end())
                                    op = it->second;
                            }
                        }
                    }
                }
            }

            // Clear dead header (compacted away cleanly).
            fn.blocks[header].insts.clear();
            inst_t unr;
            unr.op = op_t::unreachable;
            unr.ty = val_ty_t::void_ty;
            u32 uid = alloc_detached_inst(fn, header, unr);
            fn.blocks[header].insts.push_back(uid);

            ++total_rotated;
            rotated_one = true;
            break;
        }

        if (!rotated_one)
            break;
    }

    return total_rotated;
}

// ---------------------------------------------------------------------------
// Pass 8e: Sink single-use addressing ops adjacent to gep_bytes + load/store
// ---------------------------------------------------------------------------

void run_sink_addr_ops(func_t& fn) {
    u32              ni = static_cast<u32>(fn.insts.size());
    std::vector<u32> uses(ni, 0u);
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                    if (inc.val_id < ni)
                        ++uses[inc.val_id];
                }
            } else {
                for (u32 op : fn.inst_ops(ins)) {
                    if (op < ni)
                        ++uses[op];
                }
            }
        }
    }

    for (block_t& blk : fn.blocks) {
        if (blk.insts.size() < 3u)
            continue;
        std::vector<u8> sunk(blk.insts.size(), 0u);
        std::vector<u32> pos_in_blk;
        bool             any_cand = false;
        for (std::size_t i = 0u; i < blk.insts.size(); ++i) {
            const inst_t& ins = fn.insts[blk.insts[i]];
            if (ins.op == op_t::gep_bytes && uses[blk.insts[i]] == 1u) {
                any_cand = true;
                break;
            }
        }
        if (!any_cand)
            continue;

        // Build local map iid -> index in block.
        std::unordered_map<u32, std::size_t> bpos;
        bpos.reserve(blk.insts.size() * 2u);
        for (std::size_t i = 0u; i < blk.insts.size(); ++i)
            bpos[blk.insts[i]] = i;

        std::vector<std::vector<u32>> before(blk.insts.size());
        bool                          moved = false;

        for (std::size_t i = 0u; i < blk.insts.size(); ++i) {
            u32           mid = blk.insts[i];
            const inst_t& mem = fn.insts[mid];
            u32           gid = invalid_id;
            if (mem.op == op_t::load && mem.op_count() >= 1u)
                gid = fn.inst_op(mem, 0u);
            else if (mem.op == op_t::store && mem.op_count() >= 2u)
                gid = fn.inst_op(mem, 1u);
            else
                continue;

            auto git = bpos.find(gid);
            if (git == bpos.end() || git->second >= i || uses[gid] != 1u || sunk[git->second])
                continue;
            const inst_t& gep = fn.insts[gid];
            if (gep.op != op_t::gep_bytes || gep.op_count() != 2u)
                continue;
            if (mem.op == op_t::store && fn.inst_op(mem, 0u) == gid)
                continue;

            // Optional chain: ext(i32->i64) -> shl(ext, 1..3) -> gep -> mem, or ext -> gep -> mem, or shl -> gep -> mem.
            u32           oid    = fn.inst_op(gep, 1u);
            std::size_t   sh_idx = blk.insts.size();
            std::size_t   ex_idx = blk.insts.size();
            auto          oit    = bpos.find(oid);
            if (oit != bpos.end() && oit->second < git->second && uses[oid] == 1u && !sunk[oit->second]) {
                const inst_t& oins = fn.insts[oid];
                if (oins.op == op_t::shl && oins.ty == val_ty_t::i64 && oins.op_count() == 2u
                    && fn.insts[fn.inst_op(oins, 1u)].op == op_t::const_int) {
                    u64 sh = fn.insts[fn.inst_op(oins, 1u)].imm_u64();
                    if (sh >= 1u && sh <= 3u) {
                        sh_idx = oit->second;
                        u32 eid = fn.inst_op(oins, 0u);
                        auto eit = bpos.find(eid);
                        if (eit != bpos.end() && eit->second < sh_idx && uses[eid] == 1u && !sunk[eit->second]) {
                            const inst_t& eins = fn.insts[eid];
                            if ((eins.op == op_t::zext || eins.op == op_t::sext) && eins.ty == val_ty_t::i64
                                && fn.insts[fn.inst_op(eins, 0u)].ty == val_ty_t::i32) {
                                ex_idx = eit->second;
                            }
                        }
                    }
                } else if ((oins.op == op_t::zext || oins.op == op_t::sext) && oins.ty == val_ty_t::i64
                           && oins.op_count() == 1u
                           && fn.insts[fn.inst_op(oins, 0u)].ty == val_ty_t::i32) {
                    ex_idx = oit->second;
                }
            }

            // Only rebuild if at least one instruction actually moves closer to `mem`.
            bool needs_move = (git->second + 1u != i)
                           || (sh_idx < blk.insts.size() && sh_idx + 1u != git->second)
                           || (ex_idx < blk.insts.size()
                               && ((sh_idx < blk.insts.size() && ex_idx + 1u != sh_idx)
                                   || (sh_idx == blk.insts.size() && ex_idx + 1u != git->second)));
            if (!needs_move)
                continue;

            if (ex_idx < blk.insts.size()) {
                sunk[ex_idx] = 1u;
                before[i].push_back(blk.insts[ex_idx]);
            }
            if (sh_idx < blk.insts.size()) {
                sunk[sh_idx] = 1u;
                before[i].push_back(blk.insts[sh_idx]);
            }
            sunk[git->second] = 1u;
            before[i].push_back(gid);
            moved = true;
        }

        if (moved) {
            std::vector<u32> rebuilt;
            rebuilt.reserve(blk.insts.size());
            for (std::size_t i = 0u; i < blk.insts.size(); ++i) {
                if (sunk[i])
                    continue;
                for (u32 sid : before[i])
                    rebuilt.push_back(sid);
                rebuilt.push_back(blk.insts[i]);
            }
            blk.insts.swap(rebuilt);
        }
    }
}

// ---------------------------------------------------------------------------
// Pass 8b: Empty Countable Loop Deletion (-O2)
// ---------------------------------------------------------------------------

u32 run_empty_loop_elim(func_t& fn) {
    if (fn.blocks.size() < 2u)
        return 0u;

    u32 total_deleted = 0u;

    for (int iter = 0; iter < 4; ++iter) {
        cfg_dom_t dom = build_cfg_dom(fn);
        std::unordered_map<u32, std::vector<u32>> header_latches;
        for (u32 b : dom.rpo) {
            for (u32 s : dom.succs[b]) {
                if (dom.dominates(s, b))
                    header_latches[s].push_back(b);
            }
        }
        if (header_latches.empty())
            break;

        bool deleted_one = false;

        for (const auto& [header, latches] : header_latches) {
            if (header == 0u || latches.size() != 1u)
                continue;
            u32 latch = latches[0u];

            // Collect natural loop blocks.
            std::vector<u8>  in_loop(dom.nb, 0u);
            std::vector<u32> loop_blocks;
            std::vector<u32> work;
            in_loop[header] = 1u;
            loop_blocks.push_back(header);
            if (!in_loop[latch]) {
                in_loop[latch] = 1u;
                loop_blocks.push_back(latch);
                work.push_back(latch);
            }
            while (!work.empty()) {
                u32 cur = work.back();
                work.pop_back();
                for (u32 p : dom.preds[cur]) {
                    if (!in_loop[p]) {
                        in_loop[p] = 1u;
                        loop_blocks.push_back(p);
                        work.push_back(p);
                    }
                }
            }

            // Require a unique outside preheader ending in `br header`.
            u32  preheader = invalid_id;
            bool valid_ph  = true;
            for (u32 p : dom.preds[header]) {
                if (in_loop[p])
                    continue;
                if (preheader != invalid_id) {
                    valid_ph = false;
                    break;
                }
                preheader = p;
            }
            if (!valid_ph || preheader == invalid_id)
                continue;
            const block_t& ph_blk = fn.blocks[preheader];
            if (ph_blk.insts.empty() || fn.insts[ph_blk.insts.back()].op != op_t::br
                || fn.insts[ph_blk.insts.back()].bb_true() != header) {
                continue;
            }

            // Require a unique exit block outside the loop and verify no side effects/trapping ops.
            u32  exit_bb    = invalid_id;
            bool valid_loop = true;
            std::vector<u8> def_in_loop(fn.insts.size(), 0u);
            for (u32 b : loop_blocks) {
                for (u32 s : dom.succs[b]) {
                    if (!in_loop[s]) {
                        if (exit_bb == invalid_id)
                            exit_bb = s;
                        else if (exit_bb != s) {
                            valid_loop = false;
                            break;
                        }
                    }
                }
                if (!valid_loop)
                    break;
                for (u32 iid : fn.blocks[b].insts) {
                    def_in_loop[iid] = 1u;
                    const inst_t& ins = fn.insts[iid];
                    if (ins.op == op_t::br || ins.op == op_t::cond_br || ins.op == op_t::switch_op)
                        continue;
                    if (is_side_effecting(ins) || ins.op == op_t::load || ins.op == op_t::alloca_op
                        || ins.op == op_t::sdiv || ins.op == op_t::udiv
                        || ins.op == op_t::srem || ins.op == op_t::urem) {
                        valid_loop = false;
                        break;
                    }
                }
                if (!valid_loop)
                    break;
            }
            if (!valid_loop || exit_bb == invalid_id)
                continue;

            // Reject if preheader already has an edge to exit_bb (would duplicate phi pred).
            for (u32 s : dom.succs[preheader]) {
                if (s == exit_bb) {
                    valid_loop = false;
                    break;
                }
            }
            if (!valid_loop)
                continue;

            // Ensure no SSA value defined inside the loop is used outside the loop,
            // and any exit_bb phi incoming from loop blocks agrees on one outer value.
            for (u32 b = 0u; b < dom.nb && valid_loop; ++b) {
                if (!dom.reachable[b] || in_loop[b])
                    continue;
                for (u32 iid : fn.blocks[b].insts) {
                    const inst_t& ins = fn.insts[iid];
                    for (u32 op : fn.inst_ops(ins)) {
                        if (op < def_in_loop.size() && def_in_loop[op]) {
                            valid_loop = false;
                            break;
                        }
                    }
                    if (!valid_loop)
                        break;
                    if (ins.op == op_t::phi) {
                        u32 agreed_val = invalid_id;
                        for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                            if (inc.val_id < def_in_loop.size() && def_in_loop[inc.val_id]) {
                                valid_loop = false;
                                break;
                            }
                            if (b == exit_bb && inc.block_id < dom.nb && in_loop[inc.block_id]) {
                                if (agreed_val == invalid_id)
                                    agreed_val = inc.val_id;
                                else if (agreed_val != inc.val_id) {
                                    valid_loop = false;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if (!valid_loop)
                continue;

            // Prove finite termination via a countable monotonic induction variable tested in
            // the header (standard `for`/`while`) or single-block latch (`do-while`).
            u32 exit_test_bb = invalid_id;
            if (!fn.blocks[header].insts.empty() && fn.insts[fn.blocks[header].insts.back()].op == op_t::cond_br) {
                const inst_t& ht = fn.insts[fn.blocks[header].insts.back()];
                if ((ht.bb_true() == exit_bb && in_loop[ht.bb_false()])
                    || (ht.bb_false() == exit_bb && in_loop[ht.bb_true()])) {
                    exit_test_bb = header;
                }
            }
            if (exit_test_bb == invalid_id && header == latch && !fn.blocks[latch].insts.empty()
                && fn.insts[fn.blocks[latch].insts.back()].op == op_t::cond_br) {
                const inst_t& lt = fn.insts[fn.blocks[latch].insts.back()];
                if ((lt.bb_true() == exit_bb && in_loop[lt.bb_false()])
                    || (lt.bb_false() == exit_bb && in_loop[lt.bb_true()])) {
                    exit_test_bb = latch;
                }
            }
            if (exit_test_bb == invalid_id)
                continue;

            const inst_t& cbr = fn.insts[fn.blocks[exit_test_bb].insts.back()];
            if (cbr.op_count() != 1u)
                continue;
            const inst_t& cmp = fn.insts[fn.inst_op(cbr, 0u)];
            if (cmp.op_count() != 2u)
                continue;

            auto is_countable_cmp = [](op_t op) noexcept -> bool {
                switch (op) {
                case op_t::icmp_eq:
                case op_t::icmp_ne:
                case op_t::icmp_slt:
                case op_t::icmp_sle:
                case op_t::icmp_sgt:
                case op_t::icmp_sge:
                case op_t::icmp_ult:
                case op_t::icmp_ule:
                case op_t::icmp_ugt:
                case op_t::icmp_uge:
                    return true;
                default:
                    return false;
                }
            };
            if (!is_countable_cmp(cmp.op))
                continue;

            auto flip_pred = [](op_t op) noexcept -> op_t {
                switch (op) {
                case op_t::icmp_slt: return op_t::icmp_sgt;
                case op_t::icmp_sle: return op_t::icmp_sge;
                case op_t::icmp_sgt: return op_t::icmp_slt;
                case op_t::icmp_sge: return op_t::icmp_sle;
                case op_t::icmp_ult: return op_t::icmp_ugt;
                case op_t::icmp_ule: return op_t::icmp_uge;
                case op_t::icmp_ugt: return op_t::icmp_ult;
                case op_t::icmp_uge: return op_t::icmp_ule;
                default:             return op;
                }
            };
            auto invert_pred = [](op_t op) noexcept -> op_t {
                switch (op) {
                case op_t::icmp_eq:  return op_t::icmp_ne;
                case op_t::icmp_ne:  return op_t::icmp_eq;
                case op_t::icmp_slt: return op_t::icmp_sge;
                case op_t::icmp_sle: return op_t::icmp_sgt;
                case op_t::icmp_sgt: return op_t::icmp_sle;
                case op_t::icmp_sge: return op_t::icmp_slt;
                case op_t::icmp_ult: return op_t::icmp_uge;
                case op_t::icmp_ule: return op_t::icmp_ugt;
                case op_t::icmp_ugt: return op_t::icmp_ule;
                case op_t::icmp_uge: return op_t::icmp_ult;
                default:             return op;
                }
            };

            u32  lhs   = fn.inst_op(cmp, 0u);
            u32  rhs   = fn.inst_op(cmp, 1u);
            op_t pred  = cmp.op;
            u32  iv_id = invalid_id;
            u32  bd_id = invalid_id;
            if (fn.insts[lhs].op == op_t::phi && fn.insts[lhs].block_id == header && !def_in_loop[rhs]) {
                iv_id = lhs;
                bd_id = rhs;
            } else if (fn.insts[rhs].op == op_t::phi && fn.insts[rhs].block_id == header && !def_in_loop[lhs]) {
                iv_id = rhs;
                bd_id = lhs;
                pred  = flip_pred(pred);
            } else {
                continue;
            }
            (void)bd_id;

            // Predicate under which the loop continues.
            op_t cont_pred = (cbr.bb_true() == exit_bb) ? invert_pred(pred) : pred;

            // Check that `iv_id` is a 2-incoming header phi stepped unconditionally by a nonzero constant.
            auto iv_in = fn.phi_in(fn.insts[iv_id]);
            if (iv_in.size() != 2u)
                continue;
            u32 step_id = invalid_id;
            bool has_ph_in = false;
            for (const phi_incoming_t& inc : iv_in) {
                if (inc.block_id == preheader)
                    has_ph_in = true;
                else if (inc.block_id == latch)
                    step_id = inc.val_id;
            }
            if (!has_ph_in || step_id == invalid_id)
                continue;

            const inst_t& step = fn.insts[step_id];
            if (!dom.dominates(step.block_id, latch) || step.op_count() != 2u)
                continue;
            i64 step_c = 0;
            if (step.op == op_t::add || step.op == op_t::sub || step.op == op_t::gep_bytes) {
                u32 s0 = fn.inst_op(step, 0u);
                u32 s1 = fn.inst_op(step, 1u);
                if (s0 == iv_id && fn.insts[s1].op == op_t::const_int) {
                    step_c = sext_int(fn.insts[s1].imm_u64(), fn.insts[s1].ty);
                    if (step.op == op_t::sub)
                        step_c = -step_c;
                } else if (step.op == op_t::add && s1 == iv_id && fn.insts[s0].op == op_t::const_int) {
                    step_c = sext_int(fn.insts[s0].imm_u64(), fn.insts[s0].ty);
                } else {
                    continue;
                }
            } else {
                continue;
            }
            if (step_c == 0)
                continue;

            bool finite = false;
            switch (cont_pred) {
            case op_t::icmp_slt:
            case op_t::icmp_sle:
            case op_t::icmp_ult:
            case op_t::icmp_ule:
                finite = (step_c > 0);
                break;
            case op_t::icmp_sgt:
            case op_t::icmp_sge:
            case op_t::icmp_ugt:
            case op_t::icmp_uge:
                finite = (step_c < 0);
                break;
            case op_t::icmp_ne:
                finite = (step_c != 0);
                break;
            default:
                break;
            }
            if (!finite)
                continue;

            // Bypass the empty loop: `preheader` jumps directly to `exit_bb`.
            fn.insts[fn.blocks[preheader].insts.back()].set_bb_true(exit_bb);

            // Rewrite any `exit_bb` phi incomings from loop blocks to a single incoming from `preheader`.
            for (u32 pid : fn.blocks[exit_bb].insts) {
                inst_t& pins = fn.insts[pid];
                if (pins.op != op_t::phi)
                    break;
                std::vector<phi_incoming_t> new_in;
                u32                         loop_val = invalid_id;
                bool                        saw_loop = false;
                for (const phi_incoming_t& inc : fn.phi_in(pins)) {
                    if (inc.block_id < dom.nb && in_loop[inc.block_id]) {
                        loop_val = inc.val_id;
                        saw_loop = true;
                    } else {
                        new_in.push_back(inc);
                    }
                }
                if (saw_loop) {
                    new_in.push_back(phi_incoming_t{preheader, loop_val});
                    fn.set_phi_in(pins, new_in);
                }
            }

            ++total_deleted;
            deleted_one = true;
            break;
        }

        if (!deleted_one)
            break;
        compact_func(fn);
    }

    return total_deleted;
}

// ---------------------------------------------------------------------------
// Pass 8c: Tail-Recursion-to-Loop Lowering (direct + associative accumulator)
// ---------------------------------------------------------------------------

u32 run_tail_rec_elim(func_t& fn) {
    if (fn.is_declaration || fn.blocks.empty() || fn.sig.is_variadic || fn.personality_fn != invalid_id)
        return 0u;
    if (fn.sig.ret.kind != abi_kind_t::direct && fn.sig.ret.kind != abi_kind_t::ignore)
        return 0u;

    // Require direct scalar/pointer parameters so call operands map 1:1 to `param` instructions.
    u32 num_params = 0u;
    for (const abi_arg_t& p : fn.sig.params) {
        if (p.kind == abi_kind_t::ignore)
            continue;
        if (p.kind != abi_kind_t::direct)
            return 0u;
        ++num_params;
    }

    // Fast pre-check: bail out immediately if `fn` has no self-recursive `call`.
    bool has_self_call = false;
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            if (ins.op == op_t::call && ins.target_id == fn.id) {
                has_self_call = true;
                break;
            }
        }
        if (has_self_call)
            break;
    }
    if (!has_self_call)
        return 0u;

    // Reject if any `alloca` escapes (anything other than direct load/store pointer) or lives
    // outside block 0; non-escaping entry allocas can safely be reused across loop iterations.
    std::vector<u8> is_entry_alloca(fn.insts.size(), 0u);
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            if (fn.insts[iid].op == op_t::alloca_op) {
                if (b.id != 0u)
                    return 0u;
                is_entry_alloca[iid] = 1u;
            }
        }
    }
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            auto          ops = fn.inst_ops(ins);
            for (std::size_t oi = 0u; oi < ops.size(); ++oi) {
                if (is_entry_alloca[ops[oi]]) {
                    bool ok = (ins.op == op_t::load && oi == 0u) || (ins.op == op_t::store && oi == 1u);
                    if (!ok)
                        return 0u;
                }
            }
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                    if (is_entry_alloca[inc.val_id])
                        return 0u;
                }
            }
        }
    }

    // Locate leading `param` and `alloca` prefix of entry block 0.
    std::size_t split_pos = 0u;
    std::vector<u32> param_insts(num_params, invalid_id);
    {
        const auto& b0 = fn.blocks[0u].insts;
        while (split_pos < b0.size()) {
            const inst_t& ins = fn.insts[b0[split_pos]];
            if (ins.op == op_t::param) {
                if (ins.target_id >= num_params)
                    return 0u;
                param_insts[ins.target_id] = b0[split_pos];
                ++split_pos;
            } else if (ins.op == op_t::alloca_op) {
                ++split_pos;
            } else {
                break;
            }
        }
        for (std::size_t i = split_pos; i < b0.size(); ++i) {
            op_t op = fn.insts[b0[i]].op;
            if (op == op_t::param || op == op_t::alloca_op)
                return 0u;
        }
    }

    // Unfold trivial `br b_ret` -> `b_ret: %p = phi ...; ret %p` (emitted by ternary `return c ? a : f(...)`)
    // into direct `ret <incoming>` on blocks containing a self-call so tail-site matching sees `ret` directly.
    for (u32 bi = 0u; bi < fn.blocks.size(); ++bi) {
        block_t& b = fn.blocks[bi];
        if (b.insts.size() < 2u)
            continue;
        u32 term_id = b.insts.back();
        if (fn.insts[term_id].op != op_t::br)
            continue;
        u32 tgt = fn.insts[term_id].bb_true();
        if (tgt == bi || tgt >= fn.blocks.size())
            continue;
        const block_t& tb = fn.blocks[tgt];
        if (tb.insts.size() == 2u && fn.insts[tb.insts[0u]].op == op_t::phi
            && fn.insts[tb.insts[1u]].op == op_t::ret && fn.insts[tb.insts[1u]].op_count() == 1u
            && fn.inst_op(fn.insts[tb.insts[1u]], 0u) == tb.insts[0u]) {
            u32 inc_val = invalid_id;
            for (const phi_incoming_t& inc : fn.phi_in(fn.insts[tb.insts[0u]])) {
                if (inc.block_id == bi) {
                    inc_val = inc.val_id;
                    break;
                }
            }
            if (inc_val != invalid_id) {
                bool near_self = (fn.insts[b.insts[b.insts.size() - 2u]].op == op_t::call
                                  && fn.insts[b.insts[b.insts.size() - 2u]].target_id == fn.id)
                              || (b.insts.size() >= 3u
                                  && fn.insts[b.insts[b.insts.size() - 3u]].op == op_t::call
                                  && fn.insts[b.insts[b.insts.size() - 3u]].target_id == fn.id);
                if (near_self) {
                    inst_t& term = fn.insts[term_id];
                    term.op      = op_t::ret;
                    term.ty      = val_ty_t::void_ty;
                    term.clear_ops();
                    term.add_inline_op(inc_val);
                    term.set_extra(invalid_id, 0u);
                    // Remove `bi` from `tb`'s phi incoming list.
                    std::vector<phi_incoming_t> kept;
                    for (const phi_incoming_t& inc : fn.phi_in(fn.insts[tb.insts[0u]])) {
                        if (inc.block_id != bi)
                            kept.push_back(inc);
                    }
                    fn.set_phi_in(fn.insts[tb.insts[0u]], kept);
                }
            }
        }
    }

    // Build use counts across the function.
    std::vector<u32> use_count(fn.insts.size(), 0u);
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            for (u32 op : fn.inst_ops(ins))
                ++use_count[op];
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& inc : fn.phi_in(ins))
                    ++use_count[inc.val_id];
            }
        }
    }

    auto is_assoc_acc_op = [](op_t op) noexcept -> bool {
        return op == op_t::add || op == op_t::mul || op == op_t::and_op
            || op == op_t::or_op || op == op_t::xor_op;
    };

    const bool     ret_is_direct = (fn.sig.ret.kind == abi_kind_t::direct);
    const val_ty_t ret_ty        = ret_is_direct ? fn.sig.ret.direct_ty : val_ty_t::void_ty;
    const bool     allow_acc     = ret_is_direct
                                && (ret_ty == val_ty_t::i8 || ret_ty == val_ty_t::i16
                                    || ret_ty == val_ty_t::i32 || ret_ty == val_ty_t::i64);

    struct tail_site_t {
        u32  bb        = invalid_id;
        u32  call_iid  = invalid_id;
        u32  acc_iid   = invalid_id;
        u32  other_id  = invalid_id;
        bool has_acc   = false;
    };

    std::vector<tail_site_t> sites;
    bool                     use_acc  = false;
    op_t                     acc_kind = op_t::add;

    for (const block_t& b : fn.blocks) {
        std::size_t n = b.insts.size();
        if (n < 2u)
            continue;
        const inst_t& ret_ins = fn.insts[b.insts[n - 1u]];
        if (ret_ins.op != op_t::ret)
            continue;

        // Case 1: direct self-tail-call (`call @self(...); ret [%call]`).
        u32           c1_id = b.insts[n - 2u];
        const inst_t& c1    = fn.insts[c1_id];
        if (c1.op == op_t::call && c1.target_id == fn.id && c1.op_count() == num_params) {
            bool match = (!ret_is_direct && ret_ins.op_count() == 0u)
                      || (ret_is_direct && ret_ins.op_count() == 1u
                          && fn.inst_op(ret_ins, 0u) == c1_id && use_count[c1_id] == 1u);
            if (match) {
                bool types_ok = true;
                for (u32 k = 0u; k < num_params; ++k) {
                    if (param_insts[k] != invalid_id
                        && fn.insts[fn.inst_op(c1, k)].ty != fn.insts[param_insts[k]].ty) {
                        types_ok = false;
                        break;
                    }
                }
                if (types_ok) {
                    sites.push_back(tail_site_t{b.id, c1_id, invalid_id, invalid_id, false});
                    continue;
                }
            }
        }

        // Case 2: associative-accumulator self-tail-call (`call @self(...); add/mul/bit %other, %call; ret %acc`).
        if (allow_acc && n >= 3u && ret_ins.op_count() == 1u) {
            u32           acc_id = b.insts[n - 2u];
            u32           c2_id  = b.insts[n - 3u];
            const inst_t& acc_in = fn.insts[acc_id];
            const inst_t& c2     = fn.insts[c2_id];
            if (c2.op == op_t::call && c2.target_id == fn.id && c2.op_count() == num_params
                && fn.inst_op(ret_ins, 0u) == acc_id && use_count[acc_id] == 1u && use_count[c2_id] == 1u
                && is_assoc_acc_op(acc_in.op) && acc_in.ty == ret_ty && acc_in.op_count() == 2u
                && (!use_acc || acc_in.op == acc_kind)) {
                u32 a0    = fn.inst_op(acc_in, 0u);
                u32 a1    = fn.inst_op(acc_in, 1u);
                u32 other = (a0 == c2_id) ? a1 : ((a1 == c2_id) ? a0 : invalid_id);
                if (other != invalid_id && other != c2_id) {
                    bool types_ok = true;
                    for (u32 k = 0u; k < num_params; ++k) {
                        if (param_insts[k] != invalid_id
                            && fn.insts[fn.inst_op(c2, k)].ty != fn.insts[param_insts[k]].ty) {
                            types_ok = false;
                            break;
                        }
                    }
                    if (types_ok) {
                        use_acc  = true;
                        acc_kind = acc_in.op;
                        sites.push_back(tail_site_t{b.id, c2_id, acc_id, other, true});
                    }
                }
            }
        }
    }

    if (sites.empty())
        return 0u;

    // Split entry block 0 after leading params/allocas into `tail_hdr`.
    u32 tail_hdr = fn.add_block("tail_hdr");
    {
        block_t& b0 = fn.blocks[0u];
        for (std::size_t i = split_pos; i < b0.insts.size(); ++i) {
            u32 iid                = b0.insts[i];
            fn.insts[iid].block_id = tail_hdr;
            fn.blocks[tail_hdr].insts.push_back(iid);
        }
        b0.insts.resize(split_pos);
    }

    // Update phi incomings in successors of `tail_hdr` that previously referenced block 0.
    for_each_succ(fn, tail_hdr, [&](u32 s) {
        for (u32 pid : fn.blocks[s].insts) {
            inst_t& pins = fn.insts[pid];
            if (pins.op != op_t::phi)
                break;
            for (phi_incoming_t& inc : fn.phi_in(pins)) {
                if (inc.block_id == 0u)
                    inc.block_id = tail_hdr;
            }
        }
    });

    for (tail_site_t& ts : sites) {
        if (ts.bb == 0u)
            ts.bb = tail_hdr;
    }

    u32 id_const = invalid_id;
    if (use_acc) {
        u64 id_val = 0u;
        if (acc_kind == op_t::mul)
            id_val = 1u;
        else if (acc_kind == op_t::and_op)
            id_val = mask_int(~u64{0}, ret_ty);
        inst_t c;
        c.op = op_t::const_int;
        c.ty = ret_ty;
        c.set_imm_u64(id_val);
        id_const = fn.append_inst(0u, c);
    }
    {
        inst_t br;
        br.op = op_t::br;
        br.set_bb_true(tail_hdr);
        fn.append_inst(0u, br);
    }

    // Insert loop-header phis for each live parameter and optional accumulator.
    std::vector<u32>                         param_phis(num_params, invalid_id);
    std::vector<std::vector<phi_incoming_t>> param_phi_in(num_params);
    std::vector<u32>                         new_phi_ids;
    std::size_t                              ins_pos = 0u;

    for (u32 k = 0u; k < num_params; ++k) {
        if (param_insts[k] == invalid_id)
            continue;
        inst_t phi;
        phi.op         = op_t::phi;
        phi.ty         = fn.insts[param_insts[k]].ty;
        u32 pid        = insert_inst_before(fn, tail_hdr, ins_pos++, phi);
        param_phis[k]  = pid;
        param_phi_in[k].push_back(phi_incoming_t{0u, param_insts[k]});
        new_phi_ids.push_back(pid);
    }

    u32                         acc_phi = invalid_id;
    std::vector<phi_incoming_t> acc_phi_in;
    if (use_acc) {
        inst_t phi;
        phi.op  = op_t::phi;
        phi.ty  = ret_ty;
        acc_phi = insert_inst_before(fn, tail_hdr, ins_pos++, phi);
        acc_phi_in.push_back(phi_incoming_t{0u, id_const});
        new_phi_ids.push_back(acc_phi);
    }

    // Rewrite all uses of entry `param` instructions outside block 0 to their header phis.
    if (!new_phi_ids.empty()) {
        std::vector<u32> pmap(fn.insts.size(), invalid_id);
        for (u32 k = 0u; k < num_params; ++k) {
            if (param_insts[k] != invalid_id && param_phis[k] != invalid_id)
                pmap[param_insts[k]] = param_phis[k];
        }
        std::vector<u8> is_new_phi(fn.insts.size(), 0u);
        for (u32 pid : new_phi_ids)
            is_new_phi[pid] = 1u;

        for (u32 bi = 1u; bi < fn.blocks.size(); ++bi) {
            for (u32 iid : fn.blocks[bi].insts) {
                if (is_new_phi[iid])
                    continue;
                inst_t& ins = fn.insts[iid];
                for (u32& op : fn.inst_ops(ins)) {
                    if (op < pmap.size() && pmap[op] != invalid_id)
                        op = pmap[op];
                }
                if (ins.op == op_t::phi) {
                    for (phi_incoming_t& inc : fn.phi_in(ins)) {
                        if (inc.val_id < pmap.size() && pmap[inc.val_id] != invalid_id)
                            inc.val_id = pmap[inc.val_id];
                    }
                }
            }
        }
        for (tail_site_t& ts : sites) {
            if (ts.has_acc && ts.other_id < pmap.size() && pmap[ts.other_id] != invalid_id)
                ts.other_id = pmap[ts.other_id];
        }
    }

    // Track which blocks were rewritten as tail-call latches.
    std::vector<u8> is_tail_bb(fn.blocks.size(), 0u);

    for (const tail_site_t& ts : sites) {
        is_tail_bb[ts.bb] = 1u;
        auto raw_args = fn.inst_ops(fn.insts[ts.call_iid]);
        std::vector<u32> call_args(raw_args.begin(), raw_args.end());
        for (u32 k = 0u; k < num_params; ++k) {
            if (param_phis[k] != invalid_id)
                param_phi_in[k].push_back(phi_incoming_t{ts.bb, call_args[k]});
        }

        // Strip trailing `call (+ acc_op) + ret` from `ts.bb`.
        block_t& tb  = fn.blocks[ts.bb];
        std::size_t drop = ts.has_acc ? 3u : 2u;
        tb.insts.resize(tb.insts.size() - drop);

        if (use_acc) {
            if (ts.has_acc) {
                inst_t na;
                na.op = acc_kind;
                na.ty = ret_ty;
                na.set_inline_ops(acc_phi, ts.other_id);
                u32 na_id = fn.append_inst(ts.bb, na);
                acc_phi_in.push_back(phi_incoming_t{ts.bb, na_id});
            } else {
                acc_phi_in.push_back(phi_incoming_t{ts.bb, acc_phi});
            }
        }

        inst_t br;
        br.op = op_t::br;
        br.set_bb_true(tail_hdr);
        fn.append_inst(ts.bb, br);
    }

    // Finalize phi incoming lists.
    for (u32 k = 0u; k < num_params; ++k) {
        if (param_phis[k] != invalid_id)
            fn.set_phi_in(fn.insts[param_phis[k]], param_phi_in[k]);
    }
    if (use_acc)
        fn.set_phi_in(fn.insts[acc_phi], acc_phi_in);

    // Combine accumulator into all remaining non-tail `ret` instructions.
    if (use_acc) {
        for (u32 bi = 1u; bi < fn.blocks.size(); ++bi) {
            if (is_tail_bb[bi] || fn.blocks[bi].insts.empty())
                continue;
            std::size_t rpos = fn.blocks[bi].insts.size() - 1u;
            u32         riid = fn.blocks[bi].insts[rpos];
            if (fn.insts[riid].op != op_t::ret || fn.insts[riid].op_count() != 1u)
                continue;
            u32    rv = fn.inst_op(fn.insts[riid], 0u);
            inst_t comb;
            comb.op = acc_kind;
            comb.ty = ret_ty;
            comb.set_inline_ops(acc_phi, rv);
            u32 cid = insert_inst_before(fn, bi, rpos, comb);
            fn.insts[riid].set_inline_ops(cid);
        }
    }

    compact_func(fn);
    return static_cast<u32>(sites.size());
}

// ---------------------------------------------------------------------------
// Pass 9: Module-level Budgeted Targeted Inlining (-O2)
// ---------------------------------------------------------------------------

bool is_inline_eligible(const func_t& callee, u32 call_sites) {
    if (call_sites == 0u || callee.is_declaration || callee.blocks.empty() || callee.sig.is_variadic)
        return false;
    if (callee.personality_fn != invalid_id)
        return false;
    if (callee.sig.ret.kind != abi_kind_t::ignore && callee.sig.ret.kind != abi_kind_t::direct
        && callee.sig.ret.kind != abi_kind_t::sret && callee.sig.ret.kind != abi_kind_t::coerce) {
        return false;
    }
    for (const abi_arg_t& p : callee.sig.params) {
        if (p.kind == abi_kind_t::sret)
            return false;
    }

    bool discardable = (callee.linkage == linkage_t::internal || callee.linkage == linkage_t::linkonce_odr);
    u32  max_insts   = (discardable && call_sites == 1u) ? 128u : 64u;
    if (callee.insts.size() > max_insts)
        return false;

    for (const block_t& b : callee.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = callee.insts[iid];
            if (ins.op == op_t::invoke || ins.op == op_t::landingpad || ins.op == op_t::resume
                || ins.op == op_t::eh_selector || ins.op == op_t::eh_typeid
                || ins.op == op_t::va_start || ins.op == op_t::va_arg
                || ins.op == op_t::va_copy || ins.op == op_t::va_end) {
                return false;
            }
            if (ins.op == op_t::alloca_op && b.id != 0u)
                return false;
            if (ins.op == op_t::call && ins.target_id == callee.id)
                return false; // Self-recursive.
        }
    }

    return true;
}

struct inline_rep_entry_t {
    u32 old_id = 0u;
    u32 new_id = 0u;
};

using inline_rep_vec_t = small_vec_t<inline_rep_entry_t, 16>;

u32 lookup_inline_rep(const inline_rep_vec_t& rrep, u32 v) noexcept {
    if (rrep.empty())
        return v;
    for (int hop = 0; hop < 16; ++hop) {
        bool found = false;
        for (const inline_rep_entry_t& e : rrep) {
            if (e.old_id == v && e.new_id != v) {
                v     = e.new_id;
                found = true;
                break;
            }
        }
        if (!found)
            break;
    }
    return v;
}

bool inline_call_site(func_t&           caller,
                      const func_t&     callee,
                      u32               call_bb,
                      std::size_t       call_pos,
                      inline_rep_vec_t& round_rep,
                      bool&             out_split_block,
                      std::size_t&      out_next_pos) {
    out_split_block            = false;
    out_next_pos               = call_pos;
    u32              call_iid  = caller.blocks[call_bb].insts[call_pos];
    inst_t           call_copy = caller.insts[call_iid];
    auto             raw_cops  = caller.inst_ops(call_copy);
    small_vec_t<u32, 8> call_ops;
    call_ops.reserve(raw_cops.size());
    for (u32 v : raw_cops)
        call_ops.push_back(lookup_inline_rep(round_rep, v));

    bool has_sret_ret   = (callee.sig.ret.kind == abi_kind_t::sret);
    bool has_coerce_ret = (callee.sig.ret.kind == abi_kind_t::coerce);

    std::vector<const abi_arg_t*> non_ignore_params;
    non_ignore_params.reserve(callee.sig.params.size());
    for (const abi_arg_t& p : callee.sig.params) {
        if (p.kind != abi_kind_t::ignore)
            non_ignore_params.push_back(&p);
    }

    // In call.ops:
    //   sret return:   ops[0] = ret_slot (callee param 0), ops[1..] = params (callee param 1..), op_offset = 0
    //   coerce return: ops[0] = ret_slot (NOT a callee param), ops[1..] = params (callee param 0..), op_offset = 1
    //   direct/ignore: ops[0..] = params (callee param 0..), op_offset = 0
    std::size_t op_offset    = has_coerce_ret ? 1u : 0u;
    std::size_t expected_ops = non_ignore_params.size() + ((has_sret_ret || has_coerce_ret) ? 1u : 0u);
    if (call_ops.size() < expected_ops)
        return false;
    if ((has_sret_ret || has_coerce_ret)
        && caller.insts[call_ops[0]].ty != val_ty_t::ptr) {
        return false;
    }

    // Verify all callee param instructions map to valid, type-compatible caller operands before mutating caller.
    for (const block_t& b : callee.blocks) {
        for (u32 ciid : b.insts) {
            const inst_t& cins = callee.insts[ciid];
            if (cins.op == op_t::param) {
                std::size_t cop = static_cast<std::size_t>(cins.target_id) + op_offset;
                if (cop >= call_ops.size() || caller.insts[call_ops[cop]].ty != cins.ty)
                    return false;
            }
            if (cins.op == op_t::ret && has_coerce_ret) {
                if (cins.op_count() == 0u || callee.insts[callee.inst_op(cins, 0u)].ty != val_ty_t::ptr)
                    return false;
            }
        }
    }

    // Fast path: single-block callee ending in `ret` -> splice in-place into call_bb (zero new blocks / branches!).
    const bool single_bb_ret = (callee.blocks.size() == 1u && !callee.blocks[0u].insts.empty()
                                && callee.insts[callee.blocks[0u].insts.back()].op == op_t::ret);
    if (single_bb_ret) {
        std::vector<u32> entry_allocas;
        std::vector<u32> spliced_insts;
        spliced_insts.reserve(callee.blocks[0u].insts.size() + 4u);

        std::size_t      num_callee_params = non_ignore_params.size() + (has_sret_ret ? 1u : 0u);
        std::vector<u32> param_arg_vals(num_callee_params, invalid_id);
        for (std::size_t pid = 0u; pid < num_callee_params; ++pid) {
            u32 caller_arg = call_ops[pid + op_offset];
            if (has_sret_ret && pid == 0u) {
                param_arg_vals[pid] = caller_arg;
                continue;
            }
            const abi_arg_t* pa = non_ignore_params[has_sret_ret ? (pid - 1u) : pid];
            if (pa->kind == abi_kind_t::coerce || pa->kind == abi_kind_t::byval) {
                u32    sz  = std::max<u32>(1u, pa->size);
                u32    aln = std::max<u32>(1u, pa->align);
                inst_t al;
                al.op = op_t::alloca_op;
                al.ty = val_ty_t::ptr;
                al.set_imm_u64(sz);
                al.align   = aln;
                u32 tmp_id = alloc_detached_inst(caller, 0u, al);
                entry_allocas.push_back(tmp_id);
                if (pa->size > 0u) {
                    inst_t csz;
                    csz.op = op_t::const_int;
                    csz.ty = val_ty_t::i64;
                    csz.set_imm_u64(pa->size);
                    u32 sz_id = alloc_detached_inst(caller, call_bb, csz);
                    spliced_insts.push_back(sz_id);

                    inst_t mc;
                    mc.op    = op_t::memcpy_op;
                    mc.ty    = val_ty_t::void_ty;
                    mc.align = aln;
                    mc.set_inline_ops(tmp_id, caller_arg, sz_id);
                    u32 mc_id = alloc_detached_inst(caller, call_bb, mc);
                    spliced_insts.push_back(mc_id);
                }
                param_arg_vals[pid] = tmp_id;
            } else {
                param_arg_vals[pid] = caller_arg;
            }
        }

        std::vector<u32> val_map(callee.insts.size(), invalid_id);
        std::vector<u32> tmp_ops;
        u32              ret_val = invalid_id;

        for (u32 ciid : callee.blocks[0u].insts) {
            const inst_t& cins = callee.insts[ciid];
            if (cins.op == op_t::param) {
                val_map[ciid] = param_arg_vals[cins.target_id];
                continue;
            }
            if (cins.op == op_t::ret) {
                if (callee.sig.ret.kind == abi_kind_t::direct && cins.op_count() > 0u) {
                    ret_val = val_map[callee.inst_op(cins, 0u)];
                } else if (has_coerce_ret && cins.op_count() > 0u && callee.sig.ret.size > 0u) {
                    inst_t csz;
                    csz.op = op_t::const_int;
                    csz.ty = val_ty_t::i64;
                    csz.set_imm_u64(callee.sig.ret.size);
                    u32 sz_id = alloc_detached_inst(caller, call_bb, csz);
                    spliced_insts.push_back(sz_id);

                    inst_t mc;
                    mc.op    = op_t::memcpy_op;
                    mc.ty    = val_ty_t::void_ty;
                    mc.align = std::max<u32>(1u, callee.sig.ret.align);
                    mc.set_inline_ops(call_ops[0], val_map[callee.inst_op(cins, 0u)], sz_id);
                    u32 mc_id = alloc_detached_inst(caller, call_bb, mc);
                    spliced_insts.push_back(mc_id);
                }
                continue;
            }

            inst_t cloned = cins;
            cloned.clear_ops();
            if (cloned.op != op_t::call && cloned.op != op_t::invoke)
                cloned.set_extra(invalid_id, 0u);
            u32 diid = invalid_id;
            if (cins.op == op_t::alloca_op) {
                diid = alloc_detached_inst(caller, 0u, cloned);
                entry_allocas.push_back(diid);
            } else {
                diid = alloc_detached_inst(caller, call_bb, cloned);
                spliced_insts.push_back(diid);
            }
            val_map[ciid] = diid;

            auto src_ops = callee.inst_ops(cins);
            if (!src_ops.empty()) {
                tmp_ops.clear();
                tmp_ops.reserve(src_ops.size());
                for (u32 op : src_ops)
                    tmp_ops.push_back(val_map[op]);
                caller.set_ops(caller.insts[diid], tmp_ops);
            }
        }

        // Replace `call_iid` at `call_pos` in `call_bb` with `spliced_insts` (preserving order).
        auto& bi_vec = caller.blocks[call_bb].insts;
        if (spliced_insts.empty()) {
            bi_vec.erase(bi_vec.begin() + static_cast<std::ptrdiff_t>(call_pos));
        } else if (spliced_insts.size() == 1u) {
            bi_vec[call_pos] = spliced_insts[0u];
        } else {
            bi_vec[call_pos] = spliced_insts[0u];
            bi_vec.insert(bi_vec.begin() + static_cast<std::ptrdiff_t>(call_pos + 1u),
                          spliced_insts.begin() + 1, spliced_insts.end());
        }
        if (!entry_allocas.empty())
            prepend_block_insts(caller.blocks[0u], entry_allocas);

        out_next_pos = call_pos + spliced_insts.size() + (call_bb == 0u ? entry_allocas.size() : 0u);
        if (ret_val != invalid_id)
            round_rep.push_back(inline_rep_entry_t{call_iid, ret_val});
        return true;
    }

    out_split_block = true;
    // Create continuation block holding instructions after the call.
    u32 cont_bb = caller.add_block(std::string{});
    {
        block_t& cb = caller.blocks[call_bb];
        for (std::size_t i = call_pos + 1u; i < cb.insts.size(); ++i) {
            u32 iid                    = cb.insts[i];
            caller.insts[iid].block_id = cont_bb;
            caller.blocks[cont_bb].insts.push_back(iid);
        }
        cb.insts.resize(call_pos); // Remove call and tail.
    }

    // Update phi incomings in successors of call_bb that now come from cont_bb.
    for_each_succ(caller, cont_bb, [&](u32 s) {
        for (u32 iid : caller.blocks[s].insts) {
            inst_t& ins = caller.insts[iid];
            if (ins.op != op_t::phi)
                break;
            for (phi_incoming_t& inc : caller.phi_in(ins)) {
                if (inc.block_id == call_bb)
                    inc.block_id = cont_bb;
            }
        }
    });

    // Collect hoisted entry allocas in a prefix buffer and splice once into b0.
    std::vector<u32> entry_allocas;

    // Allocate private stack copies for by-value aggregate (coerce/byval) params in call_bb.
    std::size_t      num_callee_params = non_ignore_params.size() + (has_sret_ret ? 1u : 0u);
    std::vector<u32> param_arg_vals(num_callee_params, invalid_id);
    for (std::size_t pid = 0u; pid < num_callee_params; ++pid) {
        u32 caller_arg = call_ops[pid + op_offset];
        if (has_sret_ret && pid == 0u) {
            param_arg_vals[pid] = caller_arg;
            continue;
        }
        const abi_arg_t* pa = non_ignore_params[has_sret_ret ? (pid - 1u) : pid];
        if (pa->kind == abi_kind_t::coerce || pa->kind == abi_kind_t::byval) {
            u32    sz  = std::max<u32>(1u, pa->size);
            u32    aln = std::max<u32>(1u, pa->align);
            inst_t al;
            al.op = op_t::alloca_op;
            al.ty = val_ty_t::ptr;
            al.set_imm_u64(sz);
            al.align   = aln;
            u32 tmp_id = alloc_detached_inst(caller, 0u, al);
            entry_allocas.push_back(tmp_id);
            if (pa->size > 0u) {
                inst_t csz;
                csz.op = op_t::const_int;
                csz.ty = val_ty_t::i64;
                csz.set_imm_u64(pa->size);
                u32 sz_id = caller.append_inst(call_bb, csz);

                inst_t mc;
                mc.op    = op_t::memcpy_op;
                mc.ty    = val_ty_t::void_ty;
                mc.align = aln;
                mc.set_inline_ops(tmp_id, caller_arg, sz_id);
                caller.append_inst(call_bb, mc);
            }
            param_arg_vals[pid] = tmp_id;
        } else {
            param_arg_vals[pid] = caller_arg;
        }
    }

    // Allocate cloned blocks for callee (empty name avoids heap string concat overhead).
    std::vector<u32> bb_map(callee.blocks.size(), invalid_id);
    for (std::size_t bi = 0u; bi < callee.blocks.size(); ++bi)
        bb_map[bi] = caller.add_block(std::string{});

    // Branch from call_bb to callee's entry block.
    {
        inst_t br;
        br.op = op_t::br;
        br.set_bb_true(bb_map[0u]);
        caller.append_inst(call_bb, br);
    }

    // Clone callee instructions, mapping params -> caller args and hoisting allocas to caller b0.
    std::vector<u32>            val_map(callee.insts.size(), invalid_id);
    std::vector<phi_incoming_t> ret_incomings;

    // First pass: assign IDs for all non-param, non-ret instructions (detaching callee pool indices).
    for (std::size_t bi = 0u; bi < callee.blocks.size(); ++bi) {
        u32 dst_bb = bb_map[bi];
        for (u32 ciid : callee.blocks[bi].insts) {
            const inst_t& cins = callee.insts[ciid];
            if (cins.op == op_t::param) {
                val_map[ciid] = param_arg_vals[cins.target_id];
                continue;
            }
            if (cins.op == op_t::ret) {
                continue;
            }
            inst_t cloned    = cins;
            cloned.clear_ops();
            if (cloned.op != op_t::call && cloned.op != op_t::invoke)
                cloned.set_extra(invalid_id, 0u);
            if (cins.op == op_t::alloca_op) {
                u32 nid = alloc_detached_inst(caller, 0u, cloned);
                entry_allocas.push_back(nid);
                val_map[ciid] = nid;
            } else {
                val_map[ciid] = caller.append_inst(dst_bb, cloned);
            }
        }
    }
    prepend_block_insts(caller.blocks[0u], entry_allocas);

    // Second pass: remap operands, branch targets, phi incomings, and lower callee rets -> br cont_bb.
    std::vector<u32>            tmp_ops;
    std::vector<switch_case_t>  tmp_cases;
    std::vector<phi_incoming_t> tmp_phis;
    for (std::size_t bi = 0u; bi < callee.blocks.size(); ++bi) {
        u32 dst_bb = bb_map[bi];
        for (u32 ciid : callee.blocks[bi].insts) {
            const inst_t& cins = callee.insts[ciid];
            if (cins.op == op_t::param)
                continue;
            if (cins.op == op_t::ret) {
                if (callee.sig.ret.kind == abi_kind_t::direct && cins.op_count() > 0u) {
                    ret_incomings.push_back(phi_incoming_t{dst_bb, val_map[callee.inst_op(cins, 0u)]});
                } else if (has_coerce_ret && cins.op_count() > 0u && callee.sig.ret.size > 0u) {
                    inst_t csz;
                    csz.op = op_t::const_int;
                    csz.ty = val_ty_t::i64;
                    csz.set_imm_u64(callee.sig.ret.size);
                    u32 sz_id = caller.append_inst(dst_bb, csz);

                    inst_t mc;
                    mc.op    = op_t::memcpy_op;
                    mc.ty    = val_ty_t::void_ty;
                    mc.align = std::max<u32>(1u, callee.sig.ret.align);
                    mc.set_inline_ops(call_ops[0], val_map[callee.inst_op(cins, 0u)], sz_id);
                    caller.append_inst(dst_bb, mc);
                }
                inst_t br;
                br.op = op_t::br;
                br.set_bb_true(cont_bb);
                caller.append_inst(dst_bb, br);
                continue;
            }

            u32     diid    = val_map[ciid];
            auto    src_ops = callee.inst_ops(cins);
            if (!src_ops.empty()) {
                tmp_ops.clear();
                tmp_ops.reserve(src_ops.size());
                for (u32 op : src_ops)
                    tmp_ops.push_back(val_map[op]);
                caller.set_ops(caller.insts[diid], tmp_ops);
            }

            inst_t& dst_ins = caller.insts[diid];
            if (dst_ins.op == op_t::br) {
                dst_ins.set_bb_true(bb_map[cins.bb_true()]);
            } else if (dst_ins.op == op_t::cond_br) {
                dst_ins.set_bbs(bb_map[cins.bb_true()], bb_map[cins.bb_false()]);
            } else if (dst_ins.op == op_t::switch_op) {
                dst_ins.set_bb_true(bb_map[cins.bb_true()]);
                auto scs = callee.switch_cases(cins);
                if (!scs.empty()) {
                    tmp_cases.clear();
                    tmp_cases.reserve(scs.size());
                    for (const switch_case_t& sc : scs)
                        tmp_cases.push_back(switch_case_t{sc.value, bb_map[sc.block_id]});
                    caller.set_switch_cases(dst_ins, tmp_cases);
                }
            } else if (dst_ins.op == op_t::phi) {
                auto pins = callee.phi_in(cins);
                if (!pins.empty()) {
                    tmp_phis.clear();
                    tmp_phis.reserve(pins.size());
                    for (const phi_incoming_t& inc : pins)
                        tmp_phis.push_back(phi_incoming_t{bb_map[inc.block_id], val_map[inc.val_id]});
                    caller.set_phi_in(dst_ins, tmp_phis);
                }
            }
        }
    }

    // Record return-value replacement for batched per-round apply_replacements.
    if (callee.sig.ret.kind == abi_kind_t::direct && !ret_incomings.empty()) {
        u32 ret_val = invalid_id;
        if (ret_incomings.size() == 1u) {
            ret_val = ret_incomings[0].val_id;
        } else {
            inst_t phi;
            phi.op = op_t::phi;
            phi.ty = call_copy.ty;
            caller.set_phi_in(phi, ret_incomings);
            ret_val = insert_inst_before(caller, cont_bb, 0u, phi);
        }
        round_rep.push_back(inline_rep_entry_t{call_iid, ret_val});
    }

    return true;
}

bool inline_tiny_invoke_site(func_t&           caller,
                             const func_t&     callee,
                             u32               call_bb,
                             std::size_t       call_pos,
                             inline_rep_vec_t& round_rep) {
    if (callee.blocks.size() != 1u || callee.blocks[0u].insts.empty()
        || callee.insts[callee.blocks[0u].insts.back()].op != op_t::ret) {
        return false;
    }
    if (callee.sig.ret.kind == abi_kind_t::coerce)
        return false;

    u32              inv_iid  = caller.blocks[call_bb].insts[call_pos];
    inst_t           inv_copy = caller.insts[inv_iid];
    if (inv_copy.op != op_t::invoke || call_pos + 1u != caller.blocks[call_bb].insts.size())
        return false;
    u32                 norm_bb  = inv_copy.bb_true();
    u32                 lpad_bb  = inv_copy.bb_false();
    auto                raw_cops = caller.inst_ops(inv_copy);
    small_vec_t<u32, 8> call_ops;
    call_ops.reserve(raw_cops.size());
    for (u32 v : raw_cops)
        call_ops.push_back(lookup_inline_rep(round_rep, v));

    bool has_sret_ret = (callee.sig.ret.kind == abi_kind_t::sret);
    std::vector<const abi_arg_t*> non_ignore_params;
    non_ignore_params.reserve(callee.sig.params.size());
    for (const abi_arg_t& p : callee.sig.params) {
        if (p.kind == abi_kind_t::coerce || p.kind == abi_kind_t::byval)
            return false;
        if (p.kind != abi_kind_t::ignore)
            non_ignore_params.push_back(&p);
    }

    std::size_t expected_ops = non_ignore_params.size() + (has_sret_ret ? 1u : 0u);
    if (call_ops.size() < expected_ops)
        return false;
    if (has_sret_ret && caller.insts[call_ops[0]].ty != val_ty_t::ptr)
        return false;

    const auto& cinsts  = callee.blocks[0u].insts;
    std::size_t call_k  = cinsts.size();
    u32         ncalls  = 0u;
    for (std::size_t i = 0u; i < cinsts.size(); ++i) {
        const inst_t& cins = callee.insts[cinsts[i]];
        if (cins.op == op_t::alloca_op)
            return false;
        if (cins.op == op_t::param) {
            std::size_t cop = static_cast<std::size_t>(cins.target_id);
            if (cop >= call_ops.size() || caller.insts[call_ops[cop]].ty != cins.ty)
                return false;
        } else if (cins.op == op_t::call) {
            ++ncalls;
            call_k = i;
        }
    }
    if (ncalls != 1u || call_k >= cinsts.size())
        return false;

    std::vector<u32> val_map(callee.insts.size(), invalid_id);
    std::vector<u32> pre_insts;
    std::vector<u32> tmp_ops;
    pre_insts.reserve(call_k + 1u);

    auto clone_one = [&](u32 ciid, u32 dst_bb, bool make_invoke, u32 inv_norm_bb) -> u32 {
        const inst_t& cins   = callee.insts[ciid];
        inst_t        cloned = cins;
        cloned.clear_ops();
        if (cloned.op != op_t::call && cloned.op != op_t::invoke)
            cloned.set_extra(invalid_id, 0u);
        if (make_invoke) {
            cloned.op = op_t::invoke;
            cloned.set_bb_true(inv_norm_bb);
            cloned.set_bb_false(lpad_bb);
        }
        u32 diid = alloc_detached_inst(caller, dst_bb, cloned);
        val_map[ciid] = diid;
        auto src_ops  = callee.inst_ops(cins);
        if (!src_ops.empty()) {
            tmp_ops.clear();
            tmp_ops.reserve(src_ops.size());
            for (u32 op : src_ops)
                tmp_ops.push_back(val_map[op]);
            caller.set_ops(caller.insts[diid], tmp_ops);
        }
        return diid;
    };

    for (u32 ciid : cinsts) {
        const inst_t& cins = callee.insts[ciid];
        if (cins.op == op_t::param)
            val_map[ciid] = call_ops[cins.target_id];
    }

    for (std::size_t i = 0u; i < call_k; ++i) {
        u32           ciid = cinsts[i];
        const inst_t& cins = callee.insts[ciid];
        if (cins.op == op_t::param)
            continue;
        pre_insts.push_back(clone_one(ciid, call_bb, false, invalid_id));
    }

    // Check whether any non-param, non-ret instruction appears after the single call.
    bool has_post = false;
    for (std::size_t i = call_k + 1u; i + 1u < cinsts.size(); ++i) {
        if (callee.insts[cinsts[i]].op != op_t::param) {
            has_post = true;
            break;
        }
    }

    u32 post_bb     = has_post ? caller.add_block(std::string{}) : norm_bb;
    u32 new_inv_iid = clone_one(cinsts[call_k], call_bb, true, post_bb);
    pre_insts.push_back(new_inv_iid);

    auto& bi_vec = caller.blocks[call_bb].insts;
    bi_vec.pop_back(); // remove old invoke
    bi_vec.insert(bi_vec.end(), pre_insts.begin(), pre_insts.end());

    if (has_post) {
        for (std::size_t i = call_k + 1u; i + 1u < cinsts.size(); ++i) {
            u32           ciid = cinsts[i];
            const inst_t& cins = callee.insts[ciid];
            if (cins.op == op_t::param) {
                val_map[ciid] = call_ops[cins.target_id];
                continue;
            }
            caller.blocks[post_bb].insts.push_back(clone_one(ciid, post_bb, false, invalid_id));
        }
        inst_t br;
        br.op = op_t::br;
        br.ty = val_ty_t::void_ty;
        br.set_bb_true(norm_bb);
        caller.append_inst(post_bb, br);

        for (u32 iid : caller.blocks[norm_bb].insts) {
            inst_t& ins = caller.insts[iid];
            if (ins.op != op_t::phi)
                break;
            for (phi_incoming_t& inc : caller.phi_in(ins)) {
                if (inc.block_id == call_bb)
                    inc.block_id = post_bb;
            }
        }
    }

    const inst_t& ret_ins = callee.insts[cinsts.back()];
    if (callee.sig.ret.kind == abi_kind_t::direct && ret_ins.op_count() > 0u)
        round_rep.push_back(inline_rep_entry_t{inv_iid, val_map[callee.inst_op(ret_ins, 0u)]});

    return true;
}

void pre_inline_clean(func_t& fn) {
    u32 c = 0u;
    if (fn.blocks.size() > 1u)
        c += run_simplify_cfg(fn);
    c += run_sroa(fn);
    c += run_mem2reg(fn);
    c += run_const_and_copy_prop(fn);
    c += run_dce(fn);
    if (fn.blocks.size() > 1u)
        c += run_simplify_cfg(fn);
    if (c > 0u)
        compact_func(fn);
}

void strip_dead_funcs(module_t& mod);

u32 run_targeted_inline(module_t& mod, std::vector<u8>& was_inlined, std::vector<u8>& pre_cleaned,
                        std::vector<u8>& caller_modified, u32 n_threads) {
    u32              nf = static_cast<u32>(mod.funcs.size());
    std::vector<u32> call_counts(nf, 0u);
    was_inlined.assign(nf, 0u);
    pre_cleaned.assign(nf, 0u);
    caller_modified.assign(nf, 0u);

    for (const func_t& fn : mod.funcs) {
        if (fn.is_declaration)
            continue;
        for (const block_t& b : fn.blocks) {
            for (u32 iid : b.insts) {
                const inst_t& ins = fn.insts[iid];
                if ((ins.op == op_t::call || ins.op == op_t::invoke) && ins.target_id < nf)
                    ++call_counts[ins.target_id];
            }
        }
    }

    // Stage D: lightweight pre-inline SSA cleanup (sroa + mem2reg + constprop + dce) on called
    // small/medium functions so C++ accessors/wrappers shrink from ~50 raw insts to ~6-15 SSA insts
    // and become eligible for inlining into hot loops.
    std::vector<u32> clean_fids;
    clean_fids.reserve(nf);
    for (u32 fid = 0u; fid < nf; ++fid) {
        const func_t& fn = mod.funcs[fid];
        if (call_counts[fid] > 0u && !fn.is_declaration && !fn.blocks.empty()
            && fn.personality_fn == invalid_id && fn.insts.size() <= 160u) {
            clean_fids.push_back(fid);
            pre_cleaned[fid] = 1u;
        }
    }
    thread_pool_t::global().parallel_for(clean_fids.size(), n_threads, [&](std::size_t idx) {
        pre_inline_clean(mod.funcs[clean_fids[idx]]);
    });

    // Convert `invoke` to provably-nounwind callees into `call + br norm_bb` and simplify dead
    // landingpads so leaf C++ helpers (`size()`, `data()`, `__annotate_shrink()`, destructors, etc.)
    // inline cleanly inside EH-cleanup functions.
    auto lower_nounwind_invokes = [&]() {
        std::vector<u8> nounwind(nf, 0u);
        for (u32 fid = 0u; fid < nf; ++fid) {
            if (mod.funcs[fid].is_nounwind)
                nounwind[fid] = 1u;
        }
        for (int iter = 0; iter < 3; ++iter) {
            bool any_new = false;
            for (u32 fid = 0u; fid < nf; ++fid) {
                if (nounwind[fid])
                    continue;
                const func_t& fn = mod.funcs[fid];
                if (fn.is_declaration || fn.blocks.empty() || fn.personality_fn != invalid_id)
                    continue;
                bool ok = true;
                for (const block_t& b : fn.blocks) {
                    for (u32 iid : b.insts) {
                        const inst_t& ins = fn.insts[iid];
                        if (ins.op == op_t::invoke || ins.op == op_t::resume || ins.op == op_t::landingpad) {
                            ok = false;
                            break;
                        }
                        if (ins.op == op_t::call) {
                            if (ins.target_id == invalid_id || ins.target_id >= nf || !nounwind[ins.target_id]) {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if (!ok)
                        break;
                }
                if (ok) {
                    nounwind[fid] = 1u;
                    any_new       = true;
                }
            }
            if (!any_new)
                break;
        }

        std::vector<u32> eh_fids;
        eh_fids.reserve(nf);
        for (u32 fid = 0u; fid < nf; ++fid) {
            if (!mod.funcs[fid].is_declaration && !mod.funcs[fid].blocks.empty()
                && mod.funcs[fid].personality_fn != invalid_id) {
                eh_fids.push_back(fid);
            }
        }
        if (!eh_fids.empty()) {
            thread_pool_t::global().parallel_for(eh_fids.size(), n_threads, [&](std::size_t idx) {
                func_t& fn       = mod.funcs[eh_fids[idx]];
                bool    modified = false;
                for (u32 bi = 0u; bi < fn.blocks.size(); ++bi) {
                    block_t& bb = fn.blocks[bi];
                    if (bb.insts.empty())
                        continue;
                    u32     term_id = bb.insts.back();
                    inst_t& term    = fn.insts[term_id];
                    if (term.op != op_t::invoke || term.target_id == invalid_id
                        || term.target_id >= nf || !nounwind[term.target_id]) {
                        continue;
                    }
                    u32 norm_bb = term.bb_true();
                    u32 lpad_bb = term.bb_false();
                    if (lpad_bb >= fn.blocks.size())
                        continue;
                    bool lpad_has_phi = false;
                    for (u32 liid : fn.blocks[lpad_bb].insts) {
                        if (fn.insts[liid].op == op_t::phi) {
                            lpad_has_phi = true;
                            break;
                        }
                    }
                    if (lpad_has_phi)
                        continue;
                    term.op = op_t::call;
                    term.set_bb_true(invalid_id);
                    term.set_bb_false(invalid_id);
                    inst_t br;
                    br.op = op_t::br;
                    br.ty = val_ty_t::void_ty;
                    br.set_bb_true(norm_bb);
                    u32 br_id = alloc_detached_inst(fn, bi, std::move(br));
                    fn.blocks[bi].insts.push_back(br_id);
                    modified = true;
                }
                if (modified) {
                    run_simplify_cfg(fn);
                    bool any_eh = false;
                    for (const block_t& b : fn.blocks) {
                        for (u32 iid : b.insts) {
                            op_t op = fn.insts[iid].op;
                            if (op == op_t::invoke || op == op_t::landingpad || op == op_t::resume) {
                                any_eh = true;
                                break;
                            }
                        }
                        if (any_eh)
                            break;
                    }
                    if (!any_eh)
                        fn.personality_fn = invalid_id;
                }
            });
        }
    };
    lower_nounwind_invokes();

    u32 total_inlined = 0u;

    // Three snapshot waves: waves 0-1 run budgeted inlining + free tiny leaves/wrappers; wave 2
    // collapses remaining multi-layer libc++ tiny leaves & 1-call wrappers (destroy_at, allocator_traits).
    for (int wave = 0; wave < 3; ++wave) {
        if (wave > 0)
            strip_dead_funcs(mod);
        if (wave == 1)
            lower_nounwind_invokes();
        if (wave > 0) {
            call_counts.assign(nf, 0u);
            for (const func_t& fn : mod.funcs) {
                if (fn.is_declaration)
                    continue;
                for (const block_t& b : fn.blocks) {
                    for (u32 iid : b.insts) {
                        const inst_t& ins = fn.insts[iid];
                        if ((ins.op == op_t::call || ins.op == op_t::invoke) && ins.target_id < nf)
                            ++call_counts[ins.target_id];
                    }
                }
            }
        }

        std::vector<u8> eligible(nf, 0u);
        std::vector<u8> tiny_free(nf, 0u);
        std::vector<u8> single_discardable(nf, 0u);
        for (u32 fid = 0u; fid < nf; ++fid) {
            if (call_counts[fid] > 0u && is_inline_eligible(mod.funcs[fid], call_counts[fid])) {
                const func_t& cf          = mod.funcs[fid];
                bool          is_tiny_free = false;
                if (cf.blocks.size() == 1u && cf.insts.size() <= 20u) {
                    u32  ncalls    = 0u;
                    bool has_alloc = false;
                    for (u32 iid : cf.blocks[0u].insts) {
                        op_t op = cf.insts[iid].op;
                        if (op == op_t::call || op == op_t::invoke)
                            ++ncalls;
                        else if (op == op_t::alloca_op)
                            has_alloc = true;
                    }
                    if (!has_alloc && ((ncalls == 0u && cf.insts.size() <= 20u)
                                       || (ncalls == 1u && cf.insts.size() <= 16u))) {
                        is_tiny_free = true;
                    }
                }
                const bool is_single_disc = (call_counts[fid] == 1u && cf.insts.size() <= 32u
                                             && (cf.linkage == linkage_t::internal
                                                 || cf.linkage == linkage_t::linkonce_odr));
                if (wave >= 2 && !is_tiny_free && !is_single_disc)
                    continue;
                eligible[fid]           = 1u;
                tiny_free[fid]          = is_tiny_free ? 1u : 0u;
                single_discardable[fid] = is_single_disc ? 1u : 0u;
            }
        }

        // Only deep-copy an eligible callee if it itself calls another eligible callee (and thus
        // could be mutated during this wave); pure leaf callees are read directly without copying!
        std::vector<const func_t*> callee_view(nf, nullptr);
        std::vector<func_t>        snapshots;
        std::vector<u32>           snap_fids;
        bool                       any_eligible = false;
        for (u32 fid = 0u; fid < nf; ++fid) {
            if (!eligible[fid])
                continue;
            any_eligible = true;
            const func_t& cf       = mod.funcs[fid];
            bool          may_edit = false;
            for (const block_t& b : cf.blocks) {
                for (u32 iid : b.insts) {
                    const inst_t& ins = cf.insts[iid];
                    if ((ins.op == op_t::call || ins.op == op_t::invoke)
                        && ins.target_id < nf && ins.target_id != fid && eligible[ins.target_id]) {
                        may_edit = true;
                        break;
                    }
                }
                if (may_edit)
                    break;
            }
            if (may_edit)
                snap_fids.push_back(fid);
            else
                callee_view[fid] = &cf;
        }
        if (!any_eligible)
            break;
        snapshots.reserve(snap_fids.size());
        for (u32 fid : snap_fids) {
            snapshots.push_back(mod.funcs[fid]);
            callee_view[fid] = &snapshots.back();
        }

        std::vector<u32> caller_fids;
        caller_fids.reserve(nf);
        for (u32 fid = 0u; fid < nf; ++fid) {
            const func_t& fn = mod.funcs[fid];
            if (fn.is_declaration || fn.blocks.empty())
                continue;
            bool has_elig = false;
            for (const block_t& b : fn.blocks) {
                for (u32 iid : b.insts) {
                    const inst_t& ins = fn.insts[iid];
                    if ((ins.op == op_t::call || ins.op == op_t::invoke)
                        && ins.target_id < nf && ins.target_id != fid && eligible[ins.target_id]) {
                        has_elig = true;
                        break;
                    }
                }
                if (has_elig)
                    break;
            }
            if (has_elig)
                caller_fids.push_back(fid);
        }
        if (caller_fids.empty())
            break;

        std::vector<u32>              per_caller_inlined(caller_fids.size(), 0u);
        std::vector<std::vector<u32>> per_caller_callees(caller_fids.size());

        thread_pool_t::global().parallel_for(caller_fids.size(), n_threads, [&](std::size_t idx) {
            u32     fid           = caller_fids[idx];
            func_t& caller        = mod.funcs[fid];
            u32     caller_insts  = static_cast<u32>(caller.insts.size());
            u32     caller_allocs = 0u;
            for (u32 iid : caller.blocks[0u].insts) {
                if (caller.insts[iid].op == op_t::alloca_op)
                    ++caller_allocs;
            }

            // Register-pressure-aware inlining budget: scale growth budget and max callee
            // size down for large/high-pressure callers while preserving inlining inside loops
            // and for tiny leaf accessors.
            u32 growth_budget    = (wave == 0) ? 450u : 300u;
            u32 max_callee_cold  = 128u;
            u32 max_callee_loop  = 128u;
            bool cold_leaf_only  = false;
            if (caller_insts > 1200u || caller_allocs > 64u) {
                growth_budget   = (wave == 0) ? 120u : 60u;
                max_callee_loop = 32u;
                max_callee_cold = 16u;
                cold_leaf_only  = true;
            } else if (caller_insts > 400u || caller_allocs > 32u) {
                growth_budget   = (wave == 0) ? 250u : 150u;
                max_callee_loop = 64u;
                max_callee_cold = 24u;
            }

            auto compute_loop_blocks = [&](const func_t& f) -> std::vector<u8> {
                std::vector<u8> in_lp(f.blocks.size(), 0u);
                if (f.blocks.size() < 2u || max_callee_cold == max_callee_loop)
                    return in_lp;
                cfg_dom_t dom = build_cfg_dom(f);
                std::vector<u32> work;
                for (u32 b : dom.rpo) {
                    for (u32 s : dom.succs[b]) {
                        if (dom.dominates(s, b)) {
                            if (!in_lp[s])
                                in_lp[s] = 1u;
                            if (!in_lp[b]) {
                                in_lp[b] = 1u;
                                work.push_back(b);
                            }
                            while (!work.empty()) {
                                u32 cur = work.back();
                                work.pop_back();
                                for (u32 p : dom.preds[cur]) {
                                    if (!in_lp[p]) {
                                        in_lp[p] = 1u;
                                        work.push_back(p);
                                    }
                                }
                            }
                        }
                    }
                }
                return in_lp;
            };

            u32 local_inlined = 0u;

            for (int round = 0; round < 2; ++round) {
                std::vector<u8>  in_loop_bb;
                bool             computed_loops = false;
                bool             did_one        = false;
                inline_rep_vec_t round_rep;
                for (u32 bi = 0u; bi < caller.blocks.size(); ++bi) {
                    for (std::size_t pos = 0u; pos < caller.blocks[bi].insts.size(); ) {
                        u32           iid = caller.blocks[bi].insts[pos];
                        const inst_t& ins = caller.insts[iid];
                        if ((ins.op != op_t::call && ins.op != op_t::invoke) || ins.target_id == invalid_id
                            || ins.target_id == fid || !eligible[ins.target_id]) {
                            ++pos;
                            continue;
                        }
                        u32           callee_fid = ins.target_id;
                        const func_t& callee     = *callee_view[callee_fid];
                        const bool    is_tiny    = (tiny_free[callee_fid] != 0u);
                        const bool    is_single  = (single_discardable[callee_fid] != 0u);
                        if (ins.op == op_t::invoke) {
                            if (is_tiny && inline_tiny_invoke_site(caller, callee, bi, pos, round_rep)) {
                                per_caller_callees[idx].push_back(callee_fid);
                                ++local_inlined;
                                did_one = true;
                                break; // invoke was terminator of block bi
                            }
                            ++pos;
                            continue;
                        }
                        if (!is_tiny && !is_single) {
                            if (!computed_loops) {
                                in_loop_bb     = compute_loop_blocks(caller);
                                computed_loops = true;
                            }
                            const bool bb_in_loop = (bi < in_loop_bb.size() && in_loop_bb[bi] != 0u);
                            const u32  site_limit = bb_in_loop ? max_callee_loop : max_callee_cold;
                            if (callee.insts.size() > growth_budget || callee.insts.size() > site_limit
                                || (!bb_in_loop && cold_leaf_only && callee.blocks.size() > 1u)) {
                                ++pos;
                                continue;
                            }
                        }
                        bool        split_bb = false;
                        std::size_t next_pos = pos;
                        if (inline_call_site(caller, callee, bi, pos, round_rep, split_bb, next_pos)) {
                            per_caller_callees[idx].push_back(callee_fid);
                            if (!is_tiny && !is_single)
                                growth_budget -= static_cast<u32>(callee.insts.size());
                            ++local_inlined;
                            did_one = true;
                            if (split_bb)
                                break; // Tail moved to new cont_bb; outer loop visits cont_bb.
                            pos = next_pos;
                            continue;
                        }
                        ++pos;
                    }
                }
                if (!did_one)
                    break;
                if (!round_rep.empty()) {
                    u32              ni = static_cast<u32>(caller.insts.size());
                    std::vector<u32> rep(ni);
                    for (u32 i = 0u; i < ni; ++i)
                        rep[i] = i;
                    for (const inline_rep_entry_t& e : round_rep)
                        rep[e.old_id] = e.new_id;
                    apply_replacements(caller, rep);
                }
            }

            if (local_inlined > 0u) {
                compact_func(caller);
                if (wave == 0 && caller.personality_fn == invalid_id && caller.insts.size() <= 240u)
                    pre_inline_clean(caller);
            }
            per_caller_inlined[idx] = local_inlined;
        });

        u32 wave_inlined = 0u;
        for (std::size_t idx = 0u; idx < caller_fids.size(); ++idx) {
            if (per_caller_inlined[idx] > 0u) {
                wave_inlined += per_caller_inlined[idx];
                caller_modified[caller_fids[idx]] = 1u;
            }
            for (u32 cfid : per_caller_callees[idx])
                was_inlined[cfid] = 1u;
        }
        total_inlined += wave_inlined;
        if (wave_inlined == 0u)
            break;
    }

    return total_inlined;
}

// Strip unreachable internal and linkonce_odr functions and globals (ISO C++ / Itanium ABI:
// linkonce_odr definitions are discardable whenever no external/weak_odr root references them).
void strip_dead_funcs(module_t& mod) {
    u32              nf = static_cast<u32>(mod.funcs.size());
    u32              ng = static_cast<u32>(mod.globals.size());
    std::vector<u8>  live_fn(nf, 0u);
    std::vector<u8>  live_gl(ng, 0u);
    std::vector<u32> fn_work;
    std::vector<u32> gl_work;

    auto mark_fn = [&](u32 fid) {
        if (fid < nf && !live_fn[fid]) {
            live_fn[fid] = 1u;
            fn_work.push_back(fid);
        }
    };
    auto mark_gl = [&](u32 gid) {
        if (gid < ng && !live_gl[gid]) {
            live_gl[gid] = 1u;
            gl_work.push_back(gid);
        }
    };

    for (u32 fid = 0u; fid < nf; ++fid) {
        const func_t& fn = mod.funcs[fid];
        if (!fn.is_declaration && fn.linkage != linkage_t::internal && fn.linkage != linkage_t::linkonce_odr)
            mark_fn(fid);
    }
    for (u32 cid : mod.global_ctors)
        mark_fn(cid);
    for (u32 gid = 0u; gid < ng; ++gid) {
        const global_t& g = mod.globals[gid];
        if (!g.is_declaration && g.linkage != linkage_t::internal && g.linkage != linkage_t::linkonce_odr)
            mark_gl(gid);
    }

    while (!fn_work.empty() || !gl_work.empty()) {
        while (!fn_work.empty()) {
            u32           fid = fn_work.back();
            const func_t& fn  = mod.funcs[fid];
            fn_work.pop_back();
            if (fn.is_declaration)
                continue;
            if (fn.personality_fn != invalid_id)
                mark_fn(fn.personality_fn);
            for (const block_t& b : fn.blocks) {
                for (u32 iid : b.insts) {
                    const inst_t& ins = fn.insts[iid];
                    if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                        && ins.target_id != invalid_id) {
                        mark_fn(ins.target_id);
                    } else if ((ins.op == op_t::global_addr || ins.op == op_t::eh_typeid)
                               && ins.target_id != invalid_id) {
                        mark_gl(ins.target_id);
                    } else if (ins.op == op_t::landingpad) {
                        for (u32 cg : fn.catch_globals(ins))
                            mark_gl(cg);
                    }
                }
            }
        }
        while (!gl_work.empty()) {
            u32             gid = gl_work.back();
            const global_t& g   = mod.globals[gid];
            gl_work.pop_back();
            if (g.is_declaration)
                continue;
            for (const reloc_t& r : g.relocs) {
                if (r.is_func)
                    mark_fn(r.target_id);
                else
                    mark_gl(r.target_id);
            }
        }
    }

    for (u32 fid = 0u; fid < nf; ++fid) {
        func_t& fn = mod.funcs[fid];
        if (!fn.is_declaration && !live_fn[fid]
            && (fn.linkage == linkage_t::internal || fn.linkage == linkage_t::linkonce_odr)) {
            fn.is_declaration = true;
            fn.linkage        = linkage_t::external;
            fn.comdat.clear();
            fn.personality_fn = invalid_id;
            fn.blocks.clear();
            fn.insts.clear();
            fn.op_pool.clear();
            fn.phi_pool.clear();
            fn.switch_pool.clear();
            fn.catch_pool.clear();
        }
    }
    for (u32 gid = 0u; gid < ng; ++gid) {
        global_t& g = mod.globals[gid];
        if (!g.is_declaration && !live_gl[gid]
            && (g.linkage == linkage_t::internal || g.linkage == linkage_t::linkonce_odr)) {
            g.is_declaration = true;
            g.linkage        = linkage_t::external;
            g.comdat.clear();
            g.init_bytes.clear();
            g.relocs.clear();
        }
    }
}

opt_stats_t optimize_func_single(func_t& fn, u32 opt_level, bool already_pre_cleaned = false) {
    opt_stats_t st;
    if (fn.is_declaration || fn.blocks.empty())
        return st;

    if (!already_pre_cleaned) {
        if (fn.blocks.size() > 1u)
            st.cfg_merges += run_simplify_cfg(fn);
        st.sroa_splits      += run_sroa(fn);
        st.promoted_allocas += run_mem2reg(fn);
        if (fn.blocks.size() > 1u)
            st.cfg_merges += run_simplify_cfg(fn);
        st.folded_insts += run_const_and_copy_prop(fn);
    }
    u32 g1 = run_gvn(fn);
    st.gvn_elim += g1;
    if (!already_pre_cleaned || g1 > 0u)
        st.dce_elim += run_dce(fn);
    if (fn.blocks.size() > 1u)
        st.cfg_merges += run_simplify_cfg(fn);

    if (opt_level >= 2u) {
        u32 tre = run_tail_rec_elim(fn);
        st.tail_recs_elim += tre;
        if (tre > 0u) {
            st.folded_insts += run_const_and_copy_prop(fn);
            st.dce_elim     += run_dce(fn);
            if (fn.blocks.size() > 1u)
                st.cfg_merges += run_simplify_cfg(fn);
        }

        u32  dse1        = run_dse_and_load_fwd(fn);
        u32  cp2         = (dse1 > 0u || !already_pre_cleaned) ? run_const_and_copy_prop(fn) : 0u;
        bool has_loops   = false;
        u32  licm        = (fn.blocks.size() > 1u) ? run_licm(fn, &has_loops) : 0u;
        u32  gvn2        = (dse1 > 0u || cp2 > 0u || licm > 0u || tre > 0u) ? run_gvn(fn) : 0u;
        u32  dse2        = (cp2 > 0u || licm > 0u || gvn2 > 0u) ? run_dse_and_load_fwd(fn) : 0u;
        u32  mid_changes = tre + dse1 + cp2 + licm + gvn2 + dse2;

        st.dse_elim     += dse1 + dse2;
        st.folded_insts += cp2;
        st.licm_hoisted += licm;
        st.gvn_elim     += gvn2;

        if (mid_changes > 0u) {
            st.dce_elim   += run_dce(fn);
            st.cfg_merges += run_simplify_cfg(fn);
            // Second scalar promotion pass catches anything exposed after folding.
            u32 sr2 = run_sroa(fn);
            u32 m2  = run_mem2reg(fn);
            st.sroa_splits      += sr2;
            st.promoted_allocas += m2;
            if (sr2 > 0u || m2 > 0u) {
                st.folded_insts += run_const_and_copy_prop(fn);
                st.dce_elim     += run_dce(fn);
                st.cfg_merges   += run_simplify_cfg(fn);
            }
        }

        u32 eloops = (has_loops || mid_changes > 0u) ? run_empty_loop_elim(fn) : 0u;
        st.empty_loops_elim += eloops;
        if (eloops > 0u) {
            st.dce_elim   += run_dce(fn);
            st.cfg_merges += run_simplify_cfg(fn);
        }

        if (has_loops && fn.blocks.size() > 1u) {
            u32 lsr = run_lsr(fn);
            if (lsr > 0u) {
                st.licm_hoisted += lsr;
                st.dce_elim     += run_dce(fn);
            }
            u32 rot = run_loop_rotate(fn);
            if (rot > 0u) {
                st.cfg_merges += rot;
                st.folded_insts += run_const_and_copy_prop(fn);
                st.dce_elim     += run_dce(fn);
                st.cfg_merges   += run_simplify_cfg(fn);
            }
        }
        run_sink_addr_ops(fn);
    }

    if (st.sroa_splits + st.promoted_allocas + st.folded_insts + st.gvn_elim
        + st.dse_elim + st.dce_elim + st.licm_hoisted + st.empty_loops_elim
        + st.tail_recs_elim + st.cfg_merges > 0u) {
        compact_func(fn);
    }

    return st;
}

} // namespace

void compact_func(func_t& fn) {
    if (fn.is_declaration || fn.blocks.empty())
        return;

    u32 nb = static_cast<u32>(fn.blocks.size());
    u32 ni = static_cast<u32>(fn.insts.size());

    // Fast path for clean single-block functions: if all insts are live, skip full rebuild!
    if (nb == 1u && fn.blocks[0u].insts.size() == ni && fn.phi_pool.empty())
        return;

    std::vector<u8>  reach(nb, 0u);
    std::vector<u32> queue;
    queue.reserve(nb);
    reach[0u] = 1u;
    queue.push_back(0u);

    const bool                          has_phis = !fn.phi_pool.empty();
    std::vector<small_vec_t<u32, 4>>    preds(has_phis ? nb : 0u);
    for (std::size_t qi = 0u; qi < queue.size(); ++qi) {
        u32 b = queue[qi];
        for_each_succ(fn, b, [&](u32 s) {
            if (s < nb) {
                if (has_phis)
                    preds[s].push_back(b);
                if (!reach[s]) {
                    reach[s] = 1u;
                    queue.push_back(s);
                }
            }
        });
    }

    u32 new_nb = 0u;
    u32 new_ni = 0u;
    for (u32 bi = 0u; bi < nb; ++bi) {
        if (!reach[bi])
            continue;
        ++new_nb;
        new_ni += static_cast<u32>(fn.blocks[bi].insts.size());
    }

    // Check if nothing needs compacting (all blocks reachable, all insts live, no stale phi preds).
    if (new_nb == nb && new_ni == ni) {
        bool clean = true;
        if (!fn.phi_pool.empty()) {
            for (u32 bi = 0u; bi < nb && clean; ++bi) {
                for (u32 iid : fn.blocks[bi].insts) {
                    const inst_t& ins = fn.insts[iid];
                    if (ins.op != op_t::phi)
                        break;
                    const auto& bpreds = preds[bi];
                    for (const phi_incoming_t& inc : fn.phi_in(ins)) {
                        if (std::find(bpreds.begin(), bpreds.end(), inc.block_id) == bpreds.end()) {
                            clean = false;
                            break;
                        }
                    }
                    if (!clean)
                        break;
                }
            }
        }
        if (clean)
            return;
    }

    std::vector<u32> bb_map(nb, invalid_id);
    u32              cur_nb = 0u;
    for (u32 bi = 0u; bi < nb; ++bi) {
        if (reach[bi])
            bb_map[bi] = cur_nb++;
    }

    std::vector<u32> inst_map(ni, invalid_id);
    u32              cur_ni = 0u;
    for (u32 bi = 0u; bi < nb; ++bi) {
        if (!reach[bi])
            continue;
        for (u32 iid : fn.blocks[bi].insts)
            inst_map[iid] = cur_ni++;
    }

    std::vector<block_t>        new_blocks(new_nb);
    std::vector<inst_t>         new_insts(new_ni);
    std::vector<u32>            new_op_pool;
    std::vector<phi_incoming_t> new_phi_pool;
    std::vector<switch_case_t>  new_switch_pool;
    std::vector<u32>            new_catch_pool;
    new_op_pool.reserve(fn.op_pool.size());
    new_phi_pool.reserve(fn.phi_pool.size());
    new_switch_pool.reserve(fn.switch_pool.size());
    new_catch_pool.reserve(fn.catch_pool.size());

    for (u32 bi = 0u; bi < nb; ++bi) {
        if (!reach[bi])
            continue;
        u32      nbi  = bb_map[bi];
        block_t& nb_b = new_blocks[nbi];
        nb_b.id       = nbi;
        nb_b.name     = std::move(fn.blocks[bi].name);
        nb_b.insts.reserve(fn.blocks[bi].insts.size());

        for (u32 iid : fn.blocks[bi].insts) {
            u32           niid = inst_map[iid];
            const inst_t& old  = fn.insts[iid];
            inst_t        ins  = old;
            ins.id             = niid;
            ins.block_id       = nbi;

            auto old_ops = fn.inst_ops(old);
            if (!old_ops.empty()) {
                if (old_ops.size() <= 3u) {
                    ins.inline_len = static_cast<u8>(old_ops.size());
                    for (std::size_t k = 0u; k < old_ops.size(); ++k)
                        ins.inline_ops[k] = inst_map[old_ops[k]];
                } else {
                    u32 off = static_cast<u32>(new_op_pool.size());
                    for (u32 op : old_ops)
                        new_op_pool.push_back(inst_map[op]);
                    ins.inline_len    = inst_t::ops_pooled_tag;
                    ins.inline_ops[0] = off;
                    ins.inline_ops[1] = static_cast<u32>(old_ops.size());
                    ins.inline_ops[2] = static_cast<u32>(old_ops.size());
                }
            } else {
                ins.clear_ops();
            }

            if (ins.op == op_t::br) {
                ins.set_bb_true(bb_map[old.bb_true()]);
            } else if (ins.op == op_t::cond_br || ins.op == op_t::invoke) {
                ins.set_bbs(bb_map[old.bb_true()], bb_map[old.bb_false()]);
            } else if (ins.op == op_t::switch_op) {
                ins.set_bb_true(bb_map[old.bb_true()]);
                auto scs = fn.switch_cases(old);
                if (!scs.empty()) {
                    u32 off = static_cast<u32>(new_switch_pool.size());
                    for (const switch_case_t& sc : scs)
                        new_switch_pool.push_back(switch_case_t{sc.value, bb_map[sc.block_id]});
                    ins.set_extra(off, static_cast<u32>(scs.size()));
                } else {
                    ins.set_extra(invalid_id, 0u);
                }
            } else if (ins.op == op_t::phi) {
                u32         off    = static_cast<u32>(new_phi_pool.size());
                const auto& bpreds = preds[bi];
                for (const phi_incoming_t& inc : fn.phi_in(old)) {
                    if (inc.block_id < nb && reach[inc.block_id] && inst_map[inc.val_id] != invalid_id
                        && std::find(bpreds.begin(), bpreds.end(), inc.block_id) != bpreds.end()) {
                        new_phi_pool.push_back(phi_incoming_t{bb_map[inc.block_id], inst_map[inc.val_id]});
                    }
                }
                u32 len = static_cast<u32>(new_phi_pool.size()) - off;
                ins.set_extra(len > 0u ? off : invalid_id, len);
            } else if (ins.op == op_t::landingpad) {
                auto cgs = fn.catch_globals(old);
                if (!cgs.empty()) {
                    u32 off = static_cast<u32>(new_catch_pool.size());
                    new_catch_pool.insert(new_catch_pool.end(), cgs.begin(), cgs.end());
                    ins.set_extra(off, static_cast<u32>(cgs.size()));
                } else {
                    ins.set_extra(invalid_id, 0u);
                }
            }

            new_insts[niid] = ins;
            nb_b.insts.push_back(niid);
        }
    }

    fn.blocks      = std::move(new_blocks);
    fn.insts       = std::move(new_insts);
    fn.op_pool     = std::move(new_op_pool);
    fn.phi_pool    = std::move(new_phi_pool);
    fn.switch_pool = std::move(new_switch_pool);
    fn.catch_pool  = std::move(new_catch_pool);
}

void split_critical_edges(func_t& fn) {
    if (fn.is_declaration || fn.blocks.size() < 2u || fn.phi_pool.empty())
        return;

    u32             nb = static_cast<u32>(fn.blocks.size());
    std::vector<u8> has_phi(nb, 0u);
    bool            any_phi = false;

    for (u32 bi = 0u; bi < nb; ++bi) {
        if (!fn.blocks[bi].insts.empty() && fn.insts[fn.blocks[bi].insts.front()].op == op_t::phi) {
            has_phi[bi] = 1u;
            any_phi     = true;
        }
    }
    if (!any_phi)
        return;

    for (u32 bi = 0u; bi < nb; ++bi) {
        if (fn.blocks[bi].insts.empty())
            continue;
        u32  term_id = fn.blocks[bi].insts.back();
        op_t top     = fn.insts[term_id].op;
        if (top != op_t::cond_br && top != op_t::switch_op && top != op_t::invoke)
            continue;

        auto split_target = [&](u32 old_target) -> u32 {
            if (old_target >= nb || !has_phi[old_target])
                return old_target;

            u32    edge_bb = fn.add_block("crit_" + std::to_string(bi) + "_" + std::to_string(old_target));
            inst_t br;
            br.op = op_t::br;
            br.set_bb_true(old_target);
            fn.append_inst(edge_bb, br);

            for (u32 pid : fn.blocks[old_target].insts) {
                inst_t& pins = fn.insts[pid];
                if (pins.op != op_t::phi)
                    break;
                for (phi_incoming_t& inc : fn.phi_in(pins)) {
                    if (inc.block_id == bi)
                        inc.block_id = edge_bb;
                }
            }

            return edge_bb;
        };

        if (top == op_t::cond_br) {
            u32 nt = split_target(fn.insts[term_id].bb_true());
            u32 nf = split_target(fn.insts[term_id].bb_false());
            fn.insts[term_id].set_bbs(nt, nf);
        } else if (top == op_t::invoke) {
            // Only split the normal edge; unwind edge goes to landingpad.
            u32 nt = split_target(fn.insts[term_id].bb_true());
            fn.insts[term_id].set_bb_true(nt);
        } else if (top == op_t::switch_op) {
            // Deduplicate targets in switch so each distinct target gets one edge block.
            std::unordered_map<u32, u32> remapped;
            auto                         get_split = [&](u32 t) -> u32 {
                auto it = remapped.find(t);
                if (it != remapped.end())
                    return it->second;
                u32 nt      = split_target(t);
                remapped[t] = nt;
                return nt;
            };
            u32 ndef = get_split(fn.insts[term_id].bb_true());
            fn.insts[term_id].set_bb_true(ndef);
            for (switch_case_t& sc : fn.switch_cases(fn.insts[term_id]))
                sc.block_id = get_split(sc.block_id);
        }
    }
}

void lower_va_arg_func(func_t& fn, arch_t arch) {
    if (fn.is_declaration || fn.blocks.empty())
        return;

    bool has_va_arg = false;
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            if (fn.insts[iid].op == op_t::va_arg) {
                has_va_arg = true;
                break;
            }
        }
        if (has_va_arg)
            break;
    }
    if (!has_va_arg)
        return;

    for (u32 bi = 0u; bi < fn.blocks.size(); ++bi) {
        std::size_t va_pos = fn.blocks[bi].insts.size();
        for (std::size_t i = 0u; i < fn.blocks[bi].insts.size(); ++i) {
            if (fn.insts[fn.blocks[bi].insts[i]].op == op_t::va_arg) {
                va_pos = i;
                break;
            }
        }
        if (va_pos == fn.blocks[bi].insts.size())
            continue;

        u32      va_iid = fn.blocks[bi].insts[va_pos];
        u32      ap     = fn.inst_op(fn.insts[va_iid], 0u);
        val_ty_t res_ty = fn.insts[va_iid].ty;
        bool     is_fp  = is_float_ty(res_ty);

        // Move tail of block bi (after va_arg) into end_bb.
        u32 end_bb = fn.add_block("va_end");
        {
            block_t& cur = fn.blocks[bi];
            for (std::size_t i = va_pos + 1u; i < cur.insts.size(); ++i) {
                u32 iid                = cur.insts[i];
                fn.insts[iid].block_id = end_bb;
                fn.blocks[end_bb].insts.push_back(iid);
            }
            cur.insts.resize(va_pos);
        }

        // Update phi incomings in successors of end_bb that referenced bi.
        for_each_succ(fn, end_bb, [&](u32 s) {
            for (u32 pid : fn.blocks[s].insts) {
                inst_t& pins = fn.insts[pid];
                if (pins.op != op_t::phi)
                    break;
                for (phi_incoming_t& inc : fn.phi_in(pins)) {
                    if (inc.block_id == bi)
                        inc.block_id = end_bb;
                }
            }
        });

        auto emit_ci = [&](u32 bb, val_ty_t ty, u64 v) -> u32 {
            inst_t c;
            c.op = op_t::const_int;
            c.ty = ty;
            c.set_imm_u64(v);
            return fn.append_inst(bb, c);
        };

        auto emit_gep = [&](u32 bb, u32 ptr, u32 off) -> u32 {
            inst_t g;
            g.op = op_t::gep_bytes;
            g.ty = val_ty_t::ptr;
            g.set_inline_ops(ptr, off);
            return fn.append_inst(bb, g);
        };

        auto emit_ld = [&](u32 bb, val_ty_t ty, u32 ptr, u32 aln) -> u32 {
            inst_t l;
            l.op    = op_t::load;
            l.ty    = ty;
            l.align = aln;
            l.add_inline_op(ptr);
            return fn.append_inst(bb, l);
        };

        auto emit_st = [&](u32 bb, u32 val, u32 ptr, u32 aln) {
            inst_t s;
            s.op    = op_t::store;
            s.ty    = val_ty_t::void_ty;
            s.align = aln;
            s.set_inline_ops(val, ptr);
            fn.append_inst(bb, s);
        };

        auto emit_bin = [&](u32 bb, op_t op, val_ty_t ty, u32 a, u32 b) -> u32 {
            inst_t i;
            i.op = op;
            i.ty = ty;
            i.set_inline_ops(a, b);
            return fn.append_inst(bb, i);
        };

        u32 reg_bb  = fn.add_block("va_reg");
        u32 stk_bb  = fn.add_block("va_stk");
        u32 r_raddr = invalid_id;
        u32 r_saddr = invalid_id;

        if (arch == arch_t::aarch64) {
            u32 chk_bb   = fn.add_block("va_chk");
            u32 top_off  = is_fp ? 16u : 8u;
            u32 offs_off = is_fp ? 28u : 24u;
            u32 step     = is_fp ? 16u : 8u;

            u32 c_offs = emit_ci(bi, val_ty_t::i64, offs_off);
            u32 optr   = emit_gep(bi, ap, c_offs);
            u32 offs   = emit_ld(bi, val_ty_t::i32, optr, 4u);
            u32 c_zero = emit_ci(bi, val_ty_t::i32, 0u);
            u32 is_neg = emit_bin(bi, op_t::icmp_slt, val_ty_t::i1, offs, c_zero);
            {
                inst_t cb;
                cb.op = op_t::cond_br;
                cb.set_bbs(chk_bb, stk_bb);
                cb.add_inline_op(is_neg);
                fn.append_inst(bi, cb);
            }

            u32 c_step = emit_ci(chk_bb, val_ty_t::i32, step);
            u32 noffs  = emit_bin(chk_bb, op_t::add, val_ty_t::i32, offs, c_step);
            emit_st(chk_bb, noffs, optr, 4u);
            u32 c_z2 = emit_ci(chk_bb, val_ty_t::i32, 0u);
            u32 fits = emit_bin(chk_bb, op_t::icmp_sle, val_ty_t::i1, noffs, c_z2);
            {
                inst_t cb;
                cb.op = op_t::cond_br;
                cb.set_bbs(reg_bb, stk_bb);
                cb.add_inline_op(fits);
                fn.append_inst(chk_bb, cb);
            }

            u32 c_top = emit_ci(reg_bb, val_ty_t::i64, top_off);
            u32 tptr  = emit_gep(reg_bb, ap, c_top);
            u32 top   = emit_ld(reg_bb, val_ty_t::ptr, tptr, 8u);
            inst_t sx;
            sx.op = op_t::sext;
            sx.ty = val_ty_t::i64;
            sx.add_inline_op(offs);
            u32 off64 = fn.append_inst(reg_bb, sx);
            r_raddr   = emit_gep(reg_bb, top, off64);
            {
                inst_t br;
                br.op = op_t::br;
                br.set_bb_true(end_bb);
                fn.append_inst(reg_bb, br);
            }

            r_saddr   = emit_ld(stk_bb, val_ty_t::ptr, ap, 8u);
            u32 c_8   = emit_ci(stk_bb, val_ty_t::i64, 8u);
            u32 snext = emit_gep(stk_bb, r_saddr, c_8);
            emit_st(stk_bb, snext, ap, 8u);
            {
                inst_t br;
                br.op = op_t::br;
                br.set_bb_true(end_bb);
                fn.append_inst(stk_bb, br);
            }
        } else {
            // System V AMD64 __va_list_tag:
            //   0: i32 gp_offset, 4: i32 fp_offset, 8: ptr overflow_arg_area, 16: ptr reg_save_area
            u32 offs_off = is_fp ? 4u : 0u;
            u32 max_off  = is_fp ? 160u : 40u;
            u32 step     = is_fp ? 16u : 8u;

            u32 c_offs = emit_ci(bi, val_ty_t::i64, offs_off);
            u32 optr   = emit_gep(bi, ap, c_offs);
            u32 offs   = emit_ld(bi, val_ty_t::i32, optr, 4u);
            u32 c_max  = emit_ci(bi, val_ty_t::i32, max_off);
            u32 inreg  = emit_bin(bi, op_t::icmp_ule, val_ty_t::i1, offs, c_max);
            {
                inst_t cb;
                cb.op = op_t::cond_br;
                cb.set_bbs(reg_bb, stk_bb);
                cb.add_inline_op(inreg);
                fn.append_inst(bi, cb);
            }

            u32 c_16   = emit_ci(reg_bb, val_ty_t::i64, 16u);
            u32 rsaptr = emit_gep(reg_bb, ap, c_16);
            u32 rsa    = emit_ld(reg_bb, val_ty_t::ptr, rsaptr, 8u);
            inst_t zx;
            zx.op = op_t::zext;
            zx.ty = val_ty_t::i64;
            zx.add_inline_op(offs);
            u32 off64  = fn.append_inst(reg_bb, zx);
            r_raddr    = emit_gep(reg_bb, rsa, off64);
            u32 c_step = emit_ci(reg_bb, val_ty_t::i32, step);
            u32 noffs  = emit_bin(reg_bb, op_t::add, val_ty_t::i32, offs, c_step);
            emit_st(reg_bb, noffs, optr, 4u);
            {
                inst_t br;
                br.op = op_t::br;
                br.set_bb_true(end_bb);
                fn.append_inst(reg_bb, br);
            }

            u32 c_8    = emit_ci(stk_bb, val_ty_t::i64, 8u);
            u32 ovfptr = emit_gep(stk_bb, ap, c_8);
            r_saddr    = emit_ld(stk_bb, val_ty_t::ptr, ovfptr, 8u);
            u32 c_8b   = emit_ci(stk_bb, val_ty_t::i64, 8u);
            u32 snext  = emit_gep(stk_bb, r_saddr, c_8b);
            emit_st(stk_bb, snext, ovfptr, 8u);
            {
                inst_t br;
                br.op = op_t::br;
                br.set_bb_true(end_bb);
                fn.append_inst(stk_bb, br);
            }
        }

        // Insert phi + load at top of end_bb, replacing va_iid.
        inst_t phi;
        phi.op = op_t::phi;
        phi.ty = val_ty_t::ptr;
        fn.set_phi_in(phi, {{reg_bb, r_raddr}, {stk_bb, r_saddr}});
        u32 addr_id = insert_inst_before(fn, end_bb, 0u, phi);

        inst_t ld;
        ld.op    = op_t::load;
        ld.ty    = res_ty;
        ld.align = 1u;
        ld.add_inline_op(addr_id);
        u32 val_id = insert_inst_before(fn, end_bb, 1u, ld);

        std::vector<u32> rep(fn.insts.size());
        for (u32 i = 0u; i < rep.size(); ++i)
            rep[i] = i;
        rep[va_iid] = val_id;
        apply_replacements(fn, rep);
    }

    compact_func(fn);
}

u32 run_module_inline_and_strip(module_t& mod, u32 threads, std::vector<u8>* out_pre_cleaned) {
    if (threads == 0u) {
        unsigned hc = std::thread::hardware_concurrency();
        threads     = hc > 0u ? hc : 1u;
    }
    std::vector<u8> was_inlined;
    std::vector<u8> pre_cleaned;
    std::vector<u8> caller_modified;
    u32             inlined = run_targeted_inline(mod, was_inlined, pre_cleaned, caller_modified, threads);
    strip_dead_funcs(mod);
    if (out_pre_cleaned != nullptr) {
        out_pre_cleaned->assign(pre_cleaned.size(), 0u);
        for (std::size_t i = 0u; i < pre_cleaned.size(); ++i) {
            if (pre_cleaned[i] != 0u && (i >= caller_modified.size() || caller_modified[i] == 0u))
                (*out_pre_cleaned)[i] = 1u;
        }
    }

    return inlined;
}

opt_stats_t optimize_func(func_t& fn, u32 opt_level, bool already_pre_cleaned) {
    if (opt_level == 0u)
        return {};

    return optimize_func_single(fn, opt_level, already_pre_cleaned);
}

opt_stats_t optimize_module(module_t& mod, const opt_options_t& opts) {
    opt_stats_t total;
    if (opts.opt_level == 0u)
        return total;

    u32 n_threads = opts.threads;
    if (n_threads == 0u) {
        unsigned hc = std::thread::hardware_concurrency();
        n_threads   = hc > 0u ? hc : 1u;
    }

    // 1. Module-level targeted inlining + dead internal/linkonce_odr stripping at -O2+.
    std::vector<u8> was_inlined;
    std::vector<u8> pre_cleaned;
    std::vector<u8> caller_modified;
    if (opts.opt_level >= 2u) {
        total.inlined_calls = run_targeted_inline(mod, was_inlined, pre_cleaned, caller_modified, n_threads);
        strip_dead_funcs(mod);
    }

    // 2. Collect defined functions and fan out per-function SSA optimization in parallel.
    std::vector<u32> def_fids;
    def_fids.reserve(mod.funcs.size());
    for (u32 fid = 0u; fid < mod.funcs.size(); ++fid) {
        if (!mod.funcs[fid].is_declaration && !mod.funcs[fid].blocks.empty())
            def_fids.push_back(fid);
    }

    std::vector<opt_stats_t> per_fn(def_fids.size());

    thread_pool_t::global().parallel_for(def_fids.size(), n_threads, [&](std::size_t idx) {
        u32  fid     = def_fids[idx];
        bool cleaned = (fid < pre_cleaned.size() && pre_cleaned[fid] != 0u
                        && (fid >= caller_modified.size() || caller_modified[fid] == 0u));
        per_fn[idx]  = optimize_func_single(mod.funcs[fid], opts.opt_level, cleaned);
    });

    if (opts.opt_level >= 2u)
        strip_dead_funcs(mod);

    for (const opt_stats_t& s : per_fn) {
        total.sroa_splits      += s.sroa_splits;
        total.promoted_allocas += s.promoted_allocas;
        total.folded_insts     += s.folded_insts;
        total.gvn_elim         += s.gvn_elim;
        total.dse_elim         += s.dse_elim;
        total.dce_elim         += s.dce_elim;
        total.licm_hoisted     += s.licm_hoisted;
        total.empty_loops_elim += s.empty_loops_elim;
        total.tail_recs_elim   += s.tail_recs_elim;
        total.cfg_merges       += s.cfg_merges;
    }

    return total;
}

} // namespace xf::ir
