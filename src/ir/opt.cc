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

    // Build use lists per instruction.
    std::vector<std::vector<u32>> users(ni);
    for (const block_t& b : fn.blocks) {
        for (u32 iid : b.insts) {
            const inst_t& ins = fn.insts[iid];
            for (u32 op : fn.inst_ops(ins))
                users[op].push_back(iid);
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& inc : fn.phi_in(ins))
                    users[inc.val_id].push_back(iid);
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
            for (u32 uid : users[ptr_id]) {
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
                    for (u32 gu : users[uid]) {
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
        for (u32 f = 0u; f < dom.nb; ++f)
            prepend_block_insts(fn.blocks[f], block_new_phis[f]);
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

    // Dominator-tree DFS rename pass.
    auto rename = [&](auto&& self, u32 b) -> void {
        std::vector<u32> pushed;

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
                u32 ai = phi_to_aidx[pid - ni];
                fn.add_phi_in(fn.insts[pid], phi_incoming_t{b, resolve_rep(rep, val_stack[ai].back())});
            }
        }

        for (u32 child : dom.dom_children[b])
            self(self, child);

        for (auto it = pushed.rbegin(); it != pushed.rend(); ++it)
            val_stack[*it].pop_back();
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

    u32  changes = 0u;
    bool again   = true;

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
        } else {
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
            for_each_succ(fn, bi, [&](u32 s) {
                if (s < nb)
                    ++pred_count[s];
            });
        }

        bool merged_any = false;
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
                merged_any = true;
                again      = true;
            }
        }

        if (merged_any)
            compact_func(fn);
    }

    return changes;
}

// ---------------------------------------------------------------------------
// Pass 4: Constant Folding, Algebraic Simplification, and Strength Reduction
// ---------------------------------------------------------------------------

u32 run_const_and_copy_prop(func_t& fn) {
    u32              ni = static_cast<u32>(fn.insts.size());
    std::vector<u32> rep(ni);
    for (u32 i = 0u; i < ni; ++i)
        rep[i] = i;

    u32              folded  = 0u;
    bool             changed = true;
    std::vector<u32> entry_consts;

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
        if (rep.size() < fn.insts.size()) {
            u32 old_sz = static_cast<u32>(rep.size());
            rep.resize(fn.insts.size());
            for (u32 i = old_sz; i < rep.size(); ++i)
                rep[i] = i;
        }

        for (u32 bi = 0u; bi < fn.blocks.size(); ++bi) {
            for (u32 iid : fn.blocks[bi].insts) {
                if (resolve_rep(rep, iid) != iid)
                    continue;
                for (u32& op : fn.inst_ops(fn.insts[iid]))
                    op = resolve_rep(rep, op);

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
                            i64 mn = -(i64{1} << (w - 1u));
                            if (sc != 0 && !(w == 64u ? (sa == std::numeric_limits<i64>::min() && sc == -1)
                                                      : (sa == mn && sc == -1))) {
                                make_const_int_inplace(fn.insts[iid], static_cast<u64>(sa / sc));
                                continue;
                            }
                            break;
                        }
                        case op_t::srem: {
                            i64 sa = sext_int(av, ity);
                            i64 sc = sext_int(cv, ity);
                            i64 mn = -(i64{1} << (w - 1u));
                            if (sc != 0 && !(w == 64u ? (sa == std::numeric_limits<i64>::min() && sc == -1)
                                                      : (sa == mn && sc == -1))) {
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

                    // Boolean comparison simplifications (eliminates frontend zext(i1)->icmp_ne(0) chains).
                    if (iop == op_t::icmp_ne && c_const && cv == 0u) {
                        if (a.ty == val_ty_t::i1) {
                            rep[iid] = op0;
                            ++folded;
                            changed = true;
                            continue;
                        }
                        if (a.op == op_t::zext && a.op_count() == 1u
                            && fn.insts[fn.inst_op(a, 0u)].ty == val_ty_t::i1) {
                            rep[iid] = fn.inst_op(a, 0u);
                            ++folded;
                            changed = true;
                            continue;
                        }
                    } else if (iop == op_t::icmp_eq && c_const && cv == 1u) {
                        if (a.ty == val_ty_t::i1) {
                            rep[iid] = op0;
                            ++folded;
                            changed = true;
                            continue;
                        }
                        if (a.op == op_t::zext && a.op_count() == 1u
                            && fn.insts[fn.inst_op(a, 0u)].ty == val_ty_t::i1) {
                            rep[iid] = fn.inst_op(a, 0u);
                            ++folded;
                            changed = true;
                            continue;
                        }
                    }

                    // Algebraic identities & strength reduction.
                    if (iop == op_t::add) {
                        if (c_const && cv == 0u) { rep[iid] = op0; ++folded; changed = true; continue; }
                        if (a_const && av == 0u) { rep[iid] = op1; ++folded; changed = true; continue; }
                    } else if (iop == op_t::sub) {
                        if (c_const && cv == 0u) { rep[iid] = op0; ++folded; changed = true; continue; }
                        if (op0 == op1) { make_const_int_inplace(fn.insts[iid], 0u); continue; }
                    } else if (iop == op_t::mul) {
                        if ((c_const && cv == 0u) || (a_const && av == 0u)) {
                            make_const_int_inplace(fn.insts[iid], 0u);
                            continue;
                        }
                        if (c_const && cv == 1u) { rep[iid] = op0; ++folded; changed = true; continue; }
                        if (a_const && av == 1u) { rep[iid] = op1; ++folded; changed = true; continue; }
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
                        if (cv == 1u) { rep[iid] = op0; ++folded; changed = true; continue; }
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
                        if (op0 == op1) { rep[iid] = op0; ++folded; changed = true; continue; }
                    } else if (iop == op_t::or_op) {
                        if (c_const && cv == 0u) { rep[iid] = op0; ++folded; changed = true; continue; }
                        if (a_const && av == 0u) { rep[iid] = op1; ++folded; changed = true; continue; }
                        if (op0 == op1) { rep[iid] = op0; ++folded; changed = true; continue; }
                    } else if (iop == op_t::xor_op) {
                        if (c_const && cv == 0u) { rep[iid] = op0; ++folded; changed = true; continue; }
                        if (a_const && av == 0u) { rep[iid] = op1; ++folded; changed = true; continue; }
                        if (op0 == op1) { make_const_int_inplace(fn.insts[iid], 0u); continue; }
                    } else if ((iop == op_t::shl || iop == op_t::lshr || iop == op_t::ashr)
                               && c_const && cv == 0u) {
                        rep[iid] = op0;
                        ++folded;
                        changed = true;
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
                        rep[iid] = s0;
                        ++folded;
                        changed = true;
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
                        rep[iid] = ops[1];
                        ++folded;
                        changed = true;
                        continue;
                    }
                    if (fn.insts[ops[0]].op == op_t::const_int) {
                        rep[iid] = (fn.insts[ops[0]].imm_u64() & 1u) != 0u ? ops[1] : ops[2];
                        ++folded;
                        changed = true;
                        continue;
                    }
                }

                // GEP simplification & reassociation.
                if (fn.insts[iid].op == op_t::gep_bytes) {
                    u32           base_id = fn.inst_op(fn.insts[iid], 0u);
                    u32           off_id  = fn.inst_op(fn.insts[iid], 1u);
                    const inst_t& off     = fn.insts[off_id];
                    if (off.op == op_t::const_int && mask_int(off.imm_u64(), off.ty) == 0u) {
                        rep[iid] = base_id;
                        ++folded;
                        changed = true;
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

    if (folded > 0u) {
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

u32 run_gvn(func_t& fn) {
    if (fn.blocks.empty() || fn.insts.size() <= 3u)
        return 0u;

    u32              ni = static_cast<u32>(fn.insts.size());
    std::vector<u32> rep(ni);
    for (u32 i = 0u; i < ni; ++i)
        rep[i] = i;
    std::vector<u8> dead(ni, 0u);

    // Flat power-of-two open-addressing scoped GVN table (zero per-node heap allocs).
    struct gvn_slot_t {
        gvn_key_t key{};
        u32       val = invalid_id; // invalid_id = empty, invalid_id - 1u = tombstone
    };
    static constexpr u32 k_gvn_tomb = invalid_id - 1u;
    std::size_t          cap        = 64u;
    while (cap < static_cast<std::size_t>(ni) * 2u)
        cap <<= 1u;
    std::vector<gvn_slot_t> table(cap);
    const std::size_t       mask = cap - 1u;
    gvn_key_hash_t          hasher;
    u32                     elim = 0u;

    auto process_inst = [&](u32 iid, std::vector<u32>* inserted_slots) {
        inst_t& ins = fn.insts[iid];
        auto    ops = fn.inst_ops(ins);
        for (u32& op : ops)
            op = resolve_rep(rep, op);

        if (!is_gvn_eligible(ins.op) || ops.size() > 3u)
            return;

        gvn_key_t k;
        k.op     = ins.op;
        k.ty     = ins.ty;
        k.target = ins.target_id;
        if (ins.op == op_t::const_int || ins.op == op_t::const_float)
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
                table[dst].key  = k;
                table[dst].val  = iid;
                if (inserted_slots != nullptr)
                    inserted_slots->push_back(static_cast<u32>(dst));
                return;
            }
            if (sl.val == k_gvn_tomb) {
                if (first_tomb == cap)
                    first_tomb = idx;
            } else if (sl.key == k) {
                rep[iid]  = sl.val;
                dead[iid] = 1u;
                ++elim;
                return;
            }
            idx = (idx + 1u) & mask;
        }
    };

    if (fn.blocks.size() == 1u) {
        for (u32 iid : fn.blocks[0u].insts)
            process_inst(iid, nullptr);
    } else {
        cfg_dom_t        dom = build_cfg_dom(fn);
        std::vector<u32> slot_stack;
        slot_stack.reserve(ni);
        auto visit = [&](auto&& self, u32 b) -> void {
            std::size_t mark = slot_stack.size();
            for (u32 iid : fn.blocks[b].insts)
                process_inst(iid, &slot_stack);

            for (u32 child : dom.dom_children[b])
                self(self, child);

            while (slot_stack.size() > mark) {
                u32 sl = slot_stack.back();
                slot_stack.pop_back();
                table[sl].val = k_gvn_tomb;
            }
        };
        visit(visit, 0u);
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

u32 run_licm(func_t& fn) {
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

    u32 hoisted = 0u;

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

        // Hoist pure non-trapping loop-invariant instructions in RPO order until fixed point.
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
                    if (is_pure_licm_op(ins.op)) {
                        bool inv = true;
                        for (u32 op : fn.inst_ops(ins)) {
                            u32 dbb = fn.insts[op].block_id;
                            if (in_loop[dbb] || !dom.dominates(dbb, preheader)) {
                                inv = false;
                                break;
                            }
                        }
                        if (inv) {
                            ins.block_id = preheader;
                            hoisted_ids.push_back(iid);
                            ++hoisted;
                            changed = true;
                            continue;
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

bool inline_call_site(func_t&                        caller,
                      const func_t&                  callee,
                      u32                            call_bb,
                      std::size_t                    call_pos,
                      std::unordered_map<u32, u32>&  round_rep,
                      bool&                          out_split_block,
                      std::size_t&                   out_next_pos) {
    out_split_block            = false;
    out_next_pos               = call_pos;
    u32              call_iid  = caller.blocks[call_bb].insts[call_pos];
    inst_t           call_copy = caller.insts[call_iid];
    auto             raw_cops  = caller.inst_ops(call_copy);
    std::vector<u32> call_ops(raw_cops.begin(), raw_cops.end());
    if (!round_rep.empty()) {
        for (u32& v : call_ops) {
            for (auto it = round_rep.find(v); it != round_rep.end() && it->second != v; it = round_rep.find(v))
                v = it->second;
        }
    }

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
            round_rep[call_iid] = ret_val;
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
        round_rep[call_iid] = ret_val;
    }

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

u32 run_targeted_inline(module_t& mod, std::vector<u8>& was_inlined, u32 n_threads) {
    u32              nf = static_cast<u32>(mod.funcs.size());
    std::vector<u32> call_counts(nf, 0u);
    was_inlined.assign(nf, 0u);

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
        }
    }
    thread_pool_t::global().parallel_for(clean_fids.size(), n_threads, [&](std::size_t idx) {
        pre_inline_clean(mod.funcs[clean_fids[idx]]);
    });

    u32 total_inlined = 0u;

    // Two snapshot waves so nested C++ wrappers (e.g. cur() -> vector::operator[] -> __begin_ptr())
    // inline into callees first and then into hot callers.
    for (int wave = 0; wave < 2; ++wave) {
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
        for (u32 fid = 0u; fid < nf; ++fid) {
            if (call_counts[fid] > 0u && is_inline_eligible(mod.funcs[fid], call_counts[fid]))
                eligible[fid] = 1u;
        }

        std::vector<func_t> snapshots;
        std::vector<u32>    snap_idx(nf, invalid_id);
        for (u32 fid = 0u; fid < nf; ++fid) {
            if (eligible[fid]) {
                snap_idx[fid] = static_cast<u32>(snapshots.size());
                snapshots.push_back(mod.funcs[fid]);
            }
        }
        if (snapshots.empty())
            break;

        std::vector<u32> caller_fids;
        caller_fids.reserve(nf);
        for (u32 fid = 0u; fid < nf; ++fid) {
            const func_t& fn = mod.funcs[fid];
            if (!fn.is_declaration && !fn.blocks.empty())
                caller_fids.push_back(fid);
        }

        std::vector<u32>              per_caller_inlined(caller_fids.size(), 0u);
        std::vector<std::vector<u32>> per_caller_callees(caller_fids.size());

        thread_pool_t::global().parallel_for(caller_fids.size(), n_threads, [&](std::size_t idx) {
            u32     fid           = caller_fids[idx];
            func_t& caller        = mod.funcs[fid];
            u32     growth_budget = (wave == 0) ? 450u : 300u;
            u32     local_inlined = 0u;

            for (int round = 0; round < 2 && growth_budget > 0u; ++round) {
                bool                         did_one = false;
                std::unordered_map<u32, u32> round_rep;
                for (u32 bi = 0u; bi < caller.blocks.size() && growth_budget > 0u; ++bi) {
                    for (std::size_t pos = 0u; pos < caller.blocks[bi].insts.size(); ) {
                        u32           iid = caller.blocks[bi].insts[pos];
                        const inst_t& ins = caller.insts[iid];
                        if (ins.op != op_t::call || ins.target_id == invalid_id
                            || ins.target_id == fid || !eligible[ins.target_id]) {
                            ++pos;
                            continue;
                        }
                        u32           callee_fid = ins.target_id;
                        const func_t& callee     = snapshots[snap_idx[callee_fid]];
                        if (callee.insts.size() > growth_budget) {
                            ++pos;
                            continue;
                        }
                        bool        split_bb = false;
                        std::size_t next_pos = pos;
                        if (inline_call_site(caller, callee, bi, pos, round_rep, split_bb, next_pos)) {
                            per_caller_callees[idx].push_back(callee_fid);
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
                    for (const auto& [old_id, new_id] : round_rep)
                        rep[old_id] = new_id;
                    apply_replacements(caller, rep);
                }
                compact_func(caller);
            }

            if (local_inlined > 0u && wave == 0 && caller.personality_fn == invalid_id
                && caller.insts.size() <= 240u) {
                pre_inline_clean(caller);
            }
            per_caller_inlined[idx] = local_inlined;
        });

        u32 wave_inlined = 0u;
        for (std::size_t idx = 0u; idx < caller_fids.size(); ++idx) {
            wave_inlined += per_caller_inlined[idx];
            for (u32 cfid : per_caller_callees[idx])
                was_inlined[cfid] = 1u;
        }
        total_inlined += wave_inlined;
        if (wave_inlined == 0u)
            break;
    }

    return total_inlined;
}

// Strip unreachable internal functions and inlined-away linkonce_odr functions.
void strip_dead_funcs(module_t& mod, const std::vector<u8>& was_inlined) {
    u32              nf = static_cast<u32>(mod.funcs.size());
    std::vector<u8>  live(nf, 0u);
    std::vector<u32> work;

    auto mark = [&](u32 fid) {
        if (fid < nf && !live[fid]) {
            live[fid] = 1u;
            work.push_back(fid);
        }
    };

    for (u32 fid = 0u; fid < nf; ++fid) {
        const func_t& fn = mod.funcs[fid];
        if (!fn.is_declaration && fn.linkage != linkage_t::internal
            && !(fn.linkage == linkage_t::linkonce_odr && fid < was_inlined.size() && was_inlined[fid])) {
            mark(fid);
        }
    }
    for (u32 cid : mod.global_ctors)
        mark(cid);
    for (const global_t& g : mod.globals) {
        if (g.is_declaration)
            continue;
        for (const reloc_t& r : g.relocs) {
            if (r.is_func)
                mark(r.target_id);
        }
    }

    while (!work.empty()) {
        u32           fid = work.back();
        const func_t& fn  = mod.funcs[fid];
        work.pop_back();
        if (fn.is_declaration)
            continue;
        if (fn.personality_fn != invalid_id)
            mark(fn.personality_fn);
        for (const block_t& b : fn.blocks) {
            for (u32 iid : b.insts) {
                const inst_t& ins = fn.insts[iid];
                if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                    && ins.target_id != invalid_id) {
                    mark(ins.target_id);
                }
            }
        }
    }

    for (u32 fid = 0u; fid < nf; ++fid) {
        func_t& fn = mod.funcs[fid];
        if (!fn.is_declaration && !live[fid]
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
}

opt_stats_t optimize_func_single(func_t& fn, u32 opt_level) {
    opt_stats_t st;
    if (fn.is_declaration || fn.blocks.empty())
        return st;

    st.cfg_merges       += run_simplify_cfg(fn);
    st.sroa_splits      += run_sroa(fn);
    st.promoted_allocas += run_mem2reg(fn);
    st.cfg_merges       += run_simplify_cfg(fn);
    st.folded_insts     += run_const_and_copy_prop(fn);
    st.gvn_elim         += run_gvn(fn);
    st.dce_elim         += run_dce(fn);
    st.cfg_merges       += run_simplify_cfg(fn);

    if (opt_level >= 2u) {
        u32 dse1        = run_dse_and_load_fwd(fn);
        u32 cp2         = run_const_and_copy_prop(fn);
        u32 licm        = run_licm(fn);
        u32 gvn2        = (dse1 > 0u || cp2 > 0u || licm > 0u) ? run_gvn(fn) : 0u;
        u32 dse2        = (cp2 > 0u || licm > 0u || gvn2 > 0u) ? run_dse_and_load_fwd(fn) : 0u;
        u32 mid_changes = dse1 + cp2 + licm + gvn2 + dse2;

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
    }

    if (st.sroa_splits + st.promoted_allocas + st.folded_insts + st.gvn_elim
        + st.dse_elim + st.dce_elim + st.licm_hoisted + st.cfg_merges > 0u) {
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

    std::vector<std::vector<u32>> preds(nb);
    for (std::size_t qi = 0u; qi < queue.size(); ++qi) {
        u32 b = queue[qi];
        for_each_succ(fn, b, [&](u32 s) {
            if (s < nb) {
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

u32 run_module_inline_and_strip(module_t& mod, u32 threads) {
    if (threads == 0u) {
        unsigned hc = std::thread::hardware_concurrency();
        threads     = hc > 0u ? hc : 1u;
    }
    std::vector<u8> was_inlined;
    u32             inlined = run_targeted_inline(mod, was_inlined, threads);
    strip_dead_funcs(mod, was_inlined);

    return inlined;
}

opt_stats_t optimize_func(func_t& fn, u32 opt_level) {
    if (opt_level == 0u)
        return {};

    return optimize_func_single(fn, opt_level);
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
    if (opts.opt_level >= 2u) {
        std::vector<u8> was_inlined;
        total.inlined_calls = run_targeted_inline(mod, was_inlined, n_threads);
        strip_dead_funcs(mod, was_inlined);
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
        per_fn[idx] = optimize_func_single(mod.funcs[def_fids[idx]], opts.opt_level);
    });

    for (const opt_stats_t& s : per_fn) {
        total.sroa_splits      += s.sroa_splits;
        total.promoted_allocas += s.promoted_allocas;
        total.folded_insts     += s.folded_insts;
        total.gvn_elim         += s.gvn_elim;
        total.dse_elim         += s.dse_elim;
        total.dce_elim         += s.dce_elim;
        total.licm_hoisted     += s.licm_hoisted;
        total.cfg_merges       += s.cfg_merges;
    }

    return total;
}

} // namespace xf::ir
