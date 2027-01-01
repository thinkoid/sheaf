#include "xf/ir/ir.hh"

#include <algorithm>
#include <sstream>
#include <string>
#include <vector>

namespace xf::ir {

namespace {

verify_result_t fail(const std::string& msg) {
    return verify_result_t{false, msg};
}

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

// Compute reachable blocks (in RPO) and immediate dominators via Cooper-Harvey-Kennedy.
struct dom_info_t {
    std::vector<bool> reachable;
    std::vector<u32>  idom;
    std::vector<u32>  rpo_num;

    bool dominates(u32 a, u32 b) const noexcept {
        if (a == b)
            return true;
        if (b >= reachable.size() || !reachable[b])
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

dom_info_t compute_dominators(const func_t& fn) {
    u32        n = static_cast<u32>(fn.blocks.size());
    dom_info_t info;
    info.reachable.assign(n, false);
    info.idom.assign(n, invalid_id);
    info.rpo_num.assign(n, invalid_id);

    if (n == 0u)
        return info;

    std::vector<std::vector<u32>> preds(n);
    std::vector<u32>              postorder;
    std::vector<u8>               visited(n, 0u);

    auto dfs = [&](auto&& self, u32 b) -> void {
        visited[b]        = 1u;
        info.reachable[b] = true;
        for_each_succ(fn, b, [&](u32 s) {
            if (s < n) {
                preds[s].push_back(b);
                if (!visited[s])
                    self(self, s);
            }
        });
        postorder.push_back(b);
    };

    dfs(dfs, 0u);

    std::vector<u32> rpo(postorder.rbegin(), postorder.rend());
    for (u32 i = 0; i < rpo.size(); ++i)
        info.rpo_num[rpo[i]] = i;

    auto intersect = [&](u32 b1, u32 b2) -> u32 {
        while (b1 != b2) {
            while (info.rpo_num[b1] > info.rpo_num[b2])
                b1 = info.idom[b1];
            while (info.rpo_num[b2] > info.rpo_num[b1])
                b2 = info.idom[b2];
        }

        return b1;
    };

    info.idom[0u] = 0u;
    bool changed  = true;

    while (changed) {
        changed = false;
        for (u32 b : rpo) {
            if (b == 0u)
                continue;

            u32 new_idom = invalid_id;
            for (u32 p : preds[b]) {
                if (info.idom[p] == invalid_id)
                    continue;
                if (new_idom == invalid_id)
                    new_idom = p;
                else
                    new_idom = intersect(p, new_idom);
            }

            if (new_idom != invalid_id && info.idom[b] != new_idom) {
                info.idom[b] = new_idom;
                changed      = true;
            }
        }
    }

    return info;
}

verify_result_t verify_func(const module_t& mod, const func_t& fn) {
    if (fn.is_declaration)
        return {};

    if (fn.blocks.empty())
        return fail("function @" + fn.name + " is a definition with no basic blocks");

    u32 nb = static_cast<u32>(fn.blocks.size());
    u32 ni = static_cast<u32>(fn.insts.size());

    // 1. Validate block instruction ordering and terminators.
    std::vector<u32> inst_pos_in_block(ni, invalid_id);

    for (u32 bi = 0; bi < nb; ++bi) {
        const block_t& b = fn.blocks[bi];
        if (b.insts.empty())
            return fail("function @" + fn.name + " block %" + b.name + " is empty");

        bool seen_non_phi = false;

        for (std::size_t idx = 0; idx < b.insts.size(); ++idx) {
            u32 iid = b.insts[idx];
            if (iid >= ni)
                return fail("function @" + fn.name + " references out-of-bounds inst id");

            const inst_t& ins = fn.insts[iid];
            if (ins.block_id != bi)
                return fail("function @" + fn.name + " inst block_id mismatch");

            inst_pos_in_block[iid] = static_cast<u32>(idx);

            if (ins.op == op_t::phi) {
                if (seen_non_phi)
                    return fail("function @" + fn.name + " phi appears after non-phi instruction");
            } else {
                seen_non_phi = true;
            }

            bool is_last = (idx + 1u == b.insts.size());
            if (is_terminator(ins.op) && !is_last)
                return fail("function @" + fn.name + " terminator in middle of block %" + b.name);
            if (!is_terminator(ins.op) && is_last)
                return fail("function @" + fn.name + " block %" + b.name + " lacks terminator");

            // Check branch targets in bounds.
            if (ins.op == op_t::br && ins.bb_true() >= nb)
                return fail("function @" + fn.name + " br target out of bounds");
            if ((ins.op == op_t::cond_br || ins.op == op_t::invoke)
                && (ins.bb_true() >= nb || ins.bb_false() >= nb)) {
                return fail("function @" + fn.name + " branch/invoke target out of bounds");
            }
            if (ins.op == op_t::switch_op) {
                if (ins.bb_true() >= nb)
                    return fail("function @" + fn.name + " switch default out of bounds");
                for (const auto& c : fn.switch_cases(ins)) {
                    if (c.block_id >= nb)
                        return fail("function @" + fn.name + " switch case target out of bounds");
                }
            }
        }
    }

    // 2. Compute dominator tree, predecessors, and verify SSA dominance + operand types.
    dom_info_t                    dom = compute_dominators(fn);
    std::vector<std::vector<u32>> preds(nb);
    for (u32 bi = 0; bi < nb; ++bi) {
        for_each_succ(fn, bi, [&](u32 s) {
            if (s < nb)
                preds[s].push_back(bi);
        });
    }

    auto check_use_dom = [&](u32 use_bb, u32 use_pos, u32 val_id) -> verify_result_t {
        if (val_id >= ni)
            return fail("function @" + fn.name + " operand id out of bounds");

        const inst_t& def = fn.insts[val_id];
        if (def.ty == val_ty_t::void_ty)
            return fail("function @" + fn.name + " uses void-typed instruction %" + std::to_string(val_id));

        if (!dom.reachable[use_bb])
            return {};

        if (def.block_id == use_bb) {
            if (inst_pos_in_block[val_id] >= use_pos)
                return fail("function @" + fn.name + " instruction %" + std::to_string(val_id) + " used before definition");
        } else if (!dom.dominates(def.block_id, use_bb)) {
            return fail("function @" + fn.name + " definition %" + std::to_string(val_id)
                        + " does not dominate use in block " + std::to_string(use_bb));
        }

        return {};
    };

    for (u32 bi = 0; bi < nb; ++bi) {
        const block_t& b = fn.blocks[bi];

        for (u32 pos = 0; pos < b.insts.size(); ++pos) {
            const inst_t& ins = fn.insts[b.insts[pos]];
            auto          ops = fn.inst_ops(ins);

            for (u32 op_id : ops) {
                auto r = check_use_dom(bi, pos, op_id);
                if (!r.ok)
                    return r;
            }

            if (ins.op == op_t::phi) {
                for (const auto& inc : fn.phi_in(ins)) {
                    if (inc.block_id >= nb)
                        return fail("function @" + fn.name + " phi incoming block out of bounds");
                    if (dom.reachable[bi]
                        && std::find(preds[bi].begin(), preds[bi].end(), inc.block_id) == preds[bi].end()) {
                        return fail("function @" + fn.name + " phi incoming block is not a CFG predecessor");
                    }
                    if (inc.val_id >= ni)
                        return fail("function @" + fn.name + " phi incoming val out of bounds");
                    if (fn.insts[inc.val_id].ty != ins.ty)
                        return fail("function @" + fn.name + " phi incoming type mismatch");
                    if (dom.reachable[inc.block_id]) {
                        const inst_t& def = fn.insts[inc.val_id];
                        if (!dom.dominates(def.block_id, inc.block_id))
                            return fail("function @" + fn.name + " phi incoming value does not dominate predecessor");
                    }
                }
            }

            // Type-check core op categories.
            switch (ins.op) {
            case op_t::add:
            case op_t::sub:
            case op_t::mul:
            case op_t::sdiv:
            case op_t::udiv:
            case op_t::srem:
            case op_t::urem:
            case op_t::shl:
            case op_t::lshr:
            case op_t::ashr:
            case op_t::and_op:
            case op_t::or_op:
            case op_t::xor_op:
                if (ops.size() != 2u || !is_int_ty(ins.ty)
                    || fn.insts[ops[0]].ty != ins.ty || fn.insts[ops[1]].ty != ins.ty) {
                    return fail("function @" + fn.name + " integer binary op operand type mismatch");
                }
                break;

            case op_t::fadd:
            case op_t::fsub:
            case op_t::fmul:
            case op_t::fdiv:
                if (ops.size() != 2u || !is_float_ty(ins.ty)
                    || fn.insts[ops[0]].ty != ins.ty || fn.insts[ops[1]].ty != ins.ty) {
                    return fail("function @" + fn.name + " floating-point binary op operand type mismatch");
                }
                break;

            case op_t::fneg:
                if (ops.size() != 1u || !is_float_ty(ins.ty) || fn.insts[ops[0]].ty != ins.ty)
                    return fail("function @" + fn.name + " fneg operand type mismatch");
                break;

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
                if (ops.size() != 2u || ins.ty != val_ty_t::i1)
                    return fail("function @" + fn.name + " icmp requires 2 operands and i1 result");
                val_ty_t lt = fn.insts[ops[0]].ty;
                val_ty_t rt = fn.insts[ops[1]].ty;
                if (lt != rt || (!is_int_ty(lt) && lt != val_ty_t::ptr))
                    return fail("function @" + fn.name + " icmp operand type mismatch");
                break;
            }

            case op_t::fcmp_oeq:
            case op_t::fcmp_one:
            case op_t::fcmp_une:
            case op_t::fcmp_olt:
            case op_t::fcmp_ole:
            case op_t::fcmp_ogt:
            case op_t::fcmp_oge: {
                if (ops.size() != 2u || ins.ty != val_ty_t::i1)
                    return fail("function @" + fn.name + " fcmp requires 2 operands and i1 result");
                val_ty_t lt = fn.insts[ops[0]].ty;
                val_ty_t rt = fn.insts[ops[1]].ty;
                if (lt != rt || !is_float_ty(lt))
                    return fail("function @" + fn.name + " fcmp operand type mismatch");
                break;
            }

            case op_t::cond_br:
                if (ops.size() != 1u || fn.insts[ops[0]].ty != val_ty_t::i1)
                    return fail("function @" + fn.name + " cond_br requires i1 condition");
                break;

            case op_t::select:
                if (ops.size() != 3u || fn.insts[ops[0]].ty != val_ty_t::i1
                    || fn.insts[ops[1]].ty != ins.ty || fn.insts[ops[2]].ty != ins.ty) {
                    return fail("function @" + fn.name + " select operand type mismatch");
                }
                break;

            case op_t::load:
            case op_t::atomic_load:
                if (ops.size() != 1u || fn.insts[ops[0]].ty != val_ty_t::ptr)
                    return fail("function @" + fn.name + " load requires ptr operand");
                break;

            case op_t::store:
            case op_t::atomic_store:
                if (ops.size() != 2u || fn.insts[ops[1]].ty != val_ty_t::ptr)
                    return fail("function @" + fn.name + " store requires (val, ptr)");
                break;

            case op_t::gep_bytes:
                if (ops.size() != 2u || fn.insts[ops[0]].ty != val_ty_t::ptr
                    || !is_int_ty(fn.insts[ops[1]].ty)) {
                    return fail("function @" + fn.name + " gep_bytes requires (ptr, int)");
                }
                break;

            case op_t::global_addr:
                if (ins.target_id >= mod.globals.size())
                    return fail("function @" + fn.name + " global_addr target out of bounds");
                break;

            case op_t::memcpy_op:
                if (ops.size() != 3u || fn.insts[ops[0]].ty != val_ty_t::ptr
                    || fn.insts[ops[1]].ty != val_ty_t::ptr || !is_int_ty(fn.insts[ops[2]].ty)) {
                    return fail("function @" + fn.name + " memcpy requires (ptr, ptr, int)");
                }
                break;

            case op_t::memset_op:
                if (ops.size() != 3u || fn.insts[ops[0]].ty != val_ty_t::ptr
                    || !is_int_ty(fn.insts[ops[1]].ty) || !is_int_ty(fn.insts[ops[2]].ty)) {
                    return fail("function @" + fn.name + " memset requires (ptr, int, int)");
                }
                break;

            case op_t::func_addr:
                if (ins.target_id >= mod.funcs.size())
                    return fail("function @" + fn.name + " func_addr target out of bounds");
                break;

            case op_t::call:
            case op_t::invoke:
                if (ins.target_id != invalid_id && ins.target_id >= mod.funcs.size())
                    return fail("function @" + fn.name + " call callee func out of bounds");
                if (ins.target_id == invalid_id && (ops.empty() || fn.insts[ops[0]].ty != val_ty_t::ptr))
                    return fail("function @" + fn.name + " indirect call requires ptr callee in ops[0]");
                if (ins.sig_id != invalid_id && ins.sig_id >= mod.sigs.size())
                    return fail("function @" + fn.name + " call sig_id out of bounds");
                {
                    auto sig_min_ops = [&](const abi_sig_t& s) -> std::size_t {
                        std::size_t n = (ins.target_id == invalid_id ? 1u : 0u)
                                      + ((s.ret.kind == abi_kind_t::sret || s.ret.kind == abi_kind_t::coerce) ? 1u : 0u);
                        for (const abi_arg_t& pa : s.params) {
                            if (pa.kind != abi_kind_t::ignore)
                                ++n;
                        }
                        return n;
                    };
                    if (ins.sig_id != invalid_id && ops.size() < sig_min_ops(mod.sigs[ins.sig_id]))
                        return fail("function @" + fn.name + " call has fewer operands than call-site abi_sig requires");
                    if (ins.target_id != invalid_id && !mod.funcs[ins.target_id].is_declaration
                        && ops.size() < sig_min_ops(mod.funcs[ins.target_id].sig)) {
                        return fail("function @" + fn.name + " direct call to @" + mod.funcs[ins.target_id].name
                                    + " has fewer operands than callee abi_sig requires");
                    }
                }
                break;

            case op_t::simd:
                if (ins.ty == val_ty_t::void_ty || ops.empty())
                    return fail("function @" + fn.name + " simd instruction requires non-void result and operand(s)");
                break;

            case op_t::landingpad:
                if (ins.ty != val_ty_t::ptr)
                    return fail("function @" + fn.name + " landingpad must produce ptr");
                if (fn.personality_fn == invalid_id)
                    return fail("function @" + fn.name + " landingpad requires personality_fn");
                for (u32 cg : fn.catch_globals(ins)) {
                    if (cg != invalid_id && cg >= mod.globals.size())
                        return fail("function @" + fn.name + " landingpad catch global out of bounds");
                }
                break;

            case op_t::eh_selector:
                if (ops.size() != 1u || ins.ty != val_ty_t::i32
                    || fn.insts[ops[0]].op != op_t::landingpad) {
                    return fail("function @" + fn.name + " eh_selector requires landingpad operand and i32 result");
                }
                break;

            case op_t::eh_typeid:
                if (ins.ty != val_ty_t::i32 || ins.target_id >= mod.globals.size())
                    return fail("function @" + fn.name + " eh_typeid requires valid global target and i32 result");
                break;

            case op_t::resume:
                if (ops.size() != 2u || fn.insts[ops[0]].ty != val_ty_t::ptr
                    || fn.insts[ops[1]].ty != val_ty_t::i32) {
                    return fail("function @" + fn.name + " resume requires (ptr, i32)");
                }
                break;

            default:
                break;
            }
        }
    }

    return {};
}

} // namespace

verify_result_t verify(const module_t& mod) {
    for (const global_t& g : mod.globals) {
        for (const reloc_t& rel : g.relocs) {
            if (rel.byte_offset + 8u > g.byte_size)
                return fail("global @" + g.name + " reloc exceeds global size");
            if (rel.is_func && rel.target_id >= mod.funcs.size())
                return fail("global @" + g.name + " func reloc target out of bounds");
            if (!rel.is_func && rel.target_id >= mod.globals.size())
                return fail("global @" + g.name + " global reloc target out of bounds");
        }
    }

    for (u32 cid : mod.global_ctors) {
        if (cid >= mod.funcs.size())
            return fail("global_ctors function id out of bounds");
    }

    for (const func_t& fn : mod.funcs) {
        if (fn.personality_fn != invalid_id && fn.personality_fn >= mod.funcs.size())
            return fail("function @" + fn.name + " personality_fn out of bounds");
        verify_result_t r = verify_func(mod, fn);
        if (!r.ok)
            return r;
    }

    return {};
}

} // namespace xf::ir
