#include <cassert>
#include <iostream>
#include <string>

#include "xf/ir/ir.hh"
#include "xf/ir/opt.hh"

namespace {

using namespace xf;
using namespace xf::ir;

void check_verified(const module_t& mod, const char* stage) {
    verify_result_t vr = verify(mod);
    if (!vr.ok) {
        std::cerr << "IR verify failed at " << stage << ": " << vr.error << "\n";
        std::cerr << print_module(mod) << "\n";
        assert(false);
    }
}

abi_sig_t sig_i32_to_i32() {
    abi_sig_t s;
    s.ret.kind      = abi_kind_t::direct;
    s.ret.direct_ty = val_ty_t::i32;
    abi_arg_t p;
    p.kind      = abi_kind_t::direct;
    p.direct_ty = val_ty_t::i32;
    s.params.push_back(p);
    s.fixed_params = 1u;
    return s;
}

void test_sroa_mem2reg_and_const_fold() {
    module_t mod;
    func_t   fn;
    fn.name = "sroa_test";
    fn.sig  = sig_i32_to_i32();

    u32 b0 = fn.add_block("entry");
    u32 b1 = fn.add_block("then");
    u32 b2 = fn.add_block("else");
    u32 b3 = fn.add_block("merge");

    // entry: param x; struct { i32 a; i32 b; } alloca(8); store x to a, store 4 to b; branch on x > 0
    inst_t px; px.op = op_t::param; px.ty = val_ty_t::i32; px.target_id = 0u;
    u32 vx = fn.append_inst(b0, px);

    inst_t al; al.op = op_t::alloca_op; al.ty = val_ty_t::ptr; al.imm_u64 = 8u; al.align = 4u;
    u32 va = fn.append_inst(b0, al);

    inst_t c4; c4.op = op_t::const_int; c4.ty = val_ty_t::i64; c4.imm_u64 = 4u;
    u32 v_off4 = fn.append_inst(b0, c4);

    inst_t gp; gp.op = op_t::gep_bytes; gp.ty = val_ty_t::ptr; gp.ops.push_back(va); gp.ops.push_back(v_off4);
    u32 vp1 = fn.append_inst(b0, gp);

    inst_t st0; st0.op = op_t::store; st0.align = 4u; st0.ops.push_back(vx); st0.ops.push_back(va);
    fn.append_inst(b0, st0);

    inst_t k8; k8.op = op_t::const_int; k8.ty = val_ty_t::i32; k8.imm_u64 = 8u;
    u32 v8 = fn.append_inst(b0, k8);

    inst_t st1; st1.op = op_t::store; st1.align = 4u; st1.ops.push_back(v8); st1.ops.push_back(vp1);
    fn.append_inst(b0, st1);

    inst_t k0; k0.op = op_t::const_int; k0.ty = val_ty_t::i32; k0.imm_u64 = 0u;
    u32 v0 = fn.append_inst(b0, k0);

    inst_t cmp; cmp.op = op_t::icmp_sgt; cmp.ty = val_ty_t::i1; cmp.ops.push_back(vx); cmp.ops.push_back(v0);
    u32 vcmp = fn.append_inst(b0, cmp);

    inst_t cb; cb.op = op_t::cond_br; cb.bb_true = b1; cb.bb_false = b2; cb.ops.push_back(vcmp);
    fn.append_inst(b0, cb);

    // then: a = x * 8 (strength reduced to shl 3)
    inst_t mul; mul.op = op_t::mul; mul.ty = val_ty_t::i32; mul.ops.push_back(vx); mul.ops.push_back(v8);
    u32 vmul = fn.append_inst(b1, mul);
    inst_t st2; st2.op = op_t::store; st2.align = 4u; st2.ops.push_back(vmul); st2.ops.push_back(va);
    fn.append_inst(b1, st2);
    inst_t br1; br1.op = op_t::br; br1.bb_true = b3;
    fn.append_inst(b1, br1);

    // else: b = 10 + 20 (folded to 30)
    inst_t k10; k10.op = op_t::const_int; k10.ty = val_ty_t::i32; k10.imm_u64 = 10u;
    u32 v10 = fn.append_inst(b2, k10);
    inst_t k20; k20.op = op_t::const_int; k20.ty = val_ty_t::i32; k20.imm_u64 = 20u;
    u32 v20 = fn.append_inst(b2, k20);
    inst_t add; add.op = op_t::add; add.ty = val_ty_t::i32; add.ops.push_back(v10); add.ops.push_back(v20);
    u32 v30 = fn.append_inst(b2, add);
    inst_t st3; st3.op = op_t::store; st3.align = 4u; st3.ops.push_back(v30); st3.ops.push_back(vp1);
    fn.append_inst(b2, st3);
    inst_t br2; br2.op = op_t::br; br2.bb_true = b3;
    fn.append_inst(b2, br2);

    // merge: return a + b
    inst_t lda; lda.op = op_t::load; lda.ty = val_ty_t::i32; lda.align = 4u; lda.ops.push_back(va);
    u32 vla = fn.append_inst(b3, lda);
    inst_t ldb; ldb.op = op_t::load; ldb.ty = val_ty_t::i32; ldb.align = 4u; ldb.ops.push_back(vp1);
    u32 vlb = fn.append_inst(b3, ldb);
    inst_t sum; sum.op = op_t::add; sum.ty = val_ty_t::i32; sum.ops.push_back(vla); sum.ops.push_back(vlb);
    u32 vsum = fn.append_inst(b3, sum);
    inst_t ret; ret.op = op_t::ret; ret.ops.push_back(vsum);
    fn.append_inst(b3, ret);

    mod.add_func(std::move(fn));
    check_verified(mod, "sroa_before");

    opt_options_t oo;
    oo.opt_level = 2u;
    opt_stats_t st = optimize_module(mod, oo);
    check_verified(mod, "sroa_after");

    assert(st.sroa_splits >= 1u);
    assert(st.promoted_allocas >= 2u);
    assert(st.folded_insts >= 2u);

    // Verify all allocas were eliminated and mul->shl strength reduction occurred.
    bool has_alloca = false;
    bool has_shl    = false;
    bool has_phi    = false;
    for (const inst_t& ins : mod.funcs[0].insts) {
        if (ins.op == op_t::alloca_op) has_alloca = true;
        if (ins.op == op_t::shl)       has_shl = true;
        if (ins.op == op_t::phi)       has_phi = true;
    }
    assert(!has_alloca);
    assert(has_shl);
    assert(has_phi);
}

void test_gvn_dse_licm_and_inline() {
    module_t mod;

    // Small helper: add_const(x) = x + 7
    func_t helper;
    helper.name    = "add7";
    helper.linkage = linkage_t::internal;
    helper.sig     = sig_i32_to_i32();
    {
        u32 b0 = helper.add_block("entry");
        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32 vp = helper.append_inst(b0, p);
        inst_t c; c.op = op_t::const_int; c.ty = val_ty_t::i32; c.imm_u64 = 7u;
        u32 vc = helper.append_inst(b0, c);
        inst_t a; a.op = op_t::add; a.ty = val_ty_t::i32; a.ops.push_back(vp); a.ops.push_back(vc);
        u32 va = helper.append_inst(b0, a);
        inst_t r; r.op = op_t::ret; r.ops.push_back(va);
        helper.append_inst(b0, r);
    }
    u32 helper_fid = mod.add_func(std::move(helper));

    // Caller with a loop containing loop-invariant computation, redundant GVN, dead store, and call to add7.
    func_t caller;
    caller.name = "loop_caller";
    caller.sig  = sig_i32_to_i32();
    {
        u32 b_ent  = caller.add_block("entry");
        u32 b_loop = caller.add_block("loop");
        u32 b_exit = caller.add_block("exit");

        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32 vn = caller.append_inst(b_ent, p);
        inst_t c0; c0.op = op_t::const_int; c0.ty = val_ty_t::i32; c0.imm_u64 = 0u;
        u32 v0 = caller.append_inst(b_ent, c0);
        inst_t c1; c1.op = op_t::const_int; c1.ty = val_ty_t::i32; c1.imm_u64 = 1u;
        u32 v1 = caller.append_inst(b_ent, c1);
        inst_t c3; c3.op = op_t::const_int; c3.ty = val_ty_t::i32; c3.imm_u64 = 3u;
        u32 v3 = caller.append_inst(b_ent, c3);

        // Call helper(n) in entry -> should inline!
        inst_t cl; cl.op = op_t::call; cl.ty = val_ty_t::i32; cl.target_id = helper_fid; cl.ops.push_back(vn);
        u32 vn7 = caller.append_inst(b_ent, cl);

        // Escaping/volatile-like alloca to test DSE (two back-to-back stores to same ptr).
        global_t g; g.name = "g_sink"; g.byte_size = 4u; g.align = 4u;
        u32 gid = mod.add_global(g);
        inst_t ga; ga.op = op_t::global_addr; ga.ty = val_ty_t::ptr; ga.target_id = gid;
        u32 vgp = caller.append_inst(b_ent, ga);
        inst_t s1; s1.op = op_t::store; s1.align = 4u; s1.ops.push_back(v1); s1.ops.push_back(vgp);
        caller.append_inst(b_ent, s1);
        inst_t s2; s2.op = op_t::store; s2.align = 4u; s2.ops.push_back(vn7); s2.ops.push_back(vgp);
        caller.append_inst(b_ent, s2);

        inst_t br0; br0.op = op_t::br; br0.bb_true = b_loop;
        caller.append_inst(b_ent, br0);

        // loop:
        inst_t phi_i; phi_i.op = op_t::phi; phi_i.ty = val_ty_t::i32;
        u32 vi = caller.append_inst(b_loop, phi_i);
        inst_t phi_s; phi_s.op = op_t::phi; phi_s.ty = val_ty_t::i32;
        u32 vs = caller.append_inst(b_loop, phi_s);

        // Loop-invariant computation + duplicate GVN expression: (vn7 * 3) computed twice!
        inst_t inv1; inv1.op = op_t::mul; inv1.ty = val_ty_t::i32; inv1.ops.push_back(vn7); inv1.ops.push_back(v3);
        u32 vinv1 = caller.append_inst(b_loop, inv1);
        inst_t inv2; inv2.op = op_t::mul; inv2.ty = val_ty_t::i32; inv2.ops.push_back(v3); inv2.ops.push_back(vn7);
        u32 vinv2 = caller.append_inst(b_loop, inv2);

        inst_t a1; a1.op = op_t::add; a1.ty = val_ty_t::i32; a1.ops.push_back(vs); a1.ops.push_back(vinv1);
        u32 va1 = caller.append_inst(b_loop, a1);
        inst_t a2; a2.op = op_t::add; a2.ty = val_ty_t::i32; a2.ops.push_back(va1); a2.ops.push_back(vinv2);
        u32 vns = caller.append_inst(b_loop, a2);

        inst_t ni; ni.op = op_t::add; ni.ty = val_ty_t::i32; ni.ops.push_back(vi); ni.ops.push_back(v1);
        u32 vni = caller.append_inst(b_loop, ni);

        inst_t cmp; cmp.op = op_t::icmp_slt; cmp.ty = val_ty_t::i1; cmp.ops.push_back(vni); cmp.ops.push_back(vn);
        u32 vc = caller.append_inst(b_loop, cmp);

        inst_t cbr; cbr.op = op_t::cond_br; cbr.bb_true = b_loop; cbr.bb_false = b_exit; cbr.ops.push_back(vc);
        caller.append_inst(b_loop, cbr);

        caller.insts[vi].phi_in = {{b_ent, v0}, {b_loop, vni}};
        caller.insts[vs].phi_in = {{b_ent, v0}, {b_loop, vns}};

        inst_t ret; ret.op = op_t::ret; ret.ops.push_back(vns);
        caller.append_inst(b_exit, ret);
    }
    mod.add_func(std::move(caller));
    check_verified(mod, "gvn_licm_before");

    opt_options_t oo;
    oo.opt_level = 2u;
    opt_stats_t st = optimize_module(mod, oo);
    check_verified(mod, "gvn_licm_after");

    assert(st.inlined_calls >= 1u);
    assert(st.gvn_elim >= 1u);
    assert(st.dse_elim >= 1u);
    assert(st.licm_hoisted >= 1u);
}

void test_parallel_and_va_arg_lowering() {
    for (arch_t arch : {arch_t::aarch64, arch_t::x86_64}) {
        module_t mod;
        mod.target.arch = arch;
        for (u32 i = 0u; i < 16u; ++i) {
            func_t fn;
            fn.name = "pfn_" + std::to_string(i);
            fn.sig  = sig_i32_to_i32();
            u32 b0  = fn.add_block("entry");
            inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
            u32 vp = fn.append_inst(b0, p);
            inst_t c; c.op = op_t::const_int; c.ty = val_ty_t::i32; c.imm_u64 = i;
            u32 vc = fn.append_inst(b0, c);
            inst_t a; a.op = op_t::add; a.ty = val_ty_t::i32; a.ops.push_back(vp); a.ops.push_back(vc);
            u32 va = fn.append_inst(b0, a);
            inst_t r; r.op = op_t::ret; r.ops.push_back(va);
            fn.append_inst(b0, r);
            mod.add_func(std::move(fn));
        }

        // Add a function with va_arg to verify target-aware va_arg lowering + critical edge splitting.
        func_t vfn;
        vfn.name            = "va_fn";
        vfn.sig             = sig_i32_to_i32();
        vfn.sig.is_variadic = true;
        {
            u32 b0 = vfn.add_block("entry");
            inst_t ap; ap.op = op_t::alloca_op; ap.ty = val_ty_t::ptr; ap.imm_u64 = 32u; ap.align = 8u;
            u32 vap = vfn.append_inst(b0, ap);
            inst_t vs; vs.op = op_t::va_start; vs.ops.push_back(vap);
            vfn.append_inst(b0, vs);
            inst_t va; va.op = op_t::va_arg; va.ty = val_ty_t::i32; va.ops.push_back(vap);
            u32 vres = vfn.append_inst(b0, va);
            inst_t ve; ve.op = op_t::va_end; ve.ops.push_back(vap);
            vfn.append_inst(b0, ve);
            inst_t r; r.op = op_t::ret; r.ops.push_back(vres);
            vfn.append_inst(b0, r);
        }
        mod.add_func(std::move(vfn));
        check_verified(mod, "parallel_va_before");

        for (func_t& f : mod.funcs)
            lower_va_arg_func(f, arch);
        check_verified(mod, "after_va_arg_lower");

        opt_options_t oo;
        oo.opt_level = 2u;
        oo.threads   = 4u;
        optimize_module(mod, oo);
        check_verified(mod, "after_parallel_opt");

        for (func_t& f : mod.funcs)
            split_critical_edges(f);
        check_verified(mod, "after_crit_split");
    }
}

} // namespace

int main() {
    test_sroa_mem2reg_and_const_fold();
    test_gvn_dse_licm_and_inline();
    test_parallel_and_va_arg_lowering();
    std::cout << "test_opt: OK\n";

    return 0;
}
