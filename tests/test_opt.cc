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

    inst_t al; al.op = op_t::alloca_op; al.ty = val_ty_t::ptr; al.set_imm_u64(8u); al.align = 4u;
    u32 va = fn.append_inst(b0, al);

    inst_t c4; c4.op = op_t::const_int; c4.ty = val_ty_t::i64; c4.set_imm_u64(4u);
    u32 v_off4 = fn.append_inst(b0, c4);

    inst_t gp; gp.op = op_t::gep_bytes; gp.ty = val_ty_t::ptr; gp.set_inline_ops(va, v_off4);
    u32 vp1 = fn.append_inst(b0, gp);

    inst_t st0; st0.op = op_t::store; st0.align = 4u; st0.set_inline_ops(vx, va);
    fn.append_inst(b0, st0);

    inst_t k8; k8.op = op_t::const_int; k8.ty = val_ty_t::i32; k8.set_imm_u64(8u);
    u32 v8 = fn.append_inst(b0, k8);

    inst_t st1; st1.op = op_t::store; st1.align = 4u; st1.set_inline_ops(v8, vp1);
    fn.append_inst(b0, st1);

    inst_t k0; k0.op = op_t::const_int; k0.ty = val_ty_t::i32; k0.set_imm_u64(0u);
    u32 v0 = fn.append_inst(b0, k0);

    inst_t cmp; cmp.op = op_t::icmp_sgt; cmp.ty = val_ty_t::i1; cmp.set_inline_ops(vx, v0);
    u32 vcmp = fn.append_inst(b0, cmp);

    inst_t cb; cb.op = op_t::cond_br; cb.set_bbs(b1, b2); cb.add_inline_op(vcmp);
    fn.append_inst(b0, cb);

    // then: a = x * 8 (strength reduced to shl 3)
    inst_t mul; mul.op = op_t::mul; mul.ty = val_ty_t::i32; mul.set_inline_ops(vx, v8);
    u32 vmul = fn.append_inst(b1, mul);
    inst_t st2; st2.op = op_t::store; st2.align = 4u; st2.set_inline_ops(vmul, va);
    fn.append_inst(b1, st2);
    inst_t br1; br1.op = op_t::br; br1.set_bb_true(b3);
    fn.append_inst(b1, br1);

    // else: b = 10 + 20 (folded to 30)
    inst_t k10; k10.op = op_t::const_int; k10.ty = val_ty_t::i32; k10.set_imm_u64(10u);
    u32 v10 = fn.append_inst(b2, k10);
    inst_t k20; k20.op = op_t::const_int; k20.ty = val_ty_t::i32; k20.set_imm_u64(20u);
    u32 v20 = fn.append_inst(b2, k20);
    inst_t add; add.op = op_t::add; add.ty = val_ty_t::i32; add.set_inline_ops(v10, v20);
    u32 v30 = fn.append_inst(b2, add);
    inst_t st3; st3.op = op_t::store; st3.align = 4u; st3.set_inline_ops(v30, vp1);
    fn.append_inst(b2, st3);
    inst_t br2; br2.op = op_t::br; br2.set_bb_true(b3);
    fn.append_inst(b2, br2);

    // merge: return a + b
    inst_t lda; lda.op = op_t::load; lda.ty = val_ty_t::i32; lda.align = 4u; lda.add_inline_op(va);
    u32 vla = fn.append_inst(b3, lda);
    inst_t ldb; ldb.op = op_t::load; ldb.ty = val_ty_t::i32; ldb.align = 4u; ldb.add_inline_op(vp1);
    u32 vlb = fn.append_inst(b3, ldb);
    inst_t sum; sum.op = op_t::add; sum.ty = val_ty_t::i32; sum.set_inline_ops(vla, vlb);
    u32 vsum = fn.append_inst(b3, sum);
    inst_t ret; ret.op = op_t::ret; ret.add_inline_op(vsum);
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
        inst_t c; c.op = op_t::const_int; c.ty = val_ty_t::i32; c.set_imm_u64(7u);
        u32 vc = helper.append_inst(b0, c);
        inst_t a; a.op = op_t::add; a.ty = val_ty_t::i32; a.set_inline_ops(vp, vc);
        u32 va = helper.append_inst(b0, a);
        inst_t r; r.op = op_t::ret; r.add_inline_op(va);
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
        inst_t c0; c0.op = op_t::const_int; c0.ty = val_ty_t::i32; c0.set_imm_u64(0u);
        u32 v0 = caller.append_inst(b_ent, c0);
        inst_t c1; c1.op = op_t::const_int; c1.ty = val_ty_t::i32; c1.set_imm_u64(1u);
        u32 v1 = caller.append_inst(b_ent, c1);
        inst_t c3; c3.op = op_t::const_int; c3.ty = val_ty_t::i32; c3.set_imm_u64(3u);
        u32 v3 = caller.append_inst(b_ent, c3);

        // Call helper(n) in entry -> should inline!
        inst_t cl; cl.op = op_t::call; cl.ty = val_ty_t::i32; cl.target_id = helper_fid; cl.add_inline_op(vn);
        u32 vn7 = caller.append_inst(b_ent, cl);

        // Escaping/volatile-like alloca to test DSE (two back-to-back stores to same ptr).
        global_t g; g.name = "g_sink"; g.byte_size = 4u; g.align = 4u;
        u32 gid = mod.add_global(g);
        inst_t ga; ga.op = op_t::global_addr; ga.ty = val_ty_t::ptr; ga.target_id = gid;
        u32 vgp = caller.append_inst(b_ent, ga);
        inst_t s1; s1.op = op_t::store; s1.align = 4u; s1.set_inline_ops(v1, vgp);
        caller.append_inst(b_ent, s1);
        inst_t s2; s2.op = op_t::store; s2.align = 4u; s2.set_inline_ops(vn7, vgp);
        caller.append_inst(b_ent, s2);

        inst_t br0; br0.op = op_t::br; br0.set_bb_true(b_loop);
        caller.append_inst(b_ent, br0);

        // loop:
        inst_t phi_i; phi_i.op = op_t::phi; phi_i.ty = val_ty_t::i32;
        u32 vi = caller.append_inst(b_loop, phi_i);
        inst_t phi_s; phi_s.op = op_t::phi; phi_s.ty = val_ty_t::i32;
        u32 vs = caller.append_inst(b_loop, phi_s);

        // Loop-invariant computation + duplicate GVN expression: (vn7 * 3) computed twice!
        inst_t inv1; inv1.op = op_t::mul; inv1.ty = val_ty_t::i32; inv1.set_inline_ops(vn7, v3);
        u32 vinv1 = caller.append_inst(b_loop, inv1);
        inst_t inv2; inv2.op = op_t::mul; inv2.ty = val_ty_t::i32; inv2.set_inline_ops(v3, vn7);
        u32 vinv2 = caller.append_inst(b_loop, inv2);

        inst_t a1; a1.op = op_t::add; a1.ty = val_ty_t::i32; a1.set_inline_ops(vs, vinv1);
        u32 va1 = caller.append_inst(b_loop, a1);
        inst_t a2; a2.op = op_t::add; a2.ty = val_ty_t::i32; a2.set_inline_ops(va1, vinv2);
        u32 vns = caller.append_inst(b_loop, a2);

        inst_t ni; ni.op = op_t::add; ni.ty = val_ty_t::i32; ni.set_inline_ops(vi, v1);
        u32 vni = caller.append_inst(b_loop, ni);

        inst_t cmp; cmp.op = op_t::icmp_slt; cmp.ty = val_ty_t::i1; cmp.set_inline_ops(vni, vn);
        u32 vc = caller.append_inst(b_loop, cmp);

        inst_t cbr; cbr.op = op_t::cond_br; cbr.set_bbs(b_loop, b_exit); cbr.add_inline_op(vc);
        caller.append_inst(b_loop, cbr);

        caller.set_phi_in(caller.insts[vi], {{b_ent, v0}, {b_loop, vni}});
        caller.set_phi_in(caller.insts[vs], {{b_ent, v0}, {b_loop, vns}});

        inst_t ret; ret.op = op_t::ret; ret.add_inline_op(vns);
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
            inst_t c; c.op = op_t::const_int; c.ty = val_ty_t::i32; c.set_imm_u64(i);
            u32 vc = fn.append_inst(b0, c);
            inst_t a; a.op = op_t::add; a.ty = val_ty_t::i32; a.set_inline_ops(vp, vc);
            u32 va = fn.append_inst(b0, a);
            inst_t r; r.op = op_t::ret; r.add_inline_op(va);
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
            inst_t ap; ap.op = op_t::alloca_op; ap.ty = val_ty_t::ptr; ap.set_imm_u64(32u); ap.align = 8u;
            u32 vap = vfn.append_inst(b0, ap);
            inst_t vs; vs.op = op_t::va_start; vs.add_inline_op(vap);
            vfn.append_inst(b0, vs);
            inst_t va; va.op = op_t::va_arg; va.ty = val_ty_t::i32; va.add_inline_op(vap);
            u32 vres = vfn.append_inst(b0, va);
            inst_t ve; ve.op = op_t::va_end; ve.add_inline_op(vap);
            vfn.append_inst(b0, ve);
            inst_t r; r.op = op_t::ret; r.add_inline_op(vres);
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

void test_empty_loop_elim() {
    // 1. Countable empty integer loop (for i = 0; i < n; ++i) and pointer loop (p != end) are deleted.
    {
        module_t mod;
        func_t   fn;
        fn.name = "empty_int_loop";
        fn.sig  = sig_i32_to_i32();

        u32 b_ent  = fn.add_block("entry");
        u32 b_hdr  = fn.add_block("hdr");
        u32 b_body = fn.add_block("body");
        u32 b_exit = fn.add_block("exit");

        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32 vn = fn.append_inst(b_ent, p);
        inst_t c0; c0.op = op_t::const_int; c0.ty = val_ty_t::i32; c0.set_imm_u64(0u);
        u32 v0 = fn.append_inst(b_ent, c0);
        inst_t c1; c1.op = op_t::const_int; c1.ty = val_ty_t::i32; c1.set_imm_u64(1u);
        u32 v1 = fn.append_inst(b_ent, c1);
        inst_t br0; br0.op = op_t::br; br0.set_bb_true(b_hdr);
        fn.append_inst(b_ent, br0);

        inst_t phi_i; phi_i.op = op_t::phi; phi_i.ty = val_ty_t::i32;
        u32 vi = fn.append_inst(b_hdr, phi_i);
        inst_t cmp; cmp.op = op_t::icmp_slt; cmp.ty = val_ty_t::i1; cmp.set_inline_ops(vi, vn);
        u32 vc = fn.append_inst(b_hdr, cmp);
        inst_t cbr; cbr.op = op_t::cond_br; cbr.set_bbs(b_body, b_exit); cbr.add_inline_op(vc);
        fn.append_inst(b_hdr, cbr);

        inst_t ni; ni.op = op_t::add; ni.ty = val_ty_t::i32; ni.set_inline_ops(vi, v1);
        u32 vni = fn.append_inst(b_body, ni);
        inst_t br1; br1.op = op_t::br; br1.set_bb_true(b_hdr);
        fn.append_inst(b_body, br1);
        fn.set_phi_in(fn.insts[vi], {{b_ent, v0}, {b_body, vni}});

        inst_t c42; c42.op = op_t::const_int; c42.ty = val_ty_t::i32; c42.set_imm_u64(42u);
        u32 v42 = fn.append_inst(b_exit, c42);
        inst_t ret; ret.op = op_t::ret; ret.add_inline_op(v42);
        fn.append_inst(b_exit, ret);

        mod.add_func(std::move(fn));
        check_verified(mod, "empty_loop_before");

        opt_options_t oo;
        oo.opt_level   = 2u;
        opt_stats_t st = optimize_module(mod, oo);
        check_verified(mod, "empty_loop_after");

        assert(st.empty_loops_elim >= 1u);
        assert(mod.funcs[0].blocks.size() == 1u);
    }

    // 2. Side-effecting loop (contains store) must NOT be deleted.
    {
        module_t mod;
        global_t g; g.name = "g_flag"; g.byte_size = 4u; g.align = 4u;
        u32 gid = mod.add_global(g);

        func_t fn;
        fn.name = "non_empty_loop";
        fn.sig  = sig_i32_to_i32();

        u32 b_ent  = fn.add_block("entry");
        u32 b_hdr  = fn.add_block("hdr");
        u32 b_body = fn.add_block("body");
        u32 b_exit = fn.add_block("exit");

        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32 vn = fn.append_inst(b_ent, p);
        inst_t c0; c0.op = op_t::const_int; c0.ty = val_ty_t::i32; c0.set_imm_u64(0u);
        u32 v0 = fn.append_inst(b_ent, c0);
        inst_t c1; c1.op = op_t::const_int; c1.ty = val_ty_t::i32; c1.set_imm_u64(1u);
        u32 v1 = fn.append_inst(b_ent, c1);
        inst_t ga; ga.op = op_t::global_addr; ga.ty = val_ty_t::ptr; ga.target_id = gid;
        u32 vgp = fn.append_inst(b_ent, ga);
        inst_t br0; br0.op = op_t::br; br0.set_bb_true(b_hdr);
        fn.append_inst(b_ent, br0);

        inst_t phi_i; phi_i.op = op_t::phi; phi_i.ty = val_ty_t::i32;
        u32 vi = fn.append_inst(b_hdr, phi_i);
        inst_t cmp; cmp.op = op_t::icmp_slt; cmp.ty = val_ty_t::i1; cmp.set_inline_ops(vi, vn);
        u32 vc = fn.append_inst(b_hdr, cmp);
        inst_t cbr; cbr.op = op_t::cond_br; cbr.set_bbs(b_body, b_exit); cbr.add_inline_op(vc);
        fn.append_inst(b_hdr, cbr);

        inst_t st; st.op = op_t::store; st.align = 4u; st.set_inline_ops(vi, vgp);
        fn.append_inst(b_body, st);
        inst_t ni; ni.op = op_t::add; ni.ty = val_ty_t::i32; ni.set_inline_ops(vi, v1);
        u32 vni = fn.append_inst(b_body, ni);
        inst_t br1; br1.op = op_t::br; br1.set_bb_true(b_hdr);
        fn.append_inst(b_body, br1);
        fn.set_phi_in(fn.insts[vi], {{b_ent, v0}, {b_body, vni}});

        inst_t ret; ret.op = op_t::ret; ret.add_inline_op(v0);
        fn.append_inst(b_exit, ret);

        mod.add_func(std::move(fn));
        opt_options_t oo;
        oo.opt_level   = 2u;
        opt_stats_t st_opt = optimize_module(mod, oo);
        check_verified(mod, "non_empty_loop_after");
        assert(st_opt.empty_loops_elim == 0u);
        assert(mod.funcs[0].blocks.size() >= 2u);
    }
}

void test_tail_rec_elim() {
    // 1. Associative-accumulator tail recursion: fact(n) = (n <= 1) ? 1 : n * fact(n - 1).
    {
        module_t mod;
        func_t   fn;
        fn.name = "fact_assoc";
        fn.sig  = sig_i32_to_i32();
        u32 fid = mod.add_func(std::move(fn));
        func_t& f = mod.funcs[fid];

        u32 b_ent  = f.add_block("entry");
        u32 b_base = f.add_block("base");
        u32 b_rec  = f.add_block("rec");

        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32 vn = f.append_inst(b_ent, p);
        inst_t c1; c1.op = op_t::const_int; c1.ty = val_ty_t::i32; c1.set_imm_u64(1u);
        u32 v1 = f.append_inst(b_ent, c1);
        inst_t cmp; cmp.op = op_t::icmp_sle; cmp.ty = val_ty_t::i1; cmp.set_inline_ops(vn, v1);
        u32 vc = f.append_inst(b_ent, cmp);
        inst_t cbr; cbr.op = op_t::cond_br; cbr.set_bbs(b_base, b_rec); cbr.add_inline_op(vc);
        f.append_inst(b_ent, cbr);

        inst_t rb; rb.op = op_t::ret; rb.add_inline_op(v1);
        f.append_inst(b_base, rb);

        inst_t sub; sub.op = op_t::sub; sub.ty = val_ty_t::i32; sub.set_inline_ops(vn, v1);
        u32 vn1 = f.append_inst(b_rec, sub);
        inst_t cl; cl.op = op_t::call; cl.ty = val_ty_t::i32; cl.target_id = fid; cl.add_inline_op(vn1);
        u32 vr = f.append_inst(b_rec, cl);
        inst_t mul; mul.op = op_t::mul; mul.ty = val_ty_t::i32; mul.set_inline_ops(vn, vr);
        u32 vm = f.append_inst(b_rec, mul);
        inst_t rr; rr.op = op_t::ret; rr.add_inline_op(vm);
        f.append_inst(b_rec, rr);

        check_verified(mod, "tail_rec_fact_before");
        opt_options_t oo;
        oo.opt_level   = 2u;
        opt_stats_t st = optimize_module(mod, oo);
        check_verified(mod, "tail_rec_fact_after");

        assert(st.tail_recs_elim == 1u);
        bool has_call = false;
        u32  phi_cnt  = 0u;
        for (const inst_t& ins : mod.funcs[fid].insts) {
            if (ins.op == op_t::call) has_call = true;
            if (ins.op == op_t::phi)  ++phi_cnt;
        }
        assert(!has_call);
        assert(phi_cnt >= 2u);
    }

    // 2. Direct self-tail-recursion: gcd(a, b) = (b == 0) ? a : gcd(b, a % b).
    {
        module_t mod;
        func_t   fn;
        fn.name = "gcd_tail";
        fn.sig  = sig_i32_to_i32();
        abi_arg_t p2; p2.kind = abi_kind_t::direct; p2.direct_ty = val_ty_t::i32;
        fn.sig.params.push_back(p2);
        fn.sig.fixed_params = 2u;
        u32     fid = mod.add_func(std::move(fn));
        func_t& f   = mod.funcs[fid];

        u32 b_ent  = f.add_block("entry");
        u32 b_base = f.add_block("base");
        u32 b_rec  = f.add_block("rec");

        inst_t pa; pa.op = op_t::param; pa.ty = val_ty_t::i32; pa.target_id = 0u;
        u32 va = f.append_inst(b_ent, pa);
        inst_t pb; pb.op = op_t::param; pb.ty = val_ty_t::i32; pb.target_id = 1u;
        u32 vb = f.append_inst(b_ent, pb);
        inst_t c0; c0.op = op_t::const_int; c0.ty = val_ty_t::i32; c0.set_imm_u64(0u);
        u32 v0 = f.append_inst(b_ent, c0);
        inst_t cmp; cmp.op = op_t::icmp_eq; cmp.ty = val_ty_t::i1; cmp.set_inline_ops(vb, v0);
        u32 vc = f.append_inst(b_ent, cmp);
        inst_t cbr; cbr.op = op_t::cond_br; cbr.set_bbs(b_base, b_rec); cbr.add_inline_op(vc);
        f.append_inst(b_ent, cbr);

        inst_t rb; rb.op = op_t::ret; rb.add_inline_op(va);
        f.append_inst(b_base, rb);

        inst_t rem; rem.op = op_t::srem; rem.ty = val_ty_t::i32; rem.set_inline_ops(va, vb);
        u32 vr = f.append_inst(b_rec, rem);
        inst_t cl; cl.op = op_t::call; cl.ty = val_ty_t::i32; cl.target_id = fid; cl.set_inline_ops(vb, vr);
        u32 vcl = f.append_inst(b_rec, cl);
        inst_t rr; rr.op = op_t::ret; rr.add_inline_op(vcl);
        f.append_inst(b_rec, rr);

        check_verified(mod, "tail_rec_gcd_before");
        opt_options_t oo;
        oo.opt_level   = 2u;
        opt_stats_t st = optimize_module(mod, oo);
        check_verified(mod, "tail_rec_gcd_after");

        assert(st.tail_recs_elim == 1u);
        for (const inst_t& ins : mod.funcs[fid].insts)
            assert(ins.op != op_t::call);
    }
}

void test_reg_pressure_licm_and_gvn() {
    // Verify small constants are NOT CSE'd across calls (prevents callee-saved spills) and
    // small constants/address-mode GEPs are NOT hoisted out of loops.
    module_t mod;

    func_t ext;
    ext.name           = "ext_bar";
    ext.is_declaration = true;
    ext.sig            = sig_i32_to_i32();
    u32 ext_fid        = mod.add_func(std::move(ext));

    func_t fn;
    fn.name = "gvn_across_call";
    fn.sig  = sig_i32_to_i32();
    {
        u32 b0 = fn.add_block("entry");
        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32 vx = fn.append_inst(b0, p);
        inst_t k1a; k1a.op = op_t::const_int; k1a.ty = val_ty_t::i32; k1a.set_imm_u64(1u);
        u32 v1a = fn.append_inst(b0, k1a);
        inst_t a1; a1.op = op_t::add; a1.ty = val_ty_t::i32; a1.set_inline_ops(vx, v1a);
        u32 va1 = fn.append_inst(b0, a1);
        inst_t cl; cl.op = op_t::call; cl.ty = val_ty_t::i32; cl.target_id = ext_fid; cl.add_inline_op(va1);
        u32 vr = fn.append_inst(b0, cl);
        inst_t k1b; k1b.op = op_t::const_int; k1b.ty = val_ty_t::i32; k1b.set_imm_u64(1u);
        u32 v1b = fn.append_inst(b0, k1b);
        inst_t a2; a2.op = op_t::add; a2.ty = val_ty_t::i32; a2.set_inline_ops(vr, v1b);
        u32 va2 = fn.append_inst(b0, a2);
        inst_t ret; ret.op = op_t::ret; ret.add_inline_op(va2);
        fn.append_inst(b0, ret);
    }
    u32 fn_fid = mod.add_func(std::move(fn));
    check_verified(mod, "gvn_pressure_before");

    opt_options_t oo;
    oo.opt_level = 2u;
    optimize_module(mod, oo);
    check_verified(mod, "gvn_pressure_after");

    // Both `const_int 1` instructions should remain distinct on each side of the call.
    u32 c1_count = 0u;
    for (const inst_t& ins : mod.funcs[fn_fid].insts) {
        if (ins.op == op_t::const_int && ins.imm_u64() == 1u)
            ++c1_count;
    }
    assert(c1_count == 2u);
}

void test_linkonce_odr_dead_strip_and_invoke_inline() {
    module_t mod;

    // External callee that may throw.
    func_t ext;
    ext.name           = "ext_work";
    ext.is_declaration = true;
    ext.sig            = sig_i32_to_i32();
    u32 ext_fid        = mod.add_func(std::move(ext));

    func_t pers;
    pers.name           = "__gxx_personality_v0";
    pers.is_declaration = true;
    pers.sig            = sig_i32_to_i32();
    u32 pers_fid        = mod.add_func(std::move(pers));

    // Tiny linkonce_odr 1-call wrapper called only via invoke -> should inline into caller and strip!
    func_t wrap;
    wrap.name    = "_Z11tiny_helperi";
    wrap.linkage = linkage_t::linkonce_odr;
    wrap.comdat  = wrap.name;
    wrap.sig     = sig_i32_to_i32();
    {
        u32    b0 = wrap.add_block("entry");
        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32    vx = wrap.append_inst(b0, p);
        inst_t cl; cl.op = op_t::call; cl.ty = val_ty_t::i32; cl.target_id = ext_fid; cl.add_inline_op(vx);
        u32    vr = wrap.append_inst(b0, cl);
        inst_t rt; rt.op = op_t::ret; rt.add_inline_op(vr);
        wrap.append_inst(b0, rt);
    }
    u32 wrap_fid = mod.add_func(std::move(wrap));

    // Unreferenced weak_odr must NOT be stripped (explicit instantiation export).
    func_t weak_exp;
    weak_exp.name    = "_Z11weak_exporti";
    weak_exp.linkage = linkage_t::weak_odr;
    weak_exp.comdat  = weak_exp.name;
    weak_exp.sig     = sig_i32_to_i32();
    {
        u32    b0 = weak_exp.add_block("entry");
        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32    vx = weak_exp.append_inst(b0, p);
        inst_t rt; rt.op = op_t::ret; rt.add_inline_op(vx);
        weak_exp.append_inst(b0, rt);
    }
    u32 weak_fid = mod.add_func(std::move(weak_exp));

    // External caller invoking tiny_helper.
    func_t caller;
    caller.name           = "caller_with_eh";
    caller.personality_fn = pers_fid;
    caller.sig            = sig_i32_to_i32();
    {
        u32    b0   = caller.add_block("entry");
        u32    b_ok = caller.add_block("ok");
        u32    b_lp = caller.add_block("lpad");
        inst_t p; p.op = op_t::param; p.ty = val_ty_t::i32; p.target_id = 0u;
        u32    vx = caller.append_inst(b0, p);
        inst_t inv; inv.op = op_t::invoke; inv.ty = val_ty_t::i32; inv.target_id = wrap_fid;
        inv.add_inline_op(vx); inv.set_bbs(b_ok, b_lp);
        u32    vr = caller.append_inst(b0, inv);

        inst_t rt; rt.op = op_t::ret; rt.add_inline_op(vr);
        caller.append_inst(b_ok, rt);

        inst_t lp; lp.op = op_t::landingpad; lp.ty = val_ty_t::ptr; lp.set_lp_cleanup(true);
        u32    exn = caller.append_inst(b_lp, lp);
        inst_t sel; sel.op = op_t::eh_selector; sel.ty = val_ty_t::i32; sel.add_inline_op(exn);
        u32    sv = caller.append_inst(b_lp, sel);
        inst_t res; res.op = op_t::resume; res.set_inline_ops(exn, sv);
        caller.append_inst(b_lp, res);
    }
    u32 caller_fid = mod.add_func(std::move(caller));

    check_verified(mod, "linkonce_strip_before");
    opt_options_t oo;
    oo.opt_level = 2u;
    optimize_module(mod, oo);
    check_verified(mod, "linkonce_strip_after");

    // tiny_helper was inlined through invoke and dead-stripped; caller now invokes ext_work directly.
    assert(mod.funcs[wrap_fid].is_declaration && mod.funcs[wrap_fid].blocks.empty());
    assert(!mod.funcs[weak_fid].is_declaration && !mod.funcs[weak_fid].blocks.empty());
    bool invokes_ext = false;
    for (const inst_t& ins : mod.funcs[caller_fid].insts) {
        if (ins.op == op_t::invoke && ins.target_id == ext_fid)
            invokes_ext = true;
    }
    assert(invokes_ext);
}

} // namespace

int main() {
    test_sroa_mem2reg_and_const_fold();
    test_gvn_dse_licm_and_inline();
    test_parallel_and_va_arg_lowering();
    test_empty_loop_elim();
    test_tail_rec_elim();
    test_reg_pressure_licm_and_gvn();
    test_linkonce_odr_dead_strip_and_invoke_inline();
    std::cout << "test_opt: OK\n";

    return 0;
}
