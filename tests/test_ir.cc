#include <cassert>
#include <iostream>
#include <string>

#include "xf/backend/llvm_emit.hh"
#include "xf/front/parser.hh"
#include "xf/front/sema.hh"
#include "xf/ir/abi.hh"
#include "xf/ir/ir.hh"
#include "xf/ir/lower.hh"
#include "xf/lex/pp.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"
#include "xf/support/undo_log.hh"

namespace {

using namespace xf;
using namespace xf::ir;

module_t make_valid_loop_module() {
    module_t mod;

    global_t g;
    g.name       = "seed";
    g.linkage    = linkage_t::internal;
    g.is_const   = true;
    g.align      = 4u;
    g.byte_size  = 4u;
    g.init_bytes = {42u, 0u, 0u, 0u};
    u32 gid      = mod.add_global(std::move(g));

    func_t fn;
    fn.name = "sum_to_n";
    fn.sig.ret.kind      = abi_kind_t::direct;
    fn.sig.ret.direct_ty = val_ty_t::i32;
    abi_arg_t p0;
    p0.kind      = abi_kind_t::direct;
    p0.direct_ty = val_ty_t::i32;
    fn.sig.params.push_back(p0);
    fn.sig.fixed_params = 1u;

    u32 b_entry = fn.add_block("entry");
    u32 b_loop  = fn.add_block("loop");
    u32 b_exit  = fn.add_block("exit");

    // entry:
    inst_t pn;
    pn.op        = op_t::param;
    pn.ty        = val_ty_t::i32;
    pn.target_id = 0u;
    u32 v_n      = fn.append_inst(b_entry, std::move(pn));

    inst_t c0;
    c0.op      = op_t::const_int;
    c0.ty      = val_ty_t::i32;
    c0.imm_u64 = 0u;
    u32 v_zero = fn.append_inst(b_entry, std::move(c0));

    inst_t c1;
    c1.op      = op_t::const_int;
    c1.ty      = val_ty_t::i32;
    c1.imm_u64 = 1u;
    u32 v_one  = fn.append_inst(b_entry, std::move(c1));

    inst_t ga;
    ga.op        = op_t::global_addr;
    ga.ty        = val_ty_t::ptr;
    ga.target_id = gid;
    u32 v_gptr   = fn.append_inst(b_entry, std::move(ga));

    inst_t ld;
    ld.op    = op_t::load;
    ld.ty    = val_ty_t::i32;
    ld.align = 4u;
    ld.ops.push_back(v_gptr);
    u32 v_seed = fn.append_inst(b_entry, std::move(ld));

    inst_t br0;
    br0.op      = op_t::br;
    br0.bb_true = b_loop;
    fn.append_inst(b_entry, std::move(br0));

    // loop:
    inst_t phi_i;
    phi_i.op = op_t::phi;
    phi_i.ty = val_ty_t::i32;
    u32 v_i  = fn.append_inst(b_loop, std::move(phi_i));

    inst_t phi_s;
    phi_s.op = op_t::phi;
    phi_s.ty = val_ty_t::i32;
    u32 v_s  = fn.append_inst(b_loop, std::move(phi_s));

    inst_t next_s;
    next_s.op = op_t::add;
    next_s.ty = val_ty_t::i32;
    next_s.ops.push_back(v_s);
    next_s.ops.push_back(v_i);
    u32 v_ns = fn.append_inst(b_loop, std::move(next_s));

    inst_t next_i;
    next_i.op = op_t::add;
    next_i.ty = val_ty_t::i32;
    next_i.ops.push_back(v_i);
    next_i.ops.push_back(v_one);
    u32 v_ni = fn.append_inst(b_loop, std::move(next_i));

    inst_t cmp;
    cmp.op = op_t::icmp_slt;
    cmp.ty = val_ty_t::i1;
    cmp.ops.push_back(v_ni);
    cmp.ops.push_back(v_n);
    u32 v_cond = fn.append_inst(b_loop, std::move(cmp));

    inst_t cbr;
    cbr.op       = op_t::cond_br;
    cbr.bb_true  = b_loop;
    cbr.bb_false = b_exit;
    cbr.ops.push_back(v_cond);
    fn.append_inst(b_loop, std::move(cbr));

    fn.insts[v_i].phi_in = {{b_entry, v_zero}, {b_loop, v_ni}};
    fn.insts[v_s].phi_in = {{b_entry, v_seed}, {b_loop, v_ns}};

    // exit:
    inst_t ret;
    ret.op = op_t::ret;
    ret.ops.push_back(v_ns);
    fn.append_inst(b_exit, std::move(ret));

    mod.add_func(std::move(fn));

    // Also add a global with a function relocation.
    global_t ftab;
    ftab.name      = "fn_table";
    ftab.align     = 8u;
    ftab.byte_size = 8u;
    ftab.init_bytes.assign(8u, 0u);
    ftab.relocs.push_back(reloc_t{0u, true, 0u, 0});
    mod.add_global(std::move(ftab));

    return mod;
}

void test_verify_valid_and_text_roundtrip() {
    module_t        mod = make_valid_loop_module();
    verify_result_t vr  = verify(mod);
    assert(vr.ok);

    std::string xir1   = print_module(mod);
    auto        parsed = parse_module(xir1);
    assert(parsed.has_value());

    verify_result_t vr2 = verify(*parsed);
    assert(vr2.ok);

    std::string xir2 = print_module(*parsed);
    assert(xir1 == xir2);

    std::string ll = backend::emit_llvm_ir(*parsed);
    assert(ll.find("define i32 @sum_to_n(i32 %p0)") != std::string::npos);
    assert(ll.find("phi i32") != std::string::npos);
}

void test_verify_biting_rejections() {
    // 1. Missing terminator.
    {
        module_t mod = make_valid_loop_module();
        mod.funcs[0].blocks[2].insts.pop_back();
        verify_result_t vr = verify(mod);
        assert(!vr.ok);
    }

    // 2. Non-dominating SSA use across sibling branches.
    {
        module_t mod;
        func_t   fn;
        fn.name              = "bad_dom";
        fn.sig.ret.kind      = abi_kind_t::direct;
        fn.sig.ret.direct_ty = val_ty_t::i32;

        u32 b0 = fn.add_block("entry");
        u32 b1 = fn.add_block("left");
        u32 b2 = fn.add_block("right");
        u32 b3 = fn.add_block("merge");

        inst_t c;
        c.op      = op_t::const_int;
        c.ty      = val_ty_t::i1;
        c.imm_u64 = 1u;
        u32 vc    = fn.append_inst(b0, std::move(c));

        inst_t cbr;
        cbr.op       = op_t::cond_br;
        cbr.bb_true  = b1;
        cbr.bb_false = b2;
        cbr.ops.push_back(vc);
        fn.append_inst(b0, std::move(cbr));

        inst_t def_left;
        def_left.op      = op_t::const_int;
        def_left.ty      = val_ty_t::i32;
        def_left.imm_u64 = 7u;
        u32 vl           = fn.append_inst(b1, std::move(def_left));

        inst_t br1;
        br1.op      = op_t::br;
        br1.bb_true = b3;
        fn.append_inst(b1, std::move(br1));

        inst_t br2;
        br2.op      = op_t::br;
        br2.bb_true = b3;
        fn.append_inst(b2, std::move(br2));

        // Illegal: vl from b1 does not dominate b3!
        inst_t ret;
        ret.op = op_t::ret;
        ret.ops.push_back(vl);
        fn.append_inst(b3, std::move(ret));

        mod.add_func(std::move(fn));
        verify_result_t vr = verify(mod);
        assert(!vr.ok);
    }

    // 3. Operand type mismatch on integer arithmetic.
    {
        module_t mod = make_valid_loop_module();
        // Mutate v_one from i32 to i64 while next_i expects i32.
        mod.funcs[0].insts[2].ty = val_ty_t::i64;
        verify_result_t vr       = verify(mod);
        assert(!vr.ok);
    }

    // 4. Non-i1 condition in cond_br.
    {
        module_t mod = make_valid_loop_module();
        // Point cond_br at v_ni (i32) instead of v_cond (i1).
        u32 last_id                       = mod.funcs[0].blocks[1].insts.back();
        mod.funcs[0].insts[last_id].ops[0] = 0u; // v_n (i32)
        verify_result_t vr                = verify(mod);
        assert(!vr.ok);
    }

    // 5. Out-of-bounds global relocation.
    {
        module_t mod = make_valid_loop_module();
        mod.globals[1].relocs[0].byte_offset = 4u; // 4 + 8 > 8
        verify_result_t vr                   = verify(mod);
        assert(!vr.ok);
    }

    // 6. Phi incoming from non-predecessor block.
    {
        module_t mod = make_valid_loop_module();
        // Change phi incoming block from b_entry (0) to b_exit (2), not a pred of b_loop.
        for (inst_t& ins : mod.funcs[0].insts) {
            if (ins.op == op_t::phi) {
                ins.phi_in[0].block_id = 2u;
                break;
            }
        }
        verify_result_t vr = verify(mod);
        assert(!vr.ok);
    }
}

void test_abi_classification() {
    const char* src = R"C(
struct S3  { char a, b, c; };
struct S8  { int x, y; };
struct S12 { int a, b, c; };
struct S16 { long a; double b; };
struct S24 { long a, b, c; };
struct HFA2f { float x, y; };
struct HFA3d { double x, y, z; };
struct HFA5f { float a, b, c, d, e; };

struct S3    f_s3(struct S3 v);
struct S8    f_s8(struct S8 v);
struct S12   f_s12(struct S12 v);
struct S16   f_s16(struct S16 v);
struct S24   f_s24(struct S24 v);
struct HFA2f f_hfa2f(struct HFA2f v);
struct HFA3d f_hfa3d(struct HFA3d v);
struct HFA5f f_hfa5f(struct HFA5f v);
int          f_var(const char* fmt, ...);
)C";

    source_map_t  sm;
    diag_engine_t diag(sm, &std::cerr);
    interner_t    interner;
    file_id_t     fid = sm.add_buffer("abi.c", src);

    pp_config_t cfg;
    cfg.cpp_mode = false;
    preprocessor_t       pp(sm, interner, diag, std::move(cfg));
    std::vector<token_t> toks = pp.preprocess_file(fid);
    assert(!diag.has_errors());

    tu_t       tu(false);
    undo_log_t undo;
    sema_t     sema(tu, interner, diag, undo);
    parser_t   parser(toks, sema);
    parser.parse_translation_unit();
    assert(!diag.has_errors());

    auto find_fn = [&](std::string_view name) -> const type_t* {
        for (decl_t* d : tu.decls) {
            if (d != nullptr && d->kind == decl_kind_t::func_decl && interner.view(d->name) == name)
                return d->type;
        }
        assert(false && "function not found");
        return nullptr;
    };

    target_spec_t arm{arch_t::aarch64};
    target_spec_t x64{arch_t::x86_64};

    // AAPCS64 checks.
    {
        abi_sig_t s3 = classify_func_sig(find_fn("f_s3"), arm, false);
        assert(s3.ret.kind == abi_kind_t::coerce && s3.ret.coerce_tys.size() == 1u
               && s3.ret.coerce_tys[0] == val_ty_t::i64);

        abi_sig_t s12 = classify_func_sig(find_fn("f_s12"), arm, false);
        assert(s12.ret.kind == abi_kind_t::coerce && s12.ret.coerce_tys.size() == 2u
               && s12.ret.coerce_tys[0] == val_ty_t::i64 && s12.ret.coerce_tys[1] == val_ty_t::i64);

        abi_sig_t s24 = classify_func_sig(find_fn("f_s24"), arm, false);
        assert(s24.ret.kind == abi_kind_t::sret);
        assert(s24.params[0].kind == abi_kind_t::indirect);

        abi_sig_t h2 = classify_func_sig(find_fn("f_hfa2f"), arm, false);
        assert(h2.ret.kind == abi_kind_t::coerce && h2.ret.coerce_tys.size() == 2u
               && h2.ret.coerce_tys[0] == val_ty_t::f32 && h2.ret.coerce_tys[1] == val_ty_t::f32);

        abi_sig_t h3 = classify_func_sig(find_fn("f_hfa3d"), arm, false);
        assert(h3.ret.kind == abi_kind_t::coerce && h3.ret.coerce_tys.size() == 3u
               && h3.ret.coerce_tys[0] == val_ty_t::f64);

        // 5 floats exceeds AAPCS64 HFA limit of 4 -> sret / indirect.
        abi_sig_t h5 = classify_func_sig(find_fn("f_hfa5f"), arm, false);
        assert(h5.ret.kind == abi_kind_t::sret);
        assert(h5.params[0].kind == abi_kind_t::indirect);
    }

    // System V AMD64 checks.
    {
        abi_sig_t s3 = classify_func_sig(find_fn("f_s3"), x64, true);
        assert(s3.ret.kind == abi_kind_t::coerce && s3.ret.coerce_tys.size() == 1u
               && s3.ret.coerce_tys[0] == val_ty_t::i32);

        abi_sig_t s12 = classify_func_sig(find_fn("f_s12"), x64, true);
        assert(s12.ret.kind == abi_kind_t::coerce && s12.ret.coerce_tys.size() == 2u
               && s12.ret.coerce_tys[0] == val_ty_t::i64 && s12.ret.coerce_tys[1] == val_ty_t::i32);

        abi_sig_t s16 = classify_func_sig(find_fn("f_s16"), x64, true);
        assert(s16.ret.kind == abi_kind_t::coerce && s16.ret.coerce_tys.size() == 2u
               && s16.ret.coerce_tys[0] == val_ty_t::i64 && s16.ret.coerce_tys[1] == val_ty_t::f64);

        abi_sig_t s24 = classify_func_sig(find_fn("f_s24"), x64, true);
        assert(s24.ret.kind == abi_kind_t::sret);
        assert(s24.params[0].kind == abi_kind_t::byval);

        // 3 doubles = 24B > 16B -> sret / byval on SysV AMD64.
        abi_sig_t h3 = classify_func_sig(find_fn("f_hfa3d"), x64, true);
        assert(h3.ret.kind == abi_kind_t::sret);
        assert(h3.params[0].kind == abi_kind_t::byval);

        abi_sig_t fv = classify_func_sig(find_fn("f_var"), x64, true);
        assert(fv.is_variadic && fv.fixed_params == 1u);
    }
}

void test_c_lowering_and_llvm_emit() {
    const char* src = R"C(
int add(int a, int b);
int add(int a, int b) {
    return a + b;
}
int main(void) {
    return add(19, 23);
}
)C";

    source_map_t  sm;
    diag_engine_t diag(sm, &std::cerr);
    interner_t    interner;
    file_id_t     fid = sm.add_buffer("smoke.c", src);

    pp_config_t cfg;
    cfg.cpp_mode = false;
    preprocessor_t       pp(sm, interner, diag, std::move(cfg));
    std::vector<token_t> toks = pp.preprocess_file(fid);
    assert(!diag.has_errors());

    tu_t       tu(false);
    undo_log_t undo;
    sema_t     sema(tu, interner, diag, undo);
    parser_t   parser(toks, sema);
    parser.parse_translation_unit();
    assert(!diag.has_errors());

    module_t mod = lower_tu(tu, interner, diag);
    assert(!diag.has_errors());
    assert(mod.funcs.size() == 2u); // forward decl merged cleanly, lowered once!

    std::string xir    = print_module(mod);
    auto        parsed = parse_module(xir);
    assert(parsed.has_value());
    assert(verify(*parsed).ok);

    std::string ll = backend::emit_llvm_ir(mod);
    assert(ll.find("define i32 @add(") != std::string::npos);
    assert(ll.find("define i32 @main()") != std::string::npos);
}

} // namespace

int main() {
    test_verify_valid_and_text_roundtrip();
    test_verify_biting_rejections();
    test_abi_classification();
    test_c_lowering_and_llvm_emit();

    std::cout << "test_ir: all checks passed\n";

    return 0;
}
