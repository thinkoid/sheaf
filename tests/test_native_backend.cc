#include <cassert>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

#include "xf/backend/native.hh"
#include "xf/ir/ir.hh"

namespace {

using namespace xf;
using namespace xf::ir;
using namespace xf::backend;

u16 read_u16(const std::vector<u8>& b, std::size_t off) {
    return static_cast<u16>(b[off]) | static_cast<u16>(b[off + 1u] << 8);
}

u32 read_u32(const std::vector<u8>& b, std::size_t off) {
    return static_cast<u32>(b[off])
         | (static_cast<u32>(b[off + 1u]) << 8)
         | (static_cast<u32>(b[off + 2u]) << 16)
         | (static_cast<u32>(b[off + 3u]) << 24);
}

u64 read_u64(const std::vector<u8>& b, std::size_t off) {
    return static_cast<u64>(read_u32(b, off)) | (static_cast<u64>(read_u32(b, off + 4u)) << 32);
}

void verify_elf_structure(const std::vector<u8>& elf, arch_t arch, bool expect_debug, bool expect_comdat) {
    assert(elf.size() >= 64u);
    assert(elf[0] == 0x7fu && elf[1] == 'E' && elf[2] == 'L' && elf[3] == 'F');
    assert(elf[4] == 2u); // ELFCLASS64
    assert(elf[5] == 1u); // ELFDATA2LSB
    assert(read_u16(elf, 16u) == 1u); // ET_REL
    assert(read_u16(elf, 18u) == (arch == arch_t::aarch64 ? 183u : 62u));

    u64 shoff    = read_u64(elf, 40u);
    u16 shentsz  = read_u16(elf, 58u);
    u16 shnum    = read_u16(elf, 60u);
    u16 shstrndx = read_u16(elf, 62u);
    assert(shentsz == 64u);
    assert(shnum > 4u);
    assert(shstrndx < shnum);
    assert(shoff + static_cast<u64>(shnum) * 64u <= elf.size());

    u64 shstr_off = read_u64(elf, static_cast<std::size_t>(shoff + static_cast<u64>(shstrndx) * 64u + 24u));

    bool has_text     = false;
    bool has_eh_frame = false;
    bool has_symtab   = false;
    bool has_group    = false;
    bool has_gnu_stk  = false;
    bool has_dbg_info = false;
    bool has_dbg_line = false;
    bool has_init_arr = false;

    for (u16 i = 0u; i < shnum; ++i) {
        std::size_t sh   = static_cast<std::size_t>(shoff + static_cast<u64>(i) * 64u);
        u32         noff = read_u32(elf, sh);
        u32         type = read_u32(elf, sh + 4u);
        const char* name = reinterpret_cast<const char*>(elf.data() + shstr_off + noff);
        std::string sn(name);

        if (sn == ".text")           has_text = true;
        if (sn == ".eh_frame")       has_eh_frame = true;
        if (sn == ".note.GNU-stack") has_gnu_stk = true;
        if (sn == ".debug_info")     has_dbg_info = true;
        if (sn == ".debug_line")     has_dbg_line = true;
        if (sn == ".init_array")     has_init_arr = true;
        if (type == 17u)             has_group = true; // SHT_GROUP
        if (type == 2u) {
            has_symtab = true;
            // Verify all STB_LOCAL symbols precede sh_info and all globals follow.
            u64 sym_off   = read_u64(elf, sh + 24u);
            u64 sym_size  = read_u64(elf, sh + 32u);
            u32 first_glb = read_u32(elf, sh + 44u);
            u32 nsyms     = static_cast<u32>(sym_size / 24u);
            assert(first_glb <= nsyms);
            for (u32 si = 0u; si < nsyms; ++si) {
                u8 bind = elf[static_cast<std::size_t>(sym_off + static_cast<u64>(si) * 24u + 4u)] >> 4;
                if (si < first_glb) assert(bind == 0u);
                else                assert(bind != 0u);
            }
        }
    }

    assert(has_text);
    assert(has_eh_frame);
    assert(has_symtab);
    assert(has_gnu_stk);
    assert(has_init_arr);
    if (expect_comdat) assert(has_group);
    if (expect_debug) {
        assert(has_dbg_info);
        assert(has_dbg_line);
    }
}

// Build a stress module exercising:
//  - 24 live variables across a call (spilling + callee-saved save/restore)
//  - phi swap cycle in a loop (a := b, b := a)
//  - COMDAT function & COMDAT global
//  - global constructor (.init_array)
module_t make_stress_module(arch_t arch) {
    module_t mod;
    mod.target.arch = arch;

    // External callee: i64 ext_ping(i64)
    func_t ext;
    ext.name           = "ext_ping";
    ext.is_declaration = true;
    ext.sig.ret.kind      = abi_kind_t::direct;
    ext.sig.ret.direct_ty = val_ty_t::i64;
    abi_arg_t p64;
    p64.kind      = abi_kind_t::direct;
    p64.direct_ty = val_ty_t::i64;
    ext.sig.params.push_back(p64);
    ext.sig.fixed_params = 1u;
    u32 ext_fid          = mod.add_func(std::move(ext));

    // COMDAT global.
    global_t cg;
    cg.name       = "comdat_val";
    cg.linkage    = linkage_t::linkonce_odr;
    cg.comdat     = "comdat_val";
    cg.align      = 8u;
    cg.byte_size  = 8u;
    cg.init_bytes = {1, 2, 3, 4, 5, 6, 7, 8};
    mod.add_global(std::move(cg));

    // High-pressure + phi-swap function in a COMDAT group.
    func_t fn;
    fn.name    = "pressure_and_swap";
    fn.linkage = linkage_t::linkonce_odr;
    fn.comdat  = "pressure_and_swap";
    fn.sig.ret.kind      = abi_kind_t::direct;
    fn.sig.ret.direct_ty = val_ty_t::i64;
    fn.sig.params.push_back(p64);
    fn.sig.params.push_back(p64);
    fn.sig.fixed_params = 2u;

    u32 b0 = fn.add_block("entry");
    u32 b1 = fn.add_block("loop");
    u32 b2 = fn.add_block("exit");

    inst_t pa; pa.op = op_t::param; pa.ty = val_ty_t::i64; pa.target_id = 0u;
    u32 va = fn.append_inst(b0, pa);
    inst_t pb; pb.op = op_t::param; pb.ty = val_ty_t::i64; pb.target_id = 1u;
    u32 vb = fn.append_inst(b0, pb);

    // Create 20 live values across ext_ping(va).
    std::vector<u32> live_vals;
    for (u64 k = 1u; k <= 20u; ++k) {
        inst_t c; c.op = op_t::const_int; c.ty = val_ty_t::i64; c.imm_u64 = k * 3u;
        u32 vc = fn.append_inst(b0, c);
        inst_t add; add.op = op_t::add; add.ty = val_ty_t::i64; add.ops.push_back(va); add.ops.push_back(vc);
        live_vals.push_back(fn.append_inst(b0, add));
    }

    inst_t call; call.op = op_t::call; call.ty = val_ty_t::i64; call.target_id = ext_fid; call.ops.push_back(va);
    u32 acc = fn.append_inst(b0, call);
    for (u32 v : live_vals) {
        inst_t add; add.op = op_t::add; add.ty = val_ty_t::i64; add.ops.push_back(acc); add.ops.push_back(v);
        acc = fn.append_inst(b0, add);
    }

    inst_t c0; c0.op = op_t::const_int; c0.ty = val_ty_t::i64; c0.imm_u64 = 0u;
    u32 v0 = fn.append_inst(b0, c0);
    inst_t c1; c1.op = op_t::const_int; c1.ty = val_ty_t::i64; c1.imm_u64 = 1u;
    u32 v1 = fn.append_inst(b0, c1);
    inst_t br0; br0.op = op_t::br; br0.bb_true = b1;
    fn.append_inst(b0, br0);

    // Loop with phi swap cycle (px := py, py := px).
    inst_t pi; pi.op = op_t::phi; pi.ty = val_ty_t::i64;
    u32 vi = fn.append_inst(b1, pi);
    inst_t px; px.op = op_t::phi; px.ty = val_ty_t::i64;
    u32 vx = fn.append_inst(b1, px);
    inst_t py; py.op = op_t::phi; py.ty = val_ty_t::i64;
    u32 vy = fn.append_inst(b1, py);

    inst_t ni; ni.op = op_t::add; ni.ty = val_ty_t::i64; ni.ops.push_back(vi); ni.ops.push_back(v1);
    u32 vni = fn.append_inst(b1, ni);
    inst_t cmp; cmp.op = op_t::icmp_slt; cmp.ty = val_ty_t::i1; cmp.ops.push_back(vni); cmp.ops.push_back(vb);
    u32 vcmp = fn.append_inst(b1, cmp);
    inst_t cbr; cbr.op = op_t::cond_br; cbr.bb_true = b1; cbr.bb_false = b2; cbr.ops.push_back(vcmp);
    fn.append_inst(b1, cbr);

    fn.insts[vi].phi_in = {{b0, v0}, {b1, vni}};
    fn.insts[vx].phi_in = {{b0, acc}, {b1, vy}};
    fn.insts[vy].phi_in = {{b0, vb}, {b1, vx}};

    inst_t sub; sub.op = op_t::sub; sub.ty = val_ty_t::i64; sub.ops.push_back(vx); sub.ops.push_back(vy);
    u32 vres = fn.append_inst(b2, sub);
    inst_t ret; ret.op = op_t::ret; ret.ops.push_back(vres);
    fn.append_inst(b2, ret);

    mod.add_func(std::move(fn));

    // Global ctor function.
    func_t ctor;
    ctor.name = "__xf_ctor";
    ctor.sig.ret.kind = abi_kind_t::ignore;
    u32 cb = ctor.add_block("entry");
    inst_t cret; cret.op = op_t::ret;
    ctor.append_inst(cb, cret);
    u32 cfid = mod.add_func(std::move(ctor));
    mod.global_ctors.push_back(cfid);

    verify_result_t vr = verify(mod);
    assert(vr.ok);
    return mod;
}

} // namespace

int main() {
    for (arch_t arch : {arch_t::aarch64, arch_t::x86_64}) {
        for (u32 opt : {0u, 1u, 2u}) {
            module_t         mod = make_stress_module(arch);
            native_options_t nopts;
            nopts.opt_level  = opt;
            nopts.debug_info = (opt == 2u);
            native_result_t  res = compile_native(mod, nopts);
            assert(res.ok);
            verify_elf_structure(res.elf_bytes, arch, opt == 2u, true);
        }

        // Also test -S textual asm emission path.
        module_t         mod = make_stress_module(arch);
        native_options_t nopts;
        nopts.opt_level = 2u;
        nopts.emit_asm  = true;
        native_result_t  res = compile_native(mod, nopts);
        assert(res.ok);
        assert(res.asm_text.find("pressure_and_swap:") != std::string::npos);
    }

    std::cout << "test_native_backend: OK\n";

    return 0;
}
