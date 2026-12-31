#include "native_common.hh"

#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstring>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/ir/abi.hh"

namespace xf::backend::detail {

namespace {

// x86-64 hardware GP register numbers.
inline constexpr u8 k_rax = 0u;
inline constexpr u8 k_rcx = 1u;
inline constexpr u8 k_rdx = 2u;
inline constexpr u8 k_rbx = 3u;
inline constexpr u8 k_rsp = 4u;
inline constexpr u8 k_rbp = 5u;
inline constexpr u8 k_rsi = 6u;
inline constexpr u8 k_rdi = 7u;
inline constexpr u8 k_r8  = 8u;
inline constexpr u8 k_r9  = 9u;
inline constexpr u8 k_r10 = 10u; // Reserved scratch GP 0
inline constexpr u8 k_r11 = 11u; // Reserved scratch GP 1
inline constexpr u8 k_r12 = 12u;
inline constexpr u8 k_r13 = 13u;
inline constexpr u8 k_r14 = 14u;
inline constexpr u8 k_r15 = 15u;

inline constexpr u8 k_xmm14 = 14u; // Reserved scratch FP 0
inline constexpr u8 k_xmm15 = 15u; // Reserved scratch FP 1

inline constexpr u8 k_gp_arg_regs[6] = {k_rdi, k_rsi, k_rdx, k_rcx, k_r8, k_r9};

// System V AMD64 DWARF register numbers for GP hardware regs 0..15.
constexpr u32 x64_dwarf_reg(u8 hw) noexcept {
    constexpr u32 tbl[16] = {
        0u,  // rax -> 0
        2u,  // rcx -> 2
        1u,  // rdx -> 1
        3u,  // rbx -> 3
        7u,  // rsp -> 7
        6u,  // rbp -> 6
        4u,  // rsi -> 4
        5u,  // rdi -> 5
        8u,  // r8  -> 8
        9u,  // r9  -> 9
        10u, // r10 -> 10
        11u, // r11 -> 11
        12u, // r12 -> 12
        13u, // r13 -> 13
        14u, // r14 -> 14
        15u, // r15 -> 15
    };
    return tbl[hw & 15u];
}

// x86-64 condition codes (low nibble of 0x70+cc / 0x0f 0x80+cc / 0x0f 0x90+cc).
enum x64_cc_t : u8 {
    xcc_o  = 0x0,
    xcc_no = 0x1,
    xcc_b  = 0x2, // unsigned <  (CF=1)
    xcc_ae = 0x3, // unsigned >= (CF=0)
    xcc_e  = 0x4, // == (ZF=1)
    xcc_ne = 0x5, // != (ZF=0)
    xcc_be = 0x6, // unsigned <= (CF=1 || ZF=1)
    xcc_a  = 0x7, // unsigned >  (CF=0 && ZF=0)
    xcc_s  = 0x8,
    xcc_ns = 0x9,
    xcc_p  = 0xa, // parity (NaN)
    xcc_np = 0xb, // not parity (ordered)
    xcc_l  = 0xc, // signed <
    xcc_ge = 0xd, // signed >=
    xcc_le = 0xe, // signed <=
    xcc_g  = 0xf, // signed >
};

u32 round_up_x64(u32 v, u32 a) noexcept {
    return (v + a - 1u) & ~(a - 1u);
}

struct x64_param_loc_t {
    enum class kind_t : u8 {
        none = 0,
        gp_reg,
        fp_reg,
        gp_pair,    // i128 in 2 GP regs
        coerce_reg, // 1..2 eightbytes in GP/XMM regs -> spilled into local slot
        stack,      // scalar/i128/byval/coerce on caller stack
    };

    kind_t          kind       = kind_t::none;
    u8              reg0       = 0u;
    u8              reg1       = 0u;
    u8              eb_count   = 0u;
    bool            eb_fp[2]   = {false, false};
    val_ty_t        eb_ty[2]   = {val_ty_t::i64, val_ty_t::i64};
    val_ty_t        elem_ty    = val_ty_t::i64;
    u32             stack_off  = 0u;
    u32             local_slot = 0u;
    u32             byte_size  = 0u;
};

struct x64_abi_layout_t {
    std::vector<x64_param_loc_t> params;
    u32                          gp_used  = 0u;
    u32                          sse_used = 0u;
    u32                          stk_used = 0u;
    bool                         has_sret = false;
};

x64_abi_layout_t layout_x64_sig(const abi_sig_t& sig, const std::vector<val_ty_t>* vararg_tys = nullptr) {
    x64_abi_layout_t l;
    u32              gp  = 0u;
    u32              sse = 0u;
    u32              stk = 0u;

    if (sig.ret.kind == abi_kind_t::sret) {
        l.has_sret = true;
        x64_param_loc_t sr;
        sr.kind      = x64_param_loc_t::kind_t::gp_reg;
        sr.reg0      = k_gp_arg_regs[gp++]; // rdi
        sr.elem_ty   = val_ty_t::ptr;
        sr.byte_size = 8u;
        l.params.push_back(sr);
    }

    auto assign_direct = [&](val_ty_t vt) -> x64_param_loc_t {
        x64_param_loc_t pl;
        pl.elem_ty   = vt;
        pl.byte_size = val_ty_bytes(vt);
        if (vt == val_ty_t::i128) {
            if (gp + 2u <= 6u) {
                pl.kind = x64_param_loc_t::kind_t::gp_pair;
                pl.reg0 = k_gp_arg_regs[gp++];
                pl.reg1 = k_gp_arg_regs[gp++];
            } else {
                stk          = round_up_x64(stk, 16u);
                pl.kind      = x64_param_loc_t::kind_t::stack;
                pl.stack_off = stk;
                stk += 16u;
            }
        } else if (is_float_ty(vt)) {
            if (sse < 8u) {
                pl.kind = x64_param_loc_t::kind_t::fp_reg;
                pl.reg0 = static_cast<u8>(sse++);
            } else {
                pl.kind      = x64_param_loc_t::kind_t::stack;
                pl.stack_off = stk;
                stk += 8u;
            }
        } else {
            if (gp < 6u) {
                pl.kind = x64_param_loc_t::kind_t::gp_reg;
                pl.reg0 = k_gp_arg_regs[gp++];
            } else {
                pl.kind      = x64_param_loc_t::kind_t::stack;
                pl.stack_off = stk;
                stk += 8u;
            }
        }
        return pl;
    };

    for (const abi_arg_t& pa : sig.params) {
        if (pa.kind == abi_kind_t::ignore)
            continue;
        if (pa.kind == abi_kind_t::direct) {
            l.params.push_back(assign_direct(pa.direct_ty));
        } else if (pa.kind == abi_kind_t::indirect) {
            l.params.push_back(assign_direct(val_ty_t::ptr));
        } else if (pa.kind == abi_kind_t::byval) {
            x64_param_loc_t pl;
            u32             aln = std::max<u32>(8u, pa.align);
            stk                 = round_up_x64(stk, aln);
            pl.kind             = x64_param_loc_t::kind_t::stack;
            pl.stack_off        = stk;
            pl.byte_size        = pa.size;
            stk += round_up_x64(pa.size, 8u);
            l.params.push_back(pl);
        } else if (pa.kind == abi_kind_t::coerce) {
            u32 need_gp  = 0u;
            u32 need_sse = 0u;
            for (val_ty_t ct : pa.coerce_tys) {
                if (is_float_ty(ct)) ++need_sse;
                else                 ++need_gp;
            }
            x64_param_loc_t pl;
            pl.byte_size = std::max(pa.size, coerce_byte_size(pa));
            pl.eb_count  = static_cast<u8>(std::min<std::size_t>(2u, pa.coerce_tys.size()));
            if (gp + need_gp <= 6u && sse + need_sse <= 8u && pl.eb_count > 0u) {
                pl.kind = x64_param_loc_t::kind_t::coerce_reg;
                for (u8 k = 0u; k < pl.eb_count; ++k) {
                    val_ty_t ct  = pa.coerce_tys[k];
                    pl.eb_ty[k]  = ct;
                    pl.eb_fp[k]  = is_float_ty(ct);
                    u8 assigned  = pl.eb_fp[k] ? static_cast<u8>(sse++) : k_gp_arg_regs[gp++];
                    if (k == 0u) pl.reg0 = assigned;
                    else         pl.reg1 = assigned;
                }
            } else {
                u32 aln      = std::max<u32>(8u, pa.align);
                stk          = round_up_x64(stk, aln);
                pl.kind      = x64_param_loc_t::kind_t::stack;
                pl.stack_off = stk;
                stk += round_up_x64(pa.size, 8u);
            }
            l.params.push_back(pl);
        }
    }

    l.gp_used  = gp;
    l.sse_used = sse;
    l.stk_used = stk;

    if (vararg_tys != nullptr) {
        for (val_ty_t vt : *vararg_tys)
            l.params.push_back(assign_direct(vt));
        l.sse_used = sse;
        l.stk_used = stk;
    }

    return l;
}

class x64_emitter_t {
public:
    x64_emitter_t(const module_t& mod, const func_t& fn, u32 opt_level, bool emit_asm)
        : m_mod(mod), m_fn(fn), m_opt_level(opt_level), m_emit_asm(emit_asm) {}

    compiled_func_t run() {
        m_out.func_id       = m_fn.id;
        m_out.eh_type_table = build_eh_type_table(m_fn);

        // 1. Linear-scan register allocation.
        reg_bank_config_t cfg;
        cfg.gp_caller     = {k_rax, k_rcx, k_rdx, k_rsi, k_rdi, k_r8, k_r9};
        cfg.gp_callee     = {k_rbx, k_r12, k_r13, k_r14, k_r15};
        cfg.fp_caller     = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13};
        cfg.fp_callee     = {};
        cfg.gp_ret0       = k_rax;
        cfg.fp_ret0       = 0u;
        cfg.eh_exn_reg    = k_rax;
        cfg.eh_sel_reg    = k_rdx;
        cfg.gp_param_regs = {k_rdi, k_rsi, k_rdx, k_rcx, k_r8, k_r9};
        cfg.fp_param_regs = {0, 1, 2, 3, 4, 5, 6, 7};
        cfg.sret_uses_gp0 = true;

        m_ra = run_linear_scan(m_fn, cfg, m_opt_level > 0u);

        // 2. Plan stack frame relative to rbp (CFA = rbp + 16).
        plan_frame();

        // 3. Emit prologue + CFI + incoming parameter marshaling.
        emit_prologue();

        // 4. Emit basic blocks in RPO order.
        m_block_offsets.assign(m_fn.blocks.size(), invalid_id);
        for (std::size_t idx = 0u; idx < m_ra.block_order.size(); ++idx) {
            u32 b      = m_ra.block_order[idx];
            u32 next_b = (idx + 1u < m_ra.block_order.size()) ? m_ra.block_order[idx + 1u] : invalid_id;
            emit_block(b, next_b);
        }

        // 5. Patch relative jumps and EH call-site landingpads.
        patch_branches();

        if (m_emit_asm)
            m_out.asm_text = format_asm_dump();

        return std::move(m_out);
    }

private:
    // -----------------------------------------------------------------------
    // Low-level x86-64 machine code encoders
    // -----------------------------------------------------------------------

    u32 cur_off() const noexcept { return static_cast<u32>(m_out.code.size()); }

    void eb(u8 b) { m_out.code.push_back(b); }

    void ew(u16 w) {
        eb(static_cast<u8>(w & 0xffu));
        eb(static_cast<u8>((w >> 8) & 0xffu));
    }

    void ed(u32 d) {
        eb(static_cast<u8>(d & 0xffu));
        eb(static_cast<u8>((d >> 8) & 0xffu));
        eb(static_cast<u8>((d >> 16) & 0xffu));
        eb(static_cast<u8>((d >> 24) & 0xffu));
    }

    void eq(u64 q) {
        ed(static_cast<u32>(q & 0xffffffffu));
        ed(static_cast<u32>(q >> 32));
    }

    void patch32(u32 off, u32 d) {
        m_out.code[off + 0u] = static_cast<u8>(d & 0xffu);
        m_out.code[off + 1u] = static_cast<u8>((d >> 8) & 0xffu);
        m_out.code[off + 2u] = static_cast<u8>((d >> 16) & 0xffu);
        m_out.code[off + 3u] = static_cast<u8>((d >> 24) & 0xffu);
    }

    void rex(bool w, u8 r, u8 x, u8 b, bool force = false) {
        u8 v = 0x40u | (w ? 8u : 0u) | ((r >> 3) ? 4u : 0u) | ((x >> 3) ? 2u : 0u) | ((b >> 3) ? 1u : 0u);
        if (force || v != 0x40u)
            eb(v);
    }

    void modrm_rr(u8 reg, u8 rm) {
        eb(static_cast<u8>(0xc0u | ((reg & 7u) << 3) | (rm & 7u)));
    }

    void modrm_mem(u8 reg, u8 base, i32 disp) {
        u8 b3 = base & 7u;
        u8 r3 = reg & 7u;
        if (disp == 0 && b3 != 5u) {
            eb(static_cast<u8>((r3 << 3) | b3));
            if (b3 == 4u) eb(0x24u); // SIB for rsp/r12
        } else if (disp >= -128 && disp <= 127) {
            eb(static_cast<u8>(0x40u | (r3 << 3) | b3));
            if (b3 == 4u) eb(0x24u);
            eb(static_cast<u8>(static_cast<i8>(disp)));
        } else {
            eb(static_cast<u8>(0x80u | (r3 << 3) | b3));
            if (b3 == 4u) eb(0x24u);
            ed(static_cast<u32>(disp));
        }
    }

    void e_push(u8 r) {
        if (r >= 8u) eb(0x41u);
        eb(static_cast<u8>(0x50u + (r & 7u)));
    }

    void e_pop(u8 r) {
        if (r >= 8u) eb(0x41u);
        eb(static_cast<u8>(0x58u + (r & 7u)));
    }

    void e_ret() { eb(0xc3u); }
    void e_ud2() { eb(0x0fu); eb(0x0bu); }
    void e_mfence() { eb(0x0fu); eb(0xaeu); eb(0xf0u); }

    void e_mov_rr(u8 dst, u8 src, bool is64 = true) {
        if (is64 && dst == src) return;
        rex(is64, src, 0u, dst);
        eb(0x89u);
        modrm_rr(src, dst);
    }

    void e_mov_imm64(u8 dst, u64 imm) {
        if (imm == 0u) {
            // xor dst32, dst32 (zero-extends to 64-bit).
            rex(false, dst, 0u, dst);
            eb(0x31u);
            modrm_rr(dst, dst);
            return;
        }
        if (imm <= 0xffffffffull) {
            // mov dst32, imm32 (zero-extends to 64-bit).
            if (dst >= 8u) eb(0x41u);
            eb(static_cast<u8>(0xb8u + (dst & 7u)));
            ed(static_cast<u32>(imm));
            return;
        }
        i64 simm = static_cast<i64>(imm);
        if (simm >= -2147483648LL && simm <= 2147483647LL) {
            // mov dst64, sign-extended imm32.
            rex(true, 0u, 0u, dst);
            eb(0xc7u);
            modrm_rr(0u, dst);
            ed(static_cast<u32>(static_cast<i32>(simm)));
            return;
        }
        // movabs dst64, imm64.
        rex(true, 0u, 0u, dst);
        eb(static_cast<u8>(0xb8u + (dst & 7u)));
        eq(imm);
    }

    void e_lea_mem(u8 dst, u8 base, i32 disp) {
        rex(true, dst, 0u, base);
        eb(0x8du);
        modrm_mem(dst, base, disp);
    }

    void e_add_imm32(u8 dst, i32 imm, bool is64 = true) {
        if (imm == 0) return;
        rex(is64, 0u, 0u, dst);
        if (imm >= -128 && imm <= 127) {
            eb(0x83u);
            modrm_rr(0u, dst);
            eb(static_cast<u8>(static_cast<i8>(imm)));
        } else {
            eb(0x81u);
            modrm_rr(0u, dst);
            ed(static_cast<u32>(imm));
        }
    }

    void e_sub_imm32(u8 dst, i32 imm, bool is64 = true) {
        if (imm == 0) return;
        rex(is64, 0u, 0u, dst);
        if (imm >= -128 && imm <= 127) {
            eb(0x83u);
            modrm_rr(5u, dst);
            eb(static_cast<u8>(static_cast<i8>(imm)));
        } else {
            eb(0x81u);
            modrm_rr(5u, dst);
            ed(static_cast<u32>(imm));
        }
    }

    // Two-address ALU op: op dst, src (opcode = 0x01 add, 0x29 sub, 0x21 and, 0x09 or, 0x31 xor, 0x39 cmp, 0x11 adc, 0x19 sbb).
    void e_alu_rr(u8 opcode, u8 dst, u8 src, bool is64 = true) {
        rex(is64, src, 0u, dst);
        eb(opcode);
        modrm_rr(src, dst);
    }

    void e_imul_rr(u8 dst, u8 src, bool is64 = true) {
        rex(is64, dst, 0u, src);
        eb(0x0fu);
        eb(0xafu);
        modrm_rr(dst, src);
    }

    void e_shift_cl(u8 ext, u8 dst, bool is64 = true) {
        rex(is64, 0u, 0u, dst);
        eb(0xd3u);
        modrm_rr(ext, dst); // 4=shl, 5=shr, 7=sar
    }

    void e_shift_imm(u8 ext, u8 dst, u8 imm8, bool is64 = true) {
        rex(is64, 0u, 0u, dst);
        eb(0xc1u);
        modrm_rr(ext, dst);
        eb(imm8);
    }

    void e_test_bit0(u8 r) {
        rex(false, 0u, 0u, r, r >= 4u);
        eb(0xf6u);
        modrm_rr(0u, r);
        eb(0x01u);
    }

    void e_and_bit0(u8 dst) {
        rex(false, 0u, 0u, dst);
        eb(0x83u);
        modrm_rr(4u, dst);
        eb(0x01u);
    }

    void e_movzx_b(u8 dst, u8 src) {
        rex(false, dst, 0u, src, src >= 4u);
        eb(0x0fu);
        eb(0xb6u);
        modrm_rr(dst, src);
    }

    void e_movzx_w(u8 dst, u8 src) {
        rex(false, dst, 0u, src);
        eb(0x0fu);
        eb(0xb7u);
        modrm_rr(dst, src);
    }

    void e_movsx_b(u8 dst, u8 src, bool is64 = true) {
        rex(is64, dst, 0u, src, src >= 4u);
        eb(0x0fu);
        eb(0xbeu);
        modrm_rr(dst, src);
    }

    void e_movsx_w(u8 dst, u8 src, bool is64 = true) {
        rex(is64, dst, 0u, src);
        eb(0x0fu);
        eb(0xbfu);
        modrm_rr(dst, src);
    }

    void e_movsxd(u8 dst, u8 src) {
        rex(true, dst, 0u, src);
        eb(0x63u);
        modrm_rr(dst, src);
    }

    void e_setcc(x64_cc_t cc, u8 dst) {
        rex(false, 0u, 0u, dst, dst >= 4u);
        eb(0x0fu);
        eb(static_cast<u8>(0x90u + static_cast<u8>(cc)));
        modrm_rr(0u, dst);
        e_movzx_b(dst, dst);
    }

    void e_xchg_rr(u8 a, u8 b) {
        rex(true, a, 0u, b);
        eb(0x87u);
        modrm_rr(a, b);
    }

    void e_ldr_gp(u8 dst, u8 base, i32 disp, u32 bytes) {
        if (bytes == 1u) {
            rex(false, dst, 0u, base);
            eb(0x0fu);
            eb(0xb6u);
            modrm_mem(dst, base, disp);
        } else if (bytes == 2u) {
            rex(false, dst, 0u, base);
            eb(0x0fu);
            eb(0xb7u);
            modrm_mem(dst, base, disp);
        } else if (bytes == 4u) {
            rex(false, dst, 0u, base);
            eb(0x8bu);
            modrm_mem(dst, base, disp);
        } else {
            rex(true, dst, 0u, base);
            eb(0x8bu);
            modrm_mem(dst, base, disp);
        }
    }

    void e_str_gp(u8 src, u8 base, i32 disp, u32 bytes) {
        if (bytes == 1u) {
            rex(false, src, 0u, base, src >= 4u);
            eb(0x88u);
            modrm_mem(src, base, disp);
        } else if (bytes == 2u) {
            eb(0x66u);
            rex(false, src, 0u, base);
            eb(0x89u);
            modrm_mem(src, base, disp);
        } else if (bytes == 4u) {
            rex(false, src, 0u, base);
            eb(0x89u);
            modrm_mem(src, base, disp);
        } else {
            rex(true, src, 0u, base);
            eb(0x89u);
            modrm_mem(src, base, disp);
        }
    }

    // SSE2 scalar FP encoders (movss/movsd/addss/addsd/etc.).
    void e_mov_xmm_rr(u8 dst, u8 src, bool is_d) {
        if (dst == src) return;
        eb(is_d ? 0xf2u : 0xf3u);
        rex(false, dst, 0u, src);
        eb(0x0fu);
        eb(0x10u);
        modrm_rr(dst, src);
    }

    void e_ldr_xmm(u8 dst, u8 base, i32 disp, u32 bytes) {
        if (bytes == 16u) {
            rex(false, dst, 0u, base);
            eb(0x0fu);
            eb(0x10u); // movups
            modrm_mem(dst, base, disp);
            return;
        }
        eb(bytes == 8u ? 0xf2u : 0xf3u);
        rex(false, dst, 0u, base);
        eb(0x0fu);
        eb(0x10u);
        modrm_mem(dst, base, disp);
    }

    void e_str_xmm(u8 src, u8 base, i32 disp, u32 bytes) {
        if (bytes == 16u) {
            rex(false, src, 0u, base);
            eb(0x0fu);
            eb(0x11u); // movups
            modrm_mem(src, base, disp);
            return;
        }
        eb(bytes == 8u ? 0xf2u : 0xf3u);
        rex(false, src, 0u, base);
        eb(0x0fu);
        eb(0x11u);
        modrm_mem(src, base, disp);
    }

    void e_sse_bin(u8 op, u8 dst, u8 src, bool is_d) {
        eb(is_d ? 0xf2u : 0xf3u);
        rex(false, dst, 0u, src);
        eb(0x0fu);
        eb(op); // 0x58 add, 0x5c sub, 0x59 mul, 0x5e div
        modrm_rr(dst, src);
    }

    void e_ucomis(u8 lhs, u8 rhs, bool is_d) {
        if (is_d) eb(0x66u);
        rex(false, lhs, 0u, rhs);
        eb(0x0fu);
        eb(0x2eu);
        modrm_rr(lhs, rhs);
    }

    void e_mov_gp_to_xmm(u8 xd, u8 gs, bool is64) {
        eb(0x66u);
        rex(is64, xd, 0u, gs);
        eb(0x0fu);
        eb(0x6eu);
        modrm_rr(xd, gs);
    }

    void e_mov_xmm_to_gp(u8 gd, u8 xs, bool is64) {
        eb(0x66u);
        rex(is64, xs, 0u, gd);
        eb(0x0fu);
        eb(0x7eu);
        modrm_rr(xs, gd);
    }

    void e_cvtss2sd(u8 dst, u8 src) {
        eb(0xf3u); rex(false, dst, 0u, src); eb(0x0fu); eb(0x5au); modrm_rr(dst, src);
    }
    void e_cvtsd2ss(u8 dst, u8 src) {
        eb(0xf2u); rex(false, dst, 0u, src); eb(0x0fu); eb(0x5au); modrm_rr(dst, src);
    }
    void e_cvtsi2s(u8 xd, u8 gs, bool src64, bool dst_d) {
        eb(dst_d ? 0xf2u : 0xf3u);
        rex(src64, xd, 0u, gs);
        eb(0x0fu);
        eb(0x2au);
        modrm_rr(xd, gs);
    }
    void e_cvtts2si(u8 gd, u8 xs, bool dst64, bool src_d) {
        eb(src_d ? 0xf2u : 0xf3u);
        rex(dst64, gd, 0u, xs);
        eb(0x0fu);
        eb(0x2cu);
        modrm_rr(gd, xs);
    }

    void e_call_sym(sym_ref_kind_t sk, u32 sid, const std::string& ext_name = "") {
        eb(0xe8u);
        obj_reloc_t r;
        r.offset   = cur_off();
        r.kind     = reloc_kind_t::x64_plt32;
        r.sym_kind = sk;
        r.sym_id   = sid;
        r.ext_name = ext_name;
        r.addend   = -4;
        m_out.relocs.push_back(std::move(r));
        ed(0u);
    }

    void e_jmp_sym(sym_ref_kind_t sk, u32 sid, const std::string& ext_name = "") {
        eb(0xe9u);
        obj_reloc_t r;
        r.offset   = cur_off();
        r.kind     = reloc_kind_t::x64_plt32;
        r.sym_kind = sk;
        r.sym_id   = sid;
        r.ext_name = ext_name;
        r.addend   = -4;
        m_out.relocs.push_back(std::move(r));
        ed(0u);
    }

    void e_call_reg(u8 r) {
        if (r >= 8u) eb(0x41u);
        eb(0xffu);
        modrm_rr(2u, r);
    }

    void e_load_tls_addr(u8 dst, u32 gid) {
        // mov %fs:0, %dst
        eb(0x64u);
        rex(true, dst, 0u, 0u);
        eb(0x8bu);
        eb(static_cast<u8>(((dst & 7u) << 3) | 4u)); // mod=00, rm=4 (SIB)
        eb(0x25u);                                   // disp32 absolute
        ed(0u);

        // lea sym@tpoff(%dst), %dst
        rex(true, dst, 0u, dst);
        eb(0x8du);
        eb(static_cast<u8>(0x80u | ((dst & 7u) << 3) | (dst & 7u))); // mod=10 (disp32)
        if ((dst & 7u) == 4u)
            eb(0x24u); // SIB for rsp/r12 base
        obj_reloc_t r;
        r.offset   = cur_off();
        r.kind     = reloc_kind_t::x64_tpoff32;
        r.sym_kind = sym_ref_kind_t::global;
        r.sym_id   = gid;
        r.addend   = 0;
        m_out.relocs.push_back(std::move(r));
        ed(0u);
    }

    void e_load_sym_addr(u8 dst, sym_ref_kind_t sk, u32 sid, bool use_got, const std::string& ext = "") {
        rex(true, dst, 0u, 0u);
        eb(use_got ? 0x8bu : 0x8du); // mov dst, [rip+got] vs lea dst, [rip+sym]
        eb(static_cast<u8>(((dst & 7u) << 3) | 5u)); // mod=00, rm=5 (RIP-relative)
        obj_reloc_t r;
        r.offset   = cur_off();
        r.kind     = use_got ? reloc_kind_t::x64_gotpcrel : reloc_kind_t::x64_pc32;
        r.sym_kind = sk;
        r.sym_id   = sid;
        r.ext_name = ext;
        r.addend   = -4;
        m_out.relocs.push_back(std::move(r));
        ed(0u);
    }

    struct branch_fixup_t {
        u32 off       = 0u;
        u32 target_bb = 0u;
    };

    void e_jmp_block(u32 target_bb) {
        eb(0xe9u);
        m_fixups.push_back(branch_fixup_t{cur_off(), target_bb});
        ed(0u);
    }

    void e_jcc_block(x64_cc_t cc, u32 target_bb) {
        eb(0x0fu);
        eb(static_cast<u8>(0x80u + static_cast<u8>(cc)));
        m_fixups.push_back(branch_fixup_t{cur_off(), target_bb});
        ed(0u);
    }

    // -----------------------------------------------------------------------
    // Frame planning & prologue/epilogue
    // -----------------------------------------------------------------------

    bool is_tail_callable(const block_t& b, std::size_t idx) const noexcept {
        if (m_has_alloca || m_has_coerce_param || m_fn.sig.is_variadic || idx + 2u != b.insts.size())
            return false;
        u32           call_iid = b.insts[idx];
        const inst_t& cur      = m_fn.insts[call_iid];
        const inst_t& nxt      = m_fn.insts[b.insts[idx + 1u]];
        if (cur.op != op_t::call || cur.target_id == invalid_id || nxt.op != op_t::ret)
            return false;
        const abi_sig_t& csig = cur.sig_id != invalid_id ? m_mod.sigs[cur.sig_id] : m_mod.funcs[cur.target_id].sig;
        if (csig.is_variadic)
            return false;

        const abi_arg_t& mret = m_fn.sig.ret;
        const abi_arg_t& cret = csig.ret;
        if (mret.kind == abi_kind_t::ignore) {
            if (cret.kind != abi_kind_t::ignore || nxt.op_count() != 0u)
                return false;
        } else if (mret.kind == abi_kind_t::direct) {
            if (cret.kind != abi_kind_t::direct || mret.direct_ty != cret.direct_ty
                || mret.direct_ty == val_ty_t::i128 || mret.zext || mret.sext || cret.zext || cret.sext
                || nxt.op_count() != 1u || m_fn.inst_op(nxt, 0) != call_iid) {
                return false;
            }
        } else {
            return false;
        }

        u32 gp   = 0u;
        u32 sse  = 0u;
        u32 narg = 0u;
        for (const abi_arg_t& pa : csig.params) {
            if (pa.kind == abi_kind_t::ignore)
                continue;
            if (pa.kind == abi_kind_t::direct) {
                if (pa.direct_ty == val_ty_t::i128)
                    return false;
                if (is_float_ty(pa.direct_ty)) {
                    if (sse >= 8u) return false;
                    ++sse;
                } else {
                    if (gp >= 6u) return false;
                    ++gp;
                }
            } else if (pa.kind == abi_kind_t::indirect) {
                if (gp >= 6u) return false;
                ++gp;
            } else {
                return false;
            }
            ++narg;
        }
        return narg == cur.op_count();
    }

    void plan_frame() {
        m_abi_layout = layout_x64_sig(m_fn.sig);

        for (u8 r : {k_rbx, k_r12, k_r13, k_r14, k_r15}) {
            if ((m_ra.used_callee_gp_mask & (1u << r)) != 0u)
                m_saved_gp.push_back(r);
        }

        m_has_alloca       = false;
        m_has_coerce_param = false;
        for (const x64_param_loc_t& pl : m_abi_layout.params) {
            if (pl.kind == x64_param_loc_t::kind_t::coerce_reg)
                m_has_coerce_param = true;
        }
        for (const block_t& b : m_fn.blocks) {
            for (u32 iid : b.insts) {
                if (m_fn.insts[iid].op == op_t::alloca_op) {
                    m_has_alloca = true;
                    break;
                }
            }
            if (m_has_alloca)
                break;
        }

        bool has_call     = false;
        bool has_phi      = false;
        bool has_va       = false;
        bool need_abi_tmp = false;
        for (const block_t& b : m_fn.blocks) {
            for (std::size_t idx = 0u; idx < b.insts.size(); ++idx) {
                u32           iid = b.insts[idx];
                const inst_t& ins = m_fn.insts[iid];
                if (ins.op == op_t::phi)
                    has_phi = true;
                if (ins.op == op_t::va_start || ins.op == op_t::va_copy)
                    has_va = true;
                if (ins.op == op_t::sdiv || ins.op == op_t::udiv
                    || ins.op == op_t::srem || ins.op == op_t::urem
                    || ins.op == op_t::atomic_rmw || ins.op == op_t::atomic_cas) {
                    need_abi_tmp = true;
                }
                if (ins.ty == val_ty_t::i128
                    || (ins.op_count() != 0u && m_fn.insts[m_fn.inst_op(ins, 0)].ty == val_ty_t::i128)) {
                    need_abi_tmp = true;
                    if (ins.op == op_t::sdiv || ins.op == op_t::udiv
                        || ins.op == op_t::srem || ins.op == op_t::urem) {
                        has_call = true;
                    }
                }
                auto call_needs_abi_tmp = [&](const inst_t& cins) -> bool {
                    if (cins.target_id == invalid_id)
                        return true;
                    const abi_sig_t& csig = cins.sig_id != invalid_id
                                                ? m_mod.sigs[cins.sig_id]
                                                : m_mod.funcs[cins.target_id].sig;
                    if (csig.ret.kind == abi_kind_t::coerce)
                        return true;
                    for (const abi_arg_t& pa : csig.params) {
                        if (pa.kind == abi_kind_t::coerce)
                            return true;
                    }
                    return false;
                };
                if (ins.op == op_t::call) {
                    if (!is_tail_callable(b, idx)) {
                        has_call = true;
                        if (call_needs_abi_tmp(ins))
                            need_abi_tmp = true;
                    }
                } else if (ins.op == op_t::invoke) {
                    has_call = true;
                    if (call_needs_abi_tmp(ins))
                        need_abi_tmp = true;
                } else if (ins.op == op_t::resume) {
                    has_call = true;
                } else if (ins.op == op_t::memcpy_op || ins.op == op_t::memset_op) {
                    has_call     = true;
                    need_abi_tmp = true;
                }
            }
        }
        if (has_phi && m_ra.spill_bytes > 0u)
            need_abi_tmp = true;

        u32 neg_cur = 0u;
        auto alloc_neg = [&](u32 bytes, u32 align) -> i32 {
            neg_cur = round_up_x64(neg_cur + bytes, align);
            return -static_cast<i32>(neg_cur);
        };

        for (u8 r : m_saved_gp) {
            m_saved_gp_off.push_back(alloc_neg(8u, 8u));
            (void)r;
        }

        if (m_abi_layout.has_sret)
            m_sret_save_off = alloc_neg(8u, 8u);

        if (m_fn.sig.is_variadic) {
            neg_cur       = round_up_x64(neg_cur, 16u);
            m_va_rsa_base = alloc_neg(176u, 16u); // 6*8 GP + 8*16 XMM
        }

        for (x64_param_loc_t& pl : m_abi_layout.params) {
            if (pl.kind == x64_param_loc_t::kind_t::coerce_reg) {
                u32 sz        = round_up_x64(std::max<u32>(8u, pl.byte_size), 8u);
                i32 off       = alloc_neg(sz, 16u);
                pl.local_slot = static_cast<u32>(-off);
            }
        }

        m_alloca_rbp_off.assign(m_fn.insts.size(), 0);
        for (const block_t& b : m_fn.blocks) {
            for (u32 iid : b.insts) {
                const inst_t& ins = m_fn.insts[iid];
                if (ins.op == op_t::alloca_op) {
                    u32 sz  = std::max<u32>(1u, static_cast<u32>(ins.imm_u64()));
                    u32 aln = std::max<u32>(8u, std::min<u32>(64u, ins.align));
                    if (aln < 16u && sz >= 16u) aln = 16u;
                    m_alloca_rbp_off[iid] = alloc_neg(round_up_x64(sz, 8u), aln);
                }
            }
        }

        if (m_ra.spill_bytes > 0u)
            m_spill_rbp_base = alloc_neg(m_ra.spill_bytes, 16u);

        if (need_abi_tmp)
            m_abi_tmp_rbp_off = alloc_neg(192u, 16u);

        // Max outgoing stack arg space (excluding tail calls).
        m_out_args_size = 0u;
        for (const block_t& b : m_fn.blocks) {
            for (std::size_t idx = 0u; idx < b.insts.size(); ++idx) {
                u32           iid = b.insts[idx];
                const inst_t& ins = m_fn.insts[iid];
                if (ins.op == op_t::call && is_tail_callable(b, idx))
                    continue;
                if (ins.op == op_t::call || ins.op == op_t::invoke) {
                    const abi_sig_t& csig = ins.sig_id != invalid_id
                                                ? m_mod.sigs[ins.sig_id]
                                                : m_mod.funcs[ins.target_id].sig;
                    std::size_t      aoff = (ins.target_id == invalid_id) ? 1u : 0u;
                    if (csig.ret.kind == abi_kind_t::sret || csig.ret.kind == abi_kind_t::coerce)
                        ++aoff;
                    std::size_t fixed_n = 0u;
                    for (const abi_arg_t& pa : csig.params) {
                        if (pa.kind != abi_kind_t::ignore)
                            ++fixed_n;
                    }
                    std::vector<val_ty_t> vts;
                    for (std::size_t k = aoff + fixed_n; k < ins.op_count(); ++k)
                        vts.push_back(m_fn.insts[m_fn.inst_op(ins, k)].ty);
                    x64_abi_layout_t cl = layout_x64_sig(csig, &vts);
                    m_out_args_size     = std::max(m_out_args_size, round_up_x64(cl.stk_used, 16u));
                }
            }
        }

        m_is_frameless = !has_call && !m_has_alloca && !need_abi_tmp && !has_va
                      && m_ra.spill_bytes == 0u && m_saved_gp.empty()
                      && !m_abi_layout.has_sret && !m_fn.sig.is_variadic
                      && !m_has_coerce_param && m_abi_layout.stk_used == 0u
                      && m_out_args_size == 0u;

        m_frame_below_rbp = m_is_frameless ? 0u : round_up_x64(neg_cur + m_out_args_size, 16u);
    }

    void emit_prologue() {
        if (!m_is_frameless) {
            e_push(k_rbp);
            u32 p1 = cur_off();
            m_out.cfi.push_back(cfi_event_t{p1, cfi_op_t::def_cfa_offset, 0u, 16});
            m_out.cfi.push_back(cfi_event_t{p1, cfi_op_t::offset_reg, x64_dwarf_reg(k_rbp), -16});

            e_mov_rr(k_rbp, k_rsp, true);
            m_out.cfi.push_back(cfi_event_t{cur_off(), cfi_op_t::def_cfa_register, x64_dwarf_reg(k_rbp), 0});

            if (m_frame_below_rbp > 0u)
                e_sub_imm32(k_rsp, static_cast<i32>(m_frame_below_rbp), true);

            for (std::size_t i = 0u; i < m_saved_gp.size(); ++i) {
                e_str_gp(m_saved_gp[i], k_rbp, m_saved_gp_off[i], 8u);
                m_out.cfi.push_back(cfi_event_t{cur_off(), cfi_op_t::offset_reg,
                                                x64_dwarf_reg(m_saved_gp[i]),
                                                m_saved_gp_off[i] - 16});
            }

            if (m_abi_layout.has_sret)
                e_str_gp(k_rdi, k_rbp, m_sret_save_off, 8u);

            // Save SysV AMD64 variadic reg_save_area.
            if (m_fn.sig.is_variadic) {
                for (u8 i = 0u; i < 6u; ++i)
                    e_str_gp(k_gp_arg_regs[i], k_rbp, m_va_rsa_base + static_cast<i32>(i) * 8, 8u);
                // test %al, %al; je skip_xmm
                eb(0x84u); eb(0xc0u);
                eb(0x0fu); eb(0x84u);
                u32 jz_off = cur_off();
                ed(0u);
                for (u8 i = 0u; i < 8u; ++i)
                    e_str_xmm(i, k_rbp, m_va_rsa_base + 48 + static_cast<i32>(i) * 16, 16u);
                u32 after_xmm = cur_off();
                patch32(jz_off, static_cast<u32>(after_xmm - (jz_off + 4u)));
            }

            // Spill coerced register parameters into addressable local slots.
            for (const x64_param_loc_t& pl : m_abi_layout.params) {
                if (pl.kind == x64_param_loc_t::kind_t::coerce_reg) {
                    i32 base = -static_cast<i32>(pl.local_slot);
                    for (u8 k = 0u; k < pl.eb_count; ++k) {
                        u8  r   = (k == 0u) ? pl.reg0 : pl.reg1;
                        i32 off = base + static_cast<i32>(k) * 8;
                        if (pl.eb_fp[k])
                            e_str_xmm(r, k_rbp, off, val_ty_bytes(pl.eb_ty[k]));
                        else
                            e_str_gp(r, k_rbp, off, 8u);
                    }
                }
            }
        }

        // Parallel-move incoming params into allocated vreg locations.
        struct mv_t { u8 dst_reg; u8 src_reg; bool is_d; };
        std::vector<mv_t> gp_moves;
        std::vector<mv_t> fp_moves;

        std::vector<u32> param_insts;
        for (u32 b : m_ra.block_order) {
            for (u32 iid : m_fn.blocks[b].insts) {
                if (m_fn.insts[iid].op == op_t::param)
                    param_insts.push_back(iid);
            }
        }

        for (u32 iid : param_insts) {
            const inst_t&     ins = m_fn.insts[iid];
            const vreg_loc_t& loc = m_ra.locs[iid];
            if (loc.kind == alloc_kind_t::none || ins.target_id >= m_abi_layout.params.size())
                continue;
            const x64_param_loc_t& pl = m_abi_layout.params[ins.target_id];

            if (pl.kind == x64_param_loc_t::kind_t::gp_reg) {
                if (loc.kind == alloc_kind_t::phys_reg)
                    gp_moves.push_back(mv_t{loc.reg, pl.reg0, true});
                else if (loc.kind == alloc_kind_t::spill)
                    e_str_gp(pl.reg0, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
            } else if (pl.kind == x64_param_loc_t::kind_t::fp_reg) {
                bool is_d = (ins.ty == val_ty_t::f64);
                if (loc.kind == alloc_kind_t::phys_reg)
                    fp_moves.push_back(mv_t{loc.reg, pl.reg0, is_d});
                else if (loc.kind == alloc_kind_t::spill)
                    e_str_xmm(pl.reg0, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), is_d ? 8u : 4u);
            } else if (pl.kind == x64_param_loc_t::kind_t::gp_pair && loc.kind == alloc_kind_t::mem_wide) {
                e_str_gp(pl.reg0, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
                e_str_gp(pl.reg1, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off) + 8, 8u);
            }
        }

        emit_parallel_reg_moves(gp_moves, false);
        emit_parallel_reg_moves(fp_moves, true);

        for (u32 iid : param_insts) {
            const inst_t&     ins = m_fn.insts[iid];
            const vreg_loc_t& loc = m_ra.locs[iid];
            if (loc.kind == alloc_kind_t::none || ins.target_id >= m_abi_layout.params.size())
                continue;
            const x64_param_loc_t& pl = m_abi_layout.params[ins.target_id];

            if (pl.kind == x64_param_loc_t::kind_t::coerce_reg) {
                u8 dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_r10;
                e_lea_mem(dst, k_rbp, -static_cast<i32>(pl.local_slot));
                if (loc.kind == alloc_kind_t::spill)
                    e_str_gp(dst, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
            } else if (pl.kind == x64_param_loc_t::kind_t::stack) {
                i32 stk_off       = 16 + static_cast<i32>(pl.stack_off);
                bool is_addr_param = false;
                u32  logical_i     = m_abi_layout.has_sret ? (ins.target_id - 1u) : ins.target_id;
                if (!m_abi_layout.has_sret || ins.target_id > 0u) {
                    u32 cur = 0u;
                    for (const abi_arg_t& pa : m_fn.sig.params) {
                        if (pa.kind == abi_kind_t::ignore) continue;
                        if (cur == logical_i) {
                            is_addr_param = (pa.kind == abi_kind_t::coerce || pa.kind == abi_kind_t::byval);
                            break;
                        }
                        ++cur;
                    }
                }
                if (is_addr_param) {
                    u8 dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_r10;
                    e_lea_mem(dst, k_rbp, stk_off);
                    if (loc.kind == alloc_kind_t::spill)
                        e_str_gp(dst, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
                } else if (loc.kind == alloc_kind_t::mem_wide) {
                    e_ldr_gp(k_r10, k_rbp, stk_off, 8u);
                    e_str_gp(k_r10, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
                    e_ldr_gp(k_r10, k_rbp, stk_off + 8, 8u);
                    e_str_gp(k_r10, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off) + 8, 8u);
                } else if (is_float_ty(ins.ty)) {
                    u32 sz  = val_ty_bytes(ins.ty);
                    u8  dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_xmm14;
                    e_ldr_xmm(dst, k_rbp, stk_off, sz);
                    if (loc.kind == alloc_kind_t::spill)
                        e_str_xmm(dst, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), sz);
                } else {
                    u32 sz  = std::min<u32>(8u, std::max<u32>(1u, val_ty_bytes(ins.ty)));
                    u8  dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_r10;
                    e_ldr_gp(dst, k_rbp, stk_off, sz);
                    if (loc.kind == alloc_kind_t::spill)
                        e_str_gp(dst, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
                }
            }
        }
    }

    void emit_epilogue_no_ret() {
        if (m_is_frameless)
            return;
        for (std::size_t i = 0u; i < m_saved_gp.size(); ++i)
            e_ldr_gp(m_saved_gp[i], k_rbp, m_saved_gp_off[i], 8u);
        e_mov_rr(k_rsp, k_rbp, true);
        e_pop(k_rbp);
    }

    void emit_epilogue() {
        emit_epilogue_no_ret();
        e_ret();
    }

    template <typename MoveT>
    void emit_parallel_reg_moves(std::vector<MoveT>& moves, bool is_fp) {
        moves.erase(std::remove_if(moves.begin(), moves.end(),
                                   [](const MoveT& m) { return m.dst_reg == m.src_reg; }),
                    moves.end());
        u8 scratch = is_fp ? k_xmm14 : k_r10;
        while (!moves.empty()) {
            bool progress = false;
            for (std::size_t i = 0u; i < moves.size(); ++i) {
                u8   d    = moves[i].dst_reg;
                bool used = false;
                for (std::size_t j = 0u; j < moves.size(); ++j) {
                    if (j != i && moves[j].src_reg == d) {
                        used = true;
                        break;
                    }
                }
                if (!used) {
                    if (is_fp) e_mov_xmm_rr(d, moves[i].src_reg, moves[i].is_d);
                    else       e_mov_rr(d, moves[i].src_reg, true);
                    moves.erase(moves.begin() + static_cast<std::ptrdiff_t>(i));
                    progress = true;
                    break;
                }
            }
            if (!progress) {
                u8 saved = moves[0].dst_reg;
                if (is_fp) e_mov_xmm_rr(scratch, saved, moves[0].is_d);
                else       e_mov_rr(scratch, saved, true);
                for (MoveT& m : moves) {
                    if (m.src_reg == saved)
                        m.src_reg = scratch;
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Operand loading & destination storing helpers
    // -----------------------------------------------------------------------

    u8 load_gp_val(u32 iid, u8 scratch) {
        const inst_t&     ins = m_fn.insts[iid];
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::phys_reg)
            return loc.reg;
        if (loc.kind == alloc_kind_t::spill) {
            e_ldr_gp(scratch, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
            return scratch;
        }
        switch (ins.op) {
        case op_t::const_int:
            e_mov_imm64(scratch, ins.imm_u64());
            return scratch;
        case op_t::const_null:
        case op_t::undef:
            e_mov_imm64(scratch, 0u);
            return scratch;
        case op_t::alloca_op:
            e_lea_mem(scratch, k_rbp, m_alloca_rbp_off[iid]);
            return scratch;
        case op_t::eh_typeid: {
            u32 tid = eh_typeid_for_global(m_out.eh_type_table, ins.target_id);
            e_mov_imm64(scratch, tid);
            return scratch;
        }
        case op_t::global_addr: {
            const global_t& g = m_mod.globals[ins.target_id];
            if (g.tls != tls_model_t::none) {
                e_load_tls_addr(scratch, ins.target_id);
            } else {
                bool use_got = (g.linkage != linkage_t::internal);
                e_load_sym_addr(scratch, sym_ref_kind_t::global, ins.target_id, use_got);
            }
            return scratch;
        }
        case op_t::func_addr: {
            const func_t& f       = m_mod.funcs[ins.target_id];
            bool          use_got = (f.linkage != linkage_t::internal);
            e_load_sym_addr(scratch, sym_ref_kind_t::func, ins.target_id, use_got);
            return scratch;
        }
        default:
            e_mov_imm64(scratch, 0u);
            return scratch;
        }
    }

    u8 load_fp_val(u32 iid, u8 scratch) {
        const inst_t&     ins  = m_fn.insts[iid];
        const vreg_loc_t& loc  = m_ra.locs[iid];
        bool              is_d = (ins.ty == val_ty_t::f64);
        if (loc.kind == alloc_kind_t::phys_reg)
            return loc.reg;
        if (loc.kind == alloc_kind_t::spill) {
            e_ldr_xmm(scratch, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), is_d ? 8u : 4u);
            return scratch;
        }
        if (ins.op == op_t::const_float) {
            if (is_d) {
                e_mov_imm64(k_r11, std::bit_cast<u64>(ins.imm_f64()));
                e_mov_gp_to_xmm(scratch, k_r11, true);
            } else {
                float f = static_cast<float>(ins.imm_f64());
                e_mov_imm64(k_r11, std::bit_cast<u32>(f));
                e_mov_gp_to_xmm(scratch, k_r11, false);
            }
            return scratch;
        }
        e_mov_imm64(k_r11, 0u);
        e_mov_gp_to_xmm(scratch, k_r11, is_d);

        return scratch;
    }

    void commit_gp_dst(u32 iid, u8 reg) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::phys_reg) {
            if (loc.reg != reg) e_mov_rr(loc.reg, reg, true);
        } else if (loc.kind == alloc_kind_t::spill) {
            e_str_gp(reg, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
        }
    }

    void commit_fp_dst(u32 iid, u8 reg, bool is_d) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::phys_reg) {
            if (loc.reg != reg) e_mov_xmm_rr(loc.reg, reg, is_d);
        } else if (loc.kind == alloc_kind_t::spill) {
            e_str_xmm(reg, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), is_d ? 8u : 4u);
        }
    }

    void load_i128(u32 iid, u8 lo, u8 hi) {
        const inst_t&     ins = m_fn.insts[iid];
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::mem_wide) {
            e_ldr_gp(lo, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
            e_ldr_gp(hi, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off) + 8, 8u);
            return;
        }
        if (ins.op == op_t::const_int) {
            e_mov_imm64(lo, ins.imm_u64());
            e_mov_imm64(hi, 0u);
            return;
        }
        e_mov_imm64(lo, 0u);
        e_mov_imm64(hi, 0u);
    }

    void store_i128(u32 iid, u8 lo, u8 hi) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::mem_wide) {
            e_str_gp(lo, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off), 8u);
            e_str_gp(hi, k_rbp, m_spill_rbp_base + static_cast<i32>(loc.stack_off) + 8, 8u);
        }
    }

    void normalize_int(u8 dst, u8 src, val_ty_t ty, bool is_signed) {
        switch (ty) {
        case val_ty_t::i1:
            e_mov_rr(dst, src, false);
            if (is_signed) {
                e_shift_imm(4u, dst, 31u, false); // shl 31
                e_shift_imm(7u, dst, 31u, false); // sar 31
            } else {
                e_and_bit0(dst);
            }
            break;
        case val_ty_t::i8:
            if (is_signed) e_movsx_b(dst, src, false);
            else           e_movzx_b(dst, src);
            break;
        case val_ty_t::i16:
            if (is_signed) e_movsx_w(dst, src, false);
            else           e_movzx_w(dst, src);
            break;
        default:
            if (dst != src) e_mov_rr(dst, src, true);
            break;
        }
    }

    void emit_phi_copies(u32 pred_bb, u32 target_bb) {
        enum class loc_kind_t : u8 { gp_reg, fp_reg, spill, wide, remat, tmp_gp, tmp_fp, tmp_mem };
        struct pcopy_t {
            loc_kind_t dst_kind = loc_kind_t::gp_reg;
            u32        dst_id   = 0u;
            loc_kind_t src_kind = loc_kind_t::gp_reg;
            u32        src_id   = 0u;
            u32        dst_iid  = invalid_id;
            u32        src_iid  = invalid_id;
            bool       is_fp    = false;
            bool       is_d     = true;
        };

        auto classify_loc = [&](const vreg_loc_t& l, bool is_fp, loc_kind_t& k, u32& id) {
            if (l.kind == alloc_kind_t::phys_reg) {
                k  = is_fp ? loc_kind_t::fp_reg : loc_kind_t::gp_reg;
                id = l.reg;
            } else if (l.kind == alloc_kind_t::spill) {
                k  = loc_kind_t::spill;
                id = l.stack_off;
            } else if (l.kind == alloc_kind_t::mem_wide) {
                k  = loc_kind_t::wide;
                id = l.stack_off;
            } else {
                k  = loc_kind_t::remat;
                id = 0u;
            }
        };

        std::vector<pcopy_t> copies;
        for (u32 pid : m_fn.blocks[target_bb].insts) {
            const inst_t& pins = m_fn.insts[pid];
            if (pins.op != op_t::phi)
                break;
            const vreg_loc_t& dloc = m_ra.locs[pid];
            if (dloc.kind == alloc_kind_t::none)
                continue;

            u32 src_id = invalid_id;
            for (const phi_incoming_t& inc : m_fn.phi_in(pins)) {
                if (inc.block_id == pred_bb) {
                    src_id = inc.val_id;
                    break;
                }
            }
            if (src_id == invalid_id)
                continue;

            bool    is_fp = is_float_ty(pins.ty);
            bool    is_d  = (pins.ty == val_ty_t::f64);
            pcopy_t c;
            c.dst_iid = pid;
            c.src_iid = src_id;
            c.is_fp   = is_fp;
            c.is_d    = is_d;
            classify_loc(dloc, is_fp, c.dst_kind, c.dst_id);
            classify_loc(m_ra.locs[src_id], is_fp, c.src_kind, c.src_id);
            if (c.dst_kind == loc_kind_t::remat)
                continue;
            if (c.dst_kind == c.src_kind && c.dst_id == c.src_id)
                continue;
            copies.push_back(c);
        }

        auto emit_one = [&](const pcopy_t& c) {
            if (c.dst_kind == loc_kind_t::gp_reg) {
                u8 d = static_cast<u8>(c.dst_id);
                if (c.src_kind == loc_kind_t::gp_reg)       e_mov_rr(d, static_cast<u8>(c.src_id), true);
                else if (c.src_kind == loc_kind_t::tmp_gp)  e_mov_rr(d, k_r10, true);
                else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_gp(d, k_rbp, m_abi_tmp_rbp_off, 8u);
                else if (c.src_kind == loc_kind_t::spill)   e_ldr_gp(d, k_rbp, m_spill_rbp_base + static_cast<i32>(c.src_id), 8u);
                else {
                    u8 r = load_gp_val(c.src_iid, d);
                    if (r != d) e_mov_rr(d, r, true);
                }
            } else if (c.dst_kind == loc_kind_t::fp_reg) {
                u8  d  = static_cast<u8>(c.dst_id);
                u32 sz = c.is_d ? 8u : 4u;
                if (c.src_kind == loc_kind_t::fp_reg)       e_mov_xmm_rr(d, static_cast<u8>(c.src_id), c.is_d);
                else if (c.src_kind == loc_kind_t::tmp_fp)  e_mov_xmm_rr(d, k_xmm14, c.is_d);
                else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_xmm(d, k_rbp, m_abi_tmp_rbp_off, sz);
                else if (c.src_kind == loc_kind_t::spill)   e_ldr_xmm(d, k_rbp, m_spill_rbp_base + static_cast<i32>(c.src_id), sz);
                else {
                    u8 r = load_fp_val(c.src_iid, d);
                    if (r != d) e_mov_xmm_rr(d, r, c.is_d);
                }
            } else if (c.dst_kind == loc_kind_t::spill) {
                if (c.is_fp) {
                    u32 sz = c.is_d ? 8u : 4u;
                    u8  r  = k_xmm14;
                    if (c.src_kind == loc_kind_t::fp_reg)       r = static_cast<u8>(c.src_id);
                    else if (c.src_kind == loc_kind_t::tmp_fp)  r = k_xmm14;
                    else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_xmm(k_xmm14, k_rbp, m_abi_tmp_rbp_off, sz);
                    else if (c.src_kind == loc_kind_t::spill)   e_ldr_xmm(k_xmm14, k_rbp, m_spill_rbp_base + static_cast<i32>(c.src_id), sz);
                    else                                        r = load_fp_val(c.src_iid, k_xmm14);
                    e_str_xmm(r, k_rbp, m_spill_rbp_base + static_cast<i32>(c.dst_id), sz);
                } else {
                    u8 r = k_r10;
                    if (c.src_kind == loc_kind_t::gp_reg)       r = static_cast<u8>(c.src_id);
                    else if (c.src_kind == loc_kind_t::tmp_gp)  r = k_r10;
                    else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
                    else if (c.src_kind == loc_kind_t::spill)   e_ldr_gp(k_r10, k_rbp, m_spill_rbp_base + static_cast<i32>(c.src_id), 8u);
                    else                                        r = load_gp_val(c.src_iid, k_r10);
                    e_str_gp(r, k_rbp, m_spill_rbp_base + static_cast<i32>(c.dst_id), 8u);
                }
            } else if (c.dst_kind == loc_kind_t::wide) {
                if (m_fn.insts[c.dst_iid].ty == val_ty_t::i128) {
                    if (c.src_kind == loc_kind_t::tmp_mem) {
                        e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
                        e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                    } else {
                        load_i128(c.src_iid, k_r10, k_r11);
                    }
                    store_i128(c.dst_iid, k_r10, k_r11);
                }
            }
        };

        while (!copies.empty()) {
            bool progress = false;
            for (std::size_t i = 0u; i < copies.size(); ++i) {
                bool used = false;
                for (std::size_t j = 0u; j < copies.size(); ++j) {
                    if (j != i && copies[j].src_kind == copies[i].dst_kind && copies[j].src_id == copies[i].dst_id) {
                        used = true;
                        break;
                    }
                }
                if (!used) {
                    emit_one(copies[i]);
                    copies.erase(copies.begin() + static_cast<std::ptrdiff_t>(i));
                    progress = true;
                    break;
                }
            }
            if (!progress) {
                bool has_mem = false;
                for (const pcopy_t& c : copies) {
                    if (c.dst_kind == loc_kind_t::spill || c.dst_kind == loc_kind_t::wide
                        || c.src_kind == loc_kind_t::spill || c.src_kind == loc_kind_t::wide) {
                        has_mem = true;
                        break;
                    }
                }
                const pcopy_t cyc      = copies[0];
                loc_kind_t    tmp_kind = loc_kind_t::tmp_mem;
                if (!has_mem && cyc.dst_kind == loc_kind_t::gp_reg) {
                    e_mov_rr(k_r10, static_cast<u8>(cyc.dst_id), true);
                    tmp_kind = loc_kind_t::tmp_gp;
                } else if (!has_mem && cyc.dst_kind == loc_kind_t::fp_reg) {
                    e_mov_xmm_rr(k_xmm14, static_cast<u8>(cyc.dst_id), cyc.is_d);
                    tmp_kind = loc_kind_t::tmp_fp;
                } else {
                    if (cyc.dst_kind == loc_kind_t::gp_reg) {
                        e_str_gp(static_cast<u8>(cyc.dst_id), k_rbp, m_abi_tmp_rbp_off, 8u);
                    } else if (cyc.dst_kind == loc_kind_t::fp_reg) {
                        e_str_xmm(static_cast<u8>(cyc.dst_id), k_rbp, m_abi_tmp_rbp_off, cyc.is_d ? 8u : 4u);
                    } else if (cyc.dst_kind == loc_kind_t::spill) {
                        e_ldr_gp(k_r10, k_rbp, m_spill_rbp_base + static_cast<i32>(cyc.dst_id), 8u);
                        e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
                    } else if (cyc.dst_kind == loc_kind_t::wide) {
                        e_ldr_gp(k_r10, k_rbp, m_spill_rbp_base + static_cast<i32>(cyc.dst_id), 8u);
                        e_ldr_gp(k_r11, k_rbp, m_spill_rbp_base + static_cast<i32>(cyc.dst_id) + 8, 8u);
                        e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
                        e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                    }
                    tmp_kind = loc_kind_t::tmp_mem;
                }
                for (pcopy_t& c : copies) {
                    if (c.src_kind == cyc.dst_kind && c.src_id == cyc.dst_id) {
                        c.src_kind = tmp_kind;
                        c.src_id   = 0u;
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Block & instruction lowering
    // -----------------------------------------------------------------------

    void emit_block(u32 bi, u32 next_bb) {
        m_block_offsets[bi] = cur_off();
        const block_t& b    = m_fn.blocks[bi];

        std::unordered_set<u32> already_emitted;
        if (!b.insts.empty() && m_fn.insts[b.insts[0]].op == op_t::landingpad) {
            u32 lp_id  = b.insts[0];
            u32 sel_id = invalid_id;
            for (u32 iid : b.insts) {
                if (m_fn.insts[iid].op == op_t::eh_selector && m_fn.inst_op(m_fn.insts[iid], 0) == lp_id) {
                    sel_id = iid;
                    break;
                }
            }
            struct mv_t { u8 dst_reg; u8 src_reg; bool is_d = true; };
            std::vector<mv_t> lmoves;
            auto place = [&](u32 vid, u8 src_r) {
                if (vid == invalid_id) return;
                const vreg_loc_t& l = m_ra.locs[vid];
                if (l.kind == alloc_kind_t::phys_reg)
                    lmoves.push_back(mv_t{l.reg, src_r, true});
                else if (l.kind == alloc_kind_t::spill)
                    e_str_gp(src_r, k_rbp, m_spill_rbp_base + static_cast<i32>(l.stack_off), 8u);
                already_emitted.insert(vid);
            };
            place(lp_id, k_rax);
            place(sel_id, k_rdx);
            emit_parallel_reg_moves(lmoves, false);
        }

        for (std::size_t idx = 0u; idx < b.insts.size(); ++idx) {
            u32 iid = b.insts[idx];
            if (already_emitted.count(iid) != 0u)
                continue;
            if (is_tail_callable(b, idx)) {
                emit_tail_call(iid);
                break;
            }
            emit_inst(bi, iid, next_bb);
        }
    }

    void emit_inst(u32 bi, u32 iid, u32 next_bb) {
        const inst_t&     ins = m_fn.insts[iid];
        const vreg_loc_t& loc = m_ra.locs[iid];

        if (ins.op == op_t::const_int || ins.op == op_t::const_null || ins.op == op_t::undef
            || ins.op == op_t::alloca_op || ins.op == op_t::param || ins.op == op_t::phi
            || ins.op == op_t::eh_typeid) {
            return;
        }
        if (ins.op == op_t::const_float) {
            if (loc.kind == alloc_kind_t::none) return;
            bool is_d = (ins.ty == val_ty_t::f64);
            u8   d    = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_xmm14;
            if (is_d) {
                e_mov_imm64(k_r11, std::bit_cast<u64>(ins.imm_f64()));
                e_mov_gp_to_xmm(d, k_r11, true);
            } else {
                float f = static_cast<float>(ins.imm_f64());
                e_mov_imm64(k_r11, std::bit_cast<u32>(f));
                e_mov_gp_to_xmm(d, k_r11, false);
            }
            commit_fp_dst(iid, d, is_d);
            return;
        }
        if (ins.op == op_t::global_addr) {
            if (loc.kind == alloc_kind_t::none) return;
            const global_t& g = m_mod.globals[ins.target_id];
            u8              d = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_r10;
            if (g.tls != tls_model_t::none) {
                e_load_tls_addr(d, ins.target_id);
            } else {
                bool use_got = (g.linkage != linkage_t::internal);
                e_load_sym_addr(d, sym_ref_kind_t::global, ins.target_id, use_got);
            }
            commit_gp_dst(iid, d);
            return;
        }
        if (ins.op == op_t::func_addr) {
            if (loc.kind == alloc_kind_t::none) return;
            const func_t& f       = m_mod.funcs[ins.target_id];
            bool          use_got = (f.linkage != linkage_t::internal);
            u8            d       = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_r10;
            e_load_sym_addr(d, sym_ref_kind_t::func, ins.target_id, use_got);
            commit_gp_dst(iid, d);
            return;
        }

        if (ins.ty == val_ty_t::i128
            || (ins.op_count() != 0u && m_fn.insts[m_fn.inst_op(ins, 0)].ty == val_ty_t::i128
                && ins.op != op_t::store && ins.op != op_t::call && ins.op != op_t::invoke)) {
            if (emit_i128_inst(iid))
                return;
        }

        switch (ins.op) {
        case op_t::add:
        case op_t::sub:
        case op_t::mul:
        case op_t::and_op:
        case op_t::or_op:
        case op_t::xor_op: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is64 = (ins.ty == val_ty_t::i64 || ins.ty == val_ty_t::ptr);
            u8   lhs  = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            u8   rhs  = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
            e_mov_rr(k_r10, lhs, is64);
            if (ins.op == op_t::mul) {
                e_imul_rr(k_r10, rhs, is64);
            } else {
                u8 opc = (ins.op == op_t::add) ? 0x01u
                       : (ins.op == op_t::sub) ? 0x29u
                       : (ins.op == op_t::and_op) ? 0x21u
                       : (ins.op == op_t::or_op) ? 0x09u : 0x31u;
                e_alu_rr(opc, k_r10, rhs, is64);
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::sdiv:
        case op_t::udiv:
        case op_t::srem:
        case op_t::urem: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is64   = (ins.ty == val_ty_t::i64);
            bool is_sgn = (ins.op == op_t::sdiv || ins.op == op_t::srem);
            bool is_rem = (ins.op == op_t::srem || ins.op == op_t::urem);

            // Save live rax & rdx around idiv/div cleanly in abi_tmp!
            e_str_gp(k_rax, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_str_gp(k_rdx, k_rbp, m_abi_tmp_rbp_off + 8, 8u);

            u8 lhs = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            u8 rhs = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
            if (lhs != k_r10) e_mov_rr(k_r10, lhs, true);
            if (rhs != k_r11) e_mov_rr(k_r11, rhs, true);

            if (!is64 && (ins.ty == val_ty_t::i1 || ins.ty == val_ty_t::i8 || ins.ty == val_ty_t::i16)) {
                normalize_int(k_r10, k_r10, ins.ty, is_sgn);
                normalize_int(k_r11, k_r11, ins.ty, is_sgn);
            }

            e_mov_rr(k_rax, k_r10, is64);
            if (is_sgn) {
                if (is64) eb(0x48u); // cqo / cdq
                eb(0x99u);
                rex(is64, 0u, 0u, k_r11);
                eb(0xf7u);
                modrm_rr(7u, k_r11); // idiv r11
            } else {
                e_mov_imm64(k_rdx, 0u);
                rex(is64, 0u, 0u, k_r11);
                eb(0xf7u);
                modrm_rr(6u, k_r11); // div r11
            }
            e_mov_rr(k_r10, is_rem ? k_rdx : k_rax, is64);
            e_ldr_gp(k_rax, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_ldr_gp(k_rdx, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::shl:
        case op_t::lshr:
        case op_t::ashr: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is64 = (ins.ty == val_ty_t::i64);
            u8   ext  = (ins.op == op_t::shl) ? 4u : (ins.op == op_t::lshr ? 5u : 7u);
            u8   lhs  = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            e_mov_rr(k_r10, lhs, is64);
            if (!is64 && (ins.ty == val_ty_t::i1 || ins.ty == val_ty_t::i8 || ins.ty == val_ty_t::i16)) {
                if (ins.op == op_t::lshr)      normalize_int(k_r10, k_r10, ins.ty, false);
                else if (ins.op == op_t::ashr) normalize_int(k_r10, k_r10, ins.ty, true);
            }
            const inst_t& amt = m_fn.insts[m_fn.inst_op(ins, 1)];
            if (amt.op == op_t::const_int) {
                e_shift_imm(ext, k_r10, static_cast<u8>(amt.imm_u64() & 63u), is64);
            } else {
                u8 rhs = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
                if (rhs != k_r11) e_mov_rr(k_r11, rhs, true);
                e_xchg_rr(k_rcx, k_r11);
                e_shift_cl(ext, k_r10, is64);
                e_xchg_rr(k_rcx, k_r11);
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::fadd:
        case op_t::fsub:
        case op_t::fmul:
        case op_t::fdiv: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is_d = (ins.ty == val_ty_t::f64);
            u8   lhs  = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
            u8   rhs  = load_fp_val(m_fn.inst_op(ins, 1), k_xmm15);
            e_mov_xmm_rr(k_xmm14, lhs, is_d);
            u8 op = (ins.op == op_t::fadd) ? 0x58u
                  : (ins.op == op_t::fsub) ? 0x5cu
                  : (ins.op == op_t::fmul) ? 0x59u : 0x5eu;
            e_sse_bin(op, k_xmm14, rhs, is_d);
            commit_fp_dst(iid, k_xmm14, is_d);
            break;
        }

        case op_t::fneg: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is_d = (ins.ty == val_ty_t::f64);
            u8   src  = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
            e_mov_xmm_to_gp(k_r10, src, is_d);
            e_mov_imm64(k_r11, is_d ? 0x8000000000000000ULL : 0x80000000ULL);
            e_alu_rr(0x31u, k_r10, k_r11, is_d); // xor sign bit
            e_mov_gp_to_xmm(k_xmm14, k_r10, is_d);
            commit_fp_dst(iid, k_xmm14, is_d);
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
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t oty    = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            bool     is64   = (oty == val_ty_t::i64 || oty == val_ty_t::ptr);
            bool     is_sgn = (ins.op == op_t::icmp_slt || ins.op == op_t::icmp_sle
                               || ins.op == op_t::icmp_sgt || ins.op == op_t::icmp_sge);
            u8       lhs    = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            u8       rhs    = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
            if (oty == val_ty_t::i1 || oty == val_ty_t::i8 || oty == val_ty_t::i16) {
                normalize_int(k_r10, lhs, oty, is_sgn);
                normalize_int(k_r11, rhs, oty, is_sgn);
                lhs = k_r10;
                rhs = k_r11;
            }
            e_alu_rr(0x39u, lhs, rhs, is64); // cmp lhs, rhs
            x64_cc_t cc = xcc_e;
            switch (ins.op) {
            case op_t::icmp_eq:  cc = xcc_e; break;
            case op_t::icmp_ne:  cc = xcc_ne; break;
            case op_t::icmp_slt: cc = xcc_l; break;
            case op_t::icmp_sle: cc = xcc_le; break;
            case op_t::icmp_sgt: cc = xcc_g; break;
            case op_t::icmp_sge: cc = xcc_ge; break;
            case op_t::icmp_ult: cc = xcc_b; break;
            case op_t::icmp_ule: cc = xcc_be; break;
            case op_t::icmp_ugt: cc = xcc_a; break;
            case op_t::icmp_uge: cc = xcc_ae; break;
            default: break;
            }
            e_setcc(cc, k_r10);
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::fcmp_oeq:
        case op_t::fcmp_one:
        case op_t::fcmp_une:
        case op_t::fcmp_olt:
        case op_t::fcmp_ole:
        case op_t::fcmp_ogt:
        case op_t::fcmp_oge: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is_d = (m_fn.insts[m_fn.inst_op(ins, 0)].ty == val_ty_t::f64);
            u8   lhs  = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
            u8   rhs  = load_fp_val(m_fn.inst_op(ins, 1), k_xmm15);
            if (ins.op == op_t::fcmp_olt) {
                e_ucomis(rhs, lhs, is_d);
                e_setcc(xcc_a, k_r10);
            } else if (ins.op == op_t::fcmp_ole) {
                e_ucomis(rhs, lhs, is_d);
                e_setcc(xcc_ae, k_r10);
            } else if (ins.op == op_t::fcmp_ogt) {
                e_ucomis(lhs, rhs, is_d);
                e_setcc(xcc_a, k_r10);
            } else if (ins.op == op_t::fcmp_oge) {
                e_ucomis(lhs, rhs, is_d);
                e_setcc(xcc_ae, k_r10);
            } else if (ins.op == op_t::fcmp_oeq) {
                e_ucomis(lhs, rhs, is_d);
                e_setcc(xcc_e, k_r10);
                e_setcc(xcc_np, k_r11);
                e_alu_rr(0x21u, k_r10, k_r11, false);
            } else if (ins.op == op_t::fcmp_une) {
                // Unordered or not-equal: ZF==0 || PF==1, true on NaN.
                e_ucomis(lhs, rhs, is_d);
                e_setcc(xcc_ne, k_r10);
                e_setcc(xcc_p, k_r11);
                e_alu_rr(0x09u, k_r10, k_r11, false);
            } else { // fcmp_one
                e_ucomis(lhs, rhs, is_d);
                e_setcc(xcc_ne, k_r10);
                e_setcc(xcc_np, k_r11);
                e_alu_rr(0x21u, k_r10, k_r11, false);
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::trunc: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            switch (ins.ty) {
            case val_ty_t::i1:  e_mov_rr(k_r10, src, false); e_and_bit0(k_r10); break;
            case val_ty_t::i8:  e_movzx_b(k_r10, src); break;
            case val_ty_t::i16: e_movzx_w(k_r10, src); break;
            case val_ty_t::i32: e_mov_rr(k_r10, src, false); break;
            default:            e_mov_rr(k_r10, src, true); break;
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::zext: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            u8       src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            switch (sty) {
            case val_ty_t::i1:  e_mov_rr(k_r10, src, false); e_and_bit0(k_r10); break;
            case val_ty_t::i8:  e_movzx_b(k_r10, src); break;
            case val_ty_t::i16: e_movzx_w(k_r10, src); break;
            case val_ty_t::i32: e_mov_rr(k_r10, src, false); break;
            default:            e_mov_rr(k_r10, src, true); break;
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::sext: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            u8       src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            switch (sty) {
            case val_ty_t::i1:
                e_mov_rr(k_r10, src, true);
                e_shift_imm(4u, k_r10, 63u, true);
                e_shift_imm(7u, k_r10, 63u, true);
                break;
            case val_ty_t::i8:  e_movsx_b(k_r10, src, true); break;
            case val_ty_t::i16: e_movsx_w(k_r10, src, true); break;
            case val_ty_t::i32: e_movsxd(k_r10, src); break;
            default:            e_mov_rr(k_r10, src, true); break;
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::fptrunc: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
            e_cvtsd2ss(k_xmm14, src);
            commit_fp_dst(iid, k_xmm14, false);
            break;
        }

        case op_t::fpext: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
            e_cvtss2sd(k_xmm14, src);
            commit_fp_dst(iid, k_xmm14, true);
            break;
        }

        case op_t::sitofp: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty  = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            bool     is_d = (ins.ty == val_ty_t::f64);
            u8       src  = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            bool     is64 = (sty == val_ty_t::i64);
            if (!is64 && sty != val_ty_t::i32) {
                normalize_int(k_r10, src, sty, true);
                src = k_r10;
            }
            e_cvtsi2s(k_xmm14, src, is64, is_d);
            commit_fp_dst(iid, k_xmm14, is_d);
            break;
        }

        case op_t::uitofp: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty  = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            bool     is_d = (ins.ty == val_ty_t::f64);
            u8       src  = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            if (sty != val_ty_t::i64) {
                // Zero-extend to 64-bit signed int, then cvtsi2sd/ss!
                if (sty == val_ty_t::i32) e_mov_rr(k_r10, src, false);
                else                      normalize_int(k_r10, src, sty, false);
                e_cvtsi2s(k_xmm14, k_r10, true, is_d);
            } else {
                // Unsigned 64-bit -> float/double (handle high bit cleanly).
                e_mov_rr(k_r10, src, true);
                e_alu_rr(0x85u, k_r10, k_r10, true); // test r10, r10
                eb(0x0fu); eb(0x88u);                // js neg_path
                u32 js_off = cur_off();
                ed(0u);
                e_cvtsi2s(k_xmm14, k_r10, true, is_d);
                eb(0xe9u);
                u32 jmp_off = cur_off();
                ed(0u);
                u32 neg_off = cur_off();
                // (v >> 1) | (v & 1), convert signed, add to self.
                e_mov_rr(k_r11, k_r10, true);
                e_shift_imm(5u, k_r10, 1u, true);
                e_and_bit0(k_r11);
                e_alu_rr(0x09u, k_r10, k_r11, true);
                e_cvtsi2s(k_xmm14, k_r10, true, is_d);
                e_sse_bin(0x58u, k_xmm14, k_xmm14, is_d);
                u32 end_off = cur_off();
                patch32(js_off, static_cast<u32>(neg_off - (js_off + 4u)));
                patch32(jmp_off, static_cast<u32>(end_off - (jmp_off + 4u)));
            }
            commit_fp_dst(iid, k_xmm14, is_d);
            break;
        }

        case op_t::fptosi: {
            if (loc.kind == alloc_kind_t::none) break;
            bool src_d = (m_fn.insts[m_fn.inst_op(ins, 0)].ty == val_ty_t::f64);
            bool dst64 = (ins.ty == val_ty_t::i64);
            u8   src   = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
            e_cvtts2si(k_r10, src, dst64, src_d);
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::fptoui: {
            if (loc.kind == alloc_kind_t::none) break;
            bool src_d = (m_fn.insts[m_fn.inst_op(ins, 0)].ty == val_ty_t::f64);
            u8   src   = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
            if (ins.ty != val_ty_t::i64) {
                e_cvtts2si(k_r10, src, true, src_d);
            } else {
                // Compare against 2^63 (0x43e0000000000000 for double, 0x5f000000 for float).
                e_mov_imm64(k_r11, src_d ? 0x43e0000000000000ULL : 0x5f000000ULL);
                e_mov_gp_to_xmm(k_xmm15, k_r11, src_d);
                e_ucomis(src, k_xmm15, src_d);
                eb(0x0fu); eb(0x83u); // jae hi_path
                u32 jae_off = cur_off();
                ed(0u);
                e_cvtts2si(k_r10, src, true, src_d);
                eb(0xe9u);
                u32 jmp_off = cur_off();
                ed(0u);
                u32 hi_off = cur_off();
                e_mov_xmm_rr(k_xmm14, src, src_d);
                e_sse_bin(0x5cu, k_xmm14, k_xmm15, src_d); // sub 2^63
                e_cvtts2si(k_r10, k_xmm14, true, src_d);
                e_mov_imm64(k_r11, 0x8000000000000000ULL);
                e_alu_rr(0x31u, k_r10, k_r11, true); // flip bit 63
                u32 end_off = cur_off();
                patch32(jae_off, static_cast<u32>(hi_off - (jae_off + 4u)));
                patch32(jmp_off, static_cast<u32>(end_off - (jmp_off + 4u)));
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::ptrtoint:
        case op_t::inttoptr: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            if (ins.op == op_t::inttoptr && m_fn.insts[m_fn.inst_op(ins, 0)].ty != val_ty_t::i64)
                normalize_int(k_r10, src, m_fn.insts[m_fn.inst_op(ins, 0)].ty, false);
            else
                e_mov_rr(k_r10, src, true);
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::bitcast: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            if (is_float_ty(sty) && !is_float_ty(ins.ty)) {
                u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
                e_mov_xmm_to_gp(k_r10, src, sty == val_ty_t::f64);
                commit_gp_dst(iid, k_r10);
            } else if (!is_float_ty(sty) && is_float_ty(ins.ty)) {
                u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
                e_mov_gp_to_xmm(k_xmm14, src, ins.ty == val_ty_t::f64);
                commit_fp_dst(iid, k_xmm14, ins.ty == val_ty_t::f64);
            } else if (is_float_ty(sty) && is_float_ty(ins.ty)) {
                u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
                commit_fp_dst(iid, src, ins.ty == val_ty_t::f64);
            } else {
                u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
                commit_gp_dst(iid, src);
            }
            break;
        }

        case op_t::load:
        case op_t::atomic_load: {
            if (loc.kind == alloc_kind_t::none && !ins.is_volatile() && ins.op != op_t::atomic_load)
                break;
            u8 ptr = load_gp_val(m_fn.inst_op(ins, 0), k_r11);
            if (is_float_ty(ins.ty)) {
                bool is_d = (ins.ty == val_ty_t::f64);
                e_ldr_xmm(k_xmm14, ptr, 0, is_d ? 8u : 4u);
                commit_fp_dst(iid, k_xmm14, is_d);
            } else {
                u32 sz = std::max<u32>(1u, val_ty_bytes(ins.ty));
                e_ldr_gp(k_r10, ptr, 0, sz);
                if (ins.ty == val_ty_t::i1)
                    e_and_bit0(k_r10);
                commit_gp_dst(iid, k_r10);
            }
            break;
        }

        case op_t::store:
        case op_t::atomic_store: {
            val_ty_t vty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            u8       ptr = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
            if (vty == val_ty_t::i128) {
                if (ptr != k_r11) e_mov_rr(k_r11, ptr, true);
                e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
                load_i128(m_fn.inst_op(ins, 0), k_r10, k_r11);
                e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
                e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                e_str_gp(k_r10, k_r11, 0, 8u);
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
                e_str_gp(k_r10, k_r11, 8, 8u);
            } else if (is_float_ty(vty)) {
                u8 val = load_fp_val(m_fn.inst_op(ins, 0), k_xmm14);
                e_str_xmm(val, ptr, 0, vty == val_ty_t::f64 ? 8u : 4u);
            } else {
                u32 sz  = std::max<u32>(1u, val_ty_bytes(vty));
                u8  val = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
                if (vty == val_ty_t::i1) {
                    e_mov_rr(k_r10, val, false);
                    e_and_bit0(k_r10);
                    val = k_r10;
                }
                e_str_gp(val, ptr, 0, sz);
            }
            if (ins.op == op_t::atomic_store && ins.order() == mem_order_t::seq_cst)
                e_mfence();
            break;
        }

        case op_t::gep_bytes: {
            if (loc.kind == alloc_kind_t::none) break;
            u8            base = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            const inst_t& oins = m_fn.insts[m_fn.inst_op(ins, 1)];
            if (oins.op == op_t::const_int) {
                i64 off = static_cast<i64>(oins.imm_u64());
                if (oins.ty == val_ty_t::i32)
                    off = static_cast<i32>(oins.imm_u64());
                if (off >= -2147483648LL && off <= 2147483647LL) {
                    e_lea_mem(k_r10, base, static_cast<i32>(off));
                } else {
                    e_mov_rr(k_r10, base, true);
                    e_mov_imm64(k_r11, static_cast<u64>(off));
                    e_alu_rr(0x01u, k_r10, k_r11, true);
                }
            } else {
                u8 off = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
                e_mov_rr(k_r10, base, true);
                if (oins.ty == val_ty_t::i32) {
                    e_movsxd(k_r11, off);
                    off = k_r11;
                }
                e_alu_rr(0x01u, k_r10, off, true);
            }
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::memcpy_op: {
            const inst_t& len_ins = m_fn.insts[m_fn.inst_op(ins, 2)];
            if (len_ins.op == op_t::const_int && len_ins.imm_u64() <= 32u) {
                u8 dst = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
                e_str_gp(dst, k_rbp, m_abi_tmp_rbp_off, 8u);
                u8 src = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
                e_str_gp(src, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                u64 n   = len_ins.imm_u64();
                u64 off = 0u;
                while (off + 8u <= n) {
                    e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                    e_ldr_gp(k_r10, k_r11, static_cast<i32>(off), 8u);
                    e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
                    e_str_gp(k_r10, k_r11, static_cast<i32>(off), 8u);
                    off += 8u;
                }
                while (off < n) {
                    e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                    e_ldr_gp(k_r10, k_r11, static_cast<i32>(off), 1u);
                    e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
                    e_str_gp(k_r10, k_r11, static_cast<i32>(off), 1u);
                    ++off;
                }
            } else {
                stage_call_args_3(m_fn.inst_op(ins, 0), m_fn.inst_op(ins, 1), m_fn.inst_op(ins, 2));
                e_call_sym(sym_ref_kind_t::external_rt, 0u, "memcpy");
            }
            break;
        }

        case op_t::memset_op: {
            const inst_t& len_ins = m_fn.insts[m_fn.inst_op(ins, 2)];
            const inst_t& val_ins = m_fn.insts[m_fn.inst_op(ins, 1)];
            if (len_ins.op == op_t::const_int && len_ins.imm_u64() <= 32u
                && val_ins.op == op_t::const_int && (val_ins.imm_u64() & 0xffu) == 0u) {
                u8 dst = load_gp_val(m_fn.inst_op(ins, 0), k_r11);
                if (dst != k_r11) e_mov_rr(k_r11, dst, true);
                e_mov_imm64(k_r10, 0u);
                u64 n   = len_ins.imm_u64();
                u64 off = 0u;
                while (off + 8u <= n) { e_str_gp(k_r10, k_r11, static_cast<i32>(off), 8u); off += 8u; }
                while (off < n)       { e_str_gp(k_r10, k_r11, static_cast<i32>(off), 1u); ++off; }
            } else {
                stage_call_args_3(m_fn.inst_op(ins, 0), m_fn.inst_op(ins, 1), m_fn.inst_op(ins, 2));
                e_movzx_b(k_rsi, k_rsi);
                e_call_sym(sym_ref_kind_t::external_rt, 0u, "memset");
            }
            break;
        }

        case op_t::atomic_rmw: {
            bool is64 = (ins.ty == val_ty_t::i64 || ins.ty == val_ty_t::ptr);
            u32  sz   = std::max<u32>(1u, val_ty_bytes(ins.ty));
            u8   ptr  = load_gp_val(m_fn.inst_op(ins, 0), k_r11);
            e_str_gp(ptr, k_rbp, m_abi_tmp_rbp_off, 8u);
            u8   arg  = load_gp_val(m_fn.inst_op(ins, 1), k_r10);
            e_str_gp(arg, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            e_str_gp(k_rax, k_rbp, m_abi_tmp_rbp_off + 16, 8u);

            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
            if (ins.rmw() == rmw_op_t::xchg) {
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                if (sz == 2u) eb(0x66u);
                rex(is64, k_r10, 0u, k_r11, sz == 1u);
                eb(sz == 1u ? 0x86u : 0x87u); // xchg [r11], r10 (implicitly locked)
                modrm_mem(k_r10, k_r11, 0);
            } else if (ins.rmw() == rmw_op_t::add || ins.rmw() == rmw_op_t::sub) {
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                if (ins.rmw() == rmw_op_t::sub) {
                    rex(is64, 0u, 0u, k_r10);
                    eb(0xf7u);
                    modrm_rr(3u, k_r10); // neg r10
                }
                eb(0xf0u); // lock
                if (sz == 2u) eb(0x66u);
                rex(is64, k_r10, 0u, k_r11, sz == 1u);
                eb(0x0fu);
                eb(sz == 1u ? 0xc0u : 0xc1u); // xadd [r11], r10
                modrm_mem(k_r10, k_r11, 0);
            } else {
                // CAS loop for atomic and/or/xor.
                e_ldr_gp(k_rax, k_r11, 0, sz);
                u32 loop_off = cur_off();
                e_mov_rr(k_r10, k_rax, true);
                e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 24, 8u); // save old
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                u8 opc = (ins.rmw() == rmw_op_t::and_op) ? 0x21u : (ins.rmw() == rmw_op_t::or_op ? 0x09u : 0x31u);
                e_alu_rr(opc, k_r10, k_rax, is64);
                eb(0xf0u); // lock cmpxchg [r11], r10
                if (sz == 2u) eb(0x66u);
                rex(is64, k_r10, 0u, k_r11, sz == 1u);
                eb(0x0fu);
                eb(sz == 1u ? 0xb0u : 0xb1u);
                modrm_mem(k_r10, k_r11, 0);
                eb(0x0fu); eb(0x85u); // jne loop
                i32 rel = static_cast<i32>(loop_off) - static_cast<i32>(cur_off() + 4u);
                ed(static_cast<u32>(rel));
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            }
            e_ldr_gp(k_rax, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::atomic_cas: {
            val_ty_t ety  = m_fn.insts[m_fn.inst_op(ins, 1)].ty;
            bool     is64 = (ety == val_ty_t::i64 || ety == val_ty_t::ptr);
            u32      sz   = std::max<u32>(1u, val_ty_bytes(ety));
            e_str_gp(k_rax, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            u8 ptr = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            e_str_gp(ptr, k_rbp, m_abi_tmp_rbp_off, 8u);
            u8 expv = load_gp_val(m_fn.inst_op(ins, 1), k_r10);
            e_str_gp(expv, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            u8 desv = load_gp_val(m_fn.inst_op(ins, 2), k_r10);
            e_str_gp(desv, k_rbp, m_abi_tmp_rbp_off + 16, 8u);

            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_ldr_gp(k_rax, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
            eb(0xf0u); // lock cmpxchg [r11], r10
            if (sz == 2u) eb(0x66u);
            rex(is64, k_r10, 0u, k_r11, sz == 1u);
            eb(0x0fu);
            eb(sz == 1u ? 0xb0u : 0xb1u);
            modrm_mem(k_r10, k_r11, 0);
            if (ins.ty == val_ty_t::i1)
                e_setcc(xcc_e, k_r10);
            else
                e_mov_rr(k_r10, k_rax, is64);
            e_ldr_gp(k_rax, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            commit_gp_dst(iid, k_r10);
            break;
        }

        case op_t::fence:
            e_mfence();
            break;

        case op_t::trap:
            e_ud2();
            break;

        case op_t::va_start: {
            // SysV AMD64 struct __va_list_tag (24 bytes):
            //   0: i32 gp_offset, 4: i32 fp_offset, 8: ptr overflow_arg_area, 16: ptr reg_save_area
            u8 ap = load_gp_val(m_fn.inst_op(ins, 0), k_r11);
            if (ap != k_r11) e_mov_rr(k_r11, ap, true);
            e_mov_imm64(k_r10, std::min<u32>(6u, m_abi_layout.gp_used) * 8u);
            e_str_gp(k_r10, k_r11, 0, 4u);
            e_mov_imm64(k_r10, 48u + std::min<u32>(8u, m_abi_layout.sse_used) * 16u);
            e_str_gp(k_r10, k_r11, 4, 4u);
            e_lea_mem(k_r10, k_rbp, 16 + static_cast<i32>(m_abi_layout.stk_used));
            e_str_gp(k_r10, k_r11, 8, 8u);
            e_lea_mem(k_r10, k_rbp, m_va_rsa_base);
            e_str_gp(k_r10, k_r11, 16, 8u);
            break;
        }

        case op_t::va_copy: {
            u8 dst = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            e_str_gp(dst, k_rbp, m_abi_tmp_rbp_off, 8u);
            u8 src = load_gp_val(m_fn.inst_op(ins, 1), k_r11);
            e_str_gp(src, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            for (i32 off = 0; off < 24; off += 8) {
                e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                e_ldr_gp(k_r10, k_r11, off, 8u);
                e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
                e_str_gp(k_r10, k_r11, off, 8u);
            }
            break;
        }

        case op_t::va_end:
            break;

        case op_t::select: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 cond = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            e_test_bit0(cond);
            eb(0x0fu); eb(0x84u); // jz false_lbl
            u32 jz_off = cur_off();
            ed(0u);
            if (is_float_ty(ins.ty)) {
                bool is_d = (ins.ty == val_ty_t::f64);
                u8   tv   = load_fp_val(m_fn.inst_op(ins, 1), k_xmm14);
                if (tv != k_xmm14) e_mov_xmm_rr(k_xmm14, tv, is_d);
                eb(0xe9u);
                u32 jmp_off = cur_off();
                ed(0u);
                u32 f_off = cur_off();
                u8  fv    = load_fp_val(m_fn.inst_op(ins, 2), k_xmm14);
                if (fv != k_xmm14) e_mov_xmm_rr(k_xmm14, fv, is_d);
                u32 e_off = cur_off();
                patch32(jz_off, static_cast<u32>(f_off - (jz_off + 4u)));
                patch32(jmp_off, static_cast<u32>(e_off - (jmp_off + 4u)));
                commit_fp_dst(iid, k_xmm14, is_d);
            } else {
                u8 tv = load_gp_val(m_fn.inst_op(ins, 1), k_r10);
                if (tv != k_r10) e_mov_rr(k_r10, tv, true);
                eb(0xe9u);
                u32 jmp_off = cur_off();
                ed(0u);
                u32 f_off = cur_off();
                u8  fv    = load_gp_val(m_fn.inst_op(ins, 2), k_r10);
                if (fv != k_r10) e_mov_rr(k_r10, fv, true);
                u32 e_off = cur_off();
                patch32(jz_off, static_cast<u32>(f_off - (jz_off + 4u)));
                patch32(jmp_off, static_cast<u32>(e_off - (jmp_off + 4u)));
                commit_gp_dst(iid, k_r10);
            }
            break;
        }

        case op_t::call:
        case op_t::invoke:
            emit_call_or_invoke(bi, iid, next_bb);
            break;

        case op_t::resume: {
            u8 exn = load_gp_val(m_fn.inst_op(ins, 0), k_rdi);
            if (exn != k_rdi) e_mov_rr(k_rdi, exn, true);
            e_call_sym(sym_ref_kind_t::external_rt, 0u, "_Unwind_Resume");
            break;
        }

        case op_t::br:
            emit_phi_copies(bi, ins.bb_true());
            if (ins.bb_true() != next_bb)
                e_jmp_block(ins.bb_true());
            break;

        case op_t::cond_br: {
            u8 cond = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            e_test_bit0(cond);
            if (ins.bb_false() == next_bb) {
                e_jcc_block(xcc_ne, ins.bb_true());
            } else if (ins.bb_true() == next_bb) {
                e_jcc_block(xcc_e, ins.bb_false());
            } else {
                e_jcc_block(xcc_ne, ins.bb_true());
                e_jmp_block(ins.bb_false());
            }
            break;
        }

        case op_t::switch_op: {
            val_ty_t vty  = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            bool     is64 = (vty == val_ty_t::i64);
            u8       val  = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            if (!is64 && vty != val_ty_t::i32) {
                normalize_int(k_r10, val, vty, true);
                val = k_r10;
            }
            for (const switch_case_t& sc : m_fn.switch_cases(ins)) {
                e_mov_imm64(k_r11, static_cast<u64>(sc.value));
                e_alu_rr(0x39u, val, k_r11, is64);
                e_jcc_block(xcc_e, sc.block_id);
            }
            if (ins.bb_true() != next_bb)
                e_jmp_block(ins.bb_true());
            break;
        }

        case op_t::ret:
            emit_ret(ins);
            break;

        case op_t::unreachable:
            e_ud2();
            break;

        default:
            break;
        }
    }

    bool emit_i128_inst(u32 iid) {
        const inst_t& ins = m_fn.insts[iid];
        switch (ins.op) {
        case op_t::load: {
            u8 ptr = load_gp_val(m_fn.inst_op(ins, 0), k_r11);
            if (ptr != k_r11) e_mov_rr(k_r11, ptr, true);
            e_ldr_gp(k_r10, k_r11, 0, 8u);
            e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_ldr_gp(k_r10, k_r11, 8, 8u);
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
            store_i128(iid, k_r11, k_r10);
            return true;
        }
        case op_t::zext: {
            u8       src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            if (sty == val_ty_t::i32)      e_mov_rr(k_r10, src, false);
            else if (sty == val_ty_t::i64) e_mov_rr(k_r10, src, true);
            else                           normalize_int(k_r10, src, sty, false);
            e_mov_imm64(k_r11, 0u);
            store_i128(iid, k_r10, k_r11);
            return true;
        }
        case op_t::sext: {
            u8       src = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            if (sty == val_ty_t::i1) {
                e_mov_rr(k_r10, src, true);
                e_shift_imm(4u, k_r10, 63u, true);
                e_shift_imm(7u, k_r10, 63u, true);
            } else if (sty == val_ty_t::i8)  e_movsx_b(k_r10, src, true);
            else if (sty == val_ty_t::i16)   e_movsx_w(k_r10, src, true);
            else if (sty == val_ty_t::i32)   e_movsxd(k_r10, src);
            else                             e_mov_rr(k_r10, src, true);
            e_mov_rr(k_r11, k_r10, true);
            e_shift_imm(7u, k_r11, 63u, true);
            store_i128(iid, k_r10, k_r11);
            return true;
        }
        case op_t::trunc: {
            load_i128(m_fn.inst_op(ins, 0), k_r10, k_r11);
            switch (ins.ty) {
            case val_ty_t::i1:  e_and_bit0(k_r10); break;
            case val_ty_t::i8:  e_movzx_b(k_r10, k_r10); break;
            case val_ty_t::i16: e_movzx_w(k_r10, k_r10); break;
            case val_ty_t::i32: e_mov_rr(k_r10, k_r10, false); break;
            default: break;
            }
            commit_gp_dst(iid, k_r10);
            return true;
        }
        case op_t::add:
        case op_t::sub:
        case op_t::and_op:
        case op_t::or_op:
        case op_t::xor_op: {
            load_i128(m_fn.inst_op(ins, 0), k_r10, k_r11);
            e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            load_i128(m_fn.inst_op(ins, 1), k_r10, k_r11);
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u); // a_lo
            if (ins.op == op_t::add) {
                e_alu_rr(0x01u, k_r11, k_r10, true); // a_lo += b_lo
                e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
                e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);  // a_hi
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 16, 8u); // b_hi
                e_alu_rr(0x11u, k_r11, k_r10, true);                // adc a_hi, b_hi
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            } else if (ins.op == op_t::sub) {
                e_alu_rr(0x29u, k_r11, k_r10, true); // a_lo -= b_lo
                e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
                e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
                e_alu_rr(0x19u, k_r11, k_r10, true); // sbb a_hi, b_hi
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            } else {
                u8 opc = (ins.op == op_t::and_op) ? 0x21u : (ins.op == op_t::or_op ? 0x09u : 0x31u);
                e_alu_rr(opc, k_r11, k_r10, true);
                e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
                e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
                e_alu_rr(opc, k_r11, k_r10, true);
                e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            }
            store_i128(iid, k_r10, k_r11);
            return true;
        }
        case op_t::mul: {
            e_str_gp(k_rax, k_rbp, m_abi_tmp_rbp_off + 32, 8u);
            e_str_gp(k_rdx, k_rbp, m_abi_tmp_rbp_off + 40, 8u);
            load_i128(m_fn.inst_op(ins, 0), k_r10, k_r11);
            e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);      // a_lo
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);  // a_hi
            load_i128(m_fn.inst_op(ins, 1), k_r10, k_r11);
            e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 16, 8u); // b_lo
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 24, 8u); // b_hi

            e_ldr_gp(k_rax, k_rbp, m_abi_tmp_rbp_off, 8u); // a_lo
            // mul r10 -> rdx:rax = a_lo * b_lo
            rex(true, 0u, 0u, k_r10);
            eb(0xf7u);
            modrm_rr(4u, k_r10);
            e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);      // a_lo
            e_imul_rr(k_r10, k_r11, true);                      // a_lo * b_hi
            e_alu_rr(0x01u, k_rdx, k_r10, true);
            e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 8, 8u);  // a_hi
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 16, 8u); // b_lo
            e_imul_rr(k_r10, k_r11, true);                      // a_hi * b_lo
            e_alu_rr(0x01u, k_rdx, k_r10, true);

            e_mov_rr(k_r10, k_rax, true);
            e_mov_rr(k_r11, k_rdx, true);
            e_ldr_gp(k_rax, k_rbp, m_abi_tmp_rbp_off + 32, 8u);
            e_ldr_gp(k_rdx, k_rbp, m_abi_tmp_rbp_off + 40, 8u);
            store_i128(iid, k_r10, k_r11);
            return true;
        }
        case op_t::sdiv:
        case op_t::udiv:
        case op_t::srem:
        case op_t::urem: {
            load_i128(m_fn.inst_op(ins, 0), k_rdi, k_rsi);
            load_i128(m_fn.inst_op(ins, 1), k_rdx, k_rcx);
            const char* fn_name = (ins.op == op_t::sdiv) ? "__divti3"
                                : (ins.op == op_t::udiv) ? "__udivti3"
                                : (ins.op == op_t::srem) ? "__modti3" : "__umodti3";
            e_call_sym(sym_ref_kind_t::external_rt, 0u, fn_name);
            store_i128(iid, k_rax, k_rdx);
            return true;
        }
        case op_t::icmp_eq:
        case op_t::icmp_ne: {
            load_i128(m_fn.inst_op(ins, 0), k_r10, k_r11);
            e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            load_i128(m_fn.inst_op(ins, 1), k_r10, k_r11);
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_alu_rr(0x31u, k_r10, k_r11, true); // lo ^ lo
            e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
            e_alu_rr(0x31u, k_r10, k_r11, true); // hi ^ hi
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 24, 8u);
            e_alu_rr(0x09u, k_r10, k_r11, true); // or -> sets ZF
            e_setcc(ins.op == op_t::icmp_eq ? xcc_e : xcc_ne, k_r10);
            commit_gp_dst(iid, k_r10);
            return true;
        }
        case op_t::icmp_slt:
        case op_t::icmp_sle:
        case op_t::icmp_sgt:
        case op_t::icmp_sge:
        case op_t::icmp_ult:
        case op_t::icmp_ule:
        case op_t::icmp_ugt:
        case op_t::icmp_uge: {
            bool is_sgn = (ins.op == op_t::icmp_slt || ins.op == op_t::icmp_sle
                           || ins.op == op_t::icmp_sgt || ins.op == op_t::icmp_sge);
            bool swap   = (ins.op == op_t::icmp_sgt || ins.op == op_t::icmp_ugt
                           || ins.op == op_t::icmp_sle || ins.op == op_t::icmp_ule);
            bool inv    = (ins.op == op_t::icmp_sge || ins.op == op_t::icmp_uge
                           || ins.op == op_t::icmp_sle || ins.op == op_t::icmp_ule);
            load_i128(m_fn.inst_op(ins, swap ? 1u : 0u), k_r10, k_r11);
            e_str_gp(k_r10, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            load_i128(m_fn.inst_op(ins, swap ? 0u : 1u), k_r10, k_r11);
            e_str_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u); // lhs_lo
            e_alu_rr(0x39u, k_r11, k_r10, true);           // cmp lhs_lo, rhs_lo (sets CF)
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
            e_ldr_gp(k_r10, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
            e_alu_rr(0x19u, k_r11, k_r10, true);           // sbb lhs_hi, rhs_hi
            x64_cc_t cc = is_sgn ? xcc_l : xcc_b;
            if (inv) cc = static_cast<x64_cc_t>(static_cast<u8>(cc) ^ 1u);
            e_setcc(cc, k_r10);
            commit_gp_dst(iid, k_r10);
            return true;
        }
        case op_t::shl:
        case op_t::lshr:
        case op_t::ashr: {
            e_str_gp(k_rcx, k_rbp, m_abi_tmp_rbp_off + 32, 8u);
            load_i128(m_fn.inst_op(ins, 1), k_r10, k_r11);
            e_mov_rr(k_rcx, k_r10, true);
            // cl &= 127
            rex(false, 0u, 0u, k_rcx);
            eb(0x83u);
            modrm_rr(4u, k_rcx);
            eb(127u);
            load_i128(m_fn.inst_op(ins, 0), k_r10, k_r11);
            // test cl, 64 -> jnz ge64
            eb(0xf6u); modrm_rr(0u, k_rcx); eb(64u);
            eb(0x0fu); eb(0x85u);
            u32 jge_off = cur_off();
            ed(0u);
            // amt < 64: shld/shrd with cl!
            if (ins.op == op_t::shl) {
                // shld r11, r10, cl: 4D 0F A5 D3
                rex(true, k_r10, 0u, k_r11); eb(0x0fu); eb(0xa5u); modrm_rr(k_r10, k_r11);
                e_shift_cl(4u, k_r10, true);
            } else {
                // shrd r10, r11, cl: 4D 0F AD DA
                rex(true, k_r11, 0u, k_r10); eb(0x0fu); eb(0xadu); modrm_rr(k_r11, k_r10);
                e_shift_cl(ins.op == op_t::ashr ? 7u : 5u, k_r11, true);
            }
            eb(0xe9u);
            u32 jmp_off = cur_off();
            ed(0u);
            u32 ge64_off = cur_off();
            if (ins.op == op_t::shl) {
                e_mov_rr(k_r11, k_r10, true);
                e_shift_cl(4u, k_r11, true); // x86-64 64-bit shift masks cl by 63!
                e_mov_imm64(k_r10, 0u);
            } else if (ins.op == op_t::lshr) {
                e_mov_rr(k_r10, k_r11, true);
                e_shift_cl(5u, k_r10, true);
                e_mov_imm64(k_r11, 0u);
            } else {
                e_mov_rr(k_r10, k_r11, true);
                e_shift_cl(7u, k_r10, true);
                e_shift_imm(7u, k_r11, 63u, true);
            }
            u32 done_off = cur_off();
            patch32(jge_off, static_cast<u32>(ge64_off - (jge_off + 4u)));
            patch32(jmp_off, static_cast<u32>(done_off - (jmp_off + 4u)));
            e_ldr_gp(k_rcx, k_rbp, m_abi_tmp_rbp_off + 32, 8u);
            store_i128(iid, k_r10, k_r11);
            return true;
        }
        case op_t::select: {
            u8 cond = load_gp_val(m_fn.inst_op(ins, 0), k_r10);
            e_test_bit0(cond);
            eb(0x0fu); eb(0x84u);
            u32 jz_off = cur_off();
            ed(0u);
            load_i128(m_fn.inst_op(ins, 1), k_r10, k_r11);
            eb(0xe9u);
            u32 jmp_off = cur_off();
            ed(0u);
            u32 f_off = cur_off();
            load_i128(m_fn.inst_op(ins, 2), k_r10, k_r11);
            u32 e_off = cur_off();
            patch32(jz_off, static_cast<u32>(f_off - (jz_off + 4u)));
            patch32(jmp_off, static_cast<u32>(e_off - (jmp_off + 4u)));
            store_i128(iid, k_r10, k_r11);
            return true;
        }
        default:
            return false;
        }
    }

    void stage_call_args_3(u32 a0, u32 a1, u32 a2) {
        u8 r0 = load_gp_val(a0, k_r10);
        e_str_gp(r0, k_rbp, m_abi_tmp_rbp_off, 8u);
        u8 r1 = load_gp_val(a1, k_r10);
        e_str_gp(r1, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
        u8 r2 = load_gp_val(a2, k_r10);
        e_str_gp(r2, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
        e_ldr_gp(k_rdi, k_rbp, m_abi_tmp_rbp_off, 8u);
        e_ldr_gp(k_rsi, k_rbp, m_abi_tmp_rbp_off + 8, 8u);
        e_ldr_gp(k_rdx, k_rbp, m_abi_tmp_rbp_off + 16, 8u);
    }

    void emit_call_or_invoke(u32 bi, u32 iid, u32 next_bb) {
        const inst_t&    ins    = m_fn.insts[iid];
        bool             is_inv = (ins.op == op_t::invoke);
        const abi_sig_t& csig   = ins.sig_id != invalid_id
                                      ? m_mod.sigs[ins.sig_id]
                                      : m_mod.funcs[ins.target_id].sig;

        std::size_t arg_off   = 0u;
        u32         callee_id = invalid_id;
        if (ins.target_id == invalid_id)
            callee_id = m_fn.inst_op(ins, arg_off++);

        u32 ret_dst_id = invalid_id;
        if (csig.ret.kind == abi_kind_t::sret || csig.ret.kind == abi_kind_t::coerce)
            ret_dst_id = m_fn.inst_op(ins, arg_off++);

        std::vector<u32>       arg_val_ids;
        std::vector<abi_arg_t> arg_abis;
        if (csig.ret.kind == abi_kind_t::sret) {
            arg_val_ids.push_back(ret_dst_id);
            arg_abis.push_back(csig.ret);
        }
        for (const abi_arg_t& pa : csig.params) {
            if (pa.kind == abi_kind_t::ignore)
                continue;
            arg_val_ids.push_back(m_fn.inst_op(ins, arg_off++));
            arg_abis.push_back(pa);
        }
        std::vector<val_ty_t> vararg_tys;
        while (arg_off < ins.op_count()) {
            u32      vid = m_fn.inst_op(ins, arg_off++);
            val_ty_t vt  = m_fn.insts[vid].ty;
            vararg_tys.push_back(vt);
            arg_val_ids.push_back(vid);
            abi_arg_t va;
            va.kind      = abi_kind_t::direct;
            va.direct_ty = vt;
            arg_abis.push_back(va);
        }

        x64_abi_layout_t cl = layout_x64_sig(csig, &vararg_tys);

        // 1. Place stack arguments into [rsp + pl.stack_off].
        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            const x64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            u32                    vid = arg_val_ids[i];
            if (pl.kind != x64_param_loc_t::kind_t::stack)
                continue;

            if (abi.kind == abi_kind_t::coerce || abi.kind == abi_kind_t::byval) {
                u8  src = load_gp_val(vid, k_r11);
                if (src != k_r11) e_mov_rr(k_r11, src, true);
                u32 off = 0u;
                while (off + 8u <= abi.size) {
                    e_ldr_gp(k_r10, k_r11, static_cast<i32>(off), 8u);
                    e_str_gp(k_r10, k_rsp, static_cast<i32>(pl.stack_off + off), 8u);
                    off += 8u;
                }
                while (off < abi.size) {
                    e_ldr_gp(k_r10, k_r11, static_cast<i32>(off), 1u);
                    e_str_gp(k_r10, k_rsp, static_cast<i32>(pl.stack_off + off), 1u);
                    ++off;
                }
            } else if (pl.elem_ty == val_ty_t::i128) {
                load_i128(vid, k_r10, k_r11);
                e_str_gp(k_r10, k_rsp, static_cast<i32>(pl.stack_off), 8u);
                e_str_gp(k_r11, k_rsp, static_cast<i32>(pl.stack_off + 8u), 8u);
            } else if (is_float_ty(pl.elem_ty)) {
                u8 r = load_fp_val(vid, k_xmm14);
                e_str_xmm(r, k_rsp, static_cast<i32>(pl.stack_off), val_ty_bytes(pl.elem_ty));
            } else {
                u8 r = load_gp_val(vid, k_r10);
                if (abi.zext)      normalize_int(k_r10, r, pl.elem_ty, false), r = k_r10;
                else if (abi.sext) normalize_int(k_r10, r, pl.elem_ty, true), r = k_r10;
                e_str_gp(r, k_rsp, static_cast<i32>(pl.stack_off), 8u);
            }
        }

        // 2. Stage indirect callee and coerce arg pointers into abi_tmp before reg moves.
        if (callee_id != invalid_id) {
            u8 cf = load_gp_val(callee_id, k_r10);
            e_str_gp(cf, k_rbp, m_abi_tmp_rbp_off, 8u);
        }
        if (csig.ret.kind == abi_kind_t::coerce && ret_dst_id != invalid_id) {
            u8 rd = load_gp_val(ret_dst_id, k_r10);
            e_str_gp(rd, k_rbp, m_abi_tmp_rbp_off + 184, 8u);
        }

        struct coerce_stage_t {
            std::size_t arg_idx = 0u;
            i32         tmp_off = 0;
        };
        std::vector<coerce_stage_t> staged_coerces;
        i32                         tmp_cur = 8;
        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            if (cl.params[i].kind == x64_param_loc_t::kind_t::coerce_reg) {
                u8  p   = load_gp_val(arg_val_ids[i], k_r10);
                i32 off = m_abi_tmp_rbp_off + tmp_cur;
                e_str_gp(p, k_rbp, off, 8u);
                staged_coerces.push_back(coerce_stage_t{i, off});
                tmp_cur += 8;
            }
        }

        struct mv_t { u8 dst_reg; u8 src_reg; bool is_d; };
        std::vector<mv_t>        gp_assigns;
        std::vector<mv_t>        fp_assigns;
        std::vector<std::size_t> def_gp;
        std::vector<std::size_t> def_fp;

        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            const x64_param_loc_t& pl  = cl.params[i];
            u32                    vid = arg_val_ids[i];
            const vreg_loc_t&      vl  = m_ra.locs[vid];

            if (pl.kind == x64_param_loc_t::kind_t::gp_reg) {
                if (vl.kind == alloc_kind_t::phys_reg)
                    gp_assigns.push_back(mv_t{pl.reg0, vl.reg, true});
                else
                    def_gp.push_back(i);
            } else if (pl.kind == x64_param_loc_t::kind_t::fp_reg) {
                bool is_d = (pl.elem_ty == val_ty_t::f64);
                if (vl.kind == alloc_kind_t::phys_reg)
                    fp_assigns.push_back(mv_t{pl.reg0, vl.reg, is_d});
                else
                    def_fp.push_back(i);
            } else if (pl.kind == x64_param_loc_t::kind_t::gp_pair) {
                def_gp.push_back(i);
            }
        }

        emit_parallel_reg_moves(gp_assigns, false);
        emit_parallel_reg_moves(fp_assigns, true);

        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            const x64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            if (pl.kind == x64_param_loc_t::kind_t::gp_reg && m_ra.locs[arg_val_ids[i]].kind == alloc_kind_t::phys_reg) {
                if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
                else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
            }
        }

        for (std::size_t i : def_gp) {
            const x64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            u32                    vid = arg_val_ids[i];
            if (pl.kind == x64_param_loc_t::kind_t::gp_pair) {
                load_i128(vid, pl.reg0, pl.reg1);
            } else {
                u8 r = load_gp_val(vid, pl.reg0);
                if (r != pl.reg0) e_mov_rr(pl.reg0, r, true);
                if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
                else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
            }
        }
        for (std::size_t i : def_fp) {
            const x64_param_loc_t& pl  = cl.params[i];
            u32                    vid = arg_val_ids[i];
            u8                     r   = load_fp_val(vid, pl.reg0);
            if (r != pl.reg0) e_mov_xmm_rr(pl.reg0, r, pl.elem_ty == val_ty_t::f64);
        }

        // Load coerced struct eightbytes from staged pointers.
        for (const coerce_stage_t& st : staged_coerces) {
            const x64_param_loc_t& pl  = cl.params[st.arg_idx];
            const abi_arg_t&       abi = arg_abis[st.arg_idx];
            e_ldr_gp(k_r11, k_rbp, st.tmp_off, 8u);
            for (u8 k = 0u; k < pl.eb_count; ++k) {
                u8  dst_r = (k == 0u) ? pl.reg0 : pl.reg1;
                u32 boff  = static_cast<u32>(k) * 8u;
                u32 rem   = abi.size > boff ? std::min<u32>(8u, abi.size - boff) : 0u;
                if (pl.eb_fp[k]) {
                    e_ldr_xmm(dst_r, k_r11, static_cast<i32>(boff), val_ty_bytes(pl.eb_ty[k]));
                } else if (rem == 8u || rem == 4u || rem == 2u || rem == 1u) {
                    e_ldr_gp(dst_r, k_r11, static_cast<i32>(boff), rem);
                } else {
                    e_mov_imm64(dst_r, 0u);
                    for (u32 b = 0u; b < rem; ++b) {
                        e_ldr_gp(k_r10, k_r11, static_cast<i32>(boff + b), 1u);
                        if (b > 0u) e_shift_imm(4u, k_r10, static_cast<u8>(b * 8u), true);
                        e_alu_rr(0x09u, dst_r, k_r10, true);
                    }
                }
            }
        }

        // SysV AMD64 variadic ABI: %al = number of vector args in XMM0..XMM7.
        if (csig.is_variadic)
            e_mov_imm64(k_rax, std::min<u32>(8u, cl.sse_used));

        // 3. Emit call / invoke.
        u32 call_start = cur_off();
        if (callee_id != invalid_id) {
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off, 8u);
            e_call_reg(k_r11);
        } else {
            e_call_sym(sym_ref_kind_t::func, ins.target_id);
        }
        u32 call_end = cur_off();

        if (is_inv) {
            eh_call_site_t cs;
            cs.start_off = call_start;
            cs.length    = call_end - call_start;
            cs.lpad_off  = ins.bb_false();
            const block_t& lp_blk = m_fn.blocks[ins.bb_false()];
            if (!lp_blk.insts.empty() && m_fn.insts[lp_blk.insts[0]].op == op_t::landingpad) {
                const inst_t& lp = m_fn.insts[lp_blk.insts[0]];
                cs.has_cleanup   = lp.lp_cleanup();
                auto lp_cg = m_fn.catch_globals(lp);
                cs.catch_globals.assign(lp_cg.begin(), lp_cg.end());
            }
            m_out.call_sites.push_back(std::move(cs));
        }

        // 4. Store return value.
        if (csig.ret.kind == abi_kind_t::direct) {
            if (csig.ret.direct_ty == val_ty_t::i128) {
                store_i128(iid, k_rax, k_rdx);
            } else if (is_float_ty(csig.ret.direct_ty)) {
                commit_fp_dst(iid, 0u, csig.ret.direct_ty == val_ty_t::f64);
            } else {
                commit_gp_dst(iid, k_rax);
            }
        } else if (csig.ret.kind == abi_kind_t::coerce && ret_dst_id != invalid_id) {
            e_ldr_gp(k_r11, k_rbp, m_abi_tmp_rbp_off + 184, 8u);
            u32 gp_i  = 0u;
            u32 fp_i  = 0u;
            for (std::size_t k = 0u; k < csig.ret.coerce_tys.size(); ++k) {
                val_ty_t ct   = csig.ret.coerce_tys[k];
                u32      boff = static_cast<u32>(k) * 8u;
                u32      rem  = csig.ret.size > boff ? std::min<u32>(8u, csig.ret.size - boff) : 0u;
                if (is_float_ty(ct)) {
                    e_str_xmm(static_cast<u8>(fp_i++), k_r11, static_cast<i32>(boff), val_ty_bytes(ct));
                } else {
                    u8 src_r = (gp_i++ == 0u) ? k_rax : k_rdx;
                    if (rem == 8u || rem == 4u || rem == 2u || rem == 1u) {
                        e_str_gp(src_r, k_r11, static_cast<i32>(boff), rem);
                    } else {
                        e_mov_rr(k_r10, src_r, true);
                        for (u32 b = 0u; b < rem; ++b) {
                            e_str_gp(k_r10, k_r11, static_cast<i32>(boff + b), 1u);
                            if (b + 1u < rem) e_shift_imm(5u, k_r10, 8u, true);
                        }
                    }
                }
            }
        }

        if (is_inv) {
            emit_phi_copies(bi, ins.bb_true());
            if (ins.bb_true() != next_bb)
                e_jmp_block(ins.bb_true());
        }
    }

    void emit_tail_call(u32 iid) {
        const inst_t&    ins  = m_fn.insts[iid];
        const abi_sig_t& csig = ins.sig_id != invalid_id ? m_mod.sigs[ins.sig_id] : m_mod.funcs[ins.target_id].sig;
        x64_abi_layout_t cl   = layout_x64_sig(csig);

        std::vector<abi_arg_t> arg_abis;
        arg_abis.reserve(cl.params.size());
        for (const abi_arg_t& pa : csig.params) {
            if (pa.kind != abi_kind_t::ignore)
                arg_abis.push_back(pa);
        }

        struct mv_t {
            u8   dst_reg = 0u;
            u8   src_reg = 0u;
            bool is_d    = true;
        };
        std::vector<mv_t>        gp_assigns;
        std::vector<mv_t>        fp_assigns;
        std::vector<std::size_t> def_gp;
        std::vector<std::size_t> def_fp;

        for (std::size_t i = 0u; i < cl.params.size(); ++i) {
            const x64_param_loc_t& pl  = cl.params[i];
            u32                    vid = m_fn.inst_op(ins, i);
            const vreg_loc_t&      vl  = m_ra.locs[vid];
            if (pl.kind == x64_param_loc_t::kind_t::gp_reg) {
                if (vl.kind == alloc_kind_t::phys_reg)
                    gp_assigns.push_back(mv_t{pl.reg0, vl.reg, true});
                else
                    def_gp.push_back(i);
            } else if (pl.kind == x64_param_loc_t::kind_t::fp_reg) {
                bool is_d = (pl.elem_ty == val_ty_t::f64);
                if (vl.kind == alloc_kind_t::phys_reg)
                    fp_assigns.push_back(mv_t{pl.reg0, vl.reg, is_d});
                else
                    def_fp.push_back(i);
            }
        }

        emit_parallel_reg_moves(gp_assigns, false);
        emit_parallel_reg_moves(fp_assigns, true);

        for (std::size_t i = 0u; i < cl.params.size(); ++i) {
            const x64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            if (pl.kind == x64_param_loc_t::kind_t::gp_reg
                && m_ra.locs[m_fn.inst_op(ins, i)].kind == alloc_kind_t::phys_reg) {
                if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
                else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
            }
        }
        for (std::size_t i : def_gp) {
            const x64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            u8                     r   = load_gp_val(m_fn.inst_op(ins, i), pl.reg0);
            if (r != pl.reg0) e_mov_rr(pl.reg0, r, true);
            if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
            else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
        }
        for (std::size_t i : def_fp) {
            const x64_param_loc_t& pl   = cl.params[i];
            bool                   is_d = (pl.elem_ty == val_ty_t::f64);
            u8                     r    = load_fp_val(m_fn.inst_op(ins, i), pl.reg0);
            if (r != pl.reg0) e_mov_xmm_rr(pl.reg0, r, is_d);
        }

        emit_epilogue_no_ret();
        e_jmp_sym(sym_ref_kind_t::func, ins.target_id);
    }

    void emit_ret(const inst_t& ins) {
        const abi_arg_t& ret = m_fn.sig.ret;
        if (ret.kind == abi_kind_t::sret) {
            // SysV AMD64 §3.2.3: return the hidden sret pointer in %rax.
            e_ldr_gp(k_rax, k_rbp, m_sret_save_off, 8u);
        } else if (ret.kind == abi_kind_t::direct && ins.op_count() != 0u) {
            if (ret.direct_ty == val_ty_t::i128) {
                load_i128(m_fn.inst_op(ins, 0), k_rax, k_rdx);
            } else if (is_float_ty(ret.direct_ty)) {
                u8 r = load_fp_val(m_fn.inst_op(ins, 0), 0u);
                if (r != 0u) e_mov_xmm_rr(0u, r, ret.direct_ty == val_ty_t::f64);
            } else {
                u8 r = load_gp_val(m_fn.inst_op(ins, 0), k_rax);
                if (r != k_rax) e_mov_rr(k_rax, r, true);
                if (ret.zext)      normalize_int(k_rax, k_rax, ret.direct_ty, false);
                else if (ret.sext) normalize_int(k_rax, k_rax, ret.direct_ty, true);
            }
        } else if (ret.kind == abi_kind_t::coerce && ins.op_count() != 0u) {
            u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_r11);
            if (src != k_r11) e_mov_rr(k_r11, src, true);
            u32 gp_i = 0u;
            u32 fp_i = 0u;
            for (std::size_t k = 0u; k < ret.coerce_tys.size(); ++k) {
                val_ty_t ct   = ret.coerce_tys[k];
                u32      boff = static_cast<u32>(k) * 8u;
                u32      rem  = ret.size > boff ? std::min<u32>(8u, ret.size - boff) : 0u;
                if (is_float_ty(ct)) {
                    e_ldr_xmm(static_cast<u8>(fp_i++), k_r11, static_cast<i32>(boff), val_ty_bytes(ct));
                } else {
                    u8 dst_r = (gp_i++ == 0u) ? k_rax : k_rdx;
                    if (rem == 8u || rem == 4u || rem == 2u || rem == 1u) {
                        e_ldr_gp(dst_r, k_r11, static_cast<i32>(boff), rem);
                    } else {
                        e_mov_imm64(dst_r, 0u);
                        for (u32 b = 0u; b < rem; ++b) {
                            e_ldr_gp(k_r10, k_r11, static_cast<i32>(boff + b), 1u);
                            if (b > 0u) e_shift_imm(4u, k_r10, static_cast<u8>(b * 8u), true);
                            e_alu_rr(0x09u, dst_r, k_r10, true);
                        }
                    }
                }
            }
        }
        emit_epilogue();
    }

    void patch_branches() {
        for (const branch_fixup_t& fx : m_fixups) {
            u32 target_off = m_block_offsets[fx.target_bb];
            i32 rel        = static_cast<i32>(target_off) - static_cast<i32>(fx.off + 4u);
            patch32(fx.off, static_cast<u32>(rel));
        }
        for (eh_call_site_t& cs : m_out.call_sites)
            cs.lpad_off = m_block_offsets[cs.lpad_off];
    }

    std::string format_asm_dump() const {
        std::ostringstream os;
        os << "  .text\n";
        if (m_fn.linkage != linkage_t::internal)
            os << "  .globl " << m_fn.name << "\n";
        os << "  .type " << m_fn.name << ", @function\n";
        os << m_fn.name << ":\n";
        for (std::size_t off = 0u; off < m_out.code.size(); off += 16u) {
            os << "  .byte ";
            std::size_t end = std::min(m_out.code.size(), off + 16u);
            for (std::size_t i = off; i < end; ++i) {
                if (i > off) os << ", ";
                char buf[8];
                std::snprintf(buf, sizeof(buf), "0x%02x", m_out.code[i]);
                os << buf;
            }
            os << "\n";
        }
        os << "  .size " << m_fn.name << ", .-" << m_fn.name << "\n\n";
        return os.str();
    }

    const module_t&             m_mod;
    const func_t&               m_fn;
    u32                         m_opt_level = 0u;
    bool                        m_emit_asm  = false;
    compiled_func_t             m_out;
    regalloc_result_t           m_ra;
    x64_abi_layout_t            m_abi_layout;

    std::vector<u8>             m_saved_gp;
    std::vector<i32>            m_saved_gp_off;
    i32                         m_sret_save_off   = 0;
    i32                         m_va_rsa_base     = 0;
    std::vector<i32>            m_alloca_rbp_off;
    i32                         m_spill_rbp_base  = 0;
    i32                         m_abi_tmp_rbp_off = 0;
    u32                         m_out_args_size   = 0u;
    u32                         m_frame_below_rbp = 0u;
    bool                        m_has_alloca       = false;
    bool                        m_has_coerce_param = false;
    bool                        m_is_frameless     = false;

    std::vector<u32>            m_block_offsets;
    std::vector<branch_fixup_t> m_fixups;
};

} // namespace

compiled_func_t codegen_x86_64(const module_t& mod, const func_t& fn, u32 opt_level, bool emit_asm) {
    x64_emitter_t em(mod, fn, opt_level, emit_asm);

    return em.run();
}

} // namespace xf::backend::detail
