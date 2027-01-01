#include "native_common.hh"

#include <algorithm>
#include <bit>
#include <cstring>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/ir/abi.hh"

namespace xf::backend::detail {

namespace {

// Dedicated scratch registers (never allocated by linear-scan):
//   GP: x15, x16, x17
//   FP: v16, v17
// Frame/Link/Stack: x29 (FP), x30 (LR), x31 (SP/XZR)
inline constexpr u8 k_x15 = 15u;
inline constexpr u8 k_x16 = 16u;
inline constexpr u8 k_x17 = 17u;
inline constexpr u8 k_fp  = 29u;
inline constexpr u8 k_lr  = 30u;
inline constexpr u8 k_sp  = 31u;
inline constexpr u8 k_xzr = 31u;

inline constexpr u8 k_v16 = 16u;
inline constexpr u8 k_v17 = 17u;
inline constexpr u8 k_v18 = 18u;

// AArch64 condition codes.
enum a64_cond_t : u8 {
    cc_eq = 0x0,
    cc_ne = 0x1,
    cc_cs = 0x2, // unsigned >= (HS)
    cc_cc = 0x3, // unsigned <  (LO)
    cc_mi = 0x4,
    cc_pl = 0x5,
    cc_vs = 0x6,
    cc_vc = 0x7,
    cc_hi = 0x8, // unsigned >
    cc_ls = 0x9, // unsigned <=
    cc_ge = 0xa, // signed >=
    cc_lt = 0xb, // signed <
    cc_gt = 0xc, // signed >
    cc_le = 0xd, // signed <=
    cc_al = 0xe,
};

struct a64_param_loc_t {
    enum class kind_t : u8 {
        none = 0,
        gp_reg,
        fp_reg,
        gp_pair,      // i128 in 2 GP regs
        coerce_gp,    // 1..2 GP regs -> spilled into local slot
        coerce_fp,    // 1..4 FP regs (HFA) -> spilled into local slot
        stack,        // direct/indirect/i128/coerce on caller stack
    };

    kind_t          kind       = kind_t::none;
    u8              reg0       = 0u;
    u8              count      = 1u;
    val_ty_t        elem_ty    = val_ty_t::i64;
    u32             stack_off  = 0u; // offset from incoming SP (i.e. x29 + 16)
    u32             local_slot = 0u; // for coerce_gp / coerce_fp spilled slot
    u32             byte_size  = 0u;
};

struct a64_abi_layout_t {
    std::vector<a64_param_loc_t> params; // indexed by param target_id
    u32                          ngrn_used = 0u;
    u32                          nsrn_used = 0u;
    u32                          nsaa_used = 0u;
    bool                         has_sret  = false;
};

inline constexpr bool is_simd_reg_ty(val_ty_t t) noexcept {
    return t == val_ty_t::f32 || t == val_ty_t::f64 || t == val_ty_t::v64;
}

inline constexpr bool is_fp_or_vec_ty(val_ty_t t) noexcept {
    return is_simd_reg_ty(t) || t == val_ty_t::v128;
}

u32 round_up(u32 v, u32 a) noexcept {
    return (v + a - 1u) & ~(a - 1u);
}

a64_abi_layout_t layout_a64_sig(const abi_sig_t& sig, const std::vector<val_ty_t>* vararg_tys = nullptr) {
    a64_abi_layout_t l;
    u32              ngrn = 0u;
    u32              nsrn = 0u;
    u32              nsaa = 0u;

    if (sig.ret.kind == abi_kind_t::sret) {
        l.has_sret = true;
        a64_param_loc_t sr;
        sr.kind      = a64_param_loc_t::kind_t::gp_reg;
        sr.reg0      = 8u; // x8
        sr.elem_ty   = val_ty_t::ptr;
        sr.byte_size = 8u;
        l.params.push_back(sr);
    }

    auto assign_direct = [&](val_ty_t vt) -> a64_param_loc_t {
        a64_param_loc_t pl;
        pl.elem_ty   = vt;
        pl.byte_size = val_ty_bytes(vt);
        if (vt == val_ty_t::i128) {
            if ((ngrn & 1u) != 0u)
                ++ngrn;
            if (ngrn + 2u <= 8u) {
                pl.kind = a64_param_loc_t::kind_t::gp_pair;
                pl.reg0 = static_cast<u8>(ngrn);
                ngrn += 2u;
            } else {
                ngrn         = 8u;
                nsaa         = round_up(nsaa, 16u);
                pl.kind      = a64_param_loc_t::kind_t::stack;
                pl.stack_off = nsaa;
                nsaa += 16u;
            }
        } else if (is_fp_or_vec_ty(vt)) {
            if (nsrn < 8u) {
                pl.kind = a64_param_loc_t::kind_t::fp_reg;
                pl.reg0 = static_cast<u8>(nsrn++);
            } else {
                if (vt == val_ty_t::v128)
                    nsaa = round_up(nsaa, 16u);
                pl.kind      = a64_param_loc_t::kind_t::stack;
                pl.stack_off = nsaa;
                nsaa += (vt == val_ty_t::v128) ? 16u : 8u;
            }
        } else {
            if (ngrn < 8u) {
                pl.kind = a64_param_loc_t::kind_t::gp_reg;
                pl.reg0 = static_cast<u8>(ngrn++);
            } else {
                pl.kind      = a64_param_loc_t::kind_t::stack;
                pl.stack_off = nsaa;
                nsaa += 8u;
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
        } else if (pa.kind == abi_kind_t::coerce) {
            a64_param_loc_t pl;
            pl.byte_size = std::max(pa.size, coerce_byte_size(pa));
            pl.count     = static_cast<u8>(pa.coerce_tys.size());
            pl.elem_ty   = pa.coerce_tys.empty() ? val_ty_t::i64 : pa.coerce_tys[0];
            if (!pa.coerce_tys.empty() && is_fp_or_vec_ty(pa.coerce_tys[0])) {
                if (nsrn + pl.count <= 8u) {
                    pl.kind = a64_param_loc_t::kind_t::coerce_fp;
                    pl.reg0 = static_cast<u8>(nsrn);
                    nsrn += pl.count;
                } else {
                    nsrn         = 8u;
                    u32 aln      = std::max<u32>(8u, pa.align);
                    nsaa         = round_up(nsaa, aln);
                    pl.kind      = a64_param_loc_t::kind_t::stack;
                    pl.stack_off = nsaa;
                    nsaa += round_up(pa.size, 8u);
                }
            } else {
                if (pa.align >= 16u && (ngrn & 1u) != 0u)
                    ++ngrn;
                if (ngrn + pl.count <= 8u) {
                    pl.kind = a64_param_loc_t::kind_t::coerce_gp;
                    pl.reg0 = static_cast<u8>(ngrn);
                    ngrn += pl.count;
                } else {
                    ngrn         = 8u;
                    u32 aln      = std::max<u32>(8u, pa.align);
                    nsaa         = round_up(nsaa, aln);
                    pl.kind      = a64_param_loc_t::kind_t::stack;
                    pl.stack_off = nsaa;
                    nsaa += round_up(pa.size, 8u);
                }
            }
            l.params.push_back(pl);
        } else if (pa.kind == abi_kind_t::byval) {
            a64_param_loc_t pl;
            u32             aln = std::max<u32>(8u, pa.align);
            nsaa                = round_up(nsaa, aln);
            pl.kind             = a64_param_loc_t::kind_t::stack;
            pl.stack_off        = nsaa;
            pl.byte_size        = pa.size;
            nsaa += round_up(pa.size, 8u);
            l.params.push_back(pl);
        }
    }

    l.ngrn_used = ngrn;
    l.nsrn_used = nsrn;
    l.nsaa_used = nsaa;

    if (vararg_tys != nullptr) {
        for (val_ty_t vt : *vararg_tys)
            l.params.push_back(assign_direct(vt));
        l.nsaa_used = nsaa;
    }

    return l;
}

class a64_emitter_t {
public:
    a64_emitter_t(const module_t& mod, const func_t& fn, u32 opt_level, bool emit_asm)
        : m_mod(mod), m_fn(fn), m_opt_level(opt_level), m_emit_asm(emit_asm) {}

    compiled_func_t run() {
        m_out.func_id       = m_fn.id;
        m_out.eh_type_table = build_eh_type_table(m_fn);

        // 1. Run shared linear-scan register allocation.
        reg_bank_config_t cfg;
        cfg.gp_caller     = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14};
        cfg.gp_callee     = {19, 20, 21, 22, 23, 24, 25, 26, 27, 28};
        cfg.fp_caller     = {0, 1, 2, 3, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31};
        cfg.fp_callee     = {8, 9, 10, 11, 12, 13, 14, 15};
        cfg.gp_ret0       = 0u;
        cfg.fp_ret0       = 0u;
        cfg.eh_exn_reg    = 0u;
        cfg.eh_sel_reg    = 1u;
        cfg.gp_param_regs = {0, 1, 2, 3, 4, 5, 6, 7};
        cfg.fp_param_regs = {0, 1, 2, 3, 4, 5, 6, 7};
        cfg.sret_uses_gp0 = false;

        m_ra = run_linear_scan(m_fn, cfg, m_opt_level > 0u);

        // 2. Plan stack frame layout (everything addressed relative to x29 = frame_top - 16).
        //    Layout from high address (x29 + 16 = caller SP) downward:
        //      [x29 + 16 ..)               : caller incoming stack args
        //      [x29 + 0 .. x29 + 16)       : saved (x29, x30)
        //      [x29 - callee_save .. x29)  : saved callee-saved GP (x19..x28) & FP (d8..d15)
        //      [x29 - va_end ..)           : variadic gr_save (64B) & vr_save (128B) if variadic
        //      [x29 - coerce_end ..)       : spilled coerced parameter slots
        //      [x29 - alloca_end ..)       : IR alloca_op slots
        //      [x29 - spill_end ..)        : linear-scan spill & wide-value slots
        //      [sp .. sp + out_args)       : outgoing call stack arguments
        plan_frame();

        // 3. Emit prologue + CFI + incoming parameter marshaling.
        emit_prologue();

        // 3b. Pre-compute O(1) instruction use counts & foldable alloca+const GEPs.
        build_use_info();

        // 3c. Identify empty trampoline blocks (e.g. coalesced critical-edge phi splits)
        //     that contain only an unconditional `br` and require zero phi copy instructions.
        build_empty_trampolines();

        // 4. Emit basic blocks in RPO layout order, skipping bypassed empty trampolines.
        m_block_offsets.assign(m_fn.blocks.size(), invalid_id);
        std::vector<u32> emit_order;
        emit_order.reserve(m_ra.block_order.size());
        for (u32 b : m_ra.block_order) {
            if (m_block_alias[b] == b)
                emit_order.push_back(b);
        }
        for (std::size_t idx = 0u; idx < emit_order.size(); ++idx) {
            u32 b      = emit_order[idx];
            u32 next_b = (idx + 1u < emit_order.size()) ? emit_order[idx + 1u] : invalid_id;
            emit_block(b, next_b);
        }
        for (u32 b = 0u; b < m_block_alias.size(); ++b) {
            if (m_block_alias[b] != b)
                m_block_offsets[b] = m_block_offsets[m_block_alias[b]];
        }

        // 4b. Emit function-end PC-relative jump tables for dense switches.
        emit_jump_tables();

        // 5. Patch all internal PC-relative branches.
        patch_branches();

        if (m_emit_asm)
            m_out.asm_text = format_asm_dump();

        return std::move(m_out);
    }

private:
    // -----------------------------------------------------------------------
    // Low-level A64 instruction encoders
    // -----------------------------------------------------------------------

    u32 cur_off() const noexcept { return static_cast<u32>(m_out.code.size()); }

    void emit32(u32 w) {
        m_out.code.push_back(static_cast<u8>(w & 0xffu));
        m_out.code.push_back(static_cast<u8>((w >> 8) & 0xffu));
        m_out.code.push_back(static_cast<u8>((w >> 16) & 0xffu));
        m_out.code.push_back(static_cast<u8>((w >> 24) & 0xffu));
    }

    void patch32(u32 off, u32 w) {
        m_out.code[off + 0u] = static_cast<u8>(w & 0xffu);
        m_out.code[off + 1u] = static_cast<u8>((w >> 8) & 0xffu);
        m_out.code[off + 2u] = static_cast<u8>((w >> 16) & 0xffu);
        m_out.code[off + 3u] = static_cast<u8>((w >> 24) & 0xffu);
    }

    void e_mov_x(u8 rd, u8 rm) {
        if (rd == rm) return;
        emit32(0xaa0003e0u | (static_cast<u32>(rm) << 16) | rd);
    }

    void e_mov_w(u8 rd, u8 rm) {
        emit32(0x2a0003e0u | (static_cast<u32>(rm) << 16) | rd);
    }

    void e_mov_sp(u8 rd, u8 rn) {
        emit32(0x91000000u | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_movz(u8 rd, u16 imm16, u8 hw) {
        emit32(0xd2800000u | (static_cast<u32>(hw) << 21) | (static_cast<u32>(imm16) << 5) | rd);
    }

    void e_movn(u8 rd, u16 imm16, u8 hw) {
        emit32(0x92800000u | (static_cast<u32>(hw) << 21) | (static_cast<u32>(imm16) << 5) | rd);
    }

    void e_movk(u8 rd, u16 imm16, u8 hw) {
        emit32(0xf2800000u | (static_cast<u32>(hw) << 21) | (static_cast<u32>(imm16) << 5) | rd);
    }

    void e_load_imm64(u8 rd, u64 val) {
        if (val == 0u) {
            e_movz(rd, 0u, 0u);
            return;
        }
        // Check if ~val fits in 16 bits (small negative).
        u64 inv = ~val;
        if ((inv & ~0xffffull) == 0u) {
            e_movn(rd, static_cast<u16>(inv), 0u);
            return;
        }
        bool first = true;
        for (u8 hw = 0u; hw < 4u; ++hw) {
            u16 chunk = static_cast<u16>((val >> (hw * 16u)) & 0xffffu);
            if (chunk != 0u) {
                if (first) {
                    e_movz(rd, chunk, hw);
                    first = false;
                } else {
                    e_movk(rd, chunk, hw);
                }
            }
        }
    }

    void e_add_imm(u8 rd, u8 rn, u32 imm12, bool is64 = true, bool shift12 = false) {
        u32 sf = is64 ? 1u : 0u;
        u32 sh = shift12 ? 1u : 0u;
        emit32((sf << 31) | 0x11000000u | (sh << 22) | ((imm12 & 0xfffu) << 10)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_sub_imm(u8 rd, u8 rn, u32 imm12, bool is64 = true, bool shift12 = false) {
        u32 sf = is64 ? 1u : 0u;
        u32 sh = shift12 ? 1u : 0u;
        emit32((sf << 31) | 0x51000000u | (sh << 22) | ((imm12 & 0xfffu) << 10)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    // Add/sub arbitrary signed 64-bit constant to/from rn (works when rn or rd is sp!).
    void e_add_offset(u8 rd, u8 rn, i64 off, u8 scratch = k_x17) {
        if (off == 0) {
            if (rd != rn) {
                if (rd == k_sp || rn == k_sp) e_mov_sp(rd, rn);
                else e_mov_x(rd, rn);
            }
            return;
        }
        bool neg = (off < 0);
        u64  mag = neg ? static_cast<u64>(-off) : static_cast<u64>(off);
        if (mag <= 0xfffu) {
            if (neg) e_sub_imm(rd, rn, static_cast<u32>(mag), true, false);
            else     e_add_imm(rd, rn, static_cast<u32>(mag), true, false);
            return;
        }
        if ((mag & 0xfffu) == 0u && (mag >> 12) <= 0xfffu) {
            if (neg) e_sub_imm(rd, rn, static_cast<u32>(mag >> 12), true, true);
            else     e_add_imm(rd, rn, static_cast<u32>(mag >> 12), true, true);
            return;
        }
        if (mag <= 0xffffffu) {
            u32 hi = static_cast<u32>((mag >> 12) & 0xfffu);
            u32 lo = static_cast<u32>(mag & 0xfffu);
            if (neg) {
                e_sub_imm(rd, rn, hi, true, true);
                e_sub_imm(rd, rd, lo, true, false);
            } else {
                e_add_imm(rd, rn, hi, true, true);
                e_add_imm(rd, rd, lo, true, false);
            }
            return;
        }
        e_load_imm64(scratch, mag);
        // Extended-register add/sub supports SP in rn and rd (option=011 UXTX).
        u32 op = neg ? 0xcb206000u : 0x8b206000u;
        emit32(op | (static_cast<u32>(scratch) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_add_reg(u8 rd, u8 rn, u8 rm, bool is64 = true, bool set_flags = false) {
        u32 sf = is64 ? 1u : 0u;
        u32 s  = set_flags ? 1u : 0u;
        emit32((sf << 31) | (s << 29) | 0x0b000000u | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_sub_reg(u8 rd, u8 rn, u8 rm, bool is64 = true, bool set_flags = false) {
        u32 sf = is64 ? 1u : 0u;
        u32 s  = set_flags ? 1u : 0u;
        emit32((sf << 31) | 0x4b000000u | (s << 29) | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_adc(u8 rd, u8 rn, u8 rm, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1a000000u | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_sbc(u8 rd, u8 rn, u8 rm, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x5a000000u | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_cmp_reg(u8 rn, u8 rm, bool is64 = true) {
        e_sub_reg(k_xzr, rn, rm, is64, true);
    }

    void e_cmp_imm(u8 rn, u32 imm12, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x71000000u | ((imm12 & 0xfffu) << 10) | (static_cast<u32>(rn) << 5) | k_xzr);
    }

    void e_cmn_imm(u8 rn, u32 imm12, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x31000000u | ((imm12 & 0xfffu) << 10) | (static_cast<u32>(rn) << 5) | k_xzr);
    }

    static bool encode_a64_logical_imm(u64 val, bool is64, u32& out_n_immr_imms) noexcept {
        if (!is64) {
            u32 v32 = static_cast<u32>(val);
            if (v32 == 0u || v32 == 0xffffffffu)
                return false;
            val = static_cast<u64>(v32) | (static_cast<u64>(v32) << 32);
        } else if (val == 0u || val == ~0ull) {
            return false;
        }

        u32 esize = 64u;
        while (esize > 2u) {
            u32 half = esize >> 1;
            u64 mask = (1ull << half) - 1ull;
            if ((val & mask) != ((val >> half) & mask))
                break;
            esize = half;
            val &= mask;
        }

        u64 mask = (esize == 64u) ? ~0ull : ((1ull << esize) - 1ull);
        u64 elem = val & mask;
        u32 ones = 0u;
        u32 immr = 0u;
        if ((elem & 1ull) == 0u) {
            u32 rot  = static_cast<u32>(std::countr_zero(elem));
            u64 norm = elem >> rot;
            if ((norm & (norm + 1ull)) != 0u)
                return false;
            ones = static_cast<u32>(std::popcount(norm));
            immr = (esize - rot) & (esize - 1u);
        } else {
            u64 inv = (~elem) & mask;
            u32 tz0 = static_cast<u32>(std::countr_zero(inv));
            u64 norm = inv >> tz0;
            if ((norm & (norm + 1ull)) != 0u)
                return false;
            u32 zeros = static_cast<u32>(std::popcount(norm));
            ones      = esize - zeros;
            immr      = (esize - tz0 - zeros) & (esize - 1u);
        }

        u32 n_bit = (esize == 64u) ? 1u : 0u;
        u32 imms  = ((~(esize * 2u - 1u)) & 0x3fu) | (ones - 1u);
        out_n_immr_imms = (n_bit << 12) | (immr << 6) | imms;
        return true;
    }

    void e_logic_imm(u8 opc, u8 rd, u8 rn, u32 n_immr_imms, bool is64) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | (static_cast<u32>(opc) << 29) | 0x12000000u
               | (n_immr_imms << 10) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_mul(u8 rd, u8 rn, u8 rm, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1b007c00u | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_madd(u8 rd, u8 rn, u8 rm, u8 ra, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1b000000u | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(ra) << 10) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_msub(u8 rd, u8 rn, u8 rm, u8 ra, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1b008000u | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(ra) << 10) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_umulh(u8 rd, u8 rn, u8 rm) {
        emit32(0x9bc07c00u | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_sdiv(u8 rd, u8 rn, u8 rm, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1ac00c00u | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_udiv(u8 rd, u8 rn, u8 rm, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1ac00800u | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_logic_reg(u8 opc, u8 rd, u8 rn, u8 rm, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | (static_cast<u32>(opc) << 29) | 0x0a000000u
               | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_and_reg(u8 rd, u8 rn, u8 rm, bool is64 = true) { e_logic_reg(0u, rd, rn, rm, is64); }
    void e_orr_reg(u8 rd, u8 rn, u8 rm, bool is64 = true) { e_logic_reg(1u, rd, rn, rm, is64); }
    void e_eor_reg(u8 rd, u8 rn, u8 rm, bool is64 = true) { e_logic_reg(2u, rd, rn, rm, is64); }

    void e_shift_imm(u8 op2, u8 rd, u8 rn, u32 sh, bool is64) {
        u32 bits = is64 ? 64u : 32u;
        sh &= (bits - 1u);
        if (sh == 0u) {
            if (is64) e_mov_x(rd, rn);
            else      e_mov_w(rd, rn);
            return;
        }
        u32 sf = is64 ? 1u : 0u;
        u32 N  = sf;
        if (op2 == 0u) {
            // LSL #sh = UBFM rd, rn, #(bits - sh), #(bits - 1 - sh)
            u32 immr = (bits - sh) & (bits - 1u);
            u32 imms = bits - 1u - sh;
            emit32((sf << 31) | 0x53000000u | (N << 22) | (immr << 16) | (imms << 10)
                   | (static_cast<u32>(rn) << 5) | rd);
        } else if (op2 == 1u) {
            // LSR #sh = UBFM rd, rn, #sh, #(bits - 1)
            emit32((sf << 31) | 0x53000000u | (N << 22) | (sh << 16) | ((bits - 1u) << 10)
                   | (static_cast<u32>(rn) << 5) | rd);
        } else {
            // ASR #sh = SBFM rd, rn, #sh, #(bits - 1)
            emit32((sf << 31) | 0x13000000u | (N << 22) | (sh << 16) | ((bits - 1u) << 10)
                   | (static_cast<u32>(rn) << 5) | rd);
        }
    }

    void e_shift_reg(u8 op2, u8 rd, u8 rn, u8 rm, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1ac02000u | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(op2) << 10) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_tst_bit0(u8 rn) { emit32(0x7200001fu | (static_cast<u32>(rn) << 5)); }
    void e_and_bit0(u8 rd, u8 rn) { emit32(0x12000000u | (static_cast<u32>(rn) << 5) | rd); }

    void e_uxtb(u8 rd, u8 rn) { emit32(0x53001c00u | (static_cast<u32>(rn) << 5) | rd); }
    void e_uxth(u8 rd, u8 rn) { emit32(0x53003c00u | (static_cast<u32>(rn) << 5) | rd); }
    void e_sxtb_x(u8 rd, u8 rn) { emit32(0x93401c00u | (static_cast<u32>(rn) << 5) | rd); }
    void e_sxth_x(u8 rd, u8 rn) { emit32(0x93403c00u | (static_cast<u32>(rn) << 5) | rd); }
    void e_sxtw_x(u8 rd, u8 rn) { emit32(0x93407c00u | (static_cast<u32>(rn) << 5) | rd); }
    void e_sxt1_x(u8 rd, u8 rn) { emit32(0x93400000u | (static_cast<u32>(rn) << 5) | rd); }
    void e_sxtb_w(u8 rd, u8 rn) { emit32(0x13001c00u | (static_cast<u32>(rn) << 5) | rd); }
    void e_sxth_w(u8 rd, u8 rn) { emit32(0x13003c00u | (static_cast<u32>(rn) << 5) | rd); }
    void e_sxt1_w(u8 rd, u8 rn) { emit32(0x13000000u | (static_cast<u32>(rn) << 5) | rd); }

    void e_cset(u8 rd, a64_cond_t cc) {
        emit32(0x1a9f07e0u | ((static_cast<u32>(cc) ^ 1u) << 12) | rd);
    }

    void e_csetm(u8 rd, a64_cond_t cc) {
        emit32(0xda9f03e0u | ((static_cast<u32>(cc) ^ 1u) << 12) | rd);
    }

    void e_csel(u8 rd, u8 rn, u8 rm, a64_cond_t cc, bool is64 = true) {
        u32 sf = is64 ? 1u : 0u;
        emit32((sf << 31) | 0x1a800000u | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(cc) << 12) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fcsel(u8 rd, u8 rn, u8 rm, a64_cond_t cc, bool is_d) {
        emit32(0x1e200c00u | (static_cast<u32>(is_d) << 22) | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(cc) << 12) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fmov_reg(u8 rd, u8 rn, bool is_d) {
        if (rd == rn) return;
        emit32(0x1e204000u | (static_cast<u32>(is_d) << 22) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fp_bin(u32 base_s, u8 rd, u8 rn, u8 rm, bool is_d) {
        emit32(base_s | (static_cast<u32>(is_d) << 22) | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fneg(u8 rd, u8 rn, bool is_d) {
        emit32(0x1e214000u | (static_cast<u32>(is_d) << 22) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fcmp(u8 rn, u8 rm, bool is_d) {
        emit32(0x1e202000u | (static_cast<u32>(is_d) << 22) | (static_cast<u32>(rm) << 16)
               | (static_cast<u32>(rn) << 5));
    }

    void e_fcvt_s_to_d(u8 rd, u8 rn) { emit32(0x1e22c000u | (static_cast<u32>(rn) << 5) | rd); }
    void e_fcvt_d_to_s(u8 rd, u8 rn) { emit32(0x1e624000u | (static_cast<u32>(rn) << 5) | rd); }

    void e_scvtf(u8 rd, u8 rn, bool src64, bool dst_d) {
        emit32((static_cast<u32>(src64) << 31) | 0x1e220000u | (static_cast<u32>(dst_d) << 22)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_ucvtf(u8 rd, u8 rn, bool src64, bool dst_d) {
        emit32((static_cast<u32>(src64) << 31) | 0x1e230000u | (static_cast<u32>(dst_d) << 22)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fcvtzs(u8 rd, u8 rn, bool dst64, bool src_d) {
        emit32((static_cast<u32>(dst64) << 31) | 0x1e380000u | (static_cast<u32>(src_d) << 22)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fcvtzu(u8 rd, u8 rn, bool dst64, bool src_d) {
        emit32((static_cast<u32>(dst64) << 31) | 0x1e390000u | (static_cast<u32>(src_d) << 22)
               | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fmov_gp_to_fp(u8 rd, u8 rn, bool is64) {
        emit32((is64 ? 0x9e670000u : 0x1e270000u) | (static_cast<u32>(rn) << 5) | rd);
    }

    void e_fmov_fp_to_gp(u8 rd, u8 rn, bool is64) {
        emit32((is64 ? 0x9e660000u : 0x1e260000u) | (static_cast<u32>(rn) << 5) | rd);
    }

    static bool encode_a64_fmov_imm8(u64 bits, bool is_d, u8& out_imm8) noexcept {
        if (is_d) {
            if ((bits & ((1ull << 48) - 1ull)) != 0u)
                return false;
            u32 sign = static_cast<u32>((bits >> 63) & 1u);
            u32 exp  = static_cast<u32>((bits >> 52) & 0x7ffu);
            u32 frac = static_cast<u32>((bits >> 48) & 0xfu);
            u32 b    = 0u;
            if ((exp >> 2) == 0xffu)       b = 1u;
            else if ((exp >> 2) == 0x100u) b = 0u;
            else                           return false;
            out_imm8 = static_cast<u8>((sign << 7) | (b << 6) | ((exp & 3u) << 4) | frac);
            return true;
        }
        u32 b32 = static_cast<u32>(bits);
        if ((b32 & ((1u << 19) - 1u)) != 0u)
            return false;
        u32 sign = (b32 >> 31) & 1u;
        u32 exp  = (b32 >> 23) & 0xffu;
        u32 frac = (b32 >> 19) & 0xfu;
        u32 b    = 0u;
        if ((exp >> 2) == 0x1fu)      b = 1u;
        else if ((exp >> 2) == 0x20u) b = 0u;
        else                          return false;
        out_imm8 = static_cast<u8>((sign << 7) | (b << 6) | ((exp & 3u) << 4) | frac);
        return true;
    }

    void e_load_fp_imm(u8 rd, double val, bool is_d) {
        u64 bits = is_d ? std::bit_cast<u64>(val)
                        : static_cast<u64>(std::bit_cast<u32>(static_cast<float>(val)));
        if (bits == 0u) {
            e_fmov_gp_to_fp(rd, k_xzr, is_d);
            return;
        }
        u8 imm8 = 0u;
        if (encode_a64_fmov_imm8(bits, is_d, imm8)) {
            emit32((is_d ? 0x1e601000u : 0x1e201000u) | (static_cast<u32>(imm8) << 13) | rd);
            return;
        }
        e_load_imm64(k_x16, bits);
        e_fmov_gp_to_fp(rd, k_x16, is_d);
    }

    // Register-indexed memory loads/stores: [base, idx] / [base, Widx, uxtw/sxtw] / [base, idx, lsl #log2(bytes)].
    // ext_opt: 3 = LSL (64-bit), 2 = UXTW (unsigned 32-bit), 6 = SXTW (signed 32-bit).
    void e_ldr_gp_reg(u8 rt, u8 base, u8 idx, u32 bytes, u32 ext_opt, bool scaled) {
        u32 sz    = (bytes == 1u) ? 0u : (bytes == 2u ? 1u : (bytes == 4u ? 2u : 3u));
        u32 s_bit = (scaled && bytes > 1u) ? 1u : 0u;
        emit32((sz << 30) | 0x38600800u | (static_cast<u32>(idx) << 16)
               | (ext_opt << 13) | (s_bit << 12) | (static_cast<u32>(base) << 5) | rt);
    }

    void e_str_gp_reg(u8 rt, u8 base, u8 idx, u32 bytes, u32 ext_opt, bool scaled) {
        u32 sz    = (bytes == 1u) ? 0u : (bytes == 2u ? 1u : (bytes == 4u ? 2u : 3u));
        u32 s_bit = (scaled && bytes > 1u) ? 1u : 0u;
        emit32((sz << 30) | 0x38200800u | (static_cast<u32>(idx) << 16)
               | (ext_opt << 13) | (s_bit << 12) | (static_cast<u32>(base) << 5) | rt);
    }

    void e_ldr_fp_reg(u8 rt, u8 base, u8 idx, u32 bytes, u32 ext_opt, bool scaled) {
        u32 base_op = (bytes == 4u) ? 0xbc600800u : 0xfc600800u;
        u32 s_bit   = scaled ? 1u : 0u;
        emit32(base_op | (static_cast<u32>(idx) << 16)
               | (ext_opt << 13) | (s_bit << 12) | (static_cast<u32>(base) << 5) | rt);
    }

    void e_str_fp_reg(u8 rt, u8 base, u8 idx, u32 bytes, u32 ext_opt, bool scaled) {
        u32 base_op = (bytes == 4u) ? 0xbc200800u : 0xfc200800u;
        u32 s_bit   = scaled ? 1u : 0u;
        emit32(base_op | (static_cast<u32>(idx) << 16)
               | (ext_opt << 13) | (s_bit << 12) | (static_cast<u32>(base) << 5) | rt);
    }

    // Memory loads/stores with arbitrary signed offset relative to base register.
    void e_ldr_gp(u8 rt, u8 base, i64 off, u32 bytes, u8 addr_scratch = k_x17) {
        u32 sz = (bytes == 1u) ? 0u : (bytes == 2u ? 1u : (bytes == 4u ? 2u : 3u));
        if (off >= 0 && (off % bytes) == 0 && (static_cast<u64>(off) / bytes) < 4096u) {
            u32 uimm = static_cast<u32>(static_cast<u64>(off) / bytes);
            emit32((sz << 30) | 0x39400000u | (uimm << 10) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        if (off >= -256 && off <= 255) {
            u32 simm9 = static_cast<u32>(off) & 0x1ffu;
            emit32((sz << 30) | 0x38400000u | (simm9 << 12) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        e_add_offset(addr_scratch, base, off, addr_scratch);
        emit32((sz << 30) | 0x39400000u | (static_cast<u32>(addr_scratch) << 5) | rt);
    }

    void e_str_gp(u8 rt, u8 base, i64 off, u32 bytes, u8 addr_scratch = k_x17) {
        u32 sz = (bytes == 1u) ? 0u : (bytes == 2u ? 1u : (bytes == 4u ? 2u : 3u));
        if (off >= 0 && (off % bytes) == 0 && (static_cast<u64>(off) / bytes) < 4096u) {
            u32 uimm = static_cast<u32>(static_cast<u64>(off) / bytes);
            emit32((sz << 30) | 0x39000000u | (uimm << 10) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        if (off >= -256 && off <= 255) {
            u32 simm9 = static_cast<u32>(off) & 0x1ffu;
            emit32((sz << 30) | 0x38000000u | (simm9 << 12) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        e_add_offset(addr_scratch, base, off, addr_scratch);
        emit32((sz << 30) | 0x39000000u | (static_cast<u32>(addr_scratch) << 5) | rt);
    }

    void e_ldr_fp(u8 rt, u8 base, i64 off, u32 bytes, u8 addr_scratch = k_x17) {
        u32 base_u = (bytes == 4u) ? 0xbd400000u : (bytes == 8u ? 0xfd400000u : 0x3dc00000u);
        u32 base_s = (bytes == 4u) ? 0xbc400000u : (bytes == 8u ? 0xfc400000u : 0x3cc00000u);
        if (off >= 0 && (off % bytes) == 0 && (static_cast<u64>(off) / bytes) < 4096u) {
            u32 uimm = static_cast<u32>(static_cast<u64>(off) / bytes);
            emit32(base_u | (uimm << 10) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        if (off >= -256 && off <= 255) {
            u32 simm9 = static_cast<u32>(off) & 0x1ffu;
            emit32(base_s | (simm9 << 12) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        e_add_offset(addr_scratch, base, off, addr_scratch);
        emit32(base_u | (static_cast<u32>(addr_scratch) << 5) | rt);
    }

    void e_str_fp(u8 rt, u8 base, i64 off, u32 bytes, u8 addr_scratch = k_x17) {
        u32 base_u = (bytes == 4u) ? 0xbd000000u : (bytes == 8u ? 0xfd000000u : 0x3d800000u);
        u32 base_s = (bytes == 4u) ? 0xbc000000u : (bytes == 8u ? 0xfc000000u : 0x3c800000u);
        if (off >= 0 && (off % bytes) == 0 && (static_cast<u64>(off) / bytes) < 4096u) {
            u32 uimm = static_cast<u32>(static_cast<u64>(off) / bytes);
            emit32(base_u | (uimm << 10) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        if (off >= -256 && off <= 255) {
            u32 simm9 = static_cast<u32>(off) & 0x1ffu;
            emit32(base_s | (simm9 << 12) | (static_cast<u32>(base) << 5) | rt);
            return;
        }
        e_add_offset(addr_scratch, base, off, addr_scratch);
        emit32(base_u | (static_cast<u32>(addr_scratch) << 5) | rt);
    }

    void e_stp_x(u8 rt1, u8 rt2, u8 base, i32 off) {
        i32 imm7 = off / 8;
        emit32(0xa9000000u | ((static_cast<u32>(imm7) & 0x7fu) << 15)
               | (static_cast<u32>(rt2) << 10) | (static_cast<u32>(base) << 5) | rt1);
    }

    void e_ldp_x(u8 rt1, u8 rt2, u8 base, i32 off) {
        i32 imm7 = off / 8;
        emit32(0xa9400000u | ((static_cast<u32>(imm7) & 0x7fu) << 15)
               | (static_cast<u32>(rt2) << 10) | (static_cast<u32>(base) << 5) | rt1);
    }

    void e_stp_d(u8 rt1, u8 rt2, u8 base, i32 off) {
        i32 imm7 = off / 8;
        emit32(0x6d000000u | ((static_cast<u32>(imm7) & 0x7fu) << 15)
               | (static_cast<u32>(rt2) << 10) | (static_cast<u32>(base) << 5) | rt1);
    }

    void e_ldp_d(u8 rt1, u8 rt2, u8 base, i32 off) {
        i32 imm7 = off / 8;
        emit32(0x6d400000u | ((static_cast<u32>(imm7) & 0x7fu) << 15)
               | (static_cast<u32>(rt2) << 10) | (static_cast<u32>(base) << 5) | rt1);
    }

    void e_blr(u8 rn) { emit32(0xd63f0000u | (static_cast<u32>(rn) << 5)); }
    void e_ret() { emit32(0xd65f03c0u); }
    void e_brk0() { emit32(0xd4200000u); }
    void e_dmb_ish() { emit32(0xd5033bbfu); }

    void e_call_sym(sym_ref_kind_t sk, u32 sid, const std::string& ext_name = "") {
        obj_reloc_t r;
        r.offset   = cur_off();
        r.kind     = reloc_kind_t::a64_call26;
        r.sym_kind = sk;
        r.sym_id   = sid;
        r.ext_name = ext_name;
        m_out.relocs.push_back(std::move(r));
        emit32(0x94000000u); // bl 0
    }

    void e_jump_sym(sym_ref_kind_t sk, u32 sid, const std::string& ext_name = "") {
        obj_reloc_t r;
        r.offset   = cur_off();
        r.kind     = reloc_kind_t::a64_jump26;
        r.sym_kind = sk;
        r.sym_id   = sid;
        r.ext_name = ext_name;
        m_out.relocs.push_back(std::move(r));
        emit32(0x14000000u); // b 0
    }

    // Load Local-Exec TLS address of a thread_local global into rd:
    //   mrs rd, tpidr_el0
    //   add rd, rd, #:tprel_hi12:sym
    //   add rd, rd, #:tprel_lo12_nc:sym
    void e_load_tls_addr(u8 rd, u32 gid) {
        emit32(0xd53bd040u | rd); // mrs rd, tpidr_el0

        obj_reloc_t r1;
        r1.offset   = cur_off();
        r1.kind     = reloc_kind_t::a64_tlsle_add_tprel_hi12;
        r1.sym_kind = sym_ref_kind_t::global;
        r1.sym_id   = gid;
        m_out.relocs.push_back(std::move(r1));
        emit32(0x91400000u | (static_cast<u32>(rd) << 5) | rd); // add rd, rd, #0, lsl #12

        obj_reloc_t r2;
        r2.offset   = cur_off();
        r2.kind     = reloc_kind_t::a64_tlsle_add_tprel_lo12_nc;
        r2.sym_kind = sym_ref_kind_t::global;
        r2.sym_id   = gid;
        m_out.relocs.push_back(std::move(r2));
        emit32(0x91000000u | (static_cast<u32>(rd) << 5) | rd); // add rd, rd, #0
    }

    // Load address of a symbol into rd (PC-relative for local/internal, GOT for external/PIC).
    void e_load_sym_addr(u8 rd, sym_ref_kind_t sk, u32 sid, bool use_got, const std::string& ext = "") {
        obj_reloc_t r1;
        r1.offset   = cur_off();
        r1.kind     = use_got ? reloc_kind_t::a64_adr_got_page : reloc_kind_t::a64_adr_prel_pg_hi21;
        r1.sym_kind = sk;
        r1.sym_id   = sid;
        r1.ext_name = ext;
        m_out.relocs.push_back(r1);
        emit32(0x90000000u | rd); // adrp rd, sym

        obj_reloc_t r2;
        r2.offset   = cur_off();
        r2.kind     = use_got ? reloc_kind_t::a64_ld64_got_lo12_nc : reloc_kind_t::a64_add_abs_lo12_nc;
        r2.sym_kind = sk;
        r2.sym_id   = sid;
        r2.ext_name = ext;
        m_out.relocs.push_back(std::move(r2));
        if (use_got)
            emit32(0xf9400000u | (static_cast<u32>(rd) << 5) | rd); // ldr rd, [rd, :got_lo12:sym]
        else
            emit32(0x91000000u | (static_cast<u32>(rd) << 5) | rd); // add rd, rd, :lo12:sym
    }

    enum class fixup_kind_t : u8 { b26, b19, tbz14 };

    struct branch_fixup_t {
        u32          off       = 0u;
        u32          target_bb = 0u;
        fixup_kind_t kind      = fixup_kind_t::b26;
        u32          base_op   = 0x14000000u;
    };

    u32 resolve_bb(u32 bb) const noexcept {
        return (bb < m_block_alias.size()) ? m_block_alias[bb] : bb;
    }

    bool phi_copies_empty(u32 pred_bb, u32 target_bb) const noexcept {
        for (u32 pid : m_fn.blocks[target_bb].insts) {
            const inst_t& pins = m_fn.insts[pid];
            if (pins.op != op_t::phi)
                break;
            const vreg_loc_t& dloc = m_ra.locs[pid];
            if (dloc.kind == alloc_kind_t::none)
                continue;
            if (dloc.kind != alloc_kind_t::phys_reg && dloc.kind != alloc_kind_t::spill
                && dloc.kind != alloc_kind_t::mem_wide) {
                continue;
            }
            u32 src_id = invalid_id;
            for (const phi_incoming_t& inc : m_fn.phi_in(pins)) {
                if (inc.block_id == pred_bb) {
                    src_id = inc.val_id;
                    break;
                }
            }
            if (src_id == invalid_id)
                continue;
            const vreg_loc_t& sloc = m_ra.locs[src_id];
            if (dloc.kind != sloc.kind)
                return false;
            if (dloc.kind == alloc_kind_t::phys_reg && dloc.reg != sloc.reg)
                return false;
            if ((dloc.kind == alloc_kind_t::spill || dloc.kind == alloc_kind_t::mem_wide)
                && dloc.stack_off != sloc.stack_off) {
                return false;
            }
        }
        return true;
    }

    void build_empty_trampolines() {
        std::size_t nb = m_fn.blocks.size();
        m_block_alias.resize(nb);
        for (u32 b = 0u; b < nb; ++b)
            m_block_alias[b] = b;

        std::vector<u8> is_lpad(nb, 0u);
        for (u32 b : m_ra.block_order) {
            if (!m_fn.blocks[b].insts.empty()) {
                const inst_t& term = m_fn.insts[m_fn.blocks[b].insts.back()];
                if (term.op == op_t::invoke && term.bb_false() < nb)
                    is_lpad[term.bb_false()] = 1u;
            }
        }

        for (u32 b : m_ra.block_order) {
            if (b == 0u || is_lpad[b])
                continue;
            const block_t& blk = m_fn.blocks[b];
            if (blk.insts.size() != 1u)
                continue;
            const inst_t& ins = m_fn.insts[blk.insts[0u]];
            if (ins.op != op_t::br)
                continue;
            u32 tgt = ins.bb_true();
            if (tgt == b || tgt >= nb)
                continue;
            if (phi_copies_empty(b, tgt))
                m_block_alias[b] = tgt;
        }

        // Flatten chains of arbitrary length; break any pure cycle so every alias target is emitted.
        for (u32 b = 0u; b < nb; ++b) {
            u32 cur   = m_block_alias[b];
            u32 steps = 0u;
            while (m_block_alias[cur] != cur && steps < nb) {
                cur = m_block_alias[cur];
                ++steps;
            }
            m_block_alias[b] = (m_block_alias[cur] == cur) ? cur : b;
        }
    }

    void e_b_block(u32 target_bb) {
        m_fixups.push_back(branch_fixup_t{cur_off(), resolve_bb(target_bb), fixup_kind_t::b26, 0x14000000u});
        emit32(0x14000000u);
    }

    void e_bcond_block(a64_cond_t cc, u32 target_bb) {
        u32 op = 0x54000000u | static_cast<u32>(cc);
        m_fixups.push_back(branch_fixup_t{cur_off(), resolve_bb(target_bb), fixup_kind_t::b19, op});
        emit32(op);
    }

    void e_cbz_block(u8 rt, bool is_nz, bool is64, u32 target_bb) {
        u32 op = (is64 ? 0xb4000000u : 0x34000000u) | (is_nz ? 0x01000000u : 0u) | rt;
        m_fixups.push_back(branch_fixup_t{cur_off(), resolve_bb(target_bb), fixup_kind_t::b19, op});
        emit32(op);
    }

    void e_tbz_block(u8 rt, u32 bit, bool is_nz, u32 target_bb) {
        u32 op = (is_nz ? 0x37000000u : 0x36000000u) | ((bit >> 5) << 31) | ((bit & 31u) << 19) | rt;
        m_fixups.push_back(branch_fixup_t{cur_off(), resolve_bb(target_bb), fixup_kind_t::tbz14, op});
        emit32(op);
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

        u32 ngrn = 0u;
        u32 nsrn = 0u;
        u32 narg = 0u;
        for (const abi_arg_t& pa : csig.params) {
            if (pa.kind == abi_kind_t::ignore)
                continue;
            if (pa.kind == abi_kind_t::direct) {
                if (pa.direct_ty == val_ty_t::i128 || pa.direct_ty == val_ty_t::v128)
                    return false;
                if (is_simd_reg_ty(pa.direct_ty)) {
                    if (nsrn >= 8u) return false;
                    ++nsrn;
                } else {
                    if (ngrn >= 8u) return false;
                    ++ngrn;
                }
            } else if (pa.kind == abi_kind_t::indirect) {
                if (ngrn >= 8u) return false;
                ++ngrn;
            } else {
                return false;
            }
            ++narg;
        }
        return narg == cur.op_count();
    }

    void plan_frame() {
        m_abi_layout = layout_a64_sig(m_fn.sig);

        // Collect used callee-saved GP and FP registers.
        for (u8 r = 19u; r <= 28u; ++r) {
            if ((m_ra.used_callee_gp_mask & (1u << r)) != 0u)
                m_saved_gp.push_back(r);
        }
        for (u8 r = 8u; r <= 15u; ++r) {
            if ((m_ra.used_callee_fp_mask & (1u << r)) != 0u)
                m_saved_fp.push_back(r);
        }

        // First scan for allocas and coerced-register params so is_tail_callable() is exact.
        m_has_alloca       = false;
        m_has_coerce_param = false;
        for (const a64_param_loc_t& pl : m_abi_layout.params) {
            if (pl.kind == a64_param_loc_t::kind_t::coerce_gp
                || pl.kind == a64_param_loc_t::kind_t::coerce_fp) {
                m_has_coerce_param = true;
            }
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
                if (ins.ty == val_ty_t::i128
                    || (ins.op_count() != 0u && m_fn.insts[m_fn.inst_op(ins, 0)].ty == val_ty_t::i128)) {
                    need_abi_tmp = true;
                    if (ins.op == op_t::sdiv || ins.op == op_t::udiv
                        || ins.op == op_t::srem || ins.op == op_t::urem) {
                        has_call = true;
                    }
                }
                if (ins.op == op_t::atomic_rmw || ins.op == op_t::atomic_cas)
                    need_abi_tmp = true;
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
                    const inst_t& len_ins = m_fn.insts[m_fn.inst_op(ins, 2)];
                    bool          inlined = (len_ins.op == op_t::const_int && len_ins.imm_u64() <= 32u);
                    if (ins.op == op_t::memset_op && inlined) {
                        const inst_t& val_ins = m_fn.insts[m_fn.inst_op(ins, 1)];
                        inlined = (val_ins.op == op_t::const_int && (val_ins.imm_u64() & 0xffu) == 0u);
                    }
                    if (!inlined) {
                        has_call     = true;
                        need_abi_tmp = true;
                    }
                }
            }
        }
        if (has_phi && m_ra.spill_bytes > 0u)
            need_abi_tmp = true;

        // Negative offsets below x29 (where [x29, x29+16) holds saved x29, x30).
        u32 neg_cur = 0u;
        auto alloc_neg = [&](u32 bytes, u32 align) -> i64 {
            neg_cur = round_up(neg_cur + bytes, align);
            return -static_cast<i64>(neg_cur);
        };

        // Place ABI staging buffer FIRST right below x29 ([-192, 0)) when needed.
        if (need_abi_tmp)
            m_abi_tmp_fp_off = alloc_neg(192u, 16u);

        for (u8 r : m_saved_gp) {
            i64 off = alloc_neg(8u, 8u);
            m_saved_gp_off.push_back(off);
            (void)r;
        }
        for (u8 r : m_saved_fp) {
            i64 off = alloc_neg(8u, 8u);
            m_saved_fp_off.push_back(off);
            (void)r;
        }

        // Variadic register save areas (must stay contiguous: gr 64B, vr 128B).
        if (m_fn.sig.is_variadic) {
            neg_cur      = round_up(neg_cur, 16u);
            m_va_gr_base = alloc_neg(64u, 16u); // gr_top = m_va_gr_base + 64
            m_va_vr_base = alloc_neg(128u, 16u); // vr_top = m_va_vr_base + 128
        }

        // Coerced parameter local slots.
        for (a64_param_loc_t& pl : m_abi_layout.params) {
            if (pl.kind == a64_param_loc_t::kind_t::coerce_gp
                || pl.kind == a64_param_loc_t::kind_t::coerce_fp) {
                u32 sz        = round_up(std::max<u32>(8u, pl.byte_size), 8u);
                i64 off       = alloc_neg(sz, 16u);
                pl.local_slot = static_cast<u32>(-off);
            }
        }

        // Alloca slots (every alloca_op has static byte size).
        m_alloca_fp_off.assign(m_fn.insts.size(), 0);
        for (const block_t& b : m_fn.blocks) {
            for (u32 iid : b.insts) {
                const inst_t& ins = m_fn.insts[iid];
                if (ins.op == op_t::alloca_op) {
                    u32 sz  = std::max<u32>(1u, static_cast<u32>(ins.imm_u64()));
                    u32 aln = std::max<u32>(8u, std::min<u32>(64u, ins.align));
                    if (aln < 16u && sz >= 16u) aln = 16u;
                    m_alloca_fp_off[iid] = alloc_neg(round_up(sz, 8u), aln);
                }
            }
        }

        // Linear-scan spill & wide-value area.
        if (m_ra.spill_bytes > 0u)
            m_spill_fp_base = alloc_neg(m_ra.spill_bytes, 16u);

        // Compute max outgoing call stack argument size (excluding tail calls).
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
                    a64_abi_layout_t cl = layout_a64_sig(csig, &vts);
                    m_out_args_size     = std::max(m_out_args_size, round_up(cl.nsaa_used, 16u));
                }
            }
        }

        m_is_frameless = !has_call && !m_has_alloca && !need_abi_tmp && !has_va
                      && m_ra.spill_bytes == 0u && m_saved_gp.empty() && m_saved_fp.empty()
                      && !m_fn.sig.is_variadic && !m_has_coerce_param
                      && m_abi_layout.nsaa_used == 0u && m_out_args_size == 0u;

        if (m_is_frameless) {
            m_frame_size = 0u;
            m_fp_from_sp = 0u;
        } else {
            // Total frame = 16 (x29,x30) + round_up(neg_cur, 16) + m_out_args_size.
            u32 below_fp = round_up(neg_cur, 16u) + m_out_args_size;
            m_frame_size = 16u + below_fp;
            m_fp_from_sp = below_fp;
        }
    }

    void emit_prologue() {
        if (!m_is_frameless) {
            // 1. Allocate stack frame.
            e_add_offset(k_sp, k_sp, -static_cast<i64>(m_frame_size), k_x16);
            m_out.cfi.push_back(cfi_event_t{cur_off(), cfi_op_t::def_cfa_offset, k_sp, static_cast<i32>(m_frame_size)});

            // 2. Save x29, x30 at [sp + m_fp_from_sp] and establish x29 = sp + m_fp_from_sp.
            if (m_fp_from_sp <= 504u) {
                e_stp_x(k_fp, k_lr, k_sp, static_cast<i32>(m_fp_from_sp));
                e_add_offset(k_fp, k_sp, static_cast<i64>(m_fp_from_sp), k_x16);
            } else {
                e_add_offset(k_x16, k_sp, static_cast<i64>(m_fp_from_sp), k_x17);
                e_stp_x(k_fp, k_lr, k_x16, 0);
                e_mov_x(k_fp, k_x16);
            }
            u32 fp_off_pc = cur_off();
            m_out.cfi.push_back(cfi_event_t{fp_off_pc, cfi_op_t::def_cfa, k_fp, 16});
            m_out.cfi.push_back(cfi_event_t{fp_off_pc, cfi_op_t::offset_reg, k_fp, -16});
            m_out.cfi.push_back(cfi_event_t{fp_off_pc, cfi_op_t::offset_reg, k_lr, -8});

            // 3. Save used callee-saved GP and FP registers (paired stp when contiguous in [-512, 504]).
            for (std::size_t i = 0u; i < m_saved_gp.size();) {
                if (i + 1u < m_saved_gp.size() && m_saved_gp_off[i + 1u] == m_saved_gp_off[i] - 8
                    && m_saved_gp_off[i + 1u] >= -512 && m_saved_gp_off[i + 1u] <= 504) {
                    e_stp_x(m_saved_gp[i + 1u], m_saved_gp[i], k_fp, static_cast<i32>(m_saved_gp_off[i + 1u]));
                    u32 pc = cur_off();
                    m_out.cfi.push_back(cfi_event_t{pc, cfi_op_t::offset_reg, m_saved_gp[i],
                                                    static_cast<i32>(m_saved_gp_off[i] - 16)});
                    m_out.cfi.push_back(cfi_event_t{pc, cfi_op_t::offset_reg, m_saved_gp[i + 1u],
                                                    static_cast<i32>(m_saved_gp_off[i + 1u] - 16)});
                    i += 2u;
                } else {
                    e_str_gp(m_saved_gp[i], k_fp, m_saved_gp_off[i], 8u, k_x16);
                    m_out.cfi.push_back(cfi_event_t{cur_off(), cfi_op_t::offset_reg, m_saved_gp[i],
                                                    static_cast<i32>(m_saved_gp_off[i] - 16)});
                    ++i;
                }
            }
            for (std::size_t i = 0u; i < m_saved_fp.size();) {
                if (i + 1u < m_saved_fp.size() && m_saved_fp_off[i + 1u] == m_saved_fp_off[i] - 8
                    && m_saved_fp_off[i + 1u] >= -512 && m_saved_fp_off[i + 1u] <= 504) {
                    e_stp_d(m_saved_fp[i + 1u], m_saved_fp[i], k_fp, static_cast<i32>(m_saved_fp_off[i + 1u]));
                    u32 pc = cur_off();
                    m_out.cfi.push_back(cfi_event_t{pc, cfi_op_t::offset_reg,
                                                    static_cast<u32>(64u + m_saved_fp[i]),
                                                    static_cast<i32>(m_saved_fp_off[i] - 16)});
                    m_out.cfi.push_back(cfi_event_t{pc, cfi_op_t::offset_reg,
                                                    static_cast<u32>(64u + m_saved_fp[i + 1u]),
                                                    static_cast<i32>(m_saved_fp_off[i + 1u] - 16)});
                    i += 2u;
                } else {
                    e_str_fp(m_saved_fp[i], k_fp, m_saved_fp_off[i], 8u, k_x16);
                    m_out.cfi.push_back(cfi_event_t{cur_off(), cfi_op_t::offset_reg,
                                                    static_cast<u32>(64u + m_saved_fp[i]),
                                                    static_cast<i32>(m_saved_fp_off[i] - 16)});
                    ++i;
                }
            }

            // 4. Save variadic register save areas if function is variadic.
            if (m_fn.sig.is_variadic) {
                for (u8 r = 0u; r < 8u; ++r)
                    e_str_gp(r, k_fp, m_va_gr_base + static_cast<i64>(r) * 8, 8u, k_x16);
                for (u8 r = 0u; r < 8u; ++r)
                    e_str_fp(r, k_fp, m_va_vr_base + static_cast<i64>(r) * 16, 16u, k_x16);
            }

            // 5. Spill coerced register parameters into their addressable local slots.
            for (const a64_param_loc_t& pl : m_abi_layout.params) {
                if (pl.kind == a64_param_loc_t::kind_t::coerce_gp) {
                    i64 base = -static_cast<i64>(pl.local_slot);
                    for (u8 k = 0u; k < pl.count; ++k)
                        e_str_gp(static_cast<u8>(pl.reg0 + k), k_fp, base + static_cast<i64>(k) * 8, 8u, k_x16);
                } else if (pl.kind == a64_param_loc_t::kind_t::coerce_fp) {
                    i64 base = -static_cast<i64>(pl.local_slot);
                    u32 esz  = val_ty_bytes(pl.elem_ty);
                    for (u8 k = 0u; k < pl.count; ++k)
                        e_str_fp(static_cast<u8>(pl.reg0 + k), k_fp, base + static_cast<i64>(k) * esz, esz, k_x16);
                }
            }
        }

        // 6. Parallel-move all incoming ABI parameters into their allocated vreg locations!
        struct reg_move_t {
            u8   dst_reg = 0u;
            u8   src_reg = 0u;
            bool is_fp   = false;
            bool is_d    = true;
        };
        std::vector<reg_move_t> gp_moves;
        std::vector<reg_move_t> fp_moves;

        // Collect all param instructions in the function.
        std::vector<u32> param_insts;
        for (u32 b : m_ra.block_order) {
            for (u32 iid : m_fn.blocks[b].insts) {
                if (m_fn.insts[iid].op == op_t::param)
                    param_insts.push_back(iid);
            }
        }

        // First handle spilled/stack/coerce params (reading incoming regs before parallel reg-to-reg moves!).
        for (u32 iid : param_insts) {
            const inst_t&     ins = m_fn.insts[iid];
            const vreg_loc_t& loc = m_ra.locs[iid];
            if (loc.kind == alloc_kind_t::none || ins.target_id >= m_abi_layout.params.size())
                continue;
            const a64_param_loc_t& pl = m_abi_layout.params[ins.target_id];

            if (pl.kind == a64_param_loc_t::kind_t::gp_reg) {
                if (loc.kind == alloc_kind_t::phys_reg)
                    gp_moves.push_back(reg_move_t{loc.reg, pl.reg0, false, true});
                else if (loc.kind == alloc_kind_t::spill)
                    e_str_gp(pl.reg0, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x16);
            } else if (pl.kind == a64_param_loc_t::kind_t::fp_reg) {
                if (ins.ty == val_ty_t::v128 && loc.kind == alloc_kind_t::mem_wide) {
                    e_str_fp(pl.reg0, k_fp, m_spill_fp_base + loc.stack_off, 16u, k_x16);
                } else {
                    bool is_d = (ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
                    if (loc.kind == alloc_kind_t::phys_reg)
                        fp_moves.push_back(reg_move_t{loc.reg, pl.reg0, true, is_d});
                    else if (loc.kind == alloc_kind_t::spill)
                        e_str_fp(pl.reg0, k_fp, m_spill_fp_base + loc.stack_off, is_d ? 8u : 4u, k_x16);
                }
            } else if (pl.kind == a64_param_loc_t::kind_t::gp_pair && loc.kind == alloc_kind_t::mem_wide) {
                e_str_gp(pl.reg0, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x16);
                e_str_gp(static_cast<u8>(pl.reg0 + 1u), k_fp, m_spill_fp_base + loc.stack_off + 8u, 8u, k_x16);
            }
        }

        // Execute parallel reg-to-reg moves for GP and FP params.
        emit_parallel_reg_moves(gp_moves, false);
        emit_parallel_reg_moves(fp_moves, true);

        // Now handle stack-passed and coerced-address params (these read memory / x29, never clobber incoming regs).
        for (u32 iid : param_insts) {
            const inst_t&     ins = m_fn.insts[iid];
            const vreg_loc_t& loc = m_ra.locs[iid];
            if (loc.kind == alloc_kind_t::none || ins.target_id >= m_abi_layout.params.size())
                continue;
            const a64_param_loc_t& pl = m_abi_layout.params[ins.target_id];

            if (pl.kind == a64_param_loc_t::kind_t::coerce_gp
                || pl.kind == a64_param_loc_t::kind_t::coerce_fp) {
                u8 dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_x15;
                e_add_offset(dst, k_fp, -static_cast<i64>(pl.local_slot), k_x16);
                if (loc.kind == alloc_kind_t::spill)
                    e_str_gp(dst, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x16);
            } else if (pl.kind == a64_param_loc_t::kind_t::stack) {
                i64 stk_fp_off = 16 + static_cast<i64>(pl.stack_off);
                // Check if this param is a coerce/byval (expects ptr to stack arg) vs direct scalar/i128.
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
                    u8 dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_x15;
                    e_add_offset(dst, k_fp, stk_fp_off, k_x16);
                    if (loc.kind == alloc_kind_t::spill)
                        e_str_gp(dst, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x16);
                } else if (loc.kind == alloc_kind_t::mem_wide) {
                    e_ldr_gp(k_x15, k_fp, stk_fp_off, 8u, k_x16);
                    e_str_gp(k_x15, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x16);
                    e_ldr_gp(k_x15, k_fp, stk_fp_off + 8, 8u, k_x16);
                    e_str_gp(k_x15, k_fp, m_spill_fp_base + loc.stack_off + 8u, 8u, k_x16);
                } else if (is_simd_reg_ty(ins.ty)) {
                    u32 sz  = val_ty_bytes(ins.ty);
                    u8  dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_v16;
                    e_ldr_fp(dst, k_fp, stk_fp_off, sz, k_x16);
                    if (loc.kind == alloc_kind_t::spill)
                        e_str_fp(dst, k_fp, m_spill_fp_base + loc.stack_off, sz, k_x16);
                } else {
                    u32 sz  = std::min<u32>(8u, std::max<u32>(1u, val_ty_bytes(ins.ty)));
                    u8  dst = (loc.kind == alloc_kind_t::phys_reg) ? loc.reg : k_x15;
                    e_ldr_gp(dst, k_fp, stk_fp_off, sz, k_x16);
                    if (loc.kind == alloc_kind_t::spill)
                        e_str_gp(dst, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x16);
                }
            }
        }
    }

    void emit_epilogue_no_ret() {
        if (m_is_frameless)
            return;
        for (std::size_t i = 0u; i < m_saved_gp.size();) {
            if (i + 1u < m_saved_gp.size() && m_saved_gp_off[i + 1u] == m_saved_gp_off[i] - 8
                && m_saved_gp_off[i + 1u] >= -512 && m_saved_gp_off[i + 1u] <= 504) {
                e_ldp_x(m_saved_gp[i + 1u], m_saved_gp[i], k_fp, static_cast<i32>(m_saved_gp_off[i + 1u]));
                i += 2u;
            } else {
                e_ldr_gp(m_saved_gp[i], k_fp, m_saved_gp_off[i], 8u, k_x16);
                ++i;
            }
        }
        for (std::size_t i = 0u; i < m_saved_fp.size();) {
            if (i + 1u < m_saved_fp.size() && m_saved_fp_off[i + 1u] == m_saved_fp_off[i] - 8
                && m_saved_fp_off[i + 1u] >= -512 && m_saved_fp_off[i + 1u] <= 504) {
                e_ldp_d(m_saved_fp[i + 1u], m_saved_fp[i], k_fp, static_cast<i32>(m_saved_fp_off[i + 1u]));
                i += 2u;
            } else {
                e_ldr_fp(m_saved_fp[i], k_fp, m_saved_fp_off[i], 8u, k_x16);
                ++i;
            }
        }

        e_mov_x(k_x16, k_fp);
        e_ldp_x(k_fp, k_lr, k_x16, 0);
        e_add_imm(k_sp, k_x16, 16u, true, false);
    }

    void emit_epilogue() {
        emit_epilogue_no_ret();
        e_ret();
    }

    template <typename MoveT>
    void emit_parallel_reg_moves(std::vector<MoveT>& moves, bool is_fp) {
        // Drop trivial self-moves.
        moves.erase(std::remove_if(moves.begin(), moves.end(),
                                   [](const MoveT& m) { return m.dst_reg == m.src_reg; }),
                    moves.end());

        u8 scratch = is_fp ? k_v16 : k_x15;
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
                    if (is_fp) e_fmov_reg(d, moves[i].src_reg, moves[i].is_d);
                    else       e_mov_x(d, moves[i].src_reg);
                    moves.erase(moves.begin() + static_cast<std::ptrdiff_t>(i));
                    progress = true;
                    break;
                }
            }
            if (!progress) {
                // Break cycle by saving moves[0].dst_reg into scratch.
                u8 saved = moves[0].dst_reg;
                if (is_fp) e_fmov_reg(scratch, saved, moves[0].is_d);
                else       e_mov_x(scratch, saved);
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

    // Materialize a GP/ptr value into a register (returns its phys reg or loads into scratch).
    u8 load_gp_val(u32 iid, u8 scratch) {
        const inst_t&     ins = m_fn.insts[iid];
        const vreg_loc_t& loc = m_ra.locs[iid];

        if (loc.kind == alloc_kind_t::phys_reg)
            return loc.reg;
        if (loc.kind == alloc_kind_t::spill) {
            e_ldr_gp(scratch, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x17);
            return scratch;
        }
        // Rematerializable values.
        switch (ins.op) {
        case op_t::const_int:
            e_load_imm64(scratch, ins.imm_u64());
            return scratch;
        case op_t::const_null:
        case op_t::undef:
            e_movz(scratch, 0u, 0u);
            return scratch;
        case op_t::alloca_op:
            e_add_offset(scratch, k_fp, m_alloca_fp_off[iid], k_x17);
            return scratch;
        case op_t::eh_typeid: {
            u32 tid = eh_typeid_for_global(m_out.eh_type_table, ins.target_id);
            e_load_imm64(scratch, tid);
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
            e_movz(scratch, 0u, 0u);
            return scratch;
        }
    }

    // Materialize a float/double/v64 value into an FP register.
    u8 load_fp_val(u32 iid, u8 scratch) {
        const inst_t&     ins = m_fn.insts[iid];
        const vreg_loc_t& loc = m_ra.locs[iid];
        bool              is_d = (ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);

        if (loc.kind == alloc_kind_t::phys_reg)
            return loc.reg;
        if (loc.kind == alloc_kind_t::spill) {
            e_ldr_fp(scratch, k_fp, m_spill_fp_base + loc.stack_off, is_d ? 8u : 4u, k_x17);
            return scratch;
        }
        if (ins.op == op_t::const_float) {
            e_load_fp_imm(scratch, ins.imm_f64(), is_d);
            return scratch;
        }
        e_fmov_gp_to_fp(scratch, k_xzr, is_d);

        return scratch;
    }

    u8 dst_gp_reg(u32 iid, u8 scratch = k_x15) const noexcept {
        const vreg_loc_t& loc = m_ra.locs[iid];
        return loc.kind == alloc_kind_t::phys_reg ? loc.reg : scratch;
    }

    void commit_gp_dst(u32 iid, u8 reg) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::phys_reg) {
            if (loc.reg != reg)
                e_mov_x(loc.reg, reg);
        } else if (loc.kind == alloc_kind_t::spill) {
            e_str_gp(reg, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x17);
        }
    }

    u8 dst_fp_reg(u32 iid, u8 scratch = k_v16) const noexcept {
        const vreg_loc_t& loc = m_ra.locs[iid];
        return loc.kind == alloc_kind_t::phys_reg ? loc.reg : scratch;
    }

    void commit_fp_dst(u32 iid, u8 reg, bool is_d) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::phys_reg) {
            if (loc.reg != reg)
                e_fmov_reg(loc.reg, reg, is_d);
        } else if (loc.kind == alloc_kind_t::spill) {
            e_str_fp(reg, k_fp, m_spill_fp_base + loc.stack_off, is_d ? 8u : 4u, k_x17);
        }
    }

    // Load an i128 value into a pair of GP registers (lo, hi).
    void load_i128(u32 iid, u8 lo, u8 hi) {
        const inst_t&     ins = m_fn.insts[iid];
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::mem_wide) {
            e_ldr_gp(lo, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x17);
            e_ldr_gp(hi, k_fp, m_spill_fp_base + loc.stack_off + 8u, 8u, k_x17);
            return;
        }
        if (ins.op == op_t::const_int) {
            e_load_imm64(lo, ins.imm_u64());
            e_movz(hi, 0u, 0u);
            return;
        }
        e_movz(lo, 0u, 0u);
        e_movz(hi, 0u, 0u);
    }

    void store_i128(u32 iid, u8 lo, u8 hi) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::mem_wide) {
            e_str_gp(lo, k_fp, m_spill_fp_base + loc.stack_off, 8u, k_x17);
            e_str_gp(hi, k_fp, m_spill_fp_base + loc.stack_off + 8u, 8u, k_x17);
        }
    }

    void load_v128(u32 iid, u8 qreg) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::mem_wide) {
            e_ldr_fp(qreg, k_fp, m_spill_fp_base + loc.stack_off, 16u, k_x17);
            return;
        }
        // EOR qreg.16b, qreg.16b, qreg.16b
        emit32(0x6e201c00u | (static_cast<u32>(qreg) << 16) | (static_cast<u32>(qreg) << 5) | qreg);
    }

    void store_v128(u32 iid, u8 qreg) {
        const vreg_loc_t& loc = m_ra.locs[iid];
        if (loc.kind == alloc_kind_t::mem_wide)
            e_str_fp(qreg, k_fp, m_spill_fp_base + loc.stack_off, 16u, k_x17);
    }

    u8 load_vec_op(u32 vid, u8 scratch) {
        if (m_fn.insts[vid].ty == val_ty_t::v128) {
            load_v128(vid, scratch);
            return scratch;
        }
        return load_fp_val(vid, scratch);
    }

    void commit_vec_dst(u32 iid, u8 vreg) {
        if (m_fn.insts[iid].ty == val_ty_t::v128)
            store_v128(iid, vreg);
        else
            commit_fp_dst(iid, vreg, true);
    }

    void emit_simd_inst(u32 iid, const inst_t& ins) {
        simd_op_t   sop  = ins.simd_op();
        simd_lane_t lane = ins.simd_lane();
        u16         imm  = ins.simd_imm();

        u32  sz    = 0u;
        bool is_fp = false;
        bool is_u  = false;
        switch (lane) {
        case simd_lane_t::u8:  sz = 0u; is_u  = true; break;
        case simd_lane_t::s8:  sz = 0u; break;
        case simd_lane_t::u16: sz = 1u; is_u  = true; break;
        case simd_lane_t::s16: sz = 1u; break;
        case simd_lane_t::u32: sz = 2u; is_u  = true; break;
        case simd_lane_t::s32: sz = 2u; break;
        case simd_lane_t::u64: sz = 3u; is_u  = true; break;
        case simd_lane_t::s64: sz = 3u; break;
        case simd_lane_t::f32: sz = 2u; is_fp = true; break;
        case simd_lane_t::f64: sz = 3u; is_fp = true; break;
        }

        val_ty_t vty   = is_vec_ty(ins.ty) ? ins.ty : m_fn.insts[m_fn.inst_op(ins, 0)].ty;
        u32      q     = (vty == val_ty_t::v128) ? 1u : 0u;
        u32      eff_q = (q == 0u && sz == 3u) ? 1u : q; // 1d ops execute cleanly as 2d in lane 0
        u32      fp_sz = (lane == simd_lane_t::f64) ? 1u : 0u;

        switch (sop) {
        case simd_op_t::dup: {
            u8 d = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            u32 imm5 = 1u << sz;
            if (is_fp) {
                u8 s = load_fp_val(m_fn.inst_op(ins, 0), k_v17);
                // DUP Vd.<T>, Vn.<Ts>[0]
                emit32((eff_q << 30) | 0x0e000400u | (imm5 << 16) | (static_cast<u32>(s) << 5) | d);
            } else {
                u8 s = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                // DUP Vd.<T>, Rn
                emit32((eff_q << 30) | 0x0e000c00u | (imm5 << 16) | (static_cast<u32>(s) << 5) | d);
            }
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::and_op:
        case simd_op_t::bic:
        case simd_op_t::or_op:
        case simd_op_t::xor_op: {
            u8  a  = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8  b  = load_vec_op(m_fn.inst_op(ins, 1), k_v17);
            u8  d  = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            u32 op = (sop == simd_op_t::and_op) ? 0x0e201c00u
                   : (sop == simd_op_t::bic)    ? 0x0e601c00u
                   : (sop == simd_op_t::or_op)  ? 0x0ea01c00u
                                                : 0x2e201c00u;
            emit32((q << 30) | op | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | d);
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::not_op: {
            u8 a = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8 d = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            emit32((q << 30) | 0x2e205800u | (static_cast<u32>(a) << 5) | d);
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::bsl: {
            u8 m = load_vec_op(m_fn.inst_op(ins, 0), k_v18);
            u8 a = load_vec_op(m_fn.inst_op(ins, 1), k_v16);
            u8 b = load_vec_op(m_fn.inst_op(ins, 2), k_v17);
            if (m != k_v18) {
                if (q != 0u) emit32(0x4ea01c00u | (static_cast<u32>(m) << 16) | (static_cast<u32>(m) << 5) | k_v18);
                else         e_fmov_reg(k_v18, m, true);
            }
            emit32((q << 30) | 0x2e601c00u | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | k_v18);
            commit_vec_dst(iid, k_v18);
            return;
        }

        case simd_op_t::add:
        case simd_op_t::sub:
        case simd_op_t::mul:
        case simd_op_t::div:
        case simd_op_t::min_op:
        case simd_op_t::max_op: {
            u8 a = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8 b = load_vec_op(m_fn.inst_op(ins, 1), k_v17);
            u8 d = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            if (is_fp) {
                u32 op = (sop == simd_op_t::add)    ? 0x0e20d400u
                       : (sop == simd_op_t::sub)    ? 0x0ea0d400u
                       : (sop == simd_op_t::mul)    ? 0x2e20dc00u
                       : (sop == simd_op_t::div)    ? 0x2e20fc00u
                       : (sop == simd_op_t::max_op) ? 0x0e20f400u
                                                    : 0x0ea0f400u;
                emit32((eff_q << 30) | op | (fp_sz << 22) | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | d);
            } else {
                u32 op = (sop == simd_op_t::add)    ? 0x0e208400u
                       : (sop == simd_op_t::sub)    ? 0x2e208400u
                       : (sop == simd_op_t::mul)    ? 0x0e209c00u
                       : (sop == simd_op_t::max_op) ? (is_u ? 0x2e206400u : 0x0e206400u)
                                                    : (is_u ? 0x2e206c00u : 0x0e206c00u);
                emit32((eff_q << 30) | op | (sz << 22) | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | d);
            }
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::fma: {
            u8 acc = load_vec_op(m_fn.inst_op(ins, 0), k_v18);
            u8 a   = load_vec_op(m_fn.inst_op(ins, 1), k_v16);
            u8 b   = load_vec_op(m_fn.inst_op(ins, 2), k_v17);
            if (acc != k_v18) {
                if (q != 0u) emit32(0x4ea01c00u | (static_cast<u32>(acc) << 16) | (static_cast<u32>(acc) << 5) | k_v18);
                else         e_fmov_reg(k_v18, acc, true);
            }
            if (is_fp)
                emit32((eff_q << 30) | 0x0e20cc00u | (fp_sz << 22) | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | k_v18);
            else
                emit32((eff_q << 30) | 0x0e209400u | (sz << 22) | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | k_v18);
            commit_vec_dst(iid, k_v18);
            return;
        }

        case simd_op_t::abs:
        case simd_op_t::neg:
        case simd_op_t::sqrt: {
            u8 a = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8 d = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            if (is_fp) {
                u32 op = (sop == simd_op_t::abs)  ? 0x0ea0f800u
                       : (sop == simd_op_t::neg)  ? 0x2ea0f800u
                                                  : 0x2ea1f800u;
                emit32((eff_q << 30) | op | (fp_sz << 22) | (static_cast<u32>(a) << 5) | d);
            } else {
                u32 op = (sop == simd_op_t::abs) ? 0x0e20b800u : 0x2e20b800u;
                emit32((eff_q << 30) | op | (sz << 22) | (static_cast<u32>(a) << 5) | d);
            }
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::ceq:
        case simd_op_t::cgt:
        case simd_op_t::cge:
        case simd_op_t::clt:
        case simd_op_t::cle:
        case simd_op_t::tst: {
            u8   a    = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8   b    = load_vec_op(m_fn.inst_op(ins, 1), k_v17);
            u8   d    = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            bool swap = (sop == simd_op_t::clt || sop == simd_op_t::cle);
            u8   rn   = swap ? b : a;
            u8   rm   = swap ? a : b;
            if (is_fp) {
                u32 op = (sop == simd_op_t::ceq) ? 0x0e20e400u
                       : (sop == simd_op_t::cgt || sop == simd_op_t::clt) ? 0x2ea0e400u
                                                                          : 0x2e20e400u;
                emit32((eff_q << 30) | op | (fp_sz << 22) | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | d);
            } else {
                u32 op = (sop == simd_op_t::ceq) ? 0x2e208c00u
                       : (sop == simd_op_t::tst) ? 0x0e208c00u
                       : (sop == simd_op_t::cgt || sop == simd_op_t::clt)
                             ? (is_u ? 0x2e203400u : 0x0e203400u)
                             : (is_u ? 0x2e203c00u : 0x0e203c00u);
                emit32((eff_q << 30) | op | (sz << 22) | (static_cast<u32>(rm) << 16) | (static_cast<u32>(rn) << 5) | d);
            }
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::shl_n:
        case simd_op_t::shr_n:
        case simd_op_t::shrn_n: {
            u8 a = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8 d = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            if (sop == simd_op_t::shl_n) {
                u32 immh_b = (8u << sz) + static_cast<u32>(imm);
                emit32((eff_q << 30) | 0x0f005400u | ((immh_b & 0x7fu) << 16) | (static_cast<u32>(a) << 5) | d);
            } else if (sop == simd_op_t::shr_n) {
                u32 immh_b = (16u << sz) - static_cast<u32>(imm);
                u32 base   = is_u ? 0x2f000400u : 0x0f000400u;
                emit32((eff_q << 30) | base | ((immh_b & 0x7fu) << 16) | (static_cast<u32>(a) << 5) | d);
            } else {
                u32 dst_sz = sz > 0u ? (sz - 1u) : 0u;
                u32 immh_b = (16u << dst_sz) - static_cast<u32>(imm);
                emit32(0x0f008400u | ((immh_b & 0x7fu) << 16) | (static_cast<u32>(a) << 5) | d);
            }
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::zip1:
        case simd_op_t::zip2:
        case simd_op_t::uzp1:
        case simd_op_t::uzp2:
        case simd_op_t::trn1:
        case simd_op_t::trn2: {
            u8  a  = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8  b  = load_vec_op(m_fn.inst_op(ins, 1), k_v17);
            u8  d  = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            u32 op = (sop == simd_op_t::zip1) ? 0x0e003800u
                   : (sop == simd_op_t::zip2) ? 0x0e007800u
                   : (sop == simd_op_t::uzp1) ? 0x0e001800u
                   : (sop == simd_op_t::uzp2) ? 0x0e005800u
                   : (sop == simd_op_t::trn1) ? 0x0e002800u
                                              : 0x0e006800u;
            emit32((q << 30) | op | (sz << 22) | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | d);
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::ext: {
            u8  a        = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8  b        = load_vec_op(m_fn.inst_op(ins, 1), k_v17);
            u8  d        = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            u32 byte_imm = static_cast<u32>(imm) << sz;
            emit32((q << 30) | 0x2e000000u | (static_cast<u32>(b) << 16)
                   | ((byte_imm & 15u) << 11) | (static_cast<u32>(a) << 5) | d);
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::rev16:
        case simd_op_t::rev32:
        case simd_op_t::rev64: {
            u8  a  = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8  d  = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            u32 op = (sop == simd_op_t::rev16) ? 0x0e201800u
                   : (sop == simd_op_t::rev32) ? 0x2e200800u
                                               : 0x0e200800u;
            emit32((q << 30) | op | (sz << 22) | (static_cast<u32>(a) << 5) | d);
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::combine: {
            u8 lo = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
            u8 hi = load_fp_val(m_fn.inst_op(ins, 1), k_v17);
            if (lo != k_v16)
                e_fmov_reg(k_v16, lo, true);
            // INS v16.d[1], hi.d[0]
            emit32(0x6e180400u | (static_cast<u32>(hi) << 5) | k_v16);
            store_v128(iid, k_v16);
            return;
        }

        case simd_op_t::get_low: {
            load_v128(m_fn.inst_op(ins, 0), k_v16);
            u8 d = dst_fp_reg(iid, k_v16);
            if (d != k_v16)
                e_fmov_reg(d, k_v16, true);
            commit_fp_dst(iid, d, true);
            return;
        }

        case simd_op_t::get_high: {
            load_v128(m_fn.inst_op(ins, 0), k_v16);
            u8 d = dst_fp_reg(iid, k_v16);
            // DUP Dd, v16.d[1]
            emit32(0x5e180400u | (static_cast<u32>(k_v16) << 5) | d);
            commit_fp_dst(iid, d, true);
            return;
        }

        case simd_op_t::get_lane: {
            u8  a    = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u32 imm5 = ((static_cast<u32>(imm) << (sz + 1u)) | (1u << sz)) & 0x1fu;
            if (is_fp) {
                u8 d = dst_fp_reg(iid, k_v17);
                emit32(0x5e000400u | (imm5 << 16) | (static_cast<u32>(a) << 5) | d);
                commit_fp_dst(iid, d, lane == simd_lane_t::f64);
            } else {
                u8  d   = dst_gp_reg(iid, k_x15);
                u32 q64 = (sz == 3u) ? 1u : 0u;
                // UMOV Wd/Xd, Vn.<Ts>[imm]
                emit32((q64 << 30) | 0x0e003c00u | (imm5 << 16) | (static_cast<u32>(a) << 5) | d);
                if (!is_u && sz < 3u) {
                    if (sz == 0u)      e_sxtb_w(d, d);
                    else if (sz == 1u) e_sxth_w(d, d);
                }
                commit_gp_dst(iid, d);
            }
            return;
        }

        case simd_op_t::set_lane: {
            u8  a    = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u32 imm5 = ((static_cast<u32>(imm) << (sz + 1u)) | (1u << sz)) & 0x1fu;
            if (a != k_v16) {
                if (q != 0u) emit32(0x4ea01c00u | (static_cast<u32>(a) << 16) | (static_cast<u32>(a) << 5) | k_v16);
                else         e_fmov_reg(k_v16, a, true);
            }
            if (is_fp) {
                u8 sv = load_fp_val(m_fn.inst_op(ins, 1), k_v17);
                // INS v16.<Ts>[imm], sv.<Ts>[0]
                emit32(0x6e000400u | (imm5 << 16) | (static_cast<u32>(sv) << 5) | k_v16);
            } else {
                u8 sv = load_gp_val(m_fn.inst_op(ins, 1), k_x15);
                // INS v16.<Ts>[imm], Rn
                emit32(0x4e001c00u | (imm5 << 16) | (static_cast<u32>(sv) << 5) | k_v16);
            }
            commit_vec_dst(iid, k_v16);
            return;
        }

        case simd_op_t::addv:
        case simd_op_t::maxv:
        case simd_op_t::minv: {
            u8 a = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            if (is_fp) {
                // FP reductions: faddp/fmaxv/fminv
                u8 d = dst_fp_reg(iid, k_v17);
                if (sop == simd_op_t::addv) {
                    if (lane == simd_lane_t::f64) {
                        if (q != 0u)
                            emit32(0x7e70d800u | (static_cast<u32>(a) << 5) | d); // faddp dd, vn.2d
                        else if (d != a)
                            e_fmov_reg(d, a, true);
                    } else if (q != 0u) {
                        emit32(0x6e20d400u | (static_cast<u32>(a) << 16) | (static_cast<u32>(a) << 5) | k_v17); // faddp v17.4s, vn.4s, vn.4s
                        emit32(0x7e30d800u | (static_cast<u32>(k_v17) << 5) | d); // faddp sd, v17.2s
                    } else {
                        emit32(0x7e30d800u | (static_cast<u32>(a) << 5) | d); // faddp sd, vn.2s
                    }
                } else {
                    bool is_max = (sop == simd_op_t::maxv);
                    if (lane == simd_lane_t::f64) {
                        if (q != 0u)
                            emit32((is_max ? 0x7e70f800u : 0x7ef0f800u) | (static_cast<u32>(a) << 5) | d); // fmaxp/fminp dd, vn.2d
                        else if (d != a)
                            e_fmov_reg(d, a, true);
                    } else if (q != 0u) {
                        emit32((is_max ? 0x6e30f800u : 0x6eb0f800u) | (static_cast<u32>(a) << 5) | d); // fmaxv/fminv sd, vn.4s
                    } else {
                        emit32((is_max ? 0x7e30f800u : 0x7eb0f800u) | (static_cast<u32>(a) << 5) | d); // fmaxp/fminp sd, vn.2s
                    }
                }
                commit_fp_dst(iid, d, lane == simd_lane_t::f64);
                return;
            }
            u8 d = dst_gp_reg(iid, k_x15);
            if (sz == 3u) {
                if (q != 0u && sop == simd_op_t::addv) {
                    emit32(0x5ef1b800u | (static_cast<u32>(a) << 5) | k_v17); // addp d17, vn.2d
                    e_fmov_fp_to_gp(d, k_v17, true);
                } else if (q != 0u) {
                    // 2x i64 max/min via two lane extracts + cmp + csel.
                    emit32(0x4e083c00u | (static_cast<u32>(a) << 5) | k_x15); // umov x15, vn.d[0]
                    emit32(0x4e183c00u | (static_cast<u32>(a) << 5) | k_x16); // umov x16, vn.d[1]
                    e_cmp_reg(k_x15, k_x16, true);
                    a64_cond_t cc = (sop == simd_op_t::maxv) ? (is_u ? cc_hi : cc_gt) : (is_u ? cc_cc : cc_lt);
                    e_csel(d, k_x15, k_x16, cc, true);
                } else {
                    e_fmov_fp_to_gp(d, a, true);
                }
                commit_gp_dst(iid, d);
                return;
            }
            if (q == 0u && sz == 2u) {
                // 2x i32 across-vector: use ADDP/SMAXP/UMAXP/SMINP/UMINP on 2s, then lane 0!
                u32 op = (sop == simd_op_t::addv) ? 0x0ea0bc00u
                       : (sop == simd_op_t::maxv) ? (is_u ? 0x2ea0a400u : 0x0ea0a400u)
                                                  : (is_u ? 0x2ea0ac00u : 0x0ea0ac00u);
                emit32(op | (static_cast<u32>(a) << 16) | (static_cast<u32>(a) << 5) | k_v17);
            } else {
                u32 op = (sop == simd_op_t::addv) ? 0x0e31b800u
                       : (sop == simd_op_t::maxv) ? (is_u ? 0x2e30a800u : 0x0e30a800u)
                                                  : (is_u ? 0x2e31a800u : 0x0e31a800u);
                emit32((q << 30) | op | (sz << 22) | (static_cast<u32>(a) << 5) | k_v17);
            }
            u32 imm5 = 1u << sz;
            emit32(0x0e003c00u | (imm5 << 16) | (static_cast<u32>(k_v17) << 5) | d); // umov wd, v17.<Ts>[0]
            if (!is_u) {
                if (sz == 0u)      e_sxtb_w(d, d);
                else if (sz == 1u) e_sxth_w(d, d);
            }
            commit_gp_dst(iid, d);
            return;
        }

        case simd_op_t::padd: {
            u8 a = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8 b = load_vec_op(m_fn.inst_op(ins, 1), k_v17);
            u8 d = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            if (is_fp)
                emit32((eff_q << 30) | 0x2e20d400u | (fp_sz << 22) | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | d);
            else
                emit32((eff_q << 30) | 0x0e20bc00u | (sz << 22) | (static_cast<u32>(b) << 16) | (static_cast<u32>(a) << 5) | d);
            commit_vec_dst(iid, d);
            return;
        }

        case simd_op_t::paddl: {
            u8  a  = load_vec_op(m_fn.inst_op(ins, 0), k_v16);
            u8  d  = (ins.ty == val_ty_t::v128) ? k_v16 : dst_fp_reg(iid, k_v16);
            u32 op = is_u ? 0x2e202800u : 0x0e202800u;
            emit32((q << 30) | op | (sz << 22) | (static_cast<u32>(a) << 5) | d);
            commit_vec_dst(iid, d);
            return;
        }
        }
    }

    // Normalize sub-word integer to 32/64-bit in rd (signed or unsigned).
    void normalize_int(u8 rd, u8 rn, val_ty_t ty, bool is_signed) {
        switch (ty) {
        case val_ty_t::i1:
            if (is_signed) e_sxt1_w(rd, rn);
            else           e_and_bit0(rd, rn);
            break;
        case val_ty_t::i8:
            if (is_signed) e_sxtb_w(rd, rn);
            else           e_uxtb(rd, rn);
            break;
        case val_ty_t::i16:
            if (is_signed) e_sxth_w(rd, rn);
            else           e_uxth(rd, rn);
            break;
        default:
            if (rd != rn) e_mov_x(rd, rn);
            break;
        }
    }

    // Emit unified parallel copies for all phi nodes in target_bb coming from pred_bb.
    // Handles arbitrary reg<->reg, reg<->mem, mem<->mem, and mixed reg+mem swap cycles cleanly.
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

            bool    is_fp = is_simd_reg_ty(pins.ty);
            bool    is_d  = (pins.ty == val_ty_t::f64 || pins.ty == val_ty_t::v64);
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
                if (c.src_kind == loc_kind_t::gp_reg)       e_mov_x(d, static_cast<u8>(c.src_id));
                else if (c.src_kind == loc_kind_t::tmp_gp)  e_mov_x(d, k_x15);
                else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_gp(d, k_fp, m_abi_tmp_fp_off, 8u);
                else if (c.src_kind == loc_kind_t::spill)   e_ldr_gp(d, k_fp, m_spill_fp_base + c.src_id, 8u, k_x17);
                else {
                    u8 r = load_gp_val(c.src_iid, d);
                    if (r != d) e_mov_x(d, r);
                }
            } else if (c.dst_kind == loc_kind_t::fp_reg) {
                u8  d  = static_cast<u8>(c.dst_id);
                u32 sz = c.is_d ? 8u : 4u;
                if (c.src_kind == loc_kind_t::fp_reg)       e_fmov_reg(d, static_cast<u8>(c.src_id), c.is_d);
                else if (c.src_kind == loc_kind_t::tmp_fp)  e_fmov_reg(d, k_v16, c.is_d);
                else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_fp(d, k_fp, m_abi_tmp_fp_off, sz);
                else if (c.src_kind == loc_kind_t::spill)   e_ldr_fp(d, k_fp, m_spill_fp_base + c.src_id, sz, k_x17);
                else {
                    u8 r = load_fp_val(c.src_iid, d);
                    if (r != d) e_fmov_reg(d, r, c.is_d);
                }
            } else if (c.dst_kind == loc_kind_t::spill) {
                if (c.is_fp) {
                    u32 sz = c.is_d ? 8u : 4u;
                    u8  r  = k_v16;
                    if (c.src_kind == loc_kind_t::fp_reg)       r = static_cast<u8>(c.src_id);
                    else if (c.src_kind == loc_kind_t::tmp_fp)  r = k_v16;
                    else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_fp(k_v16, k_fp, m_abi_tmp_fp_off, sz);
                    else if (c.src_kind == loc_kind_t::spill)   e_ldr_fp(k_v16, k_fp, m_spill_fp_base + c.src_id, sz, k_x17);
                    else                                        r = load_fp_val(c.src_iid, k_v16);
                    e_str_fp(r, k_fp, m_spill_fp_base + c.dst_id, sz, k_x17);
                } else {
                    u8 r = k_x15;
                    if (c.src_kind == loc_kind_t::gp_reg)       r = static_cast<u8>(c.src_id);
                    else if (c.src_kind == loc_kind_t::tmp_gp)  r = k_x15;
                    else if (c.src_kind == loc_kind_t::tmp_mem) e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
                    else if (c.src_kind == loc_kind_t::spill)   e_ldr_gp(k_x15, k_fp, m_spill_fp_base + c.src_id, 8u, k_x17);
                    else                                        r = load_gp_val(c.src_iid, k_x15);
                    e_str_gp(r, k_fp, m_spill_fp_base + c.dst_id, 8u, k_x17);
                }
            } else if (c.dst_kind == loc_kind_t::wide) {
                if (m_fn.insts[c.dst_iid].ty == val_ty_t::i128) {
                    if (c.src_kind == loc_kind_t::tmp_mem) {
                        e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
                        e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
                    } else {
                        load_i128(c.src_iid, k_x15, k_x16);
                    }
                    store_i128(c.dst_iid, k_x15, k_x16);
                } else if (m_fn.insts[c.dst_iid].ty == val_ty_t::v128) {
                    if (c.src_kind == loc_kind_t::tmp_mem)
                        e_ldr_fp(k_v16, k_fp, m_abi_tmp_fp_off, 16u);
                    else
                        load_v128(c.src_iid, k_v16);
                    store_v128(c.dst_iid, k_v16);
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
                    e_mov_x(k_x15, static_cast<u8>(cyc.dst_id));
                    tmp_kind = loc_kind_t::tmp_gp;
                } else if (!has_mem && cyc.dst_kind == loc_kind_t::fp_reg) {
                    e_fmov_reg(k_v16, static_cast<u8>(cyc.dst_id), cyc.is_d);
                    tmp_kind = loc_kind_t::tmp_fp;
                } else {
                    if (cyc.dst_kind == loc_kind_t::gp_reg) {
                        e_str_gp(static_cast<u8>(cyc.dst_id), k_fp, m_abi_tmp_fp_off, 8u);
                    } else if (cyc.dst_kind == loc_kind_t::fp_reg) {
                        e_str_fp(static_cast<u8>(cyc.dst_id), k_fp, m_abi_tmp_fp_off, cyc.is_d ? 8u : 4u);
                    } else if (cyc.dst_kind == loc_kind_t::spill) {
                        e_ldr_gp(k_x15, k_fp, m_spill_fp_base + cyc.dst_id, 8u, k_x17);
                        e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
                    } else if (cyc.dst_kind == loc_kind_t::wide) {
                        e_ldr_gp(k_x15, k_fp, m_spill_fp_base + cyc.dst_id, 8u, k_x17);
                        e_ldr_gp(k_x16, k_fp, m_spill_fp_base + cyc.dst_id + 8u, 8u, k_x17);
                        e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
                        e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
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

    void build_use_info() {
        std::size_t ni = m_fn.insts.size();
        m_use_count.assign(ni, 0u);
        m_folded_alloca_gep.assign(ni, 0u);

        std::vector<u8> non_mem_use(ni, 0u);
        for (const block_t& b : m_fn.blocks) {
            for (u32 iid : b.insts) {
                const inst_t& ins = m_fn.insts[iid];
                for (std::size_t oi = 0u; oi < ins.op_count(); ++oi) {
                    u32 op = m_fn.inst_op(ins, oi);
                    ++m_use_count[op];
                    bool is_mem_ptr = (ins.op == op_t::load && oi == 0u && ins.ty != val_ty_t::i128)
                                   || (ins.op == op_t::store && oi == 1u
                                       && m_fn.insts[m_fn.inst_op(ins, 0)].ty != val_ty_t::i128);
                    if (!is_mem_ptr)
                        non_mem_use[op] = 1u;
                }
                if (ins.op == op_t::phi) {
                    for (const phi_incoming_t& inc : m_fn.phi_in(ins)) {
                        ++m_use_count[inc.val_id];
                        non_mem_use[inc.val_id] = 1u;
                    }
                }
            }
        }

        for (std::size_t iid = 0u; iid < ni; ++iid) {
            const inst_t& ins = m_fn.insts[iid];
            if (ins.op == op_t::gep_bytes && !non_mem_use[iid] && m_use_count[iid] > 0u
                && m_fn.insts[m_fn.inst_op(ins, 0)].op == op_t::alloca_op
                && m_fn.insts[m_fn.inst_op(ins, 1)].op == op_t::const_int) {
                m_folded_alloca_gep[iid] = 1u;
            }
        }
    }

    static i64 gep_const_offset(const inst_t& oins) noexcept {
        i64 off = static_cast<i64>(oins.imm_u64());
        if (oins.ty == val_ty_t::i32)
            off = static_cast<i32>(oins.imm_u64());
        return off;
    }

    void emit_load_imm(u32 ld_iid, u8 base_reg, i64 off) {
        const inst_t&     ins = m_fn.insts[ld_iid];
        const vreg_loc_t& loc = m_ra.locs[ld_iid];
        if (loc.kind == alloc_kind_t::none && !ins.is_volatile())
            return;
        if (ins.ty == val_ty_t::v128) {
            e_ldr_fp(k_v16, base_reg, off, 16u, k_x17);
            store_v128(ld_iid, k_v16);
        } else if (is_simd_reg_ty(ins.ty)) {
            bool is_d = (ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
            u8   d    = dst_fp_reg(ld_iid, k_v16);
            e_ldr_fp(d, base_reg, off, is_d ? 8u : 4u, k_x17);
            commit_fp_dst(ld_iid, d, is_d);
        } else {
            u32 sz = std::max<u32>(1u, val_ty_bytes(ins.ty));
            u8  d  = dst_gp_reg(ld_iid, k_x15);
            e_ldr_gp(d, base_reg, off, sz, k_x17);
            if (ins.ty == val_ty_t::i1)
                e_and_bit0(d, d);
            commit_gp_dst(ld_iid, d);
        }
    }

    void emit_store_imm(u32 st_iid, u8 base_reg, i64 off) {
        const inst_t& ins = m_fn.insts[st_iid];
        u32           vid = m_fn.inst_op(ins, 0);
        const inst_t& vin = m_fn.insts[vid];
        val_ty_t      vty = vin.ty;
        if (vty == val_ty_t::v128) {
            load_v128(vid, k_v16);
            e_str_fp(k_v16, base_reg, off, 16u, k_x17);
        } else if (is_simd_reg_ty(vty)) {
            bool is_d = (vty == val_ty_t::f64 || vty == val_ty_t::v64);
            u8   val  = load_fp_val(vid, k_v16);
            e_str_fp(val, base_reg, off, is_d ? 8u : 4u, k_x17);
        } else {
            u32 sz = std::max<u32>(1u, val_ty_bytes(vty));
            if (vin.op == op_t::const_null || (vin.op == op_t::const_int && vin.imm_u64() == 0u)) {
                e_str_gp(k_xzr, base_reg, off, sz, k_x17);
                return;
            }
            u8 val = load_gp_val(vid, k_x15);
            if (vty == val_ty_t::i1) {
                e_and_bit0(k_x15, val);
                val = k_x15;
            }
            e_str_gp(val, base_reg, off, sz, k_x17);
        }
    }

    void emit_load_reg_idx(u32 ld_iid, u32 base_id, u32 idx_id, u32 ext_opt, bool scaled) {
        const inst_t&     ins = m_fn.insts[ld_iid];
        const vreg_loc_t& loc = m_ra.locs[ld_iid];
        if (loc.kind == alloc_kind_t::none && !ins.is_volatile())
            return;
        u8 base = load_gp_val(base_id, k_x16);
        u8 idx  = load_gp_val(idx_id, k_x17);
        if (is_simd_reg_ty(ins.ty)) {
            bool is_d = (ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
            u8   d    = dst_fp_reg(ld_iid, k_v16);
            e_ldr_fp_reg(d, base, idx, is_d ? 8u : 4u, ext_opt, scaled);
            commit_fp_dst(ld_iid, d, is_d);
        } else {
            u32 sz = std::max<u32>(1u, val_ty_bytes(ins.ty));
            u8  d  = dst_gp_reg(ld_iid, k_x15);
            e_ldr_gp_reg(d, base, idx, sz, ext_opt, scaled);
            if (ins.ty == val_ty_t::i1)
                e_and_bit0(d, d);
            commit_gp_dst(ld_iid, d);
        }
    }

    void emit_store_reg_idx(u32 st_iid, u32 base_id, u32 idx_id, u32 ext_opt, bool scaled) {
        const inst_t& ins = m_fn.insts[st_iid];
        u32           vid = m_fn.inst_op(ins, 0);
        const inst_t& vin = m_fn.insts[vid];
        val_ty_t      vty = vin.ty;
        if (is_simd_reg_ty(vty)) {
            bool is_d = (vty == val_ty_t::f64 || vty == val_ty_t::v64);
            u8   val  = load_fp_val(vid, k_v16);
            u8   base = load_gp_val(base_id, k_x16);
            u8   idx  = load_gp_val(idx_id, k_x17);
            e_str_fp_reg(val, base, idx, is_d ? 8u : 4u, ext_opt, scaled);
        } else {
            u32 sz = std::max<u32>(1u, val_ty_bytes(vty));
            if (vin.op == op_t::const_null || (vin.op == op_t::const_int && vin.imm_u64() == 0u)) {
                u8 base = load_gp_val(base_id, k_x16);
                u8 idx  = load_gp_val(idx_id, k_x17);
                e_str_gp_reg(k_xzr, base, idx, sz, ext_opt, scaled);
                return;
            }
            u8 val = load_gp_val(vid, k_x15);
            if (vty == val_ty_t::i1) {
                e_and_bit0(k_x15, val);
                val = k_x15;
            }
            u8 base = load_gp_val(base_id, k_x16);
            u8 idx  = load_gp_val(idx_id, k_x17);
            e_str_gp_reg(val, base, idx, sz, ext_opt, scaled);
        }
    }

    void emit_block(u32 bi, u32 next_bb) {
        m_block_offsets[bi] = cur_off();
        const block_t& b    = m_fn.blocks[bi];

        // If block starts with landingpad, capture unwinder outputs (x0=exn_ptr, x1=selector) atomically.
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
            auto place_lp_reg = [&](u32 vid, u8 src_r) {
                if (vid == invalid_id) return;
                const vreg_loc_t& l = m_ra.locs[vid];
                if (l.kind == alloc_kind_t::phys_reg)
                    lmoves.push_back(mv_t{l.reg, src_r, true});
                else if (l.kind == alloc_kind_t::spill)
                    e_str_gp(src_r, k_fp, m_spill_fp_base + l.stack_off, 8u, k_x16);
                already_emitted.insert(vid);
            };
            place_lp_reg(lp_id, 0u);
            place_lp_reg(sel_id, 1u);
            emit_parallel_reg_moves(lmoves, false);
        }

        for (std::size_t idx = 0u; idx < b.insts.size(); ++idx) {
            u32 iid = b.insts[idx];
            if (already_emitted.count(iid) != 0u)
                continue;
            if (m_folded_alloca_gep[iid])
                continue;

            // Fuse 4-inst extended scaled addressing: zext/sext(i32->i64) + shl(ext, 1..3) + gep_bytes + load/store!
            if (idx + 3u < b.insts.size()) {
                const inst_t& ext = m_fn.insts[iid];
                u32           sid = b.insts[idx + 1u];
                u32           gid = b.insts[idx + 2u];
                u32           mid = b.insts[idx + 3u];
                const inst_t& sh  = m_fn.insts[sid];
                const inst_t& gep = m_fn.insts[gid];
                const inst_t& mem = m_fn.insts[mid];
                if ((ext.op == op_t::zext || ext.op == op_t::sext) && ext.ty == val_ty_t::i64
                    && m_fn.insts[m_fn.inst_op(ext, 0)].ty == val_ty_t::i32
                    && is_single_use_in_func(iid)
                    && sh.op == op_t::shl && sh.ty == val_ty_t::i64 && m_fn.inst_op(sh, 0) == iid
                    && is_single_use_in_func(sid) && m_fn.insts[m_fn.inst_op(sh, 1)].op == op_t::const_int
                    && gep.op == op_t::gep_bytes && m_fn.inst_op(gep, 1) == sid && is_single_use_in_func(gid)) {
                    u64 sh_amt = m_fn.insts[m_fn.inst_op(sh, 1)].imm_u64();
                    u32 eopt   = (ext.op == op_t::zext) ? 2u : 6u;
                    if (sh_amt >= 1u && sh_amt <= 3u) {
                        u32 scale_bytes = 1u << sh_amt;
                        if (mem.op == op_t::load && m_fn.inst_op(mem, 0) == gid
                            && mem.ty != val_ty_t::i128 && mem.ty != val_ty_t::v128
                            && val_ty_bytes(mem.ty) == scale_bytes) {
                            emit_load_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(ext, 0), eopt, true);
                            idx += 3u;
                            continue;
                        }
                        if (mem.op == op_t::store && m_fn.inst_op(mem, 1) == gid && m_fn.inst_op(mem, 0) != gid
                            && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::i128
                            && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::v128
                            && val_ty_bytes(m_fn.insts[m_fn.inst_op(mem, 0)].ty) == scale_bytes) {
                            emit_store_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(ext, 0), eopt, true);
                            idx += 3u;
                            continue;
                        }
                    }
                }
            }

            // Fuse 3-inst extended unscaled addressing: zext/sext(i32->i64) + gep_bytes(base, ext) + load/store!
            if (idx + 2u < b.insts.size()) {
                const inst_t& ext = m_fn.insts[iid];
                u32           gid = b.insts[idx + 1u];
                u32           mid = b.insts[idx + 2u];
                const inst_t& gep = m_fn.insts[gid];
                const inst_t& mem = m_fn.insts[mid];
                if ((ext.op == op_t::zext || ext.op == op_t::sext) && ext.ty == val_ty_t::i64
                    && m_fn.insts[m_fn.inst_op(ext, 0)].ty == val_ty_t::i32
                    && is_single_use_in_func(iid)
                    && gep.op == op_t::gep_bytes && m_fn.inst_op(gep, 1) == iid && is_single_use_in_func(gid)) {
                    u32 eopt = (ext.op == op_t::zext) ? 2u : 6u;
                    if (mem.op == op_t::load && m_fn.inst_op(mem, 0) == gid
                        && mem.ty != val_ty_t::i128 && mem.ty != val_ty_t::v128) {
                        emit_load_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(ext, 0), eopt, false);
                        idx += 2u;
                        continue;
                    }
                    if (mem.op == op_t::store && m_fn.inst_op(mem, 1) == gid && m_fn.inst_op(mem, 0) != gid
                        && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::i128
                        && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::v128) {
                        emit_store_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(ext, 0), eopt, false);
                        idx += 2u;
                        continue;
                    }
                }
            }

            // Fuse 3-inst scaled indexed addressing: shl(i64, log2(sz)) + gep_bytes(base, shl) + load/store!
            if (idx + 2u < b.insts.size()) {
                const inst_t& sh  = m_fn.insts[iid];
                u32           gid = b.insts[idx + 1u];
                u32           mid = b.insts[idx + 2u];
                const inst_t& gep = m_fn.insts[gid];
                const inst_t& mem = m_fn.insts[mid];
                if (sh.op == op_t::shl && sh.ty == val_ty_t::i64 && is_single_use_in_func(iid)
                    && m_fn.insts[m_fn.inst_op(sh, 1)].op == op_t::const_int
                    && gep.op == op_t::gep_bytes && m_fn.inst_op(gep, 1) == iid && is_single_use_in_func(gid)) {
                    u64 sh_amt = m_fn.insts[m_fn.inst_op(sh, 1)].imm_u64();
                    if (sh_amt >= 1u && sh_amt <= 3u) {
                        u32 scale_bytes = 1u << sh_amt;
                        if (mem.op == op_t::load && m_fn.inst_op(mem, 0) == gid
                            && mem.ty != val_ty_t::i128 && mem.ty != val_ty_t::v128
                            && val_ty_bytes(mem.ty) == scale_bytes) {
                            emit_load_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(sh, 0), 3u, true);
                            idx += 2u;
                            continue;
                        }
                        if (mem.op == op_t::store && m_fn.inst_op(mem, 1) == gid && m_fn.inst_op(mem, 0) != gid
                            && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::i128
                            && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::v128
                            && val_ty_bytes(m_fn.insts[m_fn.inst_op(mem, 0)].ty) == scale_bytes) {
                            emit_store_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(sh, 0), 3u, true);
                            idx += 2u;
                            continue;
                        }
                    }
                }
            }

            // Fuse 2-inst addressing: single-use gep_bytes(base, imm/reg) + load/store!
            if (idx + 1u < b.insts.size()) {
                const inst_t& gep = m_fn.insts[iid];
                u32           mid = b.insts[idx + 1u];
                const inst_t& mem = m_fn.insts[mid];
                if (gep.op == op_t::gep_bytes && is_single_use_in_func(iid)) {
                    bool is_ld = (mem.op == op_t::load && m_fn.inst_op(mem, 0) == iid
                                  && mem.ty != val_ty_t::i128 && mem.ty != val_ty_t::v128);
                    bool is_st = (mem.op == op_t::store && m_fn.inst_op(mem, 1) == iid && m_fn.inst_op(mem, 0) != iid
                                  && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::i128
                                  && m_fn.insts[m_fn.inst_op(mem, 0)].ty != val_ty_t::v128);
                    if (is_ld || is_st) {
                        const inst_t& oins = m_fn.insts[m_fn.inst_op(gep, 1)];
                        if (oins.op == op_t::const_int) {
                            i64 off = gep_const_offset(oins);
                            u8  base = (m_fn.insts[m_fn.inst_op(gep, 0)].op == op_t::alloca_op)
                                           ? k_fp
                                           : load_gp_val(m_fn.inst_op(gep, 0), k_x16);
                            if (m_fn.insts[m_fn.inst_op(gep, 0)].op == op_t::alloca_op)
                                off += m_alloca_fp_off[m_fn.inst_op(gep, 0)];
                            if (is_ld) emit_load_imm(mid, base, off);
                            else       emit_store_imm(mid, base, off);
                            ++idx;
                            continue;
                        }
                        if (oins.ty == val_ty_t::i64 || oins.ty == val_ty_t::i32) {
                            u32 eopt = (oins.ty == val_ty_t::i32) ? 6u : 3u;
                            if (is_ld) emit_load_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(gep, 1), eopt, false);
                            else       emit_store_reg_idx(mid, m_fn.inst_op(gep, 0), m_fn.inst_op(gep, 1), eopt, false);
                            ++idx;
                            continue;
                        }
                    }
                }
            }

            // Fuse 3-inst bit-test branch: and(x, 1<<bit) + icmp_eq/ne(and, 0) + cond_br -> tbz/tbnz!
            if (idx + 3u == b.insts.size() && m_fn.insts.size() <= 2000u) {
                const inst_t& an  = m_fn.insts[iid];
                u32           cid = b.insts[idx + 1u];
                const inst_t& cmp = m_fn.insts[cid];
                const inst_t& br  = m_fn.insts[b.insts[idx + 2u]];
                if (an.op == op_t::and_op && (an.ty == val_ty_t::i32 || an.ty == val_ty_t::i64)
                    && is_single_use_in_func(iid) && is_single_use_in_func(cid)
                    && br.op == op_t::cond_br && m_fn.inst_op(br, 0) == cid
                    && (cmp.op == op_t::icmp_eq || cmp.op == op_t::icmp_ne)
                    && m_fn.inst_op(cmp, 0) == iid
                    && m_fn.insts[m_fn.inst_op(cmp, 1)].op == op_t::const_int
                    && m_fn.insts[m_fn.inst_op(cmp, 1)].imm_u64() == 0u
                    && m_fn.insts[m_fn.inst_op(an, 1)].op == op_t::const_int) {
                    u64 mask = (an.ty == val_ty_t::i64) ? m_fn.insts[m_fn.inst_op(an, 1)].imm_u64()
                                                        : (m_fn.insts[m_fn.inst_op(an, 1)].imm_u64() & 0xffffffffull);
                    if (mask != 0u && (mask & (mask - 1ull)) == 0u) {
                        u32  bit   = static_cast<u32>(std::countr_zero(mask));
                        u8   val   = load_gp_val(m_fn.inst_op(an, 0), k_x15);
                        bool is_nz = (cmp.op == op_t::icmp_ne);
                        u32 bt = resolve_bb(br.bb_true());
                        u32 bf = resolve_bb(br.bb_false());
                        if (bf == next_bb) {
                            e_tbz_block(val, bit, is_nz, bt);
                        } else if (bt == next_bb) {
                            e_tbz_block(val, bit, !is_nz, bf);
                        } else {
                            e_tbz_block(val, bit, is_nz, bt);
                            e_b_block(bf);
                        }
                        break;
                    }
                }
            }

            // Fuse 2-inst multiply-accumulate: single-use mul(a, b) + add(mul, c) / sub(c, mul) -> madd/msub!
            if (idx + 1u < b.insts.size()) {
                const inst_t& mul = m_fn.insts[iid];
                u32           nid = b.insts[idx + 1u];
                const inst_t& nxt = m_fn.insts[nid];
                if (mul.op == op_t::mul && (mul.ty == val_ty_t::i32 || mul.ty == val_ty_t::i64)
                    && is_single_use_in_func(iid) && nxt.ty == mul.ty
                    && m_ra.locs[nid].kind != alloc_kind_t::none) {
                    bool is_madd = (nxt.op == op_t::add && (m_fn.inst_op(nxt, 0) == iid || m_fn.inst_op(nxt, 1) == iid));
                    bool is_msub = (nxt.op == op_t::sub && m_fn.inst_op(nxt, 1) == iid && m_fn.inst_op(nxt, 0) != iid);
                    if (is_madd || is_msub) {
                        u32  acc_id = is_madd ? ((m_fn.inst_op(nxt, 0) == iid) ? m_fn.inst_op(nxt, 1) : m_fn.inst_op(nxt, 0))
                                              : m_fn.inst_op(nxt, 0);
                        bool is64   = (mul.ty == val_ty_t::i64);
                        u8   rn     = load_gp_val(m_fn.inst_op(mul, 0), k_x15);
                        u8   rm     = load_gp_val(m_fn.inst_op(mul, 1), k_x16);
                        u8   ra     = load_gp_val(acc_id, k_x17);
                        u8   d      = dst_gp_reg(nid, k_x15);
                        if (is_madd) e_madd(d, rn, rm, ra, is64);
                        else         e_msub(d, rn, rm, ra, is64);
                        commit_gp_dst(nid, d);
                        ++idx;
                        continue;
                    }
                }
            }

            // Direct tail-call optimization: call + ret -> stage args + epilogue + b callee!
            if (is_tail_callable(b, idx)) {
                emit_tail_call(iid);
                break;
            }

            // Fuse single-use icmp + cond_br immediately following it into cmp/cbz + b.cc!
            if (idx + 2u == b.insts.size()) {
                const inst_t& cur = m_fn.insts[iid];
                const inst_t& nxt = m_fn.insts[b.insts[idx + 1u]];
                if (nxt.op == op_t::cond_br && m_fn.inst_op(nxt, 0) == iid
                    && cur.op >= op_t::icmp_eq && cur.op <= op_t::icmp_uge
                    && m_fn.insts[m_fn.inst_op(cur, 0)].ty != val_ty_t::i128
                    && is_single_use_in_func(iid)) {
                    emit_fused_icmp_br(cur, nxt, next_bb);
                    break;
                }
            }
            emit_inst(bi, iid, next_bb);
        }
    }

    void emit_inst(u32 bi, u32 iid, u32 next_bb) {
        const inst_t&     ins = m_fn.insts[iid];
        const vreg_loc_t& loc = m_ra.locs[iid];

        // Skip rematerialized or dead pure ops.
        if (ins.op == op_t::const_int || ins.op == op_t::const_null || ins.op == op_t::undef
            || ins.op == op_t::alloca_op || ins.op == op_t::param || ins.op == op_t::phi
            || ins.op == op_t::eh_typeid) {
            return;
        }
        if (ins.op == op_t::const_float) {
            if (loc.kind == alloc_kind_t::none) return;
            bool is_d = (ins.ty == val_ty_t::f64);
            u8   d    = dst_fp_reg(iid, k_v16);
            e_load_fp_imm(d, ins.imm_f64(), is_d);
            commit_fp_dst(iid, d, is_d);
            return;
        }
        if (ins.op == op_t::global_addr) {
            if (loc.kind == alloc_kind_t::none) return;
            const global_t& g = m_mod.globals[ins.target_id];
            u8              d = dst_gp_reg(iid, k_x15);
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
            u8            d       = dst_gp_reg(iid, k_x15);
            e_load_sym_addr(d, sym_ref_kind_t::func, ins.target_id, use_got);
            commit_gp_dst(iid, d);
            return;
        }

        // Handle i128 operations cleanly.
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
        case op_t::sdiv:
        case op_t::udiv:
        case op_t::srem:
        case op_t::urem:
        case op_t::shl:
        case op_t::lshr:
        case op_t::ashr:
        case op_t::and_op:
        case op_t::or_op:
        case op_t::xor_op: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is64 = (ins.ty == val_ty_t::i64 || ins.ty == val_ty_t::ptr);
            u8   d    = dst_gp_reg(iid, k_x15);

            // Fast paths for immediate add/sub/shift (huge inner-loop win!).
            const inst_t& rhs_ins = m_fn.insts[m_fn.inst_op(ins, 1)];
            if (rhs_ins.op == op_t::const_int && (ins.ty == val_ty_t::i32 || ins.ty == val_ty_t::i64)) {
                u64 rv = is64 ? rhs_ins.imm_u64() : (rhs_ins.imm_u64() & 0xffffffffull);
                if (ins.op == op_t::add && rv <= 4095u) {
                    u8 lhs = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                    e_add_imm(d, lhs, static_cast<u32>(rv), is64, false);
                    commit_gp_dst(iid, d);
                    break;
                }
                if (ins.op == op_t::sub && rv <= 4095u) {
                    u8 lhs = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                    e_sub_imm(d, lhs, static_cast<u32>(rv), is64, false);
                    commit_gp_dst(iid, d);
                    break;
                }
                if (ins.op == op_t::shl || ins.op == op_t::lshr || ins.op == op_t::ashr) {
                    u8 lhs = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                    u8 op2 = (ins.op == op_t::shl) ? 0u : (ins.op == op_t::lshr ? 1u : 2u);
                    e_shift_imm(op2, d, lhs, static_cast<u32>(rv), is64);
                    commit_gp_dst(iid, d);
                    break;
                }
                if (ins.op == op_t::and_op || ins.op == op_t::or_op || ins.op == op_t::xor_op) {
                    u32 imm_enc = 0u;
                    if (encode_a64_logical_imm(rv, is64, imm_enc)) {
                        u8 lhs = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                        u8 opc = (ins.op == op_t::and_op) ? 0u : (ins.op == op_t::or_op ? 1u : 2u);
                        e_logic_imm(opc, d, lhs, imm_enc, is64);
                        commit_gp_dst(iid, d);
                        break;
                    }
                }
            }

            u8 lhs = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u8 rhs = load_gp_val(m_fn.inst_op(ins, 1), k_x16);

            // Sub-word normalization for div/rem/rshift.
            if (!is64 && (ins.ty == val_ty_t::i1 || ins.ty == val_ty_t::i8 || ins.ty == val_ty_t::i16)) {
                if (ins.op == op_t::sdiv || ins.op == op_t::srem) {
                    normalize_int(k_x15, lhs, ins.ty, true);
                    normalize_int(k_x16, rhs, ins.ty, true);
                    lhs = k_x15;
                    rhs = k_x16;
                } else if (ins.op == op_t::udiv || ins.op == op_t::urem) {
                    normalize_int(k_x15, lhs, ins.ty, false);
                    normalize_int(k_x16, rhs, ins.ty, false);
                    lhs = k_x15;
                    rhs = k_x16;
                } else if (ins.op == op_t::lshr) {
                    normalize_int(k_x15, lhs, ins.ty, false);
                    lhs = k_x15;
                } else if (ins.op == op_t::ashr) {
                    normalize_int(k_x15, lhs, ins.ty, true);
                    lhs = k_x15;
                }
            }

            switch (ins.op) {
            case op_t::add:    e_add_reg(d, lhs, rhs, is64); break;
            case op_t::sub:    e_sub_reg(d, lhs, rhs, is64); break;
            case op_t::mul:    e_mul(d, lhs, rhs, is64); break;
            case op_t::sdiv:   e_sdiv(d, lhs, rhs, is64); break;
            case op_t::udiv:   e_udiv(d, lhs, rhs, is64); break;
            case op_t::srem:
                e_sdiv(k_x17, lhs, rhs, is64);
                e_msub(d, k_x17, rhs, lhs, is64);
                break;
            case op_t::urem:
                e_udiv(k_x17, lhs, rhs, is64);
                e_msub(d, k_x17, rhs, lhs, is64);
                break;
            case op_t::shl:    e_shift_reg(0u, d, lhs, rhs, is64); break;
            case op_t::lshr:   e_shift_reg(1u, d, lhs, rhs, is64); break;
            case op_t::ashr:   e_shift_reg(2u, d, lhs, rhs, is64); break;
            case op_t::and_op: e_and_reg(d, lhs, rhs, is64); break;
            case op_t::or_op:  e_orr_reg(d, lhs, rhs, is64); break;
            case op_t::xor_op: e_eor_reg(d, lhs, rhs, is64); break;
            default: break;
            }
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::fadd:
        case op_t::fsub:
        case op_t::fmul:
        case op_t::fdiv: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is_d = (ins.ty == val_ty_t::f64);
            u8   lhs  = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
            u8   rhs  = load_fp_val(m_fn.inst_op(ins, 1), k_v17);
            u8   d    = dst_fp_reg(iid, k_v16);
            u32  base = (ins.op == op_t::fadd) ? 0x1e202800u
                      : (ins.op == op_t::fsub) ? 0x1e203800u
                      : (ins.op == op_t::fmul) ? 0x1e200800u : 0x1e201800u;
            e_fp_bin(base, d, lhs, rhs, is_d);
            commit_fp_dst(iid, d, is_d);
            break;
        }

        case op_t::fneg: {
            if (loc.kind == alloc_kind_t::none) break;
            bool is_d = (ins.ty == val_ty_t::f64);
            u8   src  = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
            u8   d    = dst_fp_reg(iid, k_v16);
            e_fneg(d, src, is_d);
            commit_fp_dst(iid, d, is_d);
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
            const inst_t& lhs_ins = m_fn.insts[m_fn.inst_op(ins, 0)];
            const inst_t& rhs_ins = m_fn.insts[m_fn.inst_op(ins, 1)];
            val_ty_t      oty     = lhs_ins.ty;
            bool          is64    = (oty == val_ty_t::i64 || oty == val_ty_t::ptr);
            bool          is_sgn  = (ins.op == op_t::icmp_slt || ins.op == op_t::icmp_sle
                                     || ins.op == op_t::icmp_sgt || ins.op == op_t::icmp_sge);
            bool          sub_zext = (lhs_ins.op == op_t::load && oty != val_ty_t::i128 && !is_fp_or_vec_ty(oty))
                                  || lhs_ins.op == op_t::zext
                                  || (lhs_ins.op >= op_t::icmp_eq && lhs_ins.op <= op_t::fcmp_oge);
            u8            lhs     = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            if ((oty == val_ty_t::i1 || oty == val_ty_t::i8 || oty == val_ty_t::i16)
                && rhs_ins.op == op_t::const_int && !is_sgn) {
                u64 mask = (oty == val_ty_t::i1) ? 1u : (oty == val_ty_t::i8 ? 0xffu : 0xffffu);
                u64 rv   = rhs_ins.imm_u64() & mask;
                if (!sub_zext) {
                    normalize_int(k_x15, lhs, oty, false);
                    lhs = k_x15;
                }
                if (rv <= 4095u) {
                    e_cmp_imm(lhs, static_cast<u32>(rv), false);
                } else {
                    e_load_imm64(k_x16, rv);
                    e_cmp_reg(lhs, k_x16, false);
                }
            } else if ((oty == val_ty_t::i32 || oty == val_ty_t::i64 || oty == val_ty_t::ptr)
                       && (rhs_ins.op == op_t::const_int || rhs_ins.op == op_t::const_null)) {
                u64 rv = (rhs_ins.op == op_t::const_null) ? 0u
                       : (is64 ? rhs_ins.imm_u64() : (rhs_ins.imm_u64() & 0xffffffffull));
                i64 sv = is64 ? static_cast<i64>(rv) : static_cast<i64>(static_cast<i32>(rv));
                if (rv <= 4095u) {
                    e_cmp_imm(lhs, static_cast<u32>(rv), is64);
                } else if (sv >= -4095 && sv <= -1) {
                    e_cmn_imm(lhs, static_cast<u32>(-sv), is64);
                } else {
                    u8 rhs = load_gp_val(m_fn.inst_op(ins, 1), k_x16);
                    e_cmp_reg(lhs, rhs, is64);
                }
            } else {
                u8 rhs = load_gp_val(m_fn.inst_op(ins, 1), k_x16);
                if (oty == val_ty_t::i1 || oty == val_ty_t::i8 || oty == val_ty_t::i16) {
                    normalize_int(k_x15, lhs, oty, is_sgn);
                    normalize_int(k_x16, rhs, oty, is_sgn);
                    lhs = k_x15;
                    rhs = k_x16;
                }
                e_cmp_reg(lhs, rhs, is64);
            }
            a64_cond_t cc = cc_eq;
            switch (ins.op) {
            case op_t::icmp_eq:  cc = cc_eq; break;
            case op_t::icmp_ne:  cc = cc_ne; break;
            case op_t::icmp_slt: cc = cc_lt; break;
            case op_t::icmp_sle: cc = cc_le; break;
            case op_t::icmp_sgt: cc = cc_gt; break;
            case op_t::icmp_sge: cc = cc_ge; break;
            case op_t::icmp_ult: cc = cc_cc; break;
            case op_t::icmp_ule: cc = cc_ls; break;
            case op_t::icmp_ugt: cc = cc_hi; break;
            case op_t::icmp_uge: cc = cc_cs; break;
            default: break;
            }
            u8 d = dst_gp_reg(iid, k_x15);
            e_cset(d, cc);
            commit_gp_dst(iid, d);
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
            u8   lhs  = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
            u8   rhs  = load_fp_val(m_fn.inst_op(ins, 1), k_v17);
            e_fcmp(lhs, rhs, is_d);
            u8 d = dst_gp_reg(iid, k_x15);
            if (ins.op == op_t::fcmp_one) {
                // Ordered not-equal: MI (less than) || GT (greater than), false on NaN.
                e_cset(k_x15, cc_mi);
                e_cset(k_x16, cc_gt);
                e_orr_reg(d, k_x15, k_x16, false);
            } else {
                a64_cond_t cc = cc_eq;
                switch (ins.op) {
                case op_t::fcmp_oeq: cc = cc_eq; break;
                case op_t::fcmp_une: cc = cc_ne; break; // Z==0: LT, GT, or unordered (NaN)
                case op_t::fcmp_olt: cc = cc_mi; break;
                case op_t::fcmp_ole: cc = cc_ls; break;
                case op_t::fcmp_ogt: cc = cc_gt; break;
                case op_t::fcmp_oge: cc = cc_ge; break;
                default: break;
                }
                e_cset(d, cc);
            }
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::trunc: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u8 d   = dst_gp_reg(iid, k_x15);
            switch (ins.ty) {
            case val_ty_t::i1:  e_and_bit0(d, src); break;
            case val_ty_t::i8:  e_uxtb(d, src); break;
            case val_ty_t::i16: e_uxth(d, src); break;
            case val_ty_t::i32: e_mov_w(d, src); break;
            default:            e_mov_x(d, src); break;
            }
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::zext: {
            if (loc.kind == alloc_kind_t::none) break;
            const inst_t& sins = m_fn.insts[m_fn.inst_op(ins, 0)];
            val_ty_t      sty  = sins.ty;
            u8            src  = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u8            d    = dst_gp_reg(iid, k_x15);
            // AArch64 ldrb/ldrh/ldr w and cset (icmp/fcmp) already zero-extend to full 64-bit register!
            bool already_zext = (sins.op == op_t::load && sty != val_ty_t::i128 && !is_fp_or_vec_ty(sty))
                             || (sins.op >= op_t::icmp_eq && sins.op <= op_t::fcmp_oge);
            if (already_zext) {
                e_mov_x(d, src);
            } else {
                switch (sty) {
                case val_ty_t::i1:  e_and_bit0(d, src); break;
                case val_ty_t::i8:  e_uxtb(d, src); break;
                case val_ty_t::i16: e_uxth(d, src); break;
                case val_ty_t::i32: e_mov_w(d, src); break; // Zero-extends W -> X.
                default:            e_mov_x(d, src); break;
                }
            }
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::sext: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            u8       src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u8       d   = dst_gp_reg(iid, k_x15);
            switch (sty) {
            case val_ty_t::i1:  e_sxt1_x(d, src); break;
            case val_ty_t::i8:  e_sxtb_x(d, src); break;
            case val_ty_t::i16: e_sxth_x(d, src); break;
            case val_ty_t::i32: e_sxtw_x(d, src); break;
            default:            e_mov_x(d, src); break;
            }
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::fptrunc: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
            u8 d   = dst_fp_reg(iid, k_v16);
            e_fcvt_d_to_s(d, src);
            commit_fp_dst(iid, d, false);
            break;
        }

        case op_t::fpext: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
            u8 d   = dst_fp_reg(iid, k_v16);
            e_fcvt_s_to_d(d, src);
            commit_fp_dst(iid, d, true);
            break;
        }

        case op_t::sitofp:
        case op_t::uitofp: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty  = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            bool     is_d = (ins.ty == val_ty_t::f64);
            bool     is_s = (ins.op == op_t::sitofp);
            u8       src  = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            bool     is64 = (sty == val_ty_t::i64);
            if (!is64 && sty != val_ty_t::i32) {
                normalize_int(k_x15, src, sty, is_s);
                src = k_x15;
            }
            u8 d = dst_fp_reg(iid, k_v16);
            if (is_s) e_scvtf(d, src, is64, is_d);
            else      e_ucvtf(d, src, is64, is_d);
            commit_fp_dst(iid, d, is_d);
            break;
        }

        case op_t::fptosi:
        case op_t::fptoui: {
            if (loc.kind == alloc_kind_t::none) break;
            bool src_d = (m_fn.insts[m_fn.inst_op(ins, 0)].ty == val_ty_t::f64);
            bool dst64 = (ins.ty == val_ty_t::i64);
            u8   src   = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
            u8   d     = dst_gp_reg(iid, k_x15);
            if (ins.op == op_t::fptosi) e_fcvtzs(d, src, dst64, src_d);
            else                        e_fcvtzu(d, src, dst64, src_d);
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::ptrtoint:
        case op_t::inttoptr: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u8 d   = dst_gp_reg(iid, k_x15);
            if (ins.op == op_t::inttoptr && m_fn.insts[m_fn.inst_op(ins, 0)].ty != val_ty_t::i64)
                normalize_int(d, src, m_fn.insts[m_fn.inst_op(ins, 0)].ty, false);
            else
                e_mov_x(d, src);
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::bitcast: {
            if (loc.kind == alloc_kind_t::none) break;
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            if (sty == val_ty_t::v128 && ins.ty == val_ty_t::v128) {
                load_v128(m_fn.inst_op(ins, 0), k_v16);
                store_v128(iid, k_v16);
            } else if (is_simd_reg_ty(sty) && !is_simd_reg_ty(ins.ty)) {
                u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
                u8 d   = dst_gp_reg(iid, k_x15);
                e_fmov_fp_to_gp(d, src, sty == val_ty_t::f64 || sty == val_ty_t::v64);
                commit_gp_dst(iid, d);
            } else if (!is_simd_reg_ty(sty) && is_simd_reg_ty(ins.ty)) {
                u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                u8 d   = dst_fp_reg(iid, k_v16);
                e_fmov_gp_to_fp(d, src, ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
                commit_fp_dst(iid, d, ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
            } else if (is_simd_reg_ty(sty) && is_simd_reg_ty(ins.ty)) {
                u8 src = load_fp_val(m_fn.inst_op(ins, 0), k_v16);
                u8 d   = dst_fp_reg(iid, k_v16);
                e_fmov_reg(d, src, ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
                commit_fp_dst(iid, d, ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
            } else {
                u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                u8 d   = dst_gp_reg(iid, k_x15);
                e_mov_x(d, src);
                commit_gp_dst(iid, d);
            }
            break;
        }

        case op_t::load: {
            if (loc.kind == alloc_kind_t::none && !ins.is_volatile()) break;
            u32           pid  = m_fn.inst_op(ins, 0);
            const inst_t& pins = m_fn.insts[pid];
            if (pins.op == op_t::alloca_op) {
                emit_load_imm(iid, k_fp, m_alloca_fp_off[pid]);
            } else if (m_folded_alloca_gep[pid]) {
                i64 off = m_alloca_fp_off[m_fn.inst_op(pins, 0)] + gep_const_offset(m_fn.insts[m_fn.inst_op(pins, 1)]);
                emit_load_imm(iid, k_fp, off);
            } else {
                u8 ptr = load_gp_val(pid, k_x16);
                emit_load_imm(iid, ptr, 0);
            }
            break;
        }

        case op_t::store: {
            val_ty_t vty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            u32      pid = m_fn.inst_op(ins, 1);
            if (vty == val_ty_t::i128) {
                u8 ptr = load_gp_val(pid, k_x16);
                e_str_gp(ptr, k_fp, m_abi_tmp_fp_off, 8u);
                load_i128(m_fn.inst_op(ins, 0), k_x15, k_x16);
                e_ldr_gp(k_x17, k_fp, m_abi_tmp_fp_off, 8u);
                e_str_gp(k_x15, k_x17, 0, 8u);
                e_str_gp(k_x16, k_x17, 8, 8u);
            } else if (m_fn.insts[pid].op == op_t::alloca_op) {
                emit_store_imm(iid, k_fp, m_alloca_fp_off[pid]);
            } else if (m_folded_alloca_gep[pid]) {
                const inst_t& pins = m_fn.insts[pid];
                i64           off  = m_alloca_fp_off[m_fn.inst_op(pins, 0)] + gep_const_offset(m_fn.insts[m_fn.inst_op(pins, 1)]);
                emit_store_imm(iid, k_fp, off);
            } else {
                u8 ptr = load_gp_val(pid, k_x16);
                emit_store_imm(iid, ptr, 0);
            }
            break;
        }

        case op_t::gep_bytes: {
            if (loc.kind == alloc_kind_t::none) break;
            u8            base = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            const inst_t& oins = m_fn.insts[m_fn.inst_op(ins, 1)];
            u8            d    = dst_gp_reg(iid, k_x15);
            if (oins.op == op_t::const_int) {
                i64 off = static_cast<i64>(oins.imm_u64());
                if (oins.ty == val_ty_t::i32)
                    off = static_cast<i32>(oins.imm_u64());
                e_add_offset(d, base, off, k_x17);
            } else {
                u8 off = load_gp_val(m_fn.inst_op(ins, 1), k_x16);
                if (oins.ty == val_ty_t::i32) {
                    e_sxtw_x(k_x16, off);
                    off = k_x16;
                }
                e_add_reg(d, base, off, true);
            }
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::memcpy_op: {
            // Inline small constant-size memcpy <= 32B, else call libc memcpy.
            const inst_t& len_ins = m_fn.insts[m_fn.inst_op(ins, 2)];
            if (len_ins.op == op_t::const_int && len_ins.imm_u64() <= 32u) {
                u8  dst = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                u8  src = load_gp_val(m_fn.inst_op(ins, 1), k_x16);
                u64 n   = len_ins.imm_u64();
                u64 off = 0u;
                while (off + 8u <= n) {
                    e_ldr_gp(k_x17, src, static_cast<i64>(off), 8u);
                    e_str_gp(k_x17, dst, static_cast<i64>(off), 8u);
                    off += 8u;
                }
                while (off < n) {
                    e_ldr_gp(k_x17, src, static_cast<i64>(off), 1u);
                    e_str_gp(k_x17, dst, static_cast<i64>(off), 1u);
                    ++off;
                }
            } else {
                load_call_args_3(m_fn.inst_op(ins, 0), m_fn.inst_op(ins, 1), m_fn.inst_op(ins, 2));
                e_call_sym(sym_ref_kind_t::external_rt, 0u, "memcpy");
            }
            break;
        }

        case op_t::memset_op: {
            const inst_t& len_ins = m_fn.insts[m_fn.inst_op(ins, 2)];
            const inst_t& val_ins = m_fn.insts[m_fn.inst_op(ins, 1)];
            if (len_ins.op == op_t::const_int && len_ins.imm_u64() <= 32u
                && val_ins.op == op_t::const_int && (val_ins.imm_u64() & 0xffu) == 0u) {
                u8  dst = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                u64 n   = len_ins.imm_u64();
                u64 off = 0u;
                while (off + 8u <= n) {
                    e_str_gp(k_xzr, dst, static_cast<i64>(off), 8u, k_x17);
                    off += 8u;
                }
                while (off < n) {
                    e_str_gp(k_xzr, dst, static_cast<i64>(off), 1u, k_x17);
                    ++off;
                }
            } else {
                load_call_args_3(m_fn.inst_op(ins, 0), m_fn.inst_op(ins, 1), m_fn.inst_op(ins, 2));
                e_uxtb(1u, 1u);
                e_call_sym(sym_ref_kind_t::external_rt, 0u, "memset");
            }
            break;
        }

        case op_t::atomic_load: {
            u8  ptr = load_gp_val(m_fn.inst_op(ins, 0), k_x16);
            u32 sz  = (val_ty_bytes(ins.ty) == 1u) ? 0u
                    : (val_ty_bytes(ins.ty) == 2u ? 1u : (val_ty_bytes(ins.ty) == 4u ? 2u : 3u));
            u8  d   = dst_gp_reg(iid, k_x15);
            emit32((sz << 30) | 0x08dffc00u | (static_cast<u32>(ptr) << 5) | d); // ldar
            commit_gp_dst(iid, d);
            break;
        }

        case op_t::atomic_store: {
            val_ty_t vty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            u8       val = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u8       ptr = load_gp_val(m_fn.inst_op(ins, 1), k_x16);
            u32      sz  = (val_ty_bytes(vty) == 1u) ? 0u
                         : (val_ty_bytes(vty) == 2u ? 1u : (val_ty_bytes(vty) == 4u ? 2u : 3u));
            emit32((sz << 30) | 0x089ffc00u | (static_cast<u32>(ptr) << 5) | val); // stlr
            break;
        }

        case op_t::atomic_rmw: {
            // ARMv8 LL/SC rule: ZERO memory accesses between ldaxr and stlxr!
            bool is64 = (ins.ty == val_ty_t::i64 || ins.ty == val_ty_t::ptr);
            u32  sz   = (val_ty_bytes(ins.ty) == 1u) ? 0u
                      : (val_ty_bytes(ins.ty) == 2u ? 1u : (val_ty_bytes(ins.ty) == 4u ? 2u : 3u));
            u8   ptr  = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            e_str_gp(ptr, k_fp, m_abi_tmp_fp_off + 16, 8u);
            u8   arg  = load_gp_val(m_fn.inst_op(ins, 1), k_x16);
            e_str_gp(arg, k_fp, m_abi_tmp_fp_off + 24, 8u);
            e_str_gp(9u, k_fp, m_abi_tmp_fp_off, 8u);
            e_str_gp(10u, k_fp, m_abi_tmp_fp_off + 8, 8u);

            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off + 16, 8u);
            e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 24, 8u);

            u32 loop_off = cur_off();
            emit32((sz << 30) | 0x085ffc00u | (static_cast<u32>(k_x15) << 5) | 9u);
            switch (ins.rmw()) {
            case rmw_op_t::xchg:   e_mov_x(k_x17, k_x16); break;
            case rmw_op_t::add:    e_add_reg(k_x17, 9u, k_x16, is64); break;
            case rmw_op_t::sub:    e_sub_reg(k_x17, 9u, k_x16, is64); break;
            case rmw_op_t::and_op: e_and_reg(k_x17, 9u, k_x16, is64); break;
            case rmw_op_t::or_op:  e_orr_reg(k_x17, 9u, k_x16, is64); break;
            case rmw_op_t::xor_op: e_eor_reg(k_x17, 9u, k_x16, is64); break;
            }
            emit32((sz << 30) | 0x0800fc00u | (10u << 16)
                   | (static_cast<u32>(k_x15) << 5) | k_x17);
            i32 disp = static_cast<i32>(loop_off - cur_off()) / 4;
            emit32(0x35000000u | ((static_cast<u32>(disp) & 0x7ffffu) << 5) | 10u);

            e_mov_x(k_x15, 9u);
            e_ldr_gp(9u, k_fp, m_abi_tmp_fp_off, 8u);
            e_ldr_gp(10u, k_fp, m_abi_tmp_fp_off + 8, 8u);
            commit_gp_dst(iid, k_x15);
            break;
        }

        case op_t::atomic_cas: {
            // ARMv8 LL/SC rule: ZERO memory accesses between ldaxr and stlxr!
            val_ty_t ety  = m_fn.insts[m_fn.inst_op(ins, 1)].ty;
            bool     is64 = (ety == val_ty_t::i64 || ety == val_ty_t::ptr);
            u32      sz   = (val_ty_bytes(ety) == 1u) ? 0u
                          : (val_ty_bytes(ety) == 2u ? 1u : (val_ty_bytes(ety) == 4u ? 2u : 3u));
            u8 ptr = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            e_str_gp(ptr, k_fp, m_abi_tmp_fp_off + 16, 8u);
            u8 expv = load_gp_val(m_fn.inst_op(ins, 1), k_x15);
            e_str_gp(expv, k_fp, m_abi_tmp_fp_off + 24, 8u);
            u8 desv = load_gp_val(m_fn.inst_op(ins, 2), k_x15);
            e_str_gp(desv, k_fp, m_abi_tmp_fp_off + 32, 8u);
            e_str_gp(9u, k_fp, m_abi_tmp_fp_off, 8u);
            e_str_gp(10u, k_fp, m_abi_tmp_fp_off + 8, 8u);

            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off + 16, 8u);
            e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 24, 8u);
            e_ldr_gp(k_x17, k_fp, m_abi_tmp_fp_off + 32, 8u);
            if (ety == val_ty_t::i8)       e_uxtb(k_x16, k_x16);
            else if (ety == val_ty_t::i16) e_uxth(k_x16, k_x16);

            u32 loop_off = cur_off();
            emit32((sz << 30) | 0x085ffc00u | (static_cast<u32>(k_x15) << 5) | 9u);
            e_cmp_reg(9u, k_x16, is64);
            u32 bne_off = cur_off();
            emit32(0x54000000u | static_cast<u32>(cc_ne));
            emit32((sz << 30) | 0x0800fc00u | (10u << 16)
                   | (static_cast<u32>(k_x15) << 5) | k_x17);
            i32 disp = static_cast<i32>(loop_off - cur_off()) / 4;
            emit32(0x35000000u | ((static_cast<u32>(disp) & 0x7ffffu) << 5) | 10u);
            u32 done_off = cur_off();
            i32 bne_disp = static_cast<i32>(done_off - bne_off) / 4;
            patch32(bne_off, 0x54000000u | ((static_cast<u32>(bne_disp) & 0x7ffffu) << 5) | static_cast<u32>(cc_ne));
            if (ins.ty == val_ty_t::i1) {
                e_cmp_reg(9u, k_x16, is64);
                e_cset(k_x15, cc_eq);
            } else {
                e_mov_x(k_x15, 9u);
            }
            e_ldr_gp(9u, k_fp, m_abi_tmp_fp_off, 8u);
            e_ldr_gp(10u, k_fp, m_abi_tmp_fp_off + 8, 8u);
            commit_gp_dst(iid, k_x15);
            break;
        }

        case op_t::fence:
            e_dmb_ish();
            break;

        case op_t::trap:
            e_brk0();
            break;

        case op_t::va_start: {
            // Initialize Linux AAPCS64 struct __va_list (32 bytes) at ap:
            //   0: __stack, 8: __gr_top, 16: __vr_top, 24: __gr_offs (i32), 28: __vr_offs (i32)
            u8 ap = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            e_add_offset(k_x16, k_fp, 16 + static_cast<i64>(m_abi_layout.nsaa_used), k_x17);
            e_str_gp(k_x16, ap, 0, 8u, k_x17);
            e_add_offset(k_x16, k_fp, m_va_gr_base + 64, k_x17);
            e_str_gp(k_x16, ap, 8, 8u, k_x17);
            e_add_offset(k_x16, k_fp, m_va_vr_base + 128, k_x17);
            e_str_gp(k_x16, ap, 16, 8u, k_x17);
            i32 gr_offs = -static_cast<i32>((8u - std::min<u32>(8u, m_abi_layout.ngrn_used)) * 8u);
            i32 vr_offs = -static_cast<i32>((8u - std::min<u32>(8u, m_abi_layout.nsrn_used)) * 16u);
            e_load_imm64(k_x16, static_cast<u64>(static_cast<u32>(gr_offs)));
            e_str_gp(k_x16, ap, 24, 4u, k_x17);
            e_load_imm64(k_x16, static_cast<u64>(static_cast<u32>(vr_offs)));
            e_str_gp(k_x16, ap, 28, 4u, k_x17);
            break;
        }

        case op_t::va_copy: {
            u8 dst = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u8 src = load_gp_val(m_fn.inst_op(ins, 1), k_x16);
            for (i64 off = 0; off < 32; off += 8) {
                e_ldr_gp(k_x17, src, off, 8u);
                e_str_gp(k_x17, dst, off, 8u);
            }
            break;
        }

        case op_t::va_end:
            break;

        case op_t::simd: {
            if (loc.kind == alloc_kind_t::none) break;
            emit_simd_inst(iid, ins);
            break;
        }

        case op_t::select: {
            if (loc.kind == alloc_kind_t::none) break;
            u8 cond = load_gp_val(m_fn.inst_op(ins, 0), k_x17);
            e_tst_bit0(cond);
            if (ins.ty == val_ty_t::v128) {
                load_v128(m_fn.inst_op(ins, 1), k_v16);
                load_v128(m_fn.inst_op(ins, 2), k_v17);
                // Build all-1s or all-0s 64-bit mask in x15, dup to v18.2d, then BSL v18.16b, v16.16b, v17.16b.
                e_csetm(k_x15, cc_ne);
                emit32(0x4e080c00u | (static_cast<u32>(k_x15) << 5) | k_v18); // dup v18.2d, x15
                emit32(0x6e601c00u | (static_cast<u32>(k_v17) << 16) | (static_cast<u32>(k_v16) << 5) | k_v18);
                store_v128(iid, k_v18);
            } else if (is_simd_reg_ty(ins.ty)) {
                bool is_d = (ins.ty == val_ty_t::f64 || ins.ty == val_ty_t::v64);
                u8   tv   = load_fp_val(m_fn.inst_op(ins, 1), k_v16);
                u8   fv   = load_fp_val(m_fn.inst_op(ins, 2), k_v17);
                u8   d    = dst_fp_reg(iid, k_v16);
                e_fcsel(d, tv, fv, cc_ne, is_d);
                commit_fp_dst(iid, d, is_d);
            } else {
                u8 tv = load_gp_val(m_fn.inst_op(ins, 1), k_x15);
                u8 fv = load_gp_val(m_fn.inst_op(ins, 2), k_x16);
                u8 d  = dst_gp_reg(iid, k_x15);
                e_csel(d, tv, fv, cc_ne, true);
                commit_gp_dst(iid, d);
            }
            break;
        }

        case op_t::call:
        case op_t::invoke:
            emit_call_or_invoke(bi, iid, next_bb);
            break;

        case op_t::resume: {
            u8 exn = load_gp_val(m_fn.inst_op(ins, 0), 0u);
            if (exn != 0u) e_mov_x(0u, exn);
            e_call_sym(sym_ref_kind_t::external_rt, 0u, "_Unwind_Resume");
            break;
        }

        case op_t::br:
            emit_phi_copies(bi, ins.bb_true());
            if (resolve_bb(ins.bb_true()) != next_bb)
                e_b_block(ins.bb_true());
            break;

        case op_t::cond_br: {
            u8  cond = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            u32 bt   = resolve_bb(ins.bb_true());
            u32 bf   = resolve_bb(ins.bb_false());
            if (m_fn.insts.size() <= 2000u) {
                if (bf == next_bb) {
                    e_tbz_block(cond, 0u, true, bt);
                } else if (bt == next_bb) {
                    e_tbz_block(cond, 0u, false, bf);
                } else {
                    e_tbz_block(cond, 0u, true, bt);
                    e_b_block(bf);
                }
            } else {
                e_tst_bit0(cond);
                if (bf == next_bb) {
                    e_bcond_block(cc_ne, bt);
                } else if (bt == next_bb) {
                    e_bcond_block(cc_eq, bf);
                } else {
                    e_bcond_block(cc_ne, bt);
                    e_b_block(bf);
                }
            }
            break;
        }

        case op_t::switch_op: {
            val_ty_t vty  = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            bool     is64 = (vty == val_ty_t::i64);

            // Emit an O(1) PC-relative jump table for dense switches (>= 6 cases, density >= 50%, span <= 1024).
            if (m_fn.switch_cases(ins).size() >= 6u && m_fn.insts.size() <= 20000u) {
                i64 min_v = m_fn.switch_cases(ins)[0].value;
                i64 max_v = m_fn.switch_cases(ins)[0].value;
                for (const switch_case_t& sc : m_fn.switch_cases(ins)) {
                    min_v = std::min(min_v, sc.value);
                    max_v = std::max(max_v, sc.value);
                }
                u64 diff = static_cast<u64>(max_v) - static_cast<u64>(min_v);
                if (min_v != std::numeric_limits<i64>::min() && diff < 1024u) {
                    u64 span = diff + 1u;
                    if (m_fn.switch_cases(ins).size() * 2u >= span) {
                        std::vector<u32> targets(static_cast<std::size_t>(span), ins.bb_true());
                        for (const switch_case_t& sc : m_fn.switch_cases(ins))
                            targets[static_cast<std::size_t>(sc.value - min_v)] = sc.block_id;

                        u8 val = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
                        if (vty == val_ty_t::i64) {
                            if (val != k_x15) e_mov_x(k_x15, val);
                        } else if (vty == val_ty_t::i32) {
                            e_sxtw_x(k_x15, val);
                        } else if (vty == val_ty_t::i16) {
                            e_sxth_x(k_x15, val);
                        } else if (vty == val_ty_t::i8) {
                            e_sxtb_x(k_x15, val);
                        } else {
                            e_sxt1_x(k_x15, val);
                        }
                        if (min_v != 0)
                            e_add_offset(k_x15, k_x15, -min_v, k_x16);
                        e_cmp_imm(k_x15, static_cast<u32>(span), true);
                        e_bcond_block(cc_cs, ins.bb_true()); // unsigned >= span -> default

                        u32 adr_off = cur_off();
                        emit32(0x10000000u | k_x16); // adr x16, .Ljtab (patched in emit_jump_tables)
                        // ldrsw x17, [x16, x15, lsl #2]
                        emit32(0xb8a07800u | (static_cast<u32>(k_x15) << 16)
                               | (static_cast<u32>(k_x16) << 5) | k_x17);
                        e_add_reg(k_x16, k_x16, k_x17, true);
                        emit32(0xd61f0000u | (static_cast<u32>(k_x16) << 5)); // br x16
                        m_jump_tables.push_back(jump_table_t{adr_off, std::move(targets)});
                        break;
                    }
                }
            }

            u8 val = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            if (!is64 && vty != val_ty_t::i32) {
                normalize_int(k_x15, val, vty, true);
                val = k_x15;
            }
            for (const switch_case_t& sc : m_fn.switch_cases(ins)) {
                if (sc.value >= 0 && sc.value <= 4095) {
                    e_cmp_imm(val, static_cast<u32>(sc.value), is64);
                } else {
                    e_load_imm64(k_x16, static_cast<u64>(sc.value));
                    e_cmp_reg(val, k_x16, is64);
                }
                e_bcond_block(cc_eq, sc.block_id);
            }
            if (resolve_bb(ins.bb_true()) != next_bb)
                e_b_block(ins.bb_true());
            break;
        }

        case op_t::ret:
            emit_ret(ins);
            break;

        case op_t::unreachable:
            e_brk0();
            break;

        default:
            break;
        }
    }

    bool is_single_use_in_func(u32 target_iid) const noexcept {
        return target_iid < m_use_count.size() && m_use_count[target_iid] == 1u;
    }

    void emit_fused_icmp_br(const inst_t& cmp, const inst_t& br, u32 next_bb) {
        const inst_t& lhs_ins = m_fn.insts[m_fn.inst_op(cmp, 0)];
        val_ty_t      oty     = lhs_ins.ty;
        bool          is64    = (oty == val_ty_t::i64 || oty == val_ty_t::ptr);
        bool          is_sgn  = (cmp.op == op_t::icmp_slt || cmp.op == op_t::icmp_sle
                                 || cmp.op == op_t::icmp_sgt || cmp.op == op_t::icmp_sge);
        u8            lhs     = load_gp_val(m_fn.inst_op(cmp, 0), k_x15);
        const inst_t& rhs_ins = m_fn.insts[m_fn.inst_op(cmp, 1)];
        bool          sub_zext = (lhs_ins.op == op_t::load && oty != val_ty_t::i128 && !is_fp_or_vec_ty(oty))
                              || lhs_ins.op == op_t::zext
                              || (lhs_ins.op >= op_t::icmp_eq && lhs_ins.op <= op_t::fcmp_oge);

        // Fast path: eq/ne against 0 or null -> single cbz/cbnz (including sub-word i1/i8/i16!).
        if ((cmp.op == op_t::icmp_eq || cmp.op == op_t::icmp_ne)
            && (rhs_ins.op == op_t::const_null
                || (rhs_ins.op == op_t::const_int
                    && ((oty == val_ty_t::i1 && (rhs_ins.imm_u64() & 1u) == 0u)
                        || (oty == val_ty_t::i8 && (rhs_ins.imm_u64() & 0xffu) == 0u)
                        || (oty == val_ty_t::i16 && (rhs_ins.imm_u64() & 0xffffu) == 0u)
                        || (oty == val_ty_t::i32 && (rhs_ins.imm_u64() & 0xffffffffull) == 0u)
                        || ((oty == val_ty_t::i64 || oty == val_ty_t::ptr) && rhs_ins.imm_u64() == 0u))))) {
            if ((oty == val_ty_t::i1 || oty == val_ty_t::i8 || oty == val_ty_t::i16) && !sub_zext) {
                normalize_int(k_x15, lhs, oty, false);
                lhs = k_x15;
            }
            bool is_nz = (cmp.op == op_t::icmp_ne);
            u32  bt    = resolve_bb(br.bb_true());
            u32  bf    = resolve_bb(br.bb_false());
            if (bf == next_bb) {
                e_cbz_block(lhs, is_nz, is64, bt);
            } else if (bt == next_bb) {
                e_cbz_block(lhs, !is_nz, is64, bf);
            } else {
                e_cbz_block(lhs, is_nz, is64, bt);
                e_b_block(bf);
            }
            return;
        }

        if ((oty == val_ty_t::i1 || oty == val_ty_t::i8 || oty == val_ty_t::i16)
            && rhs_ins.op == op_t::const_int && !is_sgn) {
            u64 mask = (oty == val_ty_t::i1) ? 1u : (oty == val_ty_t::i8 ? 0xffu : 0xffffu);
            u64 rv   = rhs_ins.imm_u64() & mask;
            if (!sub_zext) {
                normalize_int(k_x15, lhs, oty, false);
                lhs = k_x15;
            }
            if (rv <= 4095u) {
                e_cmp_imm(lhs, static_cast<u32>(rv), false);
            } else {
                e_load_imm64(k_x16, rv);
                e_cmp_reg(lhs, k_x16, false);
            }
        } else if ((oty == val_ty_t::i32 || oty == val_ty_t::i64 || oty == val_ty_t::ptr)
                   && rhs_ins.op == op_t::const_int) {
            u64 rv = is64 ? rhs_ins.imm_u64() : (rhs_ins.imm_u64() & 0xffffffffull);
            i64 sv = is64 ? static_cast<i64>(rv) : static_cast<i64>(static_cast<i32>(rv));
            if (rv <= 4095u) {
                e_cmp_imm(lhs, static_cast<u32>(rv), is64);
            } else if (sv >= -4095 && sv <= -1) {
                e_cmn_imm(lhs, static_cast<u32>(-sv), is64);
            } else {
                u8 rhs = load_gp_val(m_fn.inst_op(cmp, 1), k_x16);
                e_cmp_reg(lhs, rhs, is64);
            }
        } else {
            u8 rhs = load_gp_val(m_fn.inst_op(cmp, 1), k_x16);
            if (oty == val_ty_t::i1 || oty == val_ty_t::i8 || oty == val_ty_t::i16) {
                normalize_int(k_x15, lhs, oty, is_sgn);
                normalize_int(k_x16, rhs, oty, is_sgn);
                lhs = k_x15;
                rhs = k_x16;
            }
            e_cmp_reg(lhs, rhs, is64);
        }
        a64_cond_t cc = cc_eq;
        switch (cmp.op) {
        case op_t::icmp_eq:  cc = cc_eq; break;
        case op_t::icmp_ne:  cc = cc_ne; break;
        case op_t::icmp_slt: cc = cc_lt; break;
        case op_t::icmp_sle: cc = cc_le; break;
        case op_t::icmp_sgt: cc = cc_gt; break;
        case op_t::icmp_sge: cc = cc_ge; break;
        case op_t::icmp_ult: cc = cc_cc; break;
        case op_t::icmp_ule: cc = cc_ls; break;
        case op_t::icmp_ugt: cc = cc_hi; break;
        case op_t::icmp_uge: cc = cc_cs; break;
        default: break;
        }
        u32 bt = resolve_bb(br.bb_true());
        u32 bf = resolve_bb(br.bb_false());
        if (bf == next_bb) {
            e_bcond_block(cc, bt);
        } else if (bt == next_bb) {
            e_bcond_block(static_cast<a64_cond_t>(static_cast<u8>(cc) ^ 1u), bf);
        } else {
            e_bcond_block(cc, bt);
            e_b_block(bf);
        }
    }

    bool emit_i128_inst(u32 iid) {
        const inst_t& ins = m_fn.insts[iid];
        switch (ins.op) {
        case op_t::load: {
            u8 ptr = load_gp_val(m_fn.inst_op(ins, 0), k_x16);
            e_ldr_gp(k_x15, ptr, 0, 8u, k_x17);
            e_ldr_gp(k_x16, ptr, 8, 8u, k_x17);
            store_i128(iid, k_x15, k_x16);
            return true;
        }
        case op_t::zext: {
            u8       src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            if (sty == val_ty_t::i1)       e_and_bit0(k_x15, src);
            else if (sty == val_ty_t::i8)  e_uxtb(k_x15, src);
            else if (sty == val_ty_t::i16) e_uxth(k_x15, src);
            else if (sty == val_ty_t::i32) e_mov_w(k_x15, src);
            else                           e_mov_x(k_x15, src);
            e_movz(k_x16, 0u, 0u);
            store_i128(iid, k_x15, k_x16);
            return true;
        }
        case op_t::sext: {
            u8       src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            val_ty_t sty = m_fn.insts[m_fn.inst_op(ins, 0)].ty;
            if (sty == val_ty_t::i1)       e_sxt1_x(k_x15, src);
            else if (sty == val_ty_t::i8)  e_sxtb_x(k_x15, src);
            else if (sty == val_ty_t::i16) e_sxth_x(k_x15, src);
            else if (sty == val_ty_t::i32) e_sxtw_x(k_x15, src);
            else                           e_mov_x(k_x15, src);
            // hi = asr(lo, 63)
            e_load_imm64(k_x17, 63u);
            e_shift_reg(2u, k_x16, k_x15, k_x17, true);
            store_i128(iid, k_x15, k_x16);
            return true;
        }
        case op_t::trunc: {
            load_i128(m_fn.inst_op(ins, 0), k_x15, k_x16);
            u8 d = dst_gp_reg(iid, k_x15);
            switch (ins.ty) {
            case val_ty_t::i1:  e_and_bit0(d, k_x15); break;
            case val_ty_t::i8:  e_uxtb(d, k_x15); break;
            case val_ty_t::i16: e_uxth(d, k_x15); break;
            case val_ty_t::i32: e_mov_w(d, k_x15); break;
            default:            e_mov_x(d, k_x15); break;
            }
            commit_gp_dst(iid, d);
            return true;
        }
        case op_t::add:
        case op_t::sub:
        case op_t::and_op:
        case op_t::or_op:
        case op_t::xor_op: {
            load_i128(m_fn.inst_op(ins, 0), k_x15, k_x16);
            e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
            load_i128(m_fn.inst_op(ins, 1), k_x16, k_x17);
            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            if (ins.op == op_t::add) {
                e_add_reg(k_x15, k_x15, k_x16, true, true); // adds lo
                e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
                e_adc(k_x16, k_x16, k_x17, true);
            } else if (ins.op == op_t::sub) {
                e_sub_reg(k_x15, k_x15, k_x16, true, true); // subs lo
                e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
                e_sbc(k_x16, k_x16, k_x17, true);
            } else {
                u8 opc = (ins.op == op_t::and_op) ? 0u : (ins.op == op_t::or_op ? 1u : 2u);
                e_logic_reg(opc, k_x15, k_x15, k_x16, true);
                e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
                e_logic_reg(opc, k_x16, k_x16, k_x17, true);
            }
            store_i128(iid, k_x15, k_x16);
            return true;
        }
        case op_t::mul: {
            // (a_lo, a_hi) * (b_lo, b_hi): lo = a_lo*b_lo; hi = umulh(a_lo,b_lo) + a_lo*b_hi + a_hi*b_lo
            load_i128(m_fn.inst_op(ins, 0), k_x15, k_x16);
            e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);      // a_lo
            e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);  // a_hi
            load_i128(m_fn.inst_op(ins, 1), k_x16, k_x17);              // b_lo, b_hi
            e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 16, 8u); // b_lo
            e_str_gp(k_x17, k_fp, m_abi_tmp_fp_off + 24, 8u); // b_hi

            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            e_umulh(k_x17, k_x15, k_x16);                     // hi = umulh(a_lo, b_lo)
            e_mul(k_x15, k_x15, k_x16, true);                 // res_lo = a_lo * b_lo
            e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off + 32, 8u);

            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);      // a_lo
            e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 24, 8u); // b_hi
            e_madd(k_x17, k_x15, k_x16, k_x17, true);

            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off + 8, 8u);  // a_hi
            e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 16, 8u); // b_lo
            e_madd(k_x17, k_x15, k_x16, k_x17, true);

            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off + 32, 8u);
            e_mov_x(k_x16, k_x17);
            store_i128(iid, k_x15, k_x16);
            return true;
        }
        case op_t::sdiv:
        case op_t::udiv:
        case op_t::srem:
        case op_t::urem: {
            load_i128(m_fn.inst_op(ins, 0), 0u, 1u);
            load_i128(m_fn.inst_op(ins, 1), 2u, 3u);
            const char* fn_name = (ins.op == op_t::sdiv) ? "__divti3"
                                : (ins.op == op_t::udiv) ? "__udivti3"
                                : (ins.op == op_t::srem) ? "__modti3" : "__umodti3";
            e_call_sym(sym_ref_kind_t::external_rt, 0u, fn_name);
            store_i128(iid, 0u, 1u);
            return true;
        }
        case op_t::icmp_eq:
        case op_t::icmp_ne: {
            load_i128(m_fn.inst_op(ins, 0), k_x15, k_x16);
            e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
            load_i128(m_fn.inst_op(ins, 1), k_x16, k_x17);
            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            e_eor_reg(k_x15, k_x15, k_x16, true);
            e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
            e_eor_reg(k_x16, k_x16, k_x17, true);
            e_orr_reg(k_x15, k_x15, k_x16, true);
            e_cmp_imm(k_x15, 0u, true);
            u8 d = dst_gp_reg(iid, k_x15);
            e_cset(d, ins.op == op_t::icmp_eq ? cc_eq : cc_ne);
            commit_gp_dst(iid, d);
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
            load_i128(m_fn.inst_op(ins, 0), k_x15, k_x16);
            e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
            load_i128(m_fn.inst_op(ins, 1), k_x16, k_x17);
            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            // Compare (a_lo, a_hi) vs (b_lo, b_hi):
            //   if (a_hi != b_hi) compare hi (signed/unsigned)
            //   else compare lo (unsigned)
            bool swap = (ins.op == op_t::icmp_sgt || ins.op == op_t::icmp_ugt
                         || ins.op == op_t::icmp_sle || ins.op == op_t::icmp_ule);
            bool inv  = (ins.op == op_t::icmp_sge || ins.op == op_t::icmp_uge
                         || ins.op == op_t::icmp_sle || ins.op == op_t::icmp_ule);
            // Compute strict < (either a < b or b < a when swap):
            //   subs xzr, lhs_lo, rhs_lo; sbcs xzr, lhs_hi, rhs_hi -> LT/CC!
            u8 a_lo = k_x15;
            u8 b_lo = k_x16;
            if (!swap) {
                e_sub_reg(k_xzr, a_lo, b_lo, true, true);
                e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off + 8, 8u);
                // sbcs xzr, a_hi, b_hi: 0xfa000000 | (rm<<16) | (rn<<5) | 31
                emit32(0xfa00001fu | (static_cast<u32>(k_x17) << 16) | (static_cast<u32>(k_x15) << 5));
            } else {
                e_sub_reg(k_xzr, b_lo, a_lo, true, true);
                e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off + 8, 8u);
                emit32(0xfa00001fu | (static_cast<u32>(k_x15) << 16) | (static_cast<u32>(k_x17) << 5));
            }
            a64_cond_t lt_cc = is_sgn ? cc_lt : cc_cc;
            if (inv) lt_cc = static_cast<a64_cond_t>(static_cast<u8>(lt_cc) ^ 1u);
            u8 d = dst_gp_reg(iid, k_x15);
            e_cset(d, lt_cc);
            commit_gp_dst(iid, d);
            return true;
        }
        case op_t::shl:
        case op_t::lshr:
        case op_t::ashr: {
            // Simple general 128-bit shift.
            load_i128(m_fn.inst_op(ins, 0), k_x15, k_x16);
            e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);
            e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u);
            load_i128(m_fn.inst_op(ins, 1), k_x15, k_x16); // shift amount in k_x15
            e_mov_x(k_x17, k_x15);
            // Compute shift via helper branch on bit 6 (>= 64 vs < 64).
            e_load_imm64(k_x15, 127u);
            e_and_reg(k_x17, k_x17, k_x15, true);
            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off, 8u);     // lo
            e_ldr_gp(k_x16, k_fp, m_abi_tmp_fp_off + 8, 8u); // hi
            e_cmp_imm(k_x17, 64u, true);
            u32 bge_off = cur_off();
            emit32(0x54000000u | static_cast<u32>(cc_cs)); // b.hs ge64
            // Case amt < 64 (and handle amt == 0 cleanly via cbz!):
            u32 cbz_off = cur_off();
            emit32(0xb4000000u | k_x17); // cbz x17, done
            // inv = 64 - amt
            e_str_gp(k_x17, k_fp, m_abi_tmp_fp_off + 16, 8u);
            if (ins.op == op_t::shl) {
                e_shift_reg(0u, k_x16, k_x16, k_x17, true);      // hi <<= amt
                e_str_gp(k_x16, k_fp, m_abi_tmp_fp_off + 24, 8u);
                e_load_imm64(k_x16, 64u);
                e_sub_reg(k_x16, k_x16, k_x17, true);            // 64 - amt
                e_shift_reg(1u, k_x16, k_x15, k_x16, true);      // lo >> (64 - amt)
                e_ldr_gp(k_x17, k_fp, m_abi_tmp_fp_off + 24, 8u);
                e_orr_reg(k_x16, k_x17, k_x16, true);
                e_ldr_gp(k_x17, k_fp, m_abi_tmp_fp_off + 16, 8u);
                e_shift_reg(0u, k_x15, k_x15, k_x17, true);      // lo <<= amt
            } else {
                u8 r_op = (ins.op == op_t::ashr) ? 2u : 1u;
                e_shift_reg(1u, k_x15, k_x15, k_x17, true);      // lo >>= amt
                e_str_gp(k_x15, k_fp, m_abi_tmp_fp_off + 24, 8u);
                e_load_imm64(k_x15, 64u);
                e_sub_reg(k_x15, k_x15, k_x17, true);            // 64 - amt
                e_shift_reg(0u, k_x15, k_x16, k_x15, true);      // hi << (64 - amt)
                e_ldr_gp(k_x17, k_fp, m_abi_tmp_fp_off + 24, 8u);
                e_orr_reg(k_x15, k_x17, k_x15, true);
                e_ldr_gp(k_x17, k_fp, m_abi_tmp_fp_off + 16, 8u);
                e_shift_reg(r_op, k_x16, k_x16, k_x17, true);    // hi >>= amt
            }
            u32 b_done_off = cur_off();
            emit32(0x14000000u); // b done

            u32 ge64_off = cur_off();
            e_sub_imm(k_x17, k_x17, 64u, true, false);
            if (ins.op == op_t::shl) {
                e_shift_reg(0u, k_x16, k_x15, k_x17, true);
                e_movz(k_x15, 0u, 0u);
            } else if (ins.op == op_t::lshr) {
                e_shift_reg(1u, k_x15, k_x16, k_x17, true);
                e_movz(k_x16, 0u, 0u);
            } else {
                e_shift_reg(2u, k_x15, k_x16, k_x17, true);
                e_load_imm64(k_x17, 63u);
                e_shift_reg(2u, k_x16, k_x16, k_x17, true);
            }
            u32 done_off = cur_off();
            patch32(bge_off, 0x54000000u | ((static_cast<u32>((ge64_off - bge_off) / 4) & 0x7ffffu) << 5) | cc_cs);
            patch32(cbz_off, 0xb4000000u | ((static_cast<u32>((done_off - cbz_off) / 4) & 0x7ffffu) << 5) | k_x17);
            patch32(b_done_off, 0x14000000u | (static_cast<u32>((done_off - b_done_off) / 4) & 0x03ffffffu));
            store_i128(iid, k_x15, k_x16);
            return true;
        }
        case op_t::select: {
            u8 cond = load_gp_val(m_fn.inst_op(ins, 0), k_x17);
            e_tst_bit0(cond);
            u32 beq_off = cur_off();
            emit32(0x54000000u | cc_eq);
            load_i128(m_fn.inst_op(ins, 1), k_x15, k_x16);
            u32 b_end = cur_off();
            emit32(0x14000000u);
            u32 f_off = cur_off();
            load_i128(m_fn.inst_op(ins, 2), k_x15, k_x16);
            u32 e_off = cur_off();
            patch32(beq_off, 0x54000000u | ((static_cast<u32>((f_off - beq_off) / 4) & 0x7ffffu) << 5) | cc_eq);
            patch32(b_end, 0x14000000u | (static_cast<u32>((e_off - b_end) / 4) & 0x03ffffffu));
            store_i128(iid, k_x15, k_x16);
            return true;
        }
        default:
            return false;
        }
    }

    void load_call_args_3(u32 a0, u32 a1, u32 a2) {
        // Stage into ABI tmp then load x0, x1, x2 to guarantee zero aliasing conflicts.
        u8 r0 = load_gp_val(a0, k_x15);
        e_str_gp(r0, k_fp, m_abi_tmp_fp_off, 8u);
        u8 r1 = load_gp_val(a1, k_x15);
        e_str_gp(r1, k_fp, m_abi_tmp_fp_off + 8, 8u);
        u8 r2 = load_gp_val(a2, k_x15);
        e_str_gp(r2, k_fp, m_abi_tmp_fp_off + 16, 8u);
        e_ldr_gp(0u, k_fp, m_abi_tmp_fp_off, 8u);
        e_ldr_gp(1u, k_fp, m_abi_tmp_fp_off + 8, 8u);
        e_ldr_gp(2u, k_fp, m_abi_tmp_fp_off + 16, 8u);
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

        // Build argument list matching layout_a64_sig.
        std::vector<u32>      arg_val_ids;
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

        a64_abi_layout_t cl = layout_a64_sig(csig, &vararg_tys);

        // 1. Place all stack arguments into [sp + pl.stack_off] first (never clobbers arg regs!).
        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            const a64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            u32                    vid = arg_val_ids[i];
            if (pl.kind != a64_param_loc_t::kind_t::stack)
                continue;

            if (abi.kind == abi_kind_t::coerce || abi.kind == abi_kind_t::byval) {
                u8  src = load_gp_val(vid, k_x15);
                u32 off = 0u;
                while (off + 8u <= abi.size) {
                    e_ldr_gp(k_x16, src, static_cast<i64>(off), 8u, k_x17);
                    e_str_gp(k_x16, k_sp, static_cast<i64>(pl.stack_off + off), 8u, k_x17);
                    off += 8u;
                }
                while (off < abi.size) {
                    e_ldr_gp(k_x16, src, static_cast<i64>(off), 1u, k_x17);
                    e_str_gp(k_x16, k_sp, static_cast<i64>(pl.stack_off + off), 1u, k_x17);
                    ++off;
                }
            } else if (pl.elem_ty == val_ty_t::i128) {
                load_i128(vid, k_x15, k_x16);
                e_str_gp(k_x15, k_sp, static_cast<i64>(pl.stack_off), 8u, k_x17);
                e_str_gp(k_x16, k_sp, static_cast<i64>(pl.stack_off + 8u), 8u, k_x17);
            } else if (pl.elem_ty == val_ty_t::v128) {
                load_v128(vid, k_v16);
                e_str_fp(k_v16, k_sp, static_cast<i64>(pl.stack_off), 16u, k_x17);
            } else if (is_simd_reg_ty(pl.elem_ty)) {
                u8 r = load_fp_val(vid, k_v16);
                e_str_fp(r, k_sp, static_cast<i64>(pl.stack_off), val_ty_bytes(pl.elem_ty), k_x17);
            } else {
                u8 r = load_gp_val(vid, k_x15);
                if (abi.zext) normalize_int(k_x15, r, pl.elem_ty, false), r = k_x15;
                else if (abi.sext) normalize_int(k_x15, r, pl.elem_ty, true), r = k_x15;
                e_str_gp(r, k_sp, static_cast<i64>(pl.stack_off), 8u, k_x17);
            }
        }

        // 2. Stage register arguments safely without clobbering any source register!
        //    We separate GP reg-to-reg moves, FP reg-to-reg moves, and memory/remat/coerce loads.
        //    Even simpler & 100% conflict-free:
        //      - First compute indirect callee ptr into k_x17 (never an arg reg!).
        //      - Save any GP/FP arg whose source is in x0..x8 / v0..v7, or use parallel moves!
        struct reg_assign_t {
            u8   dst_reg = 0u;
            u8   src_reg = 0u;
            bool is_d    = true;
        };
        std::vector<reg_assign_t> gp_reg_assigns;
        std::vector<reg_assign_t> fp_reg_assigns;
        std::vector<std::size_t>  deferred_gp_loads;
        std::vector<std::size_t>  deferred_fp_loads;

        // Stage coerce/i128 register values into a small temporary buffer? Wait: coerce pointers might live in x0..x7!
        // So load coerce structs from their pointer into k_x16/m_abi_tmp? Better: if a coerce ptr is in x0..x8,
        // it might get overwritten if we write x0..x8 first!
        // Solution: spill any live pointer/value needed by coerce/i128/indirect-callee FIRST, then parallel-move
        // reg-to-reg args, then materialize remat/spill/staged-coerce into their target arg regs!
        if (callee_id != invalid_id) {
            u8 cf = load_gp_val(callee_id, k_x15);
            e_str_gp(cf, k_fp, m_abi_tmp_fp_off, 8u); // indirect callee saved at abi_tmp+0
        }
        // Save coerce return destination pointer across call (may live in a caller-saved reg!).
        if (csig.ret.kind == abi_kind_t::coerce && ret_dst_id != invalid_id) {
            u8 rd = load_gp_val(ret_dst_id, k_x15);
            e_str_gp(rd, k_fp, m_abi_tmp_fp_off + 184, 8u);
        }

        // Save any coerced-struct pointers or i128 values to abi_tmp if their pointer is in x0..x8.
        struct coerce_stage_t {
            std::size_t arg_idx = 0u;
            i64         ptr_tmp_off = 0;
        };
        std::vector<coerce_stage_t> staged_coerces;
        u32                         tmp_cursor = 8u; // +0 reserved for indirect callee
        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            const a64_param_loc_t& pl = cl.params[i];
            if (pl.kind == a64_param_loc_t::kind_t::coerce_gp
                || pl.kind == a64_param_loc_t::kind_t::coerce_fp) {
                u8  p   = load_gp_val(arg_val_ids[i], k_x15);
                i64 off = m_abi_tmp_fp_off + static_cast<i64>(tmp_cursor);
                // If tmp_cursor would exceed 64B, we can safely use a reg? Max 8 coerce args = 64B;
                // wait: we have at most 8 reg coerce args (x0..x7 / v0..v7), so 8 + 8*8 = 72 -> bump m_abi_tmp_fp_off to 128B!
                e_str_gp(p, k_fp, off, 8u);
                staged_coerces.push_back(coerce_stage_t{i, off});
                tmp_cursor += 8u;
            }
        }

        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            const a64_param_loc_t& pl  = cl.params[i];
            u32                    vid = arg_val_ids[i];
            const vreg_loc_t&      vl  = m_ra.locs[vid];

            if (pl.kind == a64_param_loc_t::kind_t::gp_reg) {
                if (vl.kind == alloc_kind_t::phys_reg)
                    gp_reg_assigns.push_back(reg_assign_t{pl.reg0, vl.reg, true});
                else
                    deferred_gp_loads.push_back(i);
            } else if (pl.kind == a64_param_loc_t::kind_t::fp_reg) {
                if (pl.elem_ty == val_ty_t::v128) {
                    deferred_fp_loads.push_back(i);
                } else {
                    bool is_d = (pl.elem_ty == val_ty_t::f64 || pl.elem_ty == val_ty_t::v64);
                    if (vl.kind == alloc_kind_t::phys_reg)
                        fp_reg_assigns.push_back(reg_assign_t{pl.reg0, vl.reg, is_d});
                    else
                        deferred_fp_loads.push_back(i);
                }
            } else if (pl.kind == a64_param_loc_t::kind_t::gp_pair) {
                deferred_gp_loads.push_back(i);
            }
        }

        emit_parallel_reg_moves(gp_reg_assigns, false);
        emit_parallel_reg_moves(fp_reg_assigns, true);

        // Apply zext/sext on register-assigned GP args if requested by ABI.
        for (std::size_t i = 0u; i < arg_val_ids.size(); ++i) {
            const a64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            if (pl.kind == a64_param_loc_t::kind_t::gp_reg && m_ra.locs[arg_val_ids[i]].kind == alloc_kind_t::phys_reg) {
                if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
                else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
            }
        }

        for (std::size_t i : deferred_gp_loads) {
            const a64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            u32                    vid = arg_val_ids[i];
            if (pl.kind == a64_param_loc_t::kind_t::gp_pair) {
                load_i128(vid, pl.reg0, static_cast<u8>(pl.reg0 + 1u));
            } else {
                u8 r = load_gp_val(vid, pl.reg0);
                if (r != pl.reg0) e_mov_x(pl.reg0, r);
                if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
                else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
            }
        }
        for (std::size_t i : deferred_fp_loads) {
            const a64_param_loc_t& pl  = cl.params[i];
            u32                    vid = arg_val_ids[i];
            if (pl.elem_ty == val_ty_t::v128) {
                load_v128(vid, pl.reg0);
            } else {
                bool is_d = (pl.elem_ty == val_ty_t::f64 || pl.elem_ty == val_ty_t::v64);
                u8   r    = load_fp_val(vid, pl.reg0);
                if (r != pl.reg0) e_fmov_reg(pl.reg0, r, is_d);
            }
        }

        // Load staged coerce structs into their target GP/FP registers (careful not to read past abi.size!).
        for (const coerce_stage_t& st : staged_coerces) {
            const a64_param_loc_t& pl  = cl.params[st.arg_idx];
            const abi_arg_t&       abi = arg_abis[st.arg_idx];
            e_ldr_gp(k_x15, k_fp, st.ptr_tmp_off, 8u);
            if (pl.kind == a64_param_loc_t::kind_t::coerce_gp) {
                for (u8 k = 0u; k < pl.count; ++k) {
                    u32 byte_off = static_cast<u32>(k) * 8u;
                    u32 rem      = abi.size > byte_off ? std::min<u32>(8u, abi.size - byte_off) : 0u;
                    u8  dst_r    = static_cast<u8>(pl.reg0 + k);
                    if (rem == 8u) {
                        e_ldr_gp(dst_r, k_x15, static_cast<i64>(byte_off), 8u, k_x17);
                    } else if (rem == 4u) {
                        e_ldr_gp(dst_r, k_x15, static_cast<i64>(byte_off), 4u, k_x17);
                    } else if (rem == 2u) {
                        e_ldr_gp(dst_r, k_x15, static_cast<i64>(byte_off), 2u, k_x17);
                    } else if (rem == 1u) {
                        e_ldr_gp(dst_r, k_x15, static_cast<i64>(byte_off), 1u, k_x17);
                    } else {
                        // Partial odd size (3, 5, 6, 7 bytes): byte-gather safely into dst_r.
                        e_movz(dst_r, 0u, 0u);
                        for (u32 b = 0u; b < rem; ++b) {
                            e_ldr_gp(k_x16, k_x15, static_cast<i64>(byte_off + b), 1u, k_x17);
                            if (b > 0u) {
                                e_load_imm64(k_x17, b * 8u);
                                e_shift_reg(0u, k_x16, k_x16, k_x17, true);
                            }
                            e_orr_reg(dst_r, dst_r, k_x16, true);
                        }
                    }
                }
            } else {
                u32 esz = val_ty_bytes(pl.elem_ty);
                for (u8 k = 0u; k < pl.count; ++k)
                    e_ldr_fp(static_cast<u8>(pl.reg0 + k), k_x15, static_cast<i64>(k) * esz, esz, k_x17);
            }
        }

        // 3. Emit call / invoke instruction (recording EH call-site span if invoke!).
        u32 call_start = cur_off();
        if (callee_id != invalid_id) {
            e_ldr_gp(k_x17, k_fp, m_abi_tmp_fp_off, 8u);
            e_blr(k_x17);
        } else {
            e_call_sym(sym_ref_kind_t::func, ins.target_id);
        }
        u32 call_end = cur_off();

        if (is_inv) {
            eh_call_site_t cs;
            cs.start_off = call_start;
            cs.length    = call_end - call_start;
            // Record target landingpad block index temporarily in lpad_off; resolved in patch_branches!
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

        // 4. Store return value into destination.
        if (csig.ret.kind == abi_kind_t::direct) {
            if (csig.ret.direct_ty == val_ty_t::i128) {
                store_i128(iid, 0u, 1u);
            } else if (csig.ret.direct_ty == val_ty_t::v128) {
                store_v128(iid, 0u);
            } else if (is_simd_reg_ty(csig.ret.direct_ty)) {
                commit_fp_dst(iid, 0u, csig.ret.direct_ty == val_ty_t::f64 || csig.ret.direct_ty == val_ty_t::v64);
            } else {
                commit_gp_dst(iid, 0u);
            }
        } else if (csig.ret.kind == abi_kind_t::coerce && ret_dst_id != invalid_id) {
            e_ldr_gp(k_x15, k_fp, m_abi_tmp_fp_off + 184, 8u);
            u8 dst = k_x15;
            if (!csig.ret.coerce_tys.empty() && is_fp_or_vec_ty(csig.ret.coerce_tys[0])) {
                u32 esz = val_ty_bytes(csig.ret.coerce_tys[0]);
                for (std::size_t k = 0u; k < csig.ret.coerce_tys.size(); ++k)
                    e_str_fp(static_cast<u8>(k), dst, static_cast<i64>(k * esz), esz, k_x17);
            } else {
                for (std::size_t k = 0u; k < csig.ret.coerce_tys.size(); ++k) {
                    u32 byte_off = static_cast<u32>(k) * 8u;
                    u32 rem      = csig.ret.size > byte_off ? std::min<u32>(8u, csig.ret.size - byte_off) : 0u;
                    u8  src_r    = static_cast<u8>(k);
                    if (rem == 8u) {
                        e_str_gp(src_r, dst, static_cast<i64>(byte_off), 8u, k_x17);
                    } else if (rem == 4u) {
                        e_str_gp(src_r, dst, static_cast<i64>(byte_off), 4u, k_x17);
                    } else if (rem == 2u) {
                        e_str_gp(src_r, dst, static_cast<i64>(byte_off), 2u, k_x17);
                    } else if (rem == 1u) {
                        e_str_gp(src_r, dst, static_cast<i64>(byte_off), 1u, k_x17);
                    } else {
                        e_mov_x(k_x16, src_r);
                        for (u32 b = 0u; b < rem; ++b) {
                            e_str_gp(k_x16, dst, static_cast<i64>(byte_off + b), 1u, k_x17);
                            if (b + 1u < rem) {
                                e_load_imm64(k_x17, 8u);
                                e_shift_reg(1u, k_x16, k_x16, k_x17, true);
                            }
                        }
                    }
                }
            }
        }

        if (is_inv) {
            emit_phi_copies(bi, ins.bb_true());
            if (resolve_bb(ins.bb_true()) != next_bb)
                e_b_block(ins.bb_true());
        }
    }

    void emit_tail_call(u32 iid) {
        const inst_t&    ins  = m_fn.insts[iid];
        const abi_sig_t& csig = ins.sig_id != invalid_id ? m_mod.sigs[ins.sig_id] : m_mod.funcs[ins.target_id].sig;
        a64_abi_layout_t cl   = layout_a64_sig(csig);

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
            const a64_param_loc_t& pl  = cl.params[i];
            u32                    vid = m_fn.inst_op(ins, i);
            const vreg_loc_t&      vl  = m_ra.locs[vid];
            if (pl.kind == a64_param_loc_t::kind_t::gp_reg) {
                if (vl.kind == alloc_kind_t::phys_reg)
                    gp_assigns.push_back(mv_t{pl.reg0, vl.reg, true});
                else
                    def_gp.push_back(i);
            } else if (pl.kind == a64_param_loc_t::kind_t::fp_reg) {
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
            const a64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            if (pl.kind == a64_param_loc_t::kind_t::gp_reg
                && m_ra.locs[m_fn.inst_op(ins, i)].kind == alloc_kind_t::phys_reg) {
                if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
                else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
            }
        }
        for (std::size_t i : def_gp) {
            const a64_param_loc_t& pl  = cl.params[i];
            const abi_arg_t&       abi = arg_abis[i];
            u8                     r   = load_gp_val(m_fn.inst_op(ins, i), pl.reg0);
            if (r != pl.reg0) e_mov_x(pl.reg0, r);
            if (abi.zext)      normalize_int(pl.reg0, pl.reg0, pl.elem_ty, false);
            else if (abi.sext) normalize_int(pl.reg0, pl.reg0, pl.elem_ty, true);
        }
        for (std::size_t i : def_fp) {
            const a64_param_loc_t& pl   = cl.params[i];
            bool                   is_d = (pl.elem_ty == val_ty_t::f64);
            u8                     r    = load_fp_val(m_fn.inst_op(ins, i), pl.reg0);
            if (r != pl.reg0) e_fmov_reg(pl.reg0, r, is_d);
        }

        emit_epilogue_no_ret();
        e_jump_sym(sym_ref_kind_t::func, ins.target_id);
    }

    void emit_ret(const inst_t& ins) {
        const abi_arg_t& ret = m_fn.sig.ret;
        if (ret.kind == abi_kind_t::direct && ins.op_count() != 0u) {
            if (ret.direct_ty == val_ty_t::i128) {
                load_i128(m_fn.inst_op(ins, 0), 0u, 1u);
            } else if (ret.direct_ty == val_ty_t::v128) {
                load_v128(m_fn.inst_op(ins, 0), 0u);
            } else if (is_simd_reg_ty(ret.direct_ty)) {
                u8 r = load_fp_val(m_fn.inst_op(ins, 0), 0u);
                if (r != 0u) e_fmov_reg(0u, r, ret.direct_ty == val_ty_t::f64 || ret.direct_ty == val_ty_t::v64);
            } else {
                u8 r = load_gp_val(m_fn.inst_op(ins, 0), 0u);
                if (r != 0u) e_mov_x(0u, r);
                if (ret.zext)      normalize_int(0u, 0u, ret.direct_ty, false);
                else if (ret.sext) normalize_int(0u, 0u, ret.direct_ty, true);
            }
        } else if (ret.kind == abi_kind_t::coerce && ins.op_count() != 0u) {
            u8 src = load_gp_val(m_fn.inst_op(ins, 0), k_x15);
            if (src != k_x15) {
                e_mov_x(k_x15, src);
                src = k_x15;
            }
            if (!ret.coerce_tys.empty() && is_fp_or_vec_ty(ret.coerce_tys[0])) {
                u32 esz = val_ty_bytes(ret.coerce_tys[0]);
                for (std::size_t k = 0u; k < ret.coerce_tys.size(); ++k)
                    e_ldr_fp(static_cast<u8>(k), src, static_cast<i64>(k * esz), esz, k_x17);
            } else {
                for (std::size_t k = 0u; k < ret.coerce_tys.size(); ++k) {
                    u32 byte_off = static_cast<u32>(k) * 8u;
                    u32 rem      = ret.size > byte_off ? std::min<u32>(8u, ret.size - byte_off) : 0u;
                    u8  dst_r    = static_cast<u8>(k);
                    if (rem == 8u) {
                        e_ldr_gp(dst_r, src, static_cast<i64>(byte_off), 8u, k_x17);
                    } else if (rem == 4u) {
                        e_ldr_gp(dst_r, src, static_cast<i64>(byte_off), 4u, k_x17);
                    } else if (rem == 2u) {
                        e_ldr_gp(dst_r, src, static_cast<i64>(byte_off), 2u, k_x17);
                    } else if (rem == 1u) {
                        e_ldr_gp(dst_r, src, static_cast<i64>(byte_off), 1u, k_x17);
                    } else {
                        e_movz(dst_r, 0u, 0u);
                        for (u32 b = 0u; b < rem; ++b) {
                            e_ldr_gp(k_x16, src, static_cast<i64>(byte_off + b), 1u, k_x17);
                            if (b > 0u) {
                                e_load_imm64(k_x17, b * 8u);
                                e_shift_reg(0u, k_x16, k_x16, k_x17, true);
                            }
                            e_orr_reg(dst_r, dst_r, k_x16, true);
                        }
                    }
                }
            }
        }
        emit_epilogue();
    }

    void emit_jump_tables() {
        for (const jump_table_t& jt : m_jump_tables) {
            u32 table_off = cur_off();
            i32 rel       = static_cast<i32>(static_cast<i64>(table_off) - static_cast<i64>(jt.adr_off));
            u32 immlo     = static_cast<u32>(rel) & 3u;
            u32 immhi     = (static_cast<u32>(rel) >> 2) & 0x7ffffu;
            patch32(jt.adr_off, 0x10000000u | (immlo << 29) | (immhi << 5) | k_x16);
            for (u32 tbb : jt.targets) {
                i32 delta = static_cast<i32>(static_cast<i64>(m_block_offsets[tbb])
                                             - static_cast<i64>(table_off));
                emit32(static_cast<u32>(delta));
            }
        }
    }

    void patch_branches() {
        for (const branch_fixup_t& fx : m_fixups) {
            u32 target_off = m_block_offsets[fx.target_bb];
            i32 rel_insns  = static_cast<i32>(static_cast<i64>(target_off) - static_cast<i64>(fx.off)) / 4;
            if (fx.kind == fixup_kind_t::b19) {
                patch32(fx.off, fx.base_op | ((static_cast<u32>(rel_insns) & 0x7ffffu) << 5));
            } else if (fx.kind == fixup_kind_t::tbz14) {
                patch32(fx.off, fx.base_op | ((static_cast<u32>(rel_insns) & 0x3fffu) << 5));
            } else {
                patch32(fx.off, fx.base_op | (static_cast<u32>(rel_insns) & 0x03ffffffu));
            }
        }

        // Resolve EH call-site landingpad block IDs -> code byte offsets.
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
        for (std::size_t off = 0u; off + 4u <= m_out.code.size(); off += 4u) {
            u32 w = static_cast<u32>(m_out.code[off])
                  | (static_cast<u32>(m_out.code[off + 1u]) << 8)
                  | (static_cast<u32>(m_out.code[off + 2u]) << 16)
                  | (static_cast<u32>(m_out.code[off + 3u]) << 24);
            char buf[48];
            std::snprintf(buf, sizeof(buf), "  .inst 0x%08x  // +0x%zx\n", w, off);
            os << buf;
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
    a64_abi_layout_t            m_abi_layout;

    std::vector<u8>             m_saved_gp;
    std::vector<i64>            m_saved_gp_off;
    std::vector<u8>             m_saved_fp;
    std::vector<i64>            m_saved_fp_off;
    i64                         m_va_gr_base     = 0;
    i64                         m_va_vr_base     = 0;
    std::vector<i64>            m_alloca_fp_off;
    i64                         m_spill_fp_base  = 0;
    i64                         m_abi_tmp_fp_off = 0;
    u32                         m_out_args_size  = 0u;
    u32                         m_frame_size     = 0u;
    u32                         m_fp_from_sp     = 0u;
    bool                        m_has_alloca       = false;
    bool                        m_has_coerce_param = false;
    bool                        m_is_frameless     = false;

    struct jump_table_t {
        u32              adr_off = 0u;
        std::vector<u32> targets;
    };

    std::vector<u32>            m_use_count;
    std::vector<u8>             m_folded_alloca_gep;
    std::vector<u32>            m_block_alias;
    std::vector<u32>            m_block_offsets;
    std::vector<branch_fixup_t> m_fixups;
    std::vector<jump_table_t>   m_jump_tables;
};

} // namespace

compiled_func_t codegen_aarch64(const module_t& mod, const func_t& fn, u32 opt_level, bool emit_asm) {
    a64_emitter_t em(mod, fn, opt_level, emit_asm);

    return em.run();
}

} // namespace xf::backend::detail
