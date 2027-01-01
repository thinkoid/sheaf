#pragma once

#include <bit>
#include <cassert>
#include <cstddef>
#include <cstring>
#include <expected>
#include <initializer_list>
#include <span>
#include <string>
#include <string_view>
#include <type_traits>
#include <vector>

#include "xf/support/small_vec.hh"
#include "xf/support/types.hh"

namespace xf::ir {

inline constexpr u32 invalid_id = ~u32{0};

enum class arch_t : u8 {
    aarch64 = 0,
    x86_64,
};

struct target_spec_t {
    arch_t arch =
#if defined(__aarch64__)
        arch_t::aarch64;
#else
        arch_t::x86_64;
#endif

    std::string_view triple() const noexcept {
        return arch == arch_t::aarch64
                   ? "aarch64-unknown-linux-gnu"
                   : "x86_64-unknown-linux-gnu";
    }

    std::string_view data_layout() const noexcept {
        return arch == arch_t::aarch64
                   ? "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
                   : "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";
    }
};

enum class val_ty_t : u8 {
    void_ty = 0,
    i1,
    i8,
    i16,
    i32,
    i64,
    i128,
    ptr,
    f32,
    f64,
    v64,
    v128,
    v256,
};

inline constexpr bool is_int_ty(val_ty_t t) noexcept {
    return t == val_ty_t::i1 || t == val_ty_t::i8 || t == val_ty_t::i16
        || t == val_ty_t::i32 || t == val_ty_t::i64 || t == val_ty_t::i128;
}

inline constexpr bool is_float_ty(val_ty_t t) noexcept {
    return t == val_ty_t::f32 || t == val_ty_t::f64;
}

inline constexpr bool is_vec_ty(val_ty_t t) noexcept {
    return t == val_ty_t::v64 || t == val_ty_t::v128 || t == val_ty_t::v256;
}

inline constexpr u32 val_ty_bytes(val_ty_t t) noexcept {
    switch (t) {
    case val_ty_t::i1:
    case val_ty_t::i8:   return 1u;
    case val_ty_t::i16:  return 2u;
    case val_ty_t::i32:
    case val_ty_t::f32:  return 4u;
    case val_ty_t::i64:
    case val_ty_t::ptr:
    case val_ty_t::f64:
    case val_ty_t::v64:  return 8u;
    case val_ty_t::i128:
    case val_ty_t::v128: return 16u;
    case val_ty_t::v256: return 32u;
    default:             return 0u;
    }
}

enum class linkage_t : u8 {
    external = 0,
    internal,
    linkonce_odr,
    weak_odr,
    weak_any,
    common,
    available_externally,
    external_weak,
};

enum class visibility_t : u8 {
    default_vis = 0,
    hidden_vis,
    protected_vis,
};

enum class tls_model_t : u8 {
    none = 0,
    general_dynamic,
    local_exec,
    initial_exec,
};

enum class mem_order_t : u8 {
    unordered = 0,
    relaxed,
    acquire,
    release,
    acq_rel,
    seq_cst,
};

enum class rmw_op_t : u8 {
    xchg = 0,
    add,
    sub,
    and_op,
    or_op,
    xor_op,
};

enum class simd_op_t : u8 {
    dup = 0,
    add,
    sub,
    mul,
    div,
    and_op,
    or_op,
    xor_op,
    bic,
    not_op,
    bsl,
    ceq,
    cgt,
    cge,
    clt,
    cle,
    tst,
    min_op,
    max_op,
    abs,
    neg,
    sqrt,
    fma,
    shl_n,
    shr_n,
    shrn_n,
    zip1,
    zip2,
    uzp1,
    uzp2,
    trn1,
    trn2,
    ext,
    rev16,
    rev32,
    rev64,
    combine,
    get_low,
    get_high,
    get_lane,
    set_lane,
    addv,
    maxv,
    minv,
    padd,
    paddl,
};

enum class simd_lane_t : u8 {
    u8 = 0,
    s8,
    u16,
    s16,
    u32,
    s32,
    u64,
    s64,
    f32,
    f64,
};

enum class abi_kind_t : u8 {
    ignore = 0,
    direct,
    coerce,
    byval,
    indirect,
    sret,
};

struct abi_arg_t {
    abi_kind_t               kind      = abi_kind_t::ignore;
    val_ty_t                 direct_ty = val_ty_t::void_ty;
    small_vec_t<val_ty_t, 4> coerce_tys;
    u32                      size      = 0u;
    u32                      align     = 1u;
    bool                     zext      = false;
    bool                     sext      = false;
};

struct abi_sig_t {
    abi_arg_t              ret;
    std::vector<abi_arg_t> params;
    bool                   is_variadic  = false;
    u32                    fixed_params = 0u;
};

enum class op_t : u8 {
    // Constants & values.
    const_int = 0,
    const_float,
    const_null,
    undef,
    param,
    global_addr,
    func_addr,
    alloca_op,

    // Integer arithmetic & bitwise.
    add,
    sub,
    mul,
    sdiv,
    udiv,
    srem,
    urem,
    shl,
    lshr,
    ashr,
    and_op,
    or_op,
    xor_op,

    // Floating-point arithmetic.
    fadd,
    fsub,
    fmul,
    fdiv,
    fneg,

    // Comparisons (produce i1).
    icmp_eq,
    icmp_ne,
    icmp_slt,
    icmp_sle,
    icmp_sgt,
    icmp_sge,
    icmp_ult,
    icmp_ule,
    icmp_ugt,
    icmp_uge,
    fcmp_oeq,
    fcmp_one,
    fcmp_une,
    fcmp_olt,
    fcmp_ole,
    fcmp_ogt,
    fcmp_oge,

    // Conversions.
    trunc,
    zext,
    sext,
    fptrunc,
    fpext,
    sitofp,
    uitofp,
    fptosi,
    fptoui,
    ptrtoint,
    inttoptr,
    bitcast,

    // Memory & GEP.
    load,
    store,
    gep_bytes,
    memcpy_op,
    memset_op,

    // Concurrency & traps.
    atomic_load,
    atomic_store,
    atomic_rmw,
    atomic_cas,
    fence,
    trap,

    // Real psABI variadics.
    va_start,
    va_copy,
    va_end,
    va_arg,

    // Select, SSA phi, calls, Itanium EH, and CFG terminators.
    simd,
    select,
    phi,
    call,
    invoke,
    landingpad,
    eh_selector,
    eh_typeid,
    resume,
    br,
    cond_br,
    switch_op,
    ret,
    unreachable,
};

inline constexpr bool is_terminator(op_t op) noexcept {
    return op == op_t::br
        || op == op_t::cond_br
        || op == op_t::switch_op
        || op == op_t::ret
        || op == op_t::unreachable
        || op == op_t::invoke
        || op == op_t::resume;
}

struct phi_incoming_t {
    u32 block_id = invalid_id;
    u32 val_id   = invalid_id;
};

struct switch_case_t {
    i64 value    = 0;
    u32 block_id = invalid_id;
};

struct inst_t {
    static constexpr u8 flag_volatile   = 1u << 0;
    static constexpr u8 flag_lp_cleanup = 1u << 1;
    static constexpr u8 ops_pooled_tag  = 0xFFu;

    u32      id            = invalid_id;        // 0..3
    u32      block_id      = invalid_id;        // 4..7
    op_t     op            = op_t::unreachable; // 8
    val_ty_t ty            = val_ty_t::void_ty; // 9
    u8       flags         = 0u;                // 10 (bit 0: volatile, bit 1: lp_cleanup)
    u8       inline_len    = 0u;                // 11 (0..3: inline_ops; 0xFF: pooled in func_t::op_pool)
    u32      align         = 0u;                // 12..15
    u32      inline_ops[3] = {invalid_id, invalid_id, invalid_id}; // 16..27 (or {op_off, op_len, op_cap})
    u32      target_id     = invalid_id;        // 28..31 (global_id, func_id, or param_idx)
    u64      payload       = 0u;                // 32..39 (imm_u64 | imm_f64 | {bb_true,bb_false} | {order,rmw})
    u32      sig_id        = invalid_id;        // 40..43 (call/invoke sig_id, or extra_off when extra_len > 0)
    u32      extra_len     = 0u;                // 44..47 (phi_pool / switch_pool / catch_pool length)

    bool is_volatile() const noexcept { return (flags & flag_volatile) != 0u; }
    void set_volatile(bool v) noexcept {
        if (v)
            flags |= flag_volatile;
        else
            flags &= static_cast<u8>(~flag_volatile);
    }

    bool lp_cleanup() const noexcept { return (flags & flag_lp_cleanup) != 0u; }
    void set_lp_cleanup(bool v) noexcept {
        if (v)
            flags |= flag_lp_cleanup;
        else
            flags &= static_cast<u8>(~flag_lp_cleanup);
    }

    bool has_pooled_ops() const noexcept { return inline_len == ops_pooled_tag; }
    u32  op_count() const noexcept { return has_pooled_ops() ? inline_ops[1] : inline_len; }
    u32  op_off() const noexcept { return inline_ops[0]; }
    u32  op_len() const noexcept { return inline_ops[1]; }
    u32  op_cap() const noexcept { return inline_ops[2]; }

    void add_inline_op(u32 v) noexcept {
        assert(inline_len < 3u);
        inline_ops[inline_len++] = v;
    }
    void set_inline_ops(u32 a) noexcept {
        inline_len    = 1u;
        inline_ops[0] = a;
    }
    void set_inline_ops(u32 a, u32 b) noexcept {
        inline_len    = 2u;
        inline_ops[0] = a;
        inline_ops[1] = b;
    }
    void set_inline_ops(u32 a, u32 b, u32 c) noexcept {
        inline_len    = 3u;
        inline_ops[0] = a;
        inline_ops[1] = b;
        inline_ops[2] = c;
    }
    void clear_ops() noexcept { inline_len = 0u; }

    u64  imm_u64() const noexcept { return payload; }
    void set_imm_u64(u64 v) noexcept { payload = v; }

    double imm_f64() const noexcept { return std::bit_cast<double>(payload); }
    void   set_imm_f64(double v) noexcept { payload = std::bit_cast<u64>(v); }

    u32  bb_true() const noexcept { return static_cast<u32>(payload); }
    u32  bb_false() const noexcept { return static_cast<u32>(payload >> 32); }
    void set_bb_true(u32 b) noexcept {
        payload = (payload & 0xFFFF'FFFF'0000'0000ULL) | static_cast<u64>(b);
    }
    void set_bb_false(u32 b) noexcept {
        payload = (payload & 0x0000'0000'FFFF'FFFFULL) | (static_cast<u64>(b) << 32);
    }
    void set_bbs(u32 t, u32 f) noexcept {
        payload = static_cast<u64>(t) | (static_cast<u64>(f) << 32);
    }

    mem_order_t order() const noexcept { return static_cast<mem_order_t>(payload & 0xFFu); }
    rmw_op_t    rmw() const noexcept { return static_cast<rmw_op_t>((payload >> 8) & 0xFFu); }
    void        set_order(mem_order_t o) noexcept {
        payload = (payload & ~0xFFULL) | static_cast<u64>(o);
    }
    void set_rmw(rmw_op_t r) noexcept {
        payload = (payload & ~0xFF00ULL) | (static_cast<u64>(r) << 8);
    }

    simd_op_t   simd_op() const noexcept { return static_cast<simd_op_t>(payload & 0xFFu); }
    simd_lane_t simd_lane() const noexcept { return static_cast<simd_lane_t>((payload >> 8) & 0xFFu); }
    u16         simd_imm() const noexcept { return static_cast<u16>((payload >> 16) & 0xFFFFu); }
    void        set_simd(simd_op_t sop, simd_lane_t lane, u16 imm = 0u) noexcept {
        payload = static_cast<u64>(sop)
                | (static_cast<u64>(lane) << 8)
                | (static_cast<u64>(imm) << 16);
    }

    u32  extra_off() const noexcept { return sig_id; }
    void set_extra(u32 off, u32 len) noexcept {
        sig_id    = off;
        extra_len = len;
    }
};

static_assert(sizeof(inst_t) <= 48u, "inst_t must stay <= 48 bytes");
static_assert(std::is_trivially_copyable_v<inst_t>, "inst_t must be trivially copyable");

struct block_t {
    u32              id = invalid_id;
    std::string      name;
    std::vector<u32> insts;
};

struct func_t {
    u32                         id             = invalid_id;
    std::string                 name;
    linkage_t                   linkage        = linkage_t::external;
    visibility_t                visibility     = visibility_t::default_vis;
    std::string                 comdat;
    std::string                 section;
    bool                        is_declaration = false;
    bool                        is_nounwind    = false;
    bool                        dso_local      = true;
    u32                         personality_fn = invalid_id; // optional __gxx_personality_v0 func_id
    abi_sig_t                   sig;
    std::vector<block_t>        blocks;
    std::vector<inst_t>         insts;
    std::vector<u32>            op_pool;
    std::vector<phi_incoming_t> phi_pool;
    std::vector<switch_case_t>  switch_pool;
    std::vector<u32>            catch_pool;

    std::span<const u32> inst_ops(const inst_t& ins) const noexcept {
        if (!ins.has_pooled_ops())
            return std::span<const u32>(ins.inline_ops, ins.inline_len);
        return std::span<const u32>(op_pool.data() + ins.inline_ops[0], ins.inline_ops[1]);
    }

    std::span<u32> inst_ops(inst_t& ins) noexcept {
        if (!ins.has_pooled_ops())
            return std::span<u32>(ins.inline_ops, ins.inline_len);
        return std::span<u32>(op_pool.data() + ins.inline_ops[0], ins.inline_ops[1]);
    }

    u32 inst_op(const inst_t& ins, std::size_t idx) const noexcept {
        return inst_ops(ins)[idx];
    }

    void add_op(inst_t& ins, u32 val) {
        if (!ins.has_pooled_ops()) {
            if (ins.inline_len < 3u) {
                ins.inline_ops[ins.inline_len++] = val;
                return;
            }
            u32 off = static_cast<u32>(op_pool.size());
            op_pool.resize(op_pool.size() + 8u, invalid_id);
            op_pool[off + 0u] = ins.inline_ops[0];
            op_pool[off + 1u] = ins.inline_ops[1];
            op_pool[off + 2u] = ins.inline_ops[2];
            op_pool[off + 3u] = val;
            ins.inline_len    = inst_t::ops_pooled_tag;
            ins.inline_ops[0] = off;
            ins.inline_ops[1] = 4u;
            ins.inline_ops[2] = 8u;
            return;
        }
        if (ins.inline_ops[1] < ins.inline_ops[2]) {
            op_pool[ins.inline_ops[0] + ins.inline_ops[1]++] = val;
            return;
        }
        u32 new_cap = ins.inline_ops[2] * 2u;
        u32 new_off = static_cast<u32>(op_pool.size());
        op_pool.resize(op_pool.size() + new_cap, invalid_id);
        std::memcpy(op_pool.data() + new_off, op_pool.data() + ins.inline_ops[0],
                    ins.inline_ops[1] * sizeof(u32));
        op_pool[new_off + ins.inline_ops[1]] = val;
        ins.inline_ops[0]                    = new_off;
        ins.inline_ops[1]                   += 1u;
        ins.inline_ops[2]                    = new_cap;
    }

    void set_ops(inst_t& ins, std::span<const u32> vals) {
        if (vals.size() <= 3u) {
            ins.inline_len = static_cast<u8>(vals.size());
            for (std::size_t i = 0u; i < vals.size(); ++i)
                ins.inline_ops[i] = vals[i];
            return;
        }
        if (ins.has_pooled_ops() && vals.size() <= ins.inline_ops[2]) {
            std::memcpy(op_pool.data() + ins.inline_ops[0], vals.data(), vals.size() * sizeof(u32));
            ins.inline_ops[1] = static_cast<u32>(vals.size());
            return;
        }
        u32 off = static_cast<u32>(op_pool.size());
        op_pool.insert(op_pool.end(), vals.begin(), vals.end());
        ins.inline_len    = inst_t::ops_pooled_tag;
        ins.inline_ops[0] = off;
        ins.inline_ops[1] = static_cast<u32>(vals.size());
        ins.inline_ops[2] = static_cast<u32>(vals.size());
    }

    void set_ops(inst_t& ins, std::initializer_list<u32> vals) {
        set_ops(ins, std::span<const u32>(vals.begin(), vals.size()));
    }

    std::span<const phi_incoming_t> phi_in(const inst_t& ins) const noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<const phi_incoming_t>(phi_pool.data() + ins.extra_off(), ins.extra_len);
    }

    std::span<phi_incoming_t> phi_in(inst_t& ins) noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<phi_incoming_t>(phi_pool.data() + ins.extra_off(), ins.extra_len);
    }

    void set_phi_in(inst_t& ins, std::span<const phi_incoming_t> vals) {
        if (vals.empty()) {
            ins.set_extra(invalid_id, 0u);
            return;
        }
        if (ins.extra_len >= vals.size()) {
            std::memcpy(phi_pool.data() + ins.extra_off(), vals.data(),
                        vals.size() * sizeof(phi_incoming_t));
            ins.extra_len = static_cast<u32>(vals.size());
            return;
        }
        u32 off = static_cast<u32>(phi_pool.size());
        phi_pool.insert(phi_pool.end(), vals.begin(), vals.end());
        ins.set_extra(off, static_cast<u32>(vals.size()));
    }

    void set_phi_in(inst_t& ins, std::initializer_list<phi_incoming_t> vals) {
        set_phi_in(ins, std::span<const phi_incoming_t>(vals.begin(), vals.size()));
    }

    void add_phi_in(inst_t& ins, phi_incoming_t inc) {
        if (ins.extra_len == 0u) {
            u32 off = static_cast<u32>(phi_pool.size());
            phi_pool.push_back(inc);
            ins.set_extra(off, 1u);
            return;
        }
        if (ins.extra_off() + ins.extra_len == phi_pool.size()) {
            phi_pool.push_back(inc);
            ins.extra_len += 1u;
            return;
        }
        u32 old_off = ins.extra_off();
        u32 old_len = ins.extra_len;
        u32 new_off = static_cast<u32>(phi_pool.size());
        phi_pool.reserve(phi_pool.size() + old_len + 1u);
        phi_pool.insert(phi_pool.end(), phi_pool.begin() + old_off,
                        phi_pool.begin() + old_off + old_len);
        phi_pool.push_back(inc);
        ins.set_extra(new_off, old_len + 1u);
    }

    std::span<const switch_case_t> switch_cases(const inst_t& ins) const noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<const switch_case_t>(switch_pool.data() + ins.extra_off(), ins.extra_len);
    }

    std::span<switch_case_t> switch_cases(inst_t& ins) noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<switch_case_t>(switch_pool.data() + ins.extra_off(), ins.extra_len);
    }

    void set_switch_cases(inst_t& ins, std::span<const switch_case_t> vals) {
        if (vals.empty()) {
            ins.set_extra(invalid_id, 0u);
            return;
        }
        if (ins.extra_len >= vals.size()) {
            std::memcpy(switch_pool.data() + ins.extra_off(), vals.data(),
                        vals.size() * sizeof(switch_case_t));
            ins.extra_len = static_cast<u32>(vals.size());
            return;
        }
        u32 off = static_cast<u32>(switch_pool.size());
        switch_pool.insert(switch_pool.end(), vals.begin(), vals.end());
        ins.set_extra(off, static_cast<u32>(vals.size()));
    }

    void add_switch_case(inst_t& ins, switch_case_t sc) {
        if (ins.extra_len == 0u) {
            u32 off = static_cast<u32>(switch_pool.size());
            switch_pool.push_back(sc);
            ins.set_extra(off, 1u);
            return;
        }
        if (ins.extra_off() + ins.extra_len == switch_pool.size()) {
            switch_pool.push_back(sc);
            ins.extra_len += 1u;
            return;
        }
        u32 old_off = ins.extra_off();
        u32 old_len = ins.extra_len;
        u32 new_off = static_cast<u32>(switch_pool.size());
        switch_pool.reserve(switch_pool.size() + old_len + 1u);
        switch_pool.insert(switch_pool.end(), switch_pool.begin() + old_off,
                           switch_pool.begin() + old_off + old_len);
        switch_pool.push_back(sc);
        ins.set_extra(new_off, old_len + 1u);
    }

    void clear_switch_cases(inst_t& ins) noexcept {
        ins.set_extra(invalid_id, 0u);
    }

    std::span<const u32> catch_globals(const inst_t& ins) const noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<const u32>(catch_pool.data() + ins.extra_off(), ins.extra_len);
    }

    std::span<u32> catch_globals(inst_t& ins) noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<u32>(catch_pool.data() + ins.extra_off(), ins.extra_len);
    }

    void set_catch_globals(inst_t& ins, std::span<const u32> vals) {
        if (vals.empty()) {
            ins.set_extra(invalid_id, 0u);
            return;
        }
        if (ins.extra_len >= vals.size()) {
            std::memcpy(catch_pool.data() + ins.extra_off(), vals.data(),
                        vals.size() * sizeof(u32));
            ins.extra_len = static_cast<u32>(vals.size());
            return;
        }
        u32 off = static_cast<u32>(catch_pool.size());
        catch_pool.insert(catch_pool.end(), vals.begin(), vals.end());
        ins.set_extra(off, static_cast<u32>(vals.size()));
    }

    u32 add_block(std::string bname) {
        u32     bid = static_cast<u32>(blocks.size());
        block_t b;
        b.id   = bid;
        b.name = std::move(bname);
        blocks.push_back(std::move(b));

        return bid;
    }

    u32 append_inst(u32 bid, inst_t inst) {
        u32 iid       = static_cast<u32>(insts.size());
        inst.id       = iid;
        inst.block_id = bid;
        insts.push_back(inst);
        blocks[bid].insts.push_back(iid);

        return iid;
    }
};

struct reloc_t {
    u64  byte_offset = 0u;
    bool is_func     = false;
    u32  target_id   = invalid_id;
    i64  addend      = 0;
};

struct global_t {
    u32                  id             = invalid_id;
    std::string          name;
    linkage_t            linkage        = linkage_t::external;
    visibility_t         visibility     = visibility_t::default_vis;
    std::string          comdat;
    std::string          section;
    tls_model_t          tls            = tls_model_t::none;
    bool                 is_const       = false;
    bool                 is_declaration = false;
    bool                 unnamed_addr   = false;
    bool                 dso_local      = true;
    u32                  align          = 1u;
    u64                  byte_size      = 0u;
    std::vector<u8>      init_bytes;
    std::vector<reloc_t> relocs;
};

struct module_t {
    target_spec_t          target;
    std::vector<global_t>  globals;
    std::vector<func_t>    funcs;
    std::vector<abi_sig_t> sigs;
    std::vector<u32>       global_ctors;

    u32 add_global(global_t g) {
        u32 gid = static_cast<u32>(globals.size());
        g.id    = gid;
        globals.push_back(std::move(g));

        return gid;
    }

    u32 add_func(func_t f) {
        u32 fid = static_cast<u32>(funcs.size());
        f.id    = fid;
        funcs.push_back(std::move(f));

        return fid;
    }

    u32 add_sig(abi_sig_t s) {
        u32 sid = static_cast<u32>(sigs.size());
        sigs.push_back(std::move(s));

        return sid;
    }
};

struct verify_result_t {
    bool        ok = true;
    std::string error;
};

// Verify CFG structure, terminators, operand types, SSA dominance, and relocations.
verify_result_t verify(const module_t& mod);

// Textual .xir round-trip printer and parser.
std::string                         print_module(const module_t& mod);
std::expected<module_t, std::string> parse_module(std::string_view text);

} // namespace xf::ir
