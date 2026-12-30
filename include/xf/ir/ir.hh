#pragma once

#include <cstddef>
#include <expected>
#include <span>
#include <string>
#include <string_view>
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

inline constexpr u32 val_ty_bytes(val_ty_t t) noexcept {
    switch (t) {
    case val_ty_t::i1:
    case val_ty_t::i8:   return 1u;
    case val_ty_t::i16:  return 2u;
    case val_ty_t::i32:
    case val_ty_t::f32:  return 4u;
    case val_ty_t::i64:
    case val_ty_t::ptr:
    case val_ty_t::f64:  return 8u;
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
    u32                 id         = invalid_id;
    op_t                op         = op_t::unreachable;
    val_ty_t            ty         = val_ty_t::void_ty;
    u16                 flags      = 0u; // bit 0: volatile
    u32                 align      = 0u;
    u32                 block_id   = invalid_id;
    mem_order_t         order      = mem_order_t::seq_cst;
    rmw_op_t            rmw        = rmw_op_t::add;
    small_vec_t<u32, 4> ops;

    // Operation-specific metadata.
    u64                         imm_u64   = 0u;
    double                      imm_f64   = 0.0;
    u32                         target_id = invalid_id; // global_id, func_id, or param_idx
    u32                         bb_true   = invalid_id; // br target / cond_br true / invoke normal / switch default
    u32                         bb_false  = invalid_id; // cond_br false / invoke unwind
    u32                         sig_id    = invalid_id; // index into module_t::sigs for call/invoke
    std::vector<phi_incoming_t> phi_in;
    std::vector<switch_case_t>  cases;
    std::vector<u32>            catch_globals; // global_ids for landingpad catch typeinfo
    bool                        lp_cleanup = false;

    bool is_volatile() const noexcept { return (flags & 1u) != 0; }
};

struct block_t {
    u32              id = invalid_id;
    std::string      name;
    std::vector<u32> insts;
};

struct func_t {
    u32                  id             = invalid_id;
    std::string          name;
    linkage_t            linkage        = linkage_t::external;
    visibility_t         visibility     = visibility_t::default_vis;
    std::string          comdat;
    std::string          section;
    bool                 is_declaration = false;
    bool                 dso_local      = true;
    u32                  personality_fn = invalid_id; // optional __gxx_personality_v0 func_id
    abi_sig_t            sig;
    std::vector<block_t> blocks;
    std::vector<inst_t>  insts;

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
        insts.push_back(std::move(inst));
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
