#pragma once

#include <cstdint>
#include <string>
#include <vector>

#include "xf/ir/ir.hh"
#include "xf/support/types.hh"

namespace xf::backend::detail {

using namespace xf::ir;

// ---------------------------------------------------------------------------
// Object relocations, DWARF CFI, and Itanium EH call-site metadata
// ---------------------------------------------------------------------------

enum class reloc_kind_t : u8 {
    // AArch64 ELF relocations.
    a64_abs64 = 0,
    a64_prel32,
    a64_call26,
    a64_jump26,
    a64_adr_prel_pg_hi21,
    a64_add_abs_lo12_nc,
    a64_adr_got_page,
    a64_ld64_got_lo12_nc,
    a64_tlsle_add_tprel_hi12,
    a64_tlsle_add_tprel_lo12_nc,

    // x86-64 ELF relocations.
    x64_abs64,
    x64_pc32,
    x64_plt32,
    x64_gotpcrel,
    x64_tpoff32,
};

enum class sym_ref_kind_t : u8 {
    func = 0,     // mod.funcs[sym_id]
    global,       // mod.globals[sym_id]
    external_rt,  // external runtime symbol by ext_name
    local_rodata, // compiled_func_t::const_pool[sym_id]
};

struct obj_reloc_t {
    u64            offset   = 0u;
    reloc_kind_t   kind     = reloc_kind_t::a64_abs64;
    sym_ref_kind_t sym_kind = sym_ref_kind_t::func;
    u32            sym_id   = 0u;
    std::string    ext_name;
    i64            addend   = 0;
};

enum class cfi_op_t : u8 {
    def_cfa = 0,      // reg, offset
    def_cfa_offset,   // offset
    def_cfa_register, // reg
    offset_reg,       // reg, signed_offset_from_cfa (negative, multiple of 8)
};

struct cfi_event_t {
    u32      code_off = 0u;
    cfi_op_t op       = cfi_op_t::def_cfa;
    u32      reg      = 0u;
    i32      offset   = 0;
};

struct eh_call_site_t {
    u32              start_off   = 0u;
    u32              length      = 0u;
    u32              lpad_off    = 0u;
    bool             has_cleanup = false;
    std::vector<u32> catch_globals;
};

struct rodata_const_t {
    u32             align = 8u;
    std::vector<u8> bytes;
};

struct compiled_func_t {
    u32                         func_id = 0u;
    std::vector<u8>             code;
    std::vector<obj_reloc_t>    relocs;
    std::vector<cfi_event_t>    cfi;
    std::vector<eh_call_site_t> call_sites;
    std::vector<u32>            eh_type_table; // 1-based tfilter -> global_id (invalid_id = catch-all)
    std::vector<rodata_const_t> const_pool;
    std::string                 asm_text;
};

// ---------------------------------------------------------------------------
// Linear-scan register allocation interface (shared by AArch64 and x86-64)
// ---------------------------------------------------------------------------

enum class reg_class_t : u8 {
    none = 0,
    gp,
    fp,
};

enum class alloc_kind_t : u8 {
    none = 0,  // void or unused
    remat,     // const_int, const_null, undef, alloca_op (rematerialized at use)
    phys_reg,  // allocated to physical register reg_id
    spill,     // allocated to 8-byte stack slot (offset from spill base)
    mem_wide,  // 16B/32B value (i128/v128/v256) in stack slot (offset from spill base)
};

struct vreg_loc_t {
    alloc_kind_t kind       = alloc_kind_t::none;
    reg_class_t  rclass     = reg_class_t::none;
    u8           reg        = 0u;
    u32          stack_off  = 0u; // byte offset within spill area
};

struct reg_bank_config_t {
    std::vector<u8> gp_caller;
    std::vector<u8> gp_callee;
    std::vector<u8> fp_caller;
    std::vector<u8> fp_callee;

    // Preferred physical register hints for ABI roles (255 = none).
    u8              gp_ret0       = 0u;
    u8              fp_ret0       = 0u;
    u8              eh_exn_reg    = 0u;
    u8              eh_sel_reg    = 1u;
    std::vector<u8> gp_param_regs;
    std::vector<u8> fp_param_regs;
    bool            sret_uses_gp0 = false; // true on x86-64 (rdi), false on AArch64 (x8)
};

struct regalloc_result_t {
    std::vector<u32>        block_order;
    std::vector<vreg_loc_t> locs; // indexed by inst_id
    u32                     used_callee_gp_mask = 0u;
    u32                     used_callee_fp_mask = 0u;
    u32                     spill_bytes         = 0u;
    u32                     spill_count         = 0u;
    u32                     coalesced_count     = 0u;
};

// Perform liveness analysis and linear-scan register allocation with coalescing and spill-slot reuse.
regalloc_result_t run_linear_scan(const func_t& fn, const reg_bank_config_t& cfg, bool enable_opt);

// Build the function-wide deduplicated EH type table (1-based tfilter -> global_id)
// and map global_id -> 1-based tfilter.
std::vector<u32> build_eh_type_table(const func_t& fn);
u32              eh_typeid_for_global(const std::vector<u32>& table, u32 global_id) noexcept;

// Target codegen entry points.
compiled_func_t codegen_aarch64(const module_t& mod, const func_t& fn, u32 opt_level, bool emit_asm);
compiled_func_t codegen_x86_64(const module_t& mod, const func_t& fn, u32 opt_level, bool emit_asm);

// Direct ELF64 relocatable object emitter (.text, .data, .rodata, .bss, COMDAT, .eh_frame, LSDA, DWARF).
std::vector<u8> emit_elf_object(const module_t&                     mod,
                                const std::vector<compiled_func_t>& compiled,
                                bool                                emit_debug_info);

} // namespace xf::backend::detail
