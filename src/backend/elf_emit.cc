#include "native_common.hh"

#include <algorithm>
#include <cstring>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

namespace xf::backend::detail {

namespace {

// ---------------------------------------------------------------------------
// ELF64 binary format definitions (SysV gABI + AArch64 / x86-64 psABI)
// ---------------------------------------------------------------------------

inline constexpr u16 k_et_rel       = 1u;
inline constexpr u16 k_em_x86_64    = 62u;
inline constexpr u16 k_em_aarch64   = 183u;

inline constexpr u32 k_sht_progbits   = 1u;
inline constexpr u32 k_sht_symtab     = 2u;
inline constexpr u32 k_sht_strtab     = 3u;
inline constexpr u32 k_sht_rela       = 4u;
inline constexpr u32 k_sht_nobits     = 8u;
inline constexpr u32 k_sht_init_array = 14u;
inline constexpr u32 k_sht_group      = 17u;

inline constexpr u64 k_shf_write     = 0x1u;
inline constexpr u64 k_shf_alloc     = 0x2u;
inline constexpr u64 k_shf_execinstr = 0x4u;
inline constexpr u64 k_shf_info_link = 0x40u;
inline constexpr u64 k_shf_group     = 0x200u;
inline constexpr u64 k_shf_tls       = 0x400u;

inline constexpr u32 k_grp_comdat = 1u;

inline constexpr u8 k_stb_local  = 0u;
inline constexpr u8 k_stb_global = 1u;
inline constexpr u8 k_stb_weak   = 2u;

inline constexpr u8 k_stt_notype  = 0u;
inline constexpr u8 k_stt_object  = 1u;
inline constexpr u8 k_stt_func    = 2u;
inline constexpr u8 k_stt_section = 3u;
inline constexpr u8 k_stt_tls     = 6u;

inline constexpr u8 k_stv_default   = 0u;
inline constexpr u8 k_stv_hidden    = 2u;
inline constexpr u8 k_stv_protected = 3u;

inline constexpr u16 k_shn_undef  = 0u;
inline constexpr u16 k_shn_common = 0xfff2u;

// AArch64 relocation types.
inline constexpr u32 k_r_a64_abs64           = 257u;
inline constexpr u32 k_r_a64_prel32          = 261u;
inline constexpr u32 k_r_a64_adr_prel_pg_hi21 = 275u;
inline constexpr u32 k_r_a64_add_abs_lo12_nc = 277u;
inline constexpr u32 k_r_a64_jump26          = 282u;
inline constexpr u32 k_r_a64_call26          = 283u;
inline constexpr u32 k_r_a64_adr_got_page        = 311u;
inline constexpr u32 k_r_a64_ld64_got_lo12_nc    = 312u;
inline constexpr u32 k_r_a64_tlsle_add_tprel_hi12    = 549u;
inline constexpr u32 k_r_a64_tlsle_add_tprel_lo12_nc = 551u;

// x86-64 relocation types.
inline constexpr u32 k_r_x64_64       = 1u;
inline constexpr u32 k_r_x64_pc32     = 2u;
inline constexpr u32 k_r_x64_plt32    = 4u;
inline constexpr u32 k_r_x64_gotpcrel = 9u;
inline constexpr u32 k_r_x64_tpoff32  = 23u;

struct elf64_ehdr_t {
    u8  e_ident[16];
    u16 e_type;
    u16 e_machine;
    u32 e_version;
    u64 e_entry;
    u64 e_phoff;
    u64 e_shoff;
    u32 e_flags;
    u16 e_ehsize;
    u16 e_phentsize;
    u16 e_phnum;
    u16 e_shentsize;
    u16 e_shnum;
    u16 e_shstrndx;
};
static_assert(sizeof(elf64_ehdr_t) == 64u);

struct elf64_shdr_t {
    u32 sh_name;
    u32 sh_type;
    u64 sh_flags;
    u64 sh_addr;
    u64 sh_offset;
    u64 sh_size;
    u32 sh_link;
    u32 sh_info;
    u64 sh_addralign;
    u64 sh_entsize;
};
static_assert(sizeof(elf64_shdr_t) == 64u);

struct elf64_sym_t {
    u32 st_name;
    u8  st_info;
    u8  st_other;
    u16 st_shndx;
    u64 st_value;
    u64 st_size;
};
static_assert(sizeof(elf64_sym_t) == 24u);

struct elf64_rela_t {
    u64 r_offset;
    u64 r_info;
    i64 r_addend;
};
static_assert(sizeof(elf64_rela_t) == 24u);

// ---------------------------------------------------------------------------
// LEB128 & binary encoding helpers
// ---------------------------------------------------------------------------

void push_u16(std::vector<u8>& v, u16 x) {
    v.push_back(static_cast<u8>(x & 0xffu));
    v.push_back(static_cast<u8>((x >> 8) & 0xffu));
}

void push_u32(std::vector<u8>& v, u32 x) {
    v.push_back(static_cast<u8>(x & 0xffu));
    v.push_back(static_cast<u8>((x >> 8) & 0xffu));
    v.push_back(static_cast<u8>((x >> 16) & 0xffu));
    v.push_back(static_cast<u8>((x >> 24) & 0xffu));
}

void push_u64(std::vector<u8>& v, u64 x) {
    push_u32(v, static_cast<u32>(x & 0xffffffffu));
    push_u32(v, static_cast<u32>(x >> 32));
}

void patch_u32(std::vector<u8>& v, std::size_t off, u32 x) {
    v[off + 0u] = static_cast<u8>(x & 0xffu);
    v[off + 1u] = static_cast<u8>((x >> 8) & 0xffu);
    v[off + 2u] = static_cast<u8>((x >> 16) & 0xffu);
    v[off + 3u] = static_cast<u8>((x >> 24) & 0xffu);
}

void push_uleb128(std::vector<u8>& v, u64 val) {
    do {
        u8 b = static_cast<u8>(val & 0x7fu);
        val >>= 7;
        if (val != 0u) b |= 0x80u;
        v.push_back(b);
    } while (val != 0u);
}

void push_sleb128(std::vector<u8>& v, i64 val) {
    bool more = true;
    while (more) {
        u8 b = static_cast<u8>(val & 0x7fu);
        val >>= 7;
        bool sign = (b & 0x40u) != 0u;
        if ((val == 0 && !sign) || (val == -1 && sign))
            more = false;
        else
            b |= 0x80u;
        v.push_back(b);
    }
}

std::size_t uleb128_size(u64 val) noexcept {
    std::size_t n = 0u;
    do {
        val >>= 7;
        ++n;
    } while (val != 0u);
    return n;
}

std::size_t align_up_sz(std::size_t v, std::size_t a) noexcept {
    if (a <= 1u) return v;
    return (v + a - 1u) & ~(a - 1u);
}

u8 map_binding(linkage_t l, bool is_decl) noexcept {
    if (is_decl)
        return (l == linkage_t::external_weak) ? k_stb_weak : k_stb_global;
    switch (l) {
    case linkage_t::internal:             return k_stb_local;
    case linkage_t::linkonce_odr:
    case linkage_t::weak_odr:
    case linkage_t::weak_any:
    case linkage_t::external_weak:        return k_stb_weak;
    default:                              return k_stb_global;
    }
}

u8 map_visibility(visibility_t v) noexcept {
    switch (v) {
    case visibility_t::hidden_vis:    return k_stv_hidden;
    case visibility_t::protected_vis: return k_stv_protected;
    default:                          return k_stv_default;
    }
}

u32 map_reloc_type(reloc_kind_t k) noexcept {
    switch (k) {
    case reloc_kind_t::a64_abs64:           return k_r_a64_abs64;
    case reloc_kind_t::a64_prel32:          return k_r_a64_prel32;
    case reloc_kind_t::a64_call26:          return k_r_a64_call26;
    case reloc_kind_t::a64_jump26:          return k_r_a64_jump26;
    case reloc_kind_t::a64_adr_prel_pg_hi21: return k_r_a64_adr_prel_pg_hi21;
    case reloc_kind_t::a64_add_abs_lo12_nc: return k_r_a64_add_abs_lo12_nc;
    case reloc_kind_t::a64_adr_got_page:           return k_r_a64_adr_got_page;
    case reloc_kind_t::a64_ld64_got_lo12_nc:       return k_r_a64_ld64_got_lo12_nc;
    case reloc_kind_t::a64_tlsle_add_tprel_hi12:   return k_r_a64_tlsle_add_tprel_hi12;
    case reloc_kind_t::a64_tlsle_add_tprel_lo12_nc: return k_r_a64_tlsle_add_tprel_lo12_nc;
    case reloc_kind_t::x64_abs64:                  return k_r_x64_64;
    case reloc_kind_t::x64_pc32:                   return k_r_x64_pc32;
    case reloc_kind_t::x64_plt32:                  return k_r_x64_plt32;
    case reloc_kind_t::x64_gotpcrel:               return k_r_x64_gotpcrel;
    case reloc_kind_t::x64_tpoff32:                return k_r_x64_tpoff32;
    }
    return 0u;
}

struct raw_rela_t {
    u64 offset     = 0u;
    u32 sym_handle = 0u;
    u32 r_type     = 0u;
    i64 addend     = 0;
};

struct raw_section_t {
    std::string             name;
    u32                     type      = k_sht_progbits;
    u64                     flags     = 0u;
    u64                     align     = 1u;
    u64                     entsize   = 0u;
    u32                     link      = 0u;
    u32                     info      = 0u;
    u64                     nobits_sz = 0u;
    std::vector<u8>         data;
    std::vector<raw_rela_t> relas;
    std::string             comdat_group;
    u32                     sec_sym_handle = invalid_id;
    u32                     final_shndx    = 0u;
    u32                     rela_shndx     = 0u;
};

struct raw_sym_t {
    std::string name;
    u8          binding    = k_stb_local;
    u8          type       = k_stt_notype;
    u8          visibility = k_stv_default;
    u32         sec_handle = invalid_id; // index into sections, or invalid_id for UNDEF
    bool        is_common  = false;
    u64         value      = 0u;
    u64         size       = 0u;
};

class elf_builder_t {
public:
    elf_builder_t(const module_t& mod, const std::vector<compiled_func_t>& compiled, bool emit_debug)
        : m_mod(mod), m_compiled(compiled), m_emit_debug(emit_debug),
          m_is_a64(mod.target.arch == arch_t::aarch64) {}

    std::vector<u8> build() {
        // 1. Pre-create standard shared sections.
        m_text_sec   = add_section(".text", k_sht_progbits, k_shf_alloc | k_shf_execinstr, 16u);
        m_rodata_sec = add_section(".rodata", k_sht_progbits, k_shf_alloc, 16u);
        m_data_sec   = add_section(".data", k_sht_progbits, k_shf_alloc | k_shf_write, 16u);
        m_bss_sec    = add_section(".bss", k_sht_nobits, k_shf_alloc | k_shf_write, 16u);

        // 2. Reserve symbol handles for all module globals and functions.
        m_global_syms.assign(m_mod.globals.size(), invalid_id);
        m_func_syms.assign(m_mod.funcs.size(), invalid_id);

        for (std::size_t gi = 0u; gi < m_mod.globals.size(); ++gi) {
            const global_t& g = m_mod.globals[gi];
            raw_sym_t       s;
            s.name       = g.name;
            s.binding    = map_binding(g.linkage, g.is_declaration);
            s.type       = (g.tls != tls_model_t::none) ? k_stt_tls : k_stt_object;
            s.visibility = map_visibility(g.visibility);
            s.size       = g.is_declaration ? 0u : g.byte_size;
            m_global_syms[gi] = add_sym(std::move(s));
        }

        for (std::size_t fi = 0u; fi < m_mod.funcs.size(); ++fi) {
            const func_t& f = m_mod.funcs[fi];
            raw_sym_t     s;
            s.name       = f.name;
            s.binding    = map_binding(f.linkage, f.is_declaration);
            s.type       = k_stt_func;
            s.visibility = map_visibility(f.visibility);
            m_func_syms[fi] = add_sym(std::move(s));
        }

        // 3. Emit globals into .rodata / .data / .bss / custom section / COMDAT section.
        emit_globals();

        // 4. Emit compiled functions into .text (or COMDAT .text.<name>), collecting FDE & LSDA info.
        emit_functions();

        // 5. Emit .init_array for global constructors.
        emit_init_array();

        // 6. Emit .eh_frame and .gcc_except_table (LSDA) for unwinding & C++ exceptions.
        emit_eh_and_lsda();

        // 7. Optionally emit minimal DWARF .debug_abbrev / .debug_info / .debug_line.
        if (m_emit_debug)
            emit_dwarf();

        // 8. Emit .note.GNU-stack (non-executable stack).
        add_section(".note.GNU-stack", k_sht_progbits, 0u, 1u);

        // 9. Serialize ELF64 binary.
        return serialize();
    }

private:
    u32 abs64_reloc() const noexcept { return m_is_a64 ? k_r_a64_abs64 : k_r_x64_64; }
    u32 prel32_reloc() const noexcept { return m_is_a64 ? k_r_a64_prel32 : k_r_x64_pc32; }

    u32 add_sym(raw_sym_t s) {
        u32 h = static_cast<u32>(m_syms.size());
        m_syms.push_back(std::move(s));
        return h;
    }

    u32 add_section(std::string name, u32 type, u64 flags, u64 align, std::string comdat = "") {
        u32           h = static_cast<u32>(m_secs.size());
        raw_section_t sec;
        sec.name         = std::move(name);
        sec.type         = type;
        sec.flags        = flags;
        sec.align        = std::max<u64>(1u, align);
        sec.comdat_group = std::move(comdat);
        if (!sec.comdat_group.empty())
            sec.flags |= k_shf_group;

        raw_sym_t ss;
        ss.binding    = k_stb_local;
        ss.type       = k_stt_section;
        ss.sec_handle = h;
        sec.sec_sym_handle = add_sym(std::move(ss));

        m_secs.push_back(std::move(sec));
        return h;
    }

    u32 get_or_add_ext_sym(const std::string& name) {
        auto it = m_ext_syms.find(name);
        if (it != m_ext_syms.end())
            return it->second;
        // Also check if a module func or global already defines/declares this name!
        for (std::size_t fi = 0u; fi < m_mod.funcs.size(); ++fi) {
            if (m_mod.funcs[fi].name == name) {
                m_ext_syms[name] = m_func_syms[fi];
                return m_func_syms[fi];
            }
        }
        for (std::size_t gi = 0u; gi < m_mod.globals.size(); ++gi) {
            if (m_mod.globals[gi].name == name) {
                m_ext_syms[name] = m_global_syms[gi];
                return m_global_syms[gi];
            }
        }
        raw_sym_t s;
        s.name       = name;
        s.binding    = k_stb_global;
        s.type       = k_stt_notype;
        s.sec_handle = invalid_id;
        u32 h        = add_sym(std::move(s));
        m_ext_syms[name] = h;
        return h;
    }

    // Create or reuse a local 8-byte pointer stub in .data holding ABS64 -> target_sym_handle.
    // Returns byte offset of the stub within m_data_sec.
    u64 get_or_add_dw_stub(u32 target_sym_handle) {
        auto it = m_dw_stubs.find(target_sym_handle);
        if (it != m_dw_stubs.end())
            return it->second;
        raw_section_t& dsec = m_secs[m_data_sec];
        std::size_t    off  = align_up_sz(dsec.data.size(), 8u);
        dsec.data.resize(off + 8u, 0u);
        dsec.align = std::max<u64>(dsec.align, 8u);
        dsec.relas.push_back(raw_rela_t{off, target_sym_handle, abs64_reloc(), 0});
        m_dw_stubs[target_sym_handle] = off;
        return off;
    }

    u32 find_or_add_named_section(const std::string& name, u32 type, u64 flags, u64 align,
                                  const std::string& comdat) {
        if (!comdat.empty())
            return add_section(name, type, flags, align, comdat);
        auto it = m_custom_secs.find(name);
        if (it != m_custom_secs.end()) {
            m_secs[it->second].align = std::max<u64>(m_secs[it->second].align, align);
            return it->second;
        }
        u32 h = add_section(name, type, flags, align);
        m_custom_secs[name] = h;
        return h;
    }

    void emit_globals() {
        for (std::size_t gi = 0u; gi < m_mod.globals.size(); ++gi) {
            const global_t& g    = m_mod.globals[gi];
            u32             symh = m_global_syms[gi];
            if (g.is_declaration)
                continue;

            u64 aln = std::max<u64>(1u, g.align);
            if (g.linkage == linkage_t::common && g.init_bytes.empty() && g.relocs.empty()) {
                m_syms[symh].is_common = true;
                m_syms[symh].value     = aln;
                m_syms[symh].size      = g.byte_size;
                continue;
            }

            bool is_zero_bss = (!g.is_const && g.relocs.empty() && g.section.empty()
                                && std::all_of(g.init_bytes.begin(), g.init_bytes.end(),
                                               [](u8 b) { return b == 0u; }));

            u32 sec_h = invalid_id;
            if (g.tls != tls_model_t::none) {
                if (is_zero_bss) {
                    if (m_tbss_sec == invalid_id) {
                        m_tbss_sec = add_section(".tbss", k_sht_nobits,
                                                 k_shf_alloc | k_shf_write | k_shf_tls, aln);
                    }
                    sec_h = m_tbss_sec;
                } else {
                    if (m_tdata_sec == invalid_id) {
                        m_tdata_sec = add_section(".tdata", k_sht_progbits,
                                                  k_shf_alloc | k_shf_write | k_shf_tls, aln);
                    }
                    sec_h = m_tdata_sec;
                }
            } else if (!g.section.empty()) {
                u64 flags = k_shf_alloc | (g.is_const ? 0u : k_shf_write);
                sec_h     = find_or_add_named_section(g.section, k_sht_progbits, flags, aln, g.comdat);
            } else if (!g.comdat.empty()) {
                if (is_zero_bss) {
                    sec_h = add_section(".bss." + g.name, k_sht_nobits,
                                        k_shf_alloc | k_shf_write, aln, g.comdat);
                } else if (g.is_const && g.relocs.empty()) {
                    sec_h = add_section(".rodata." + g.name, k_sht_progbits,
                                        k_shf_alloc, aln, g.comdat);
                } else {
                    // Put globals with relocs into .data.rel.ro / .data so PIE dynamic loader can relocate!
                    sec_h = add_section((g.is_const ? ".data.rel.ro." : ".data.") + g.name,
                                        k_sht_progbits, k_shf_alloc | k_shf_write, aln, g.comdat);
                }
            } else {
                if (is_zero_bss) {
                    sec_h = m_bss_sec;
                } else if (g.is_const && g.relocs.empty()) {
                    sec_h = m_rodata_sec;
                } else {
                    // Note: const globals containing pointer relocations (e.g. vtables, RTTI) go in writable
                    // .data / .data.rel.ro so PIE/shared linking never hits DT_TEXTREL!
                    sec_h = m_data_sec;
                }
            }

            raw_section_t& sec = m_secs[sec_h];
            sec.align          = std::max<u64>(sec.align, aln);
            u64 off            = 0u;

            if (sec.type == k_sht_nobits) {
                off           = align_up_sz(static_cast<std::size_t>(sec.nobits_sz), static_cast<std::size_t>(aln));
                sec.nobits_sz = off + g.byte_size;
            } else {
                off = align_up_sz(sec.data.size(), static_cast<std::size_t>(aln));
                sec.data.resize(static_cast<std::size_t>(off + g.byte_size), 0u);
                if (!g.init_bytes.empty()) {
                    std::size_t copy_n = std::min<std::size_t>(g.init_bytes.size(), static_cast<std::size_t>(g.byte_size));
                    std::memcpy(sec.data.data() + off, g.init_bytes.data(), copy_n);
                }
                for (const reloc_t& rel : g.relocs) {
                    u32 target_sym = rel.is_func ? m_func_syms[rel.target_id] : m_global_syms[rel.target_id];
                    sec.relas.push_back(raw_rela_t{off + rel.byte_offset, target_sym, abs64_reloc(), rel.addend});
                }
            }

            m_syms[symh].sec_handle = sec_h;
            m_syms[symh].value      = off;
            m_syms[symh].size       = g.byte_size;
        }
    }

    struct placed_func_t {
        std::size_t compiled_idx = 0u;
        u32         func_id      = 0u;
        u32         sec_handle   = 0u;
        u64         code_off     = 0u;
        u64         code_size    = 0u;
    };

    void emit_functions() {
        // Emit non-COMDAT functions in source order, followed by COMDAT functions sorted by
        // (comdat, name) so ELF sections, .rodata constant pools, and .eh_frame are invariant
        // to cross-TU ODR-cache hit order.
        std::vector<std::size_t> order(m_compiled.size());
        for (std::size_t i = 0u; i < m_compiled.size(); ++i)
            order[i] = i;
        std::stable_sort(order.begin(), order.end(), [&](std::size_t a, std::size_t b) {
            const func_t& fa = m_mod.funcs[m_compiled[a].func_id];
            const func_t& fb = m_mod.funcs[m_compiled[b].func_id];
            bool          ca = !fa.comdat.empty();
            bool          cb = !fb.comdat.empty();
            if (ca != cb)
                return !ca;
            if (ca) {
                if (fa.comdat != fb.comdat)
                    return fa.comdat < fb.comdat;
                return fa.name < fb.name;
            }
            return false;
        });

        for (std::size_t ci : order) {
            const compiled_func_t& cf   = m_compiled[ci];
            const func_t&          fn   = m_mod.funcs[cf.func_id];
            u32                    symh = m_func_syms[cf.func_id];

            // Emit function-local rodata constants first.
            std::vector<u64> cp_offs(cf.const_pool.size(), 0u);
            for (std::size_t pi = 0u; pi < cf.const_pool.size(); ++pi) {
                raw_section_t& rsec = m_secs[m_rodata_sec];
                u64            aln  = std::max<u64>(1u, cf.const_pool[pi].align);
                rsec.align          = std::max<u64>(rsec.align, aln);
                u64 off             = align_up_sz(rsec.data.size(), static_cast<std::size_t>(aln));
                rsec.data.resize(static_cast<std::size_t>(off + cf.const_pool[pi].bytes.size()), 0u);
                std::memcpy(rsec.data.data() + off, cf.const_pool[pi].bytes.data(), cf.const_pool[pi].bytes.size());
                cp_offs[pi] = off;
            }

            u32 sec_h = m_text_sec;
            if (!fn.section.empty()) {
                sec_h = find_or_add_named_section(fn.section, k_sht_progbits,
                                                  k_shf_alloc | k_shf_execinstr, 16u, fn.comdat);
            } else if (!fn.comdat.empty()) {
                sec_h = add_section(".text." + fn.name, k_sht_progbits,
                                    k_shf_alloc | k_shf_execinstr, 16u, fn.comdat);
            }

            raw_section_t& tsec = m_secs[sec_h];
            u64            off  = align_up_sz(tsec.data.size(), 16u);
            tsec.data.resize(static_cast<std::size_t>(off + cf.code.size()), 0u);
            if (!cf.code.empty())
                std::memcpy(tsec.data.data() + off, cf.code.data(), cf.code.size());

            for (const obj_reloc_t& r : cf.relocs) {
                u32 target_sym = invalid_id;
                i64 addend     = r.addend;
                switch (r.sym_kind) {
                case sym_ref_kind_t::func:         target_sym = m_func_syms[r.sym_id]; break;
                case sym_ref_kind_t::global:       target_sym = m_global_syms[r.sym_id]; break;
                case sym_ref_kind_t::external_rt:  target_sym = get_or_add_ext_sym(r.ext_name); break;
                case sym_ref_kind_t::local_rodata:
                    target_sym = m_secs[m_rodata_sec].sec_sym_handle;
                    addend += static_cast<i64>(cp_offs[r.sym_id]);
                    break;
                }
                tsec.relas.push_back(raw_rela_t{off + r.offset, target_sym, map_reloc_type(r.kind), addend});
            }

            m_syms[symh].sec_handle = sec_h;
            m_syms[symh].value      = off;
            m_syms[symh].size       = cf.code.size();

            m_placed_funcs.push_back(placed_func_t{ci, cf.func_id, sec_h, off, cf.code.size()});
        }
    }

    void emit_init_array() {
        if (m_mod.global_ctors.empty())
            return;
        u32            sec_h = add_section(".init_array", k_sht_init_array, k_shf_alloc | k_shf_write, 8u);
        raw_section_t& sec   = m_secs[sec_h];
        sec.entsize          = 8u;
        for (u32 cid : m_mod.global_ctors) {
            u64 off = sec.data.size();
            sec.data.resize(static_cast<std::size_t>(off + 8u), 0u);
            sec.relas.push_back(raw_rela_t{off, m_func_syms[cid], abs64_reloc(), 0});
        }
    }

    // Build .gcc_except_table LSDA bytes + relocations for a single function with invokes.
    void emit_func_lsda(const compiled_func_t& cf, u32 lsda_sec_h, u64& out_lsda_off) {
        raw_section_t& lsec = m_secs[lsda_sec_h];
        out_lsda_off        = align_up_sz(lsec.data.size(), 4u);
        lsec.data.resize(static_cast<std::size_t>(out_lsda_off), 0u);

        // Sort call sites by start_off and fill gaps with (lp=0, action=0) so non-invoke calls unwind!
        std::vector<eh_call_site_t> sorted = cf.call_sites;
        std::sort(sorted.begin(), sorted.end(), [](const eh_call_site_t& a, const eh_call_site_t& b) {
            return a.start_off < b.start_off;
        });

        struct flat_cs_t {
            u32 start  = 0u;
            u32 len    = 0u;
            u32 lp     = 0u;
            u32 action = 0u;
        };
        std::vector<flat_cs_t> cs_entries;
        std::vector<u8>        action_table;

        auto append_action_chain = [&](const eh_call_site_t& cs) -> u32 {
            if (cs.catch_globals.empty())
                return 0u; // Cleanup-only (lp != 0, action == 0).

            i64 prev_off = -1;
            if (cs.has_cleanup) {
                prev_off = static_cast<i64>(action_table.size());
                push_sleb128(action_table, 0);
                push_sleb128(action_table, 0);
            }

            // Walk catch_globals from outermost (back) to innermost (front) so the chain starts at innermost!
            for (std::size_t i = cs.catch_globals.size(); i > 0u; --i) {
                u32 g        = cs.catch_globals[i - 1u];
                u32 tf       = eh_typeid_for_global(cf.eh_type_table, g);
                i64 rec_off  = static_cast<i64>(action_table.size());
                push_sleb128(action_table, static_cast<i64>(tf));
                i64 disp_pos = static_cast<i64>(action_table.size());
                i64 disp     = (prev_off < 0) ? 0 : (prev_off - disp_pos);
                push_sleb128(action_table, disp);
                prev_off = rec_off;
            }

            return static_cast<u32>(prev_off + 1);
        };

        u32 cursor = 0u;
        for (const eh_call_site_t& cs : sorted) {
            if (cs.start_off > cursor)
                cs_entries.push_back(flat_cs_t{cursor, cs.start_off - cursor, 0u, 0u});
            u32 act = append_action_chain(cs);
            cs_entries.push_back(flat_cs_t{cs.start_off, cs.length, cs.lpad_off, act});
            cursor = std::max(cursor, cs.start_off + cs.length);
        }
        if (cursor < cf.code.size())
            cs_entries.push_back(flat_cs_t{cursor, static_cast<u32>(cf.code.size()) - cursor, 0u, 0u});

        // Encode call-site table bytes.
        std::vector<u8> cst_bytes;
        for (const flat_cs_t& e : cs_entries) {
            push_uleb128(cst_bytes, e.start);
            push_uleb128(cst_bytes, e.len);
            push_uleb128(cst_bytes, e.lp);
            push_uleb128(cst_bytes, e.action);
        }

        // Encode header + body.
        bool has_types = !cf.eh_type_table.empty();
        std::vector<u8> body;
        body.push_back(0x01u); // Call-site encoding: DW_EH_PE_uleb128
        push_uleb128(body, cst_bytes.size());
        body.insert(body.end(), cst_bytes.begin(), cst_bytes.end());
        body.insert(body.end(), action_table.begin(), action_table.end());

        if (!has_types) {
            lsec.data.push_back(0xffu); // LPStart = omit
            lsec.data.push_back(0xffu); // TType = omit
            lsec.data.insert(lsec.data.end(), body.begin(), body.end());
            return;
        }

        // Compute header size + padding so type table entries are 4-byte aligned.
        u64 ttype_bytes = static_cast<u64>(cf.eh_type_table.size()) * 4u;
        u64 pad         = 0u;
        u64 ttbase_val  = body.size() + ttype_bytes;
        // Iterate twice to converge header size + 4-byte alignment of type table.
        for (int iter = 0; iter < 3; ++iter) {
            u64 hdr_sz = 2u + uleb128_size(ttbase_val);
            u64 tt_pos = out_lsda_off + hdr_sz + body.size();
            pad        = (4u - (tt_pos & 3u)) & 3u;
            ttbase_val = body.size() + pad + ttype_bytes;
        }

        lsec.data.push_back(0xffu); // LPStart = omit
        lsec.data.push_back(0x9bu); // TType = indirect | pcrel | sdata4
        push_uleb128(lsec.data, ttbase_val);
        lsec.data.insert(lsec.data.end(), body.begin(), body.end());
        lsec.data.insert(lsec.data.end(), static_cast<std::size_t>(pad), 0u);

        // Emit type table in reverse order (1-based tfilter N .. 1).
        for (std::size_t i = cf.eh_type_table.size(); i > 0u; --i) {
            u32 gid = cf.eh_type_table[i - 1u];
            u64 pos = lsec.data.size();
            push_u32(lsec.data, 0u);
            if (gid != invalid_id) {
                u64 stub_off = get_or_add_dw_stub(m_global_syms[gid]);
                lsec.relas.push_back(raw_rela_t{pos, m_secs[m_data_sec].sec_sym_handle,
                                                prel32_reloc(), static_cast<i64>(stub_off)});
            }
        }
    }

    void emit_eh_and_lsda() {
        if (m_placed_funcs.empty())
            return;

        u32 eh_sec_h = add_section(".eh_frame", k_sht_progbits, k_shf_alloc, 8u);
        u32 shared_lsda_sec = invalid_id;

        auto emit_cie = [&](u32 personality_sym_handle) -> u64 {
            raw_section_t& eh      = m_secs[eh_sec_h];
            u64            cie_off = eh.data.size();
            push_u32(eh.data, 0u); // length placeholder
            push_u32(eh.data, 0u); // CIE ID = 0
            eh.data.push_back(1u); // version = 1

            bool has_pers = (personality_sym_handle != invalid_id);
            if (has_pers) {
                const char* aug = "zPLR";
                eh.data.insert(eh.data.end(), aug, aug + 5);
            } else {
                const char* aug = "zR";
                eh.data.insert(eh.data.end(), aug, aug + 3);
            }

            push_uleb128(eh.data, m_is_a64 ? 4u : 1u);   // code_alignment_factor
            push_sleb128(eh.data, -8);                   // data_alignment_factor
            push_uleb128(eh.data, m_is_a64 ? 30u : 16u); // return_address_register

            if (has_pers) {
                push_uleb128(eh.data, 7u); // aug_data len: 1 + 4 + 1 + 1
                eh.data.push_back(0x9bu);  // P = indirect | pcrel | sdata4
                u64 p_pos    = eh.data.size();
                u64 stub_off = get_or_add_dw_stub(personality_sym_handle);
                push_u32(eh.data, 0u);
                m_secs[eh_sec_h].relas.push_back(raw_rela_t{p_pos, m_secs[m_data_sec].sec_sym_handle,
                                                            prel32_reloc(), static_cast<i64>(stub_off)});
                eh.data.push_back(0x1bu);  // L = pcrel | sdata4
                eh.data.push_back(0x1bu);  // R = pcrel | sdata4
            } else {
                push_uleb128(eh.data, 1u);
                eh.data.push_back(0x1bu);  // R = pcrel | sdata4
            }

            // Initial CFI instructions.
            if (m_is_a64) {
                eh.data.push_back(0x0cu); // DW_CFA_def_cfa
                push_uleb128(eh.data, 31u); // sp
                push_uleb128(eh.data, 0u);
            } else {
                eh.data.push_back(0x0cu); // DW_CFA_def_cfa
                push_uleb128(eh.data, 7u);  // rsp
                push_uleb128(eh.data, 8u);
                eh.data.push_back(0x80u | 16u); // DW_CFA_offset rip(16), factored=1 (cfa-8)
                push_uleb128(eh.data, 1u);
            }

            while ((eh.data.size() & 7u) != 0u)
                eh.data.push_back(0x00u); // DW_CFA_nop
            patch_u32(eh.data, static_cast<std::size_t>(cie_off),
                      static_cast<u32>(eh.data.size() - cie_off - 4u));
            return cie_off;
        };

        u64                              plain_cie_off = invalid_id;
        std::unordered_map<u32, u64>     pers_cie_offs; // personality_fn_id -> cie_off
        u32                              caf           = m_is_a64 ? 4u : 1u;

        for (const placed_func_t& pf : m_placed_funcs) {
            const compiled_func_t& cf       = m_compiled[pf.compiled_idx];
            const func_t&          fn       = m_mod.funcs[pf.func_id];
            bool                   has_pers = (fn.personality_fn != invalid_id && !cf.call_sites.empty());

            u64 cie_off = 0u;
            if (has_pers) {
                auto it = pers_cie_offs.find(fn.personality_fn);
                if (it == pers_cie_offs.end()) {
                    cie_off = emit_cie(m_func_syms[fn.personality_fn]);
                    pers_cie_offs[fn.personality_fn] = cie_off;
                } else {
                    cie_off = it->second;
                }
            } else {
                if (plain_cie_off == invalid_id)
                    plain_cie_off = emit_cie(invalid_id);
                cie_off = plain_cie_off;
            }

            // Emit LSDA first if this function has invokes.
            u32 lsda_sec_h = invalid_id;
            u64 lsda_off   = 0u;
            if (has_pers) {
                if (!fn.comdat.empty()) {
                    lsda_sec_h = add_section(".gcc_except_table." + fn.name, k_sht_progbits,
                                             k_shf_alloc, 4u, fn.comdat);
                } else {
                    if (shared_lsda_sec == invalid_id)
                        shared_lsda_sec = add_section(".gcc_except_table", k_sht_progbits, k_shf_alloc, 4u);
                    lsda_sec_h = shared_lsda_sec;
                }
                emit_func_lsda(cf, lsda_sec_h, lsda_off);
            }

            // Emit FDE into .eh_frame.
            raw_section_t& eh      = m_secs[eh_sec_h];
            u64            fde_off = eh.data.size();
            push_u32(eh.data, 0u); // length placeholder
            u64 cie_ptr_pos = eh.data.size();
            push_u32(eh.data, static_cast<u32>(cie_ptr_pos - cie_off));

            // pc_begin: PC-relative reloc to function's text section symbol + pf.code_off.
            u64 pc_pos = eh.data.size();
            push_u32(eh.data, 0u);
            eh.relas.push_back(raw_rela_t{pc_pos, m_secs[pf.sec_handle].sec_sym_handle,
                                          prel32_reloc(), static_cast<i64>(pf.code_off)});
            push_u32(eh.data, static_cast<u32>(pf.code_size));

            if (has_pers) {
                push_uleb128(eh.data, 4u); // augmentation length = 4
                u64 l_pos = eh.data.size();
                push_u32(eh.data, 0u);
                eh.relas.push_back(raw_rela_t{l_pos, m_secs[lsda_sec_h].sec_sym_handle,
                                              prel32_reloc(), static_cast<i64>(lsda_off)});
            } else {
                push_uleb128(eh.data, 0u);
            }

            // Emit CFI events.
            u32 cur_pc = 0u;
            for (const cfi_event_t& ev : cf.cfi) {
                if (ev.code_off > cur_pc) {
                    u32 delta = (ev.code_off - cur_pc) / caf;
                    if (delta > 0u) {
                        if (delta < 64u) {
                            eh.data.push_back(static_cast<u8>(0x40u | delta));
                        } else if (delta < 256u) {
                            eh.data.push_back(0x02u);
                            eh.data.push_back(static_cast<u8>(delta));
                        } else if (delta < 65536u) {
                            eh.data.push_back(0x03u);
                            push_u16(eh.data, static_cast<u16>(delta));
                        } else {
                            eh.data.push_back(0x04u);
                            push_u32(eh.data, delta);
                        }
                    }
                    cur_pc = ev.code_off;
                }

                switch (ev.op) {
                case cfi_op_t::def_cfa:
                    eh.data.push_back(0x0cu);
                    push_uleb128(eh.data, ev.reg);
                    push_uleb128(eh.data, static_cast<u64>(ev.offset));
                    break;
                case cfi_op_t::def_cfa_offset:
                    eh.data.push_back(0x0eu);
                    push_uleb128(eh.data, static_cast<u64>(ev.offset));
                    break;
                case cfi_op_t::def_cfa_register:
                    eh.data.push_back(0x0du);
                    push_uleb128(eh.data, ev.reg);
                    break;
                case cfi_op_t::offset_reg: {
                    u64 factored = static_cast<u64>(-ev.offset) / 8u;
                    if (ev.reg < 64u) {
                        eh.data.push_back(static_cast<u8>(0x80u | ev.reg));
                    } else {
                        eh.data.push_back(0x05u); // DW_CFA_offset_extended
                        push_uleb128(eh.data, ev.reg);
                    }
                    push_uleb128(eh.data, factored);
                    break;
                }
                }
            }

            while ((eh.data.size() & 7u) != 0u)
                eh.data.push_back(0x00u);
            patch_u32(eh.data, static_cast<std::size_t>(fde_off),
                      static_cast<u32>(eh.data.size() - fde_off - 4u));
        }
    }

    // Minimal valid DWARF v4 .debug_abbrev + .debug_info + .debug_line when -g is passed.
    void emit_dwarf() {
        u32 abbrev_h = add_section(".debug_abbrev", k_sht_progbits, 0u, 1u);
        u32 info_h   = add_section(".debug_info", k_sht_progbits, 0u, 1u);
        u32 line_h   = add_section(".debug_line", k_sht_progbits, 0u, 1u);

        // Abbrev 1: DW_TAG_compile_unit (0x11), DW_CHILDREN_yes (1)
        //   DW_AT_producer (0x25) DW_FORM_string (0x08)
        //   DW_AT_stmt_list (0x10) DW_FORM_sec_offset (0x17)
        // Abbrev 2: DW_TAG_subprogram (0x2e), DW_CHILDREN_no (0)
        //   DW_AT_name (0x03) DW_FORM_string (0x08)
        //   DW_AT_low_pc (0x11) DW_FORM_addr (0x01)
        //   DW_AT_high_pc (0x12) DW_FORM_data4 (0x06)
        {
            auto& ab = m_secs[abbrev_h].data;
            ab.insert(ab.end(), {1u, 0x11u, 1u, 0x25u, 0x08u, 0x10u, 0x17u, 0u, 0u});
            ab.insert(ab.end(), {2u, 0x2eu, 0u, 0x03u, 0x08u, 0x11u, 0x01u, 0x12u, 0x06u, 0u, 0u});
            ab.push_back(0u);
        }

        // Minimal DWARF v4 .debug_line header.
        {
            auto& ln = m_secs[line_h].data;
            push_u32(ln, 0u);  // unit_length placeholder
            push_u16(ln, 4u);  // version = 4
            push_u32(ln, 0u);  // header_length placeholder
            u64 hdr_start = ln.size();
            ln.push_back(m_is_a64 ? 4u : 1u); // minimum_instruction_length
            ln.push_back(1u);                 // max_ops_per_insn
            ln.push_back(1u);                 // default_is_stmt
            ln.push_back(static_cast<u8>(-5)); // line_base
            ln.push_back(14u);                // line_range
            ln.push_back(13u);                // opcode_base
            const u8 std_lens[12] = {0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1};
            ln.insert(ln.end(), std_lens, std_lens + 12);
            ln.push_back(0u); // include_directories end
            ln.push_back(0u); // file_names end
            patch_u32(ln, 6u, static_cast<u32>(ln.size() - hdr_start));
            // Extended opcode: DW_LNE_end_sequence
            ln.insert(ln.end(), {0u, 1u, 1u});
            patch_u32(ln, 0u, static_cast<u32>(ln.size() - 4u));
        }

        // .debug_info CU + subprogram DIEs.
        {
            auto& di = m_secs[info_h];
            push_u32(di.data, 0u); // unit_length placeholder
            push_u16(di.data, 4u); // DWARF v4
            u64 ab_pos = di.data.size();
            push_u32(di.data, 0u); // debug_abbrev_offset
            di.relas.push_back(raw_rela_t{ab_pos, m_secs[abbrev_h].sec_sym_handle,
                                          m_is_a64 ? 258u : 10u, 0}); // ABS32 / R_X86_64_32
            di.data.push_back(8u); // address_size = 8

            di.data.push_back(1u); // Abbrev 1 (CU)
            const char* prod = "sheaf 0.0.1";
            di.data.insert(di.data.end(), prod, prod + std::strlen(prod) + 1u);
            u64 sl_pos = di.data.size();
            push_u32(di.data, 0u);
            di.relas.push_back(raw_rela_t{sl_pos, m_secs[line_h].sec_sym_handle,
                                          m_is_a64 ? 258u : 10u, 0});

            for (const placed_func_t& pf : m_placed_funcs) {
                const func_t& fn = m_mod.funcs[pf.func_id];
                di.data.push_back(2u); // Abbrev 2 (subprogram)
                di.data.insert(di.data.end(), fn.name.begin(), fn.name.end());
                di.data.push_back('\0');
                u64 lpc_pos = di.data.size();
                push_u64(di.data, 0u);
                di.relas.push_back(raw_rela_t{lpc_pos, m_secs[pf.sec_handle].sec_sym_handle,
                                              abs64_reloc(), static_cast<i64>(pf.code_off)});
                push_u32(di.data, static_cast<u32>(pf.code_size));
            }
            di.data.push_back(0u); // End of CU children
            patch_u32(di.data, 0u, static_cast<u32>(di.data.size() - 4u));
        }
    }

    std::vector<u8> serialize() {
        // 1. Create SHT_GROUP sections for every unique non-empty COMDAT group name.
        std::map<std::string, std::vector<u32>> comdat_members;
        for (u32 si = 0u; si < m_secs.size(); ++si) {
            if (!m_secs[si].comdat_group.empty())
                comdat_members[m_secs[si].comdat_group].push_back(si);
        }

        // Map symbol name -> symbol handle for COMDAT group signatures.
        std::unordered_map<std::string, u32> name_to_sym;
        for (u32 h = 0u; h < m_syms.size(); ++h) {
            if (!m_syms[h].name.empty() && name_to_sym.find(m_syms[h].name) == name_to_sym.end())
                name_to_sym[m_syms[h].name] = h;
        }

        struct group_info_t {
            std::string      sig_name;
            u32              sig_sym_handle = invalid_id;
            std::vector<u32> member_sec_handles;
            u32              group_shndx = 0u;
        };
        std::vector<group_info_t> groups;
        for (auto& [gname, members] : comdat_members) {
            group_info_t gi;
            gi.sig_name           = gname;
            gi.member_sec_handles = std::move(members);
            auto it               = name_to_sym.find(gname);
            if (it != name_to_sym.end()) {
                gi.sig_sym_handle = it->second;
            } else {
                raw_sym_t ss;
                ss.name       = gname;
                ss.binding    = k_stb_weak;
                ss.type       = k_stt_notype;
                ss.sec_handle = gi.member_sec_handles[0];
                gi.sig_sym_handle = add_sym(std::move(ss));
            }
            groups.push_back(std::move(gi));
        }

        // 2. Assign final ELF section indices:
        //    0 = SHT_NULL
        //    1..G = SHT_GROUP sections (must precede member sections per ELF spec!)
        //    then emitted user sections + their .rela.* sections
        //    then .symtab, .strtab, .shstrtab
        u32 next_shndx = 1u;
        for (group_info_t& gi : groups)
            gi.group_shndx = next_shndx++;

        std::vector<u32> active_secs;
        for (u32 si = 0u; si < m_secs.size(); ++si) {
            const raw_section_t& sec = m_secs[si];
            bool                 empty_shared = (sec.comdat_group.empty() && sec.data.empty()
                                                 && sec.nobits_sz == 0u && sec.relas.empty()
                                                 && sec.name != ".text" && sec.name != ".note.GNU-stack");
            if (empty_shared)
                continue;
            active_secs.push_back(si);
        }
        std::stable_sort(active_secs.begin(), active_secs.end(), [&](u32 a, u32 b) {
            const raw_section_t& sa = m_secs[a];
            const raw_section_t& sb = m_secs[b];
            bool                 ca = !sa.comdat_group.empty();
            bool                 cb = !sb.comdat_group.empty();
            if (ca != cb)
                return !ca;
            if (ca) {
                if (sa.comdat_group != sb.comdat_group)
                    return sa.comdat_group < sb.comdat_group;
                return sa.name < sb.name;
            }
            return false;
        });
        for (u32 si : active_secs)
            m_secs[si].final_shndx = next_shndx++;

        for (u32 si : active_secs) {
            if (!m_secs[si].relas.empty())
                m_secs[si].rela_shndx = next_shndx++;
        }

        u32 symtab_shndx   = next_shndx++;
        u32 strtab_shndx   = next_shndx++;
        u32 shstrtab_shndx = next_shndx++;

        // 3. Build .strtab and sorted .symtab (all STB_LOCAL before STB_GLOBAL/STB_WEAK).
        std::vector<u8> strtab(1u, 0u);
        auto            add_str = [&](const std::string& s) -> u32 {
            if (s.empty()) return 0u;
            u32 off = static_cast<u32>(strtab.size());
            strtab.insert(strtab.end(), s.begin(), s.end());
            strtab.push_back('\0');
            return off;
        };

        // Mark all defined, relocated, or COMDAT-signature symbols so unreferenced declarations are omitted.
        std::vector<u8> sym_used(m_syms.size(), 0u);
        for (u32 h = 0u; h < m_syms.size(); ++h) {
            const raw_sym_t& s = m_syms[h];
            if (s.sec_handle != invalid_id || s.is_common)
                sym_used[h] = 1u;
        }
        for (u32 si : active_secs) {
            for (const raw_rela_t& r : m_secs[si].relas) {
                if (r.sym_handle < sym_used.size())
                    sym_used[r.sym_handle] = 1u;
            }
        }
        for (const group_info_t& gi : groups) {
            if (gi.sig_sym_handle < sym_used.size())
                sym_used[gi.sig_sym_handle] = 1u;
        }

        std::vector<u32> local_handles;
        std::vector<u32> global_handles;
        for (u32 h = 0u; h < m_syms.size(); ++h) {
            if (!sym_used[h])
                continue;
            const raw_sym_t& s = m_syms[h];
            // Skip section symbols of omitted empty shared sections.
            if (s.type == k_stt_section && s.sec_handle != invalid_id
                && m_secs[s.sec_handle].final_shndx == 0u) {
                continue;
            }
            if (s.binding == k_stb_local) local_handles.push_back(h);
            else                          global_handles.push_back(h);
        }

        std::vector<u32>         handle_to_symidx(m_syms.size(), 0u);
        std::vector<elf64_sym_t> elf_syms;
        elf_syms.push_back(elf64_sym_t{}); // index 0: STN_UNDEF

        auto push_sym = [&](u32 h) {
            const raw_sym_t& s = m_syms[h];
            elf64_sym_t      es{};
            es.st_name  = add_str(s.name);
            es.st_info  = static_cast<u8>((s.binding << 4) | (s.type & 0xfu));
            es.st_other = s.visibility;
            if (s.is_common)
                es.st_shndx = k_shn_common;
            else if (s.sec_handle == invalid_id)
                es.st_shndx = k_shn_undef;
            else
                es.st_shndx = static_cast<u16>(m_secs[s.sec_handle].final_shndx);
            es.st_value         = s.value;
            es.st_size          = s.size;
            handle_to_symidx[h] = static_cast<u32>(elf_syms.size());
            elf_syms.push_back(es);
        };

        std::stable_sort(local_handles.begin(), local_handles.end(), [&](u32 a, u32 b) {
            const raw_sym_t& sa = m_syms[a];
            const raw_sym_t& sb = m_syms[b];
            bool             xa = (sa.type == k_stt_section);
            bool             xb = (sb.type == k_stt_section);
            if (xa != xb)
                return xa;
            if (xa)
                return m_secs[sa.sec_handle].final_shndx < m_secs[sb.sec_handle].final_shndx;
            return sa.name < sb.name;
        });
        std::stable_sort(global_handles.begin(), global_handles.end(), [&](u32 a, u32 b) {
            return m_syms[a].name < m_syms[b].name;
        });

        for (u32 h : local_handles)  push_sym(h);
        u32 first_global_idx = static_cast<u32>(elf_syms.size());
        for (u32 h : global_handles) push_sym(h);

        // 4. Build .shstrtab and final section header + payload lists.
        std::vector<u8> shstrtab(1u, 0u);
        auto            add_shstr = [&](const std::string& s) -> u32 {
            if (s.empty()) return 0u;
            u32 off = static_cast<u32>(shstrtab.size());
            shstrtab.insert(shstrtab.end(), s.begin(), s.end());
            shstrtab.push_back('\0');
            return off;
        };

        struct out_sec_t {
            elf64_shdr_t    hdr{};
            std::vector<u8> bytes;
        };
        std::vector<out_sec_t> out_secs(shstrtab_shndx + 1u);

        // Section 0: SHT_NULL (already zeroed).
        // Group sections (share one ".group" string in .shstrtab).
        const u32 group_sh_name = groups.empty() ? 0u : add_shstr(".group");
        for (const group_info_t& gi : groups) {
            out_sec_t& os     = out_secs[gi.group_shndx];
            os.hdr.sh_name    = group_sh_name;
            os.hdr.sh_type    = k_sht_group;
            os.hdr.sh_link    = symtab_shndx;
            os.hdr.sh_info    = handle_to_symidx[gi.sig_sym_handle];
            os.hdr.sh_addralign = 4u;
            os.hdr.sh_entsize = 4u;
            push_u32(os.bytes, k_grp_comdat);
            for (u32 mh : gi.member_sec_handles) {
                push_u32(os.bytes, m_secs[mh].final_shndx);
                if (m_secs[mh].rela_shndx != 0u)
                    push_u32(os.bytes, m_secs[mh].rela_shndx);
            }
            os.hdr.sh_size = os.bytes.size();
        }

        // User sections + relocation (.rela.*) sections: emit ".rela" + name once and tail-share name at off + 5!
        for (u32 si : active_secs) {
            const raw_section_t& sec = m_secs[si];
            out_sec_t&           os  = out_secs[sec.final_shndx];
            if (sec.rela_shndx != 0u) {
                u32 rela_name_off               = add_shstr(".rela" + sec.name);
                out_secs[sec.rela_shndx].hdr.sh_name = rela_name_off;
                os.hdr.sh_name                  = rela_name_off + 5u;
            } else {
                os.hdr.sh_name = add_shstr(sec.name);
            }
            os.hdr.sh_type      = sec.type;
            os.hdr.sh_flags     = sec.flags;
            os.hdr.sh_addralign = sec.align;
            os.hdr.sh_entsize   = sec.entsize;
            if (sec.type == k_sht_nobits) {
                os.hdr.sh_size = sec.nobits_sz;
            } else {
                os.bytes       = sec.data;
                os.hdr.sh_size = os.bytes.size();
            }
        }

        for (u32 si : active_secs) {
            const raw_section_t& sec = m_secs[si];
            if (sec.rela_shndx == 0u)
                continue;
            out_sec_t& os       = out_secs[sec.rela_shndx];
            os.hdr.sh_type      = k_sht_rela;
            os.hdr.sh_flags     = k_shf_info_link | (sec.comdat_group.empty() ? 0u : k_shf_group);
            os.hdr.sh_link      = symtab_shndx;
            os.hdr.sh_info      = sec.final_shndx;
            os.hdr.sh_addralign = 8u;
            os.hdr.sh_entsize   = sizeof(elf64_rela_t);
            os.bytes.reserve(sec.relas.size() * sizeof(elf64_rela_t));
            for (const raw_rela_t& r : sec.relas) {
                elf64_rela_t er{};
                er.r_offset = r.offset;
                er.r_info   = (static_cast<u64>(handle_to_symidx[r.sym_handle]) << 32) | r.r_type;
                er.r_addend = r.addend;
                const u8* p = reinterpret_cast<const u8*>(&er);
                os.bytes.insert(os.bytes.end(), p, p + sizeof(er));
            }
            os.hdr.sh_size = os.bytes.size();
        }

        // .symtab
        {
            out_sec_t& os       = out_secs[symtab_shndx];
            os.hdr.sh_name      = add_shstr(".symtab");
            os.hdr.sh_type      = k_sht_symtab;
            os.hdr.sh_link      = strtab_shndx;
            os.hdr.sh_info      = first_global_idx;
            os.hdr.sh_addralign = 8u;
            os.hdr.sh_entsize   = sizeof(elf64_sym_t);
            os.bytes.resize(elf_syms.size() * sizeof(elf64_sym_t));
            std::memcpy(os.bytes.data(), elf_syms.data(), os.bytes.size());
            os.hdr.sh_size = os.bytes.size();
        }

        // .strtab
        {
            out_sec_t& os       = out_secs[strtab_shndx];
            os.hdr.sh_name      = add_shstr(".strtab");
            os.hdr.sh_type      = k_sht_strtab;
            os.hdr.sh_addralign = 1u;
            os.bytes            = std::move(strtab);
            os.hdr.sh_size      = os.bytes.size();
        }

        // .shstrtab
        {
            out_sec_t& os       = out_secs[shstrtab_shndx];
            os.hdr.sh_name      = add_shstr(".shstrtab");
            os.hdr.sh_type      = k_sht_strtab;
            os.hdr.sh_addralign = 1u;
            os.bytes            = std::move(shstrtab);
            os.hdr.sh_size      = os.bytes.size();
        }

        // 5. Assemble final ELF64 file image.
        std::vector<u8> file(sizeof(elf64_ehdr_t), 0u);
        for (std::size_t i = 1u; i < out_secs.size(); ++i) {
            out_sec_t& os = out_secs[i];
            if (os.hdr.sh_type == k_sht_nobits) {
                os.hdr.sh_offset = file.size();
                continue;
            }
            std::size_t off = align_up_sz(file.size(), static_cast<std::size_t>(std::max<u64>(1u, os.hdr.sh_addralign)));
            file.resize(off, 0u);
            os.hdr.sh_offset = off;
            file.insert(file.end(), os.bytes.begin(), os.bytes.end());
        }

        std::size_t shoff = align_up_sz(file.size(), 8u);
        file.resize(shoff, 0u);
        for (const out_sec_t& os : out_secs) {
            const u8* p = reinterpret_cast<const u8*>(&os.hdr);
            file.insert(file.end(), p, p + sizeof(os.hdr));
        }

        elf64_ehdr_t ehdr{};
        ehdr.e_ident[0]  = 0x7fu;
        ehdr.e_ident[1]  = 'E';
        ehdr.e_ident[2]  = 'L';
        ehdr.e_ident[3]  = 'F';
        ehdr.e_ident[4]  = 2u; // ELFCLASS64
        ehdr.e_ident[5]  = 1u; // ELFDATA2LSB
        ehdr.e_ident[6]  = 1u; // EV_CURRENT
        ehdr.e_type      = k_et_rel;
        ehdr.e_machine   = m_is_a64 ? k_em_aarch64 : k_em_x86_64;
        ehdr.e_version   = 1u;
        ehdr.e_shoff     = shoff;
        ehdr.e_ehsize    = sizeof(elf64_ehdr_t);
        ehdr.e_shentsize = sizeof(elf64_shdr_t);
        ehdr.e_shnum     = static_cast<u16>(out_secs.size());
        ehdr.e_shstrndx  = static_cast<u16>(shstrtab_shndx);
        std::memcpy(file.data(), &ehdr, sizeof(ehdr));

        return file;
    }

    const module_t&                      m_mod;
    const std::vector<compiled_func_t>&  m_compiled;
    bool                                 m_emit_debug = false;
    bool                                 m_is_a64     = true;

    std::vector<raw_section_t>           m_secs;
    std::vector<raw_sym_t>               m_syms;
    u32                                  m_text_sec   = 0u;
    u32                                  m_rodata_sec = 0u;
    u32                                  m_data_sec   = 0u;
    u32                                  m_bss_sec    = 0u;
    u32                                  m_tdata_sec  = invalid_id;
    u32                                  m_tbss_sec   = invalid_id;

    std::vector<u32>                     m_global_syms;
    std::vector<u32>                     m_func_syms;
    std::unordered_map<std::string, u32> m_ext_syms;
    std::unordered_map<std::string, u32> m_custom_secs;
    std::unordered_map<u32, u64>         m_dw_stubs;
    std::vector<placed_func_t>           m_placed_funcs;
};

} // namespace

std::vector<u8> emit_elf_object(const module_t&                     mod,
                                const std::vector<compiled_func_t>& compiled,
                                bool                                emit_debug_info) {
    elf_builder_t builder(mod, compiled, emit_debug_info);

    return builder.build();
}

} // namespace xf::backend::detail
