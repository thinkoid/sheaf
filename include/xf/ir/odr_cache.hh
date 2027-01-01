#pragma once

#include <array>
#include <atomic>
#include <memory>
#include <mutex>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "xf/ir/ir.hh"
#include "xf/support/types.hh"

namespace xf::ir {

struct odr_key_t {
    u64         template_def_hash     = 0u;
    std::string canonical_sym;
    u64         visible_lookup_digest = 0u;
    u64         dialect_flags         = 0u;

    bool operator==(const odr_key_t& o) const noexcept = default;
};

struct odr_key_hash_t {
    std::size_t operator()(const odr_key_t& k) const noexcept;
};

// Heap-allocated, thread-independent function snapshots (inst_t is trivially copyable and slab-free).
struct odr_abi_arg_t {
    abi_kind_t            kind      = abi_kind_t::ignore;
    val_ty_t              direct_ty = val_ty_t::void_ty;
    std::vector<val_ty_t> coerce_tys;
    u32                   size      = 0u;
    u32                   align     = 1u;
    bool                  zext      = false;
    bool                  sext      = false;
};

struct odr_abi_sig_t {
    odr_abi_arg_t              ret;
    std::vector<odr_abi_arg_t> params;
    bool                       is_variadic  = false;
    u32                        fixed_params = 0u;
};

struct odr_func_t {
    std::string                 name;
    linkage_t                   linkage        = linkage_t::external;
    visibility_t                visibility     = visibility_t::default_vis;
    std::string                 comdat;
    std::string                 section;
    bool                        is_declaration = false;
    bool                        dso_local      = true;
    bool                        is_nounwind    = false;
    u32                         personality_fn = invalid_id;
    odr_abi_sig_t               sig;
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
    std::span<const phi_incoming_t> phi_in(const inst_t& ins) const noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<const phi_incoming_t>(phi_pool.data() + ins.extra_off(), ins.extra_len);
    }
    std::span<const switch_case_t> switch_cases(const inst_t& ins) const noexcept {
        if (ins.extra_len == 0u)
            return {};
        return std::span<const switch_case_t>(switch_pool.data() + ins.extra_off(), ins.extra_len);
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
};

struct odr_func_ref_t {
    std::string   name;
    odr_abi_sig_t sig;
    bool          was_odr_def = false;
    bool          is_nounwind = false;
};

struct odr_global_ref_t {
    std::string  name;
    bool         is_const   = false;
    u64          byte_size  = 0u;
    u32          align      = 1u;
    visibility_t visibility = visibility_t::default_vis;
};

// Module-independent, verified IR snapshot of one LinkOnceOdr / WeakOdr function.
// All func_id / global_id / sig_id fields inside `func` index into `ref_funcs`,
// `ref_globals`, and `ref_sigs` respectively.
struct odr_entry_t {
    odr_key_t                     key;
    odr_func_t                    func;
    std::vector<odr_func_ref_t>   ref_funcs;
    std::vector<odr_global_ref_t> ref_globals;
    std::vector<odr_abi_sig_t>    ref_sigs;
};

abi_sig_t odr_to_abi_sig(const odr_abi_sig_t& s);
func_t    odr_to_func(const odr_func_t& f, u32 fid);

struct odr_stats_t {
    u64 entries     = 0u;
    u64 sema_skips  = 0u;
    u64 ir_hits     = 0u;
    u64 ir_misses   = 0u;
    u64 published   = 0u;
    u64 cg_entries  = 0u;
    u64 cg_hits     = 0u;
    u64 cg_misses   = 0u;
};

struct odr_compiled_key_t {
    std::string canonical_sym;
    u64         ir_hash_lo    = 0u;
    u64         ir_hash_hi    = 0u;
    u32         codegen_flags = 0u; // (arch << 0) | (opt_level << 8) | (pic << 16) | (emit_asm << 17)

    bool operator==(const odr_compiled_key_t& o) const noexcept = default;
};

struct odr_compiled_key_hash_t {
    std::size_t operator()(const odr_compiled_key_t& k) const noexcept;
};

struct odr_compiled_reloc_t {
    u64         offset   = 0u;
    u8          kind     = 0u;
    u8          sym_kind = 0u;
    u32         sym_id   = 0u;
    std::string ext_name;
    i64         addend   = 0;
};

struct odr_compiled_cfi_t {
    u32 code_off = 0u;
    u8  op       = 0u;
    u32 reg      = 0u;
    i32 offset   = 0;
};

struct odr_compiled_eh_site_t {
    u32              start_off   = 0u;
    u32              length      = 0u;
    u32              lpad_off    = 0u;
    bool             has_cleanup = false;
    std::vector<u32> catch_globals;
};

struct odr_compiled_rodata_t {
    u32             align = 8u;
    std::vector<u8> bytes;
};

// Module-independent compiled machine-code snapshot of one LinkOnceOdr / WeakOdr function.
struct odr_compiled_entry_t {
    odr_compiled_key_t                  key;
    std::vector<u8>                     code;
    std::vector<odr_compiled_reloc_t>   relocs;
    std::vector<odr_compiled_cfi_t>     cfi;
    std::vector<odr_compiled_eh_site_t> call_sites;
    std::vector<u32>                    eh_type_table;
    std::vector<odr_compiled_rodata_t>  const_pool;
    std::string                         asm_text;
    std::vector<odr_func_ref_t>         ref_funcs;
    std::vector<odr_global_ref_t>       ref_globals;
};

class odr_cache_t {
public:
    bool empty() const noexcept { return m_published.load(std::memory_order_relaxed) == 0u && m_loaded.load(std::memory_order_relaxed) == 0u; }
    bool compiled_empty() const noexcept { return m_cg_published.load(std::memory_order_relaxed) == 0u; }

    bool contains(u64 def_hash, std::string_view canonical_sym,
                  u64 lookup_digest, u64 dialect_flags) const;

    std::shared_ptr<const odr_entry_t> lookup(const odr_key_t& key) const;

    // Transitive lookup for LinkOnceOdr callees referenced by an already-matched cached function.
    std::shared_ptr<const odr_entry_t> lookup_by_sym(std::string_view canonical_sym,
                                                     u64              lookup_digest,
                                                     u64              dialect_flags) const;

    // Publish all transitively self-contained verified LinkOnceOdr/WeakOdr functions from `mod`.
    void publish_from_module(const module_t&                            mod,
                             const std::unordered_map<u32, odr_key_t>&  cand_keys);

    void record_sema_skip() noexcept { m_sema_skips.fetch_add(1u, std::memory_order_relaxed); }
    void record_ir_hit() noexcept { m_ir_hits.fetch_add(1u, std::memory_order_relaxed); }
    void record_ir_miss() noexcept { m_ir_misses.fetch_add(1u, std::memory_order_relaxed); }
    void record_cg_hit() noexcept { m_cg_hits.fetch_add(1u, std::memory_order_relaxed); }
    void record_cg_miss() noexcept { m_cg_misses.fetch_add(1u, std::memory_order_relaxed); }

    std::shared_ptr<const odr_compiled_entry_t> lookup_compiled(const odr_compiled_key_t& key) const;
    void                                        publish_compiled(std::vector<std::shared_ptr<odr_compiled_entry_t>>&& entries);

    // Persistent binary shard I/O for cross-invocation ODR sharing (`--odr-cache-dir`).
    std::size_t load_file(const std::string& path);
    bool        save_file(const std::string& path) const;

    odr_stats_t stats() const noexcept;

private:
    static constexpr std::size_t k_num_shards = 64u;

    struct alignas(64) entry_shard_t {
        struct slot_t {
            u64                                hash = 0u;
            std::shared_ptr<const odr_entry_t> ent;
        };
        mutable std::mutex  mu;
        std::vector<slot_t> slots;
        std::size_t         count = 0u;

        bool        contains_view(u64 h, u64 def_hash, std::string_view sym, u64 lookup_digest, u64 dialect_flags) const noexcept;
        std::shared_ptr<const odr_entry_t> find_key(u64 h, const odr_key_t& k) const;
        bool        insert_entry(u64 h, const std::shared_ptr<const odr_entry_t>& ent);
    };

    struct alignas(64) sym_shard_t {
        struct slot_t {
            u64                                hash = 0u;
            std::shared_ptr<const odr_entry_t> ent;
        };
        mutable std::mutex  mu;
        std::vector<slot_t> slots;
        std::size_t         count = 0u;

        bool        contains_sym(u64 h, std::string_view sym, u64 lookup_digest, u64 dialect_flags) const noexcept;
        std::shared_ptr<const odr_entry_t> find_sym(u64 h, std::string_view sym, u64 lookup_digest, u64 dialect_flags) const;
        void        insert_sym(u64 h, std::shared_ptr<const odr_entry_t> ent);
    };

    struct alignas(64) cg_shard_t {
        mutable std::mutex mu;
        std::unordered_map<odr_compiled_key_t, std::shared_ptr<const odr_compiled_entry_t>,
                           odr_compiled_key_hash_t>
            compiled;
    };

    static std::size_t shard_of_hash(std::size_t h) noexcept { return (h ^ (h >> 16)) & (k_num_shards - 1u); }

    std::array<entry_shard_t, k_num_shards> m_entry_shards;
    std::array<sym_shard_t, k_num_shards>   m_sym_shards;
    std::array<cg_shard_t, k_num_shards>    m_cg_shards;
    std::atomic<u64>                        m_sema_skips{0u};
    std::atomic<u64>                        m_ir_hits{0u};
    std::atomic<u64>                        m_ir_misses{0u};
    std::atomic<u64>                        m_published{0u};
    std::atomic<u64>                        m_loaded{0u};
    std::atomic<u64>                        m_cg_published{0u};
    std::atomic<u64>                        m_cg_hits{0u};
    std::atomic<u64>                        m_cg_misses{0u};
};

// Deterministic symbol-resolved dump of a function (used by XF_VERIFY_MEMO to cross-check
// cached ODR IR against fresh per-TU lowering).
std::string canonical_func_dump(const func_t& fn, const module_t& mod);
std::string canonical_entry_dump(const odr_entry_t& ent);

} // namespace xf::ir
