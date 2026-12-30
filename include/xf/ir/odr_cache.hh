#pragma once

#include <atomic>
#include <memory>
#include <shared_mutex>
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

// Heap-allocated, thread-independent instruction & function snapshots (never touching thread-local slab_pool_t).
struct odr_inst_t {
    u32                         id         = invalid_id;
    op_t                        op         = op_t::unreachable;
    val_ty_t                    ty         = val_ty_t::void_ty;
    u16                         flags      = 0u;
    u32                         align      = 0u;
    u32                         block_id   = invalid_id;
    mem_order_t                 order      = mem_order_t::seq_cst;
    rmw_op_t                    rmw        = rmw_op_t::add;
    std::vector<u32>            ops;
    u64                         imm_u64    = 0u;
    double                      imm_f64    = 0.0;
    u32                         target_id  = invalid_id;
    u32                         bb_true    = invalid_id;
    u32                         bb_false   = invalid_id;
    u32                         sig_id     = invalid_id;
    std::vector<phi_incoming_t> phi_in;
    std::vector<switch_case_t>  cases;
    std::vector<u32>            catch_globals;
    bool                        lp_cleanup = false;
};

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
    std::string             name;
    linkage_t               linkage        = linkage_t::external;
    visibility_t            visibility     = visibility_t::default_vis;
    std::string             comdat;
    std::string             section;
    bool                    is_declaration = false;
    bool                    dso_local      = true;
    u32                     personality_fn = invalid_id;
    odr_abi_sig_t           sig;
    std::vector<block_t>    blocks;
    std::vector<odr_inst_t> insts;
};

struct odr_func_ref_t {
    std::string   name;
    odr_abi_sig_t sig;
    bool          was_odr_def = false;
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
};

class odr_cache_t {
public:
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

    // Persistent binary shard I/O for cross-invocation ODR sharing (`--odr-cache-dir`).
    std::size_t load_file(const std::string& path);
    bool        save_file(const std::string& path) const;

    odr_stats_t stats() const noexcept;

private:
    static std::string make_sym_key(std::string_view sym, u64 lookup_digest, u64 dialect_flags);

    mutable std::shared_mutex                                             m_mu;
    std::unordered_map<odr_key_t, std::shared_ptr<const odr_entry_t>, odr_key_hash_t> m_entries;
    std::unordered_map<std::string, std::shared_ptr<const odr_entry_t>>               m_by_sym;
    std::atomic<u64>                                                      m_sema_skips{0u};
    std::atomic<u64>                                                      m_ir_hits{0u};
    std::atomic<u64>                                                      m_ir_misses{0u};
    std::atomic<u64>                                                      m_published{0u};
};

// Deterministic symbol-resolved dump of a function (used by XF_VERIFY_MEMO to cross-check
// cached ODR IR against fresh per-TU lowering).
std::string canonical_func_dump(const func_t& fn, const module_t& mod);
std::string canonical_entry_dump(const odr_entry_t& ent);

} // namespace xf::ir
