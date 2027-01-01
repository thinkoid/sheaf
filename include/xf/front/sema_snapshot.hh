#pragma once

#include <array>
#include <atomic>
#include <cstddef>
#include <memory>
#include <mutex>
#include <span>
#include <utility>
#include <vector>

#include "xf/front/ast.hh"
#include "xf/front/sema.hh"
#include "xf/lex/token.hh"
#include "xf/support/interner.hh"
#include "xf/support/types.hh"

namespace xf {

struct shared_tmpl_arg_t {
    tmpl_arg_kind_t kind        = tmpl_arg_kind_t::type_arg;
    bool            is_unsigned = false;
    type_t*         type        = nullptr;
    union {
        i64              ival;
        template_decl_t* tmpl;
    };
    shared_tmpl_arg_t() noexcept : ival(0) {}
};

struct shared_concept_entry_t {
    u64                    key       = 0;
    const template_decl_t* concept_d = nullptr;
    u8                     argc      = 0;
    bool                   satisfied = false;
    shared_tmpl_arg_t      args[4]{};
};

struct shared_alias_entry_t {
    u64                    key      = 0;
    const template_decl_t* tmpl     = nullptr;
    type_t*                res_type = nullptr;
    u8                     argc     = 0;
    shared_tmpl_arg_t      args[4]{};
};

struct shared_tmpl_cache_t {
    static constexpr std::size_t num_shards = 16u;
    struct shard_t {
        std::mutex                          mu;
        std::vector<shared_concept_entry_t> concepts;
        std::vector<shared_alias_entry_t>   aliases;
    };
    std::array<shard_t, num_shards> shards;
    std::atomic<u64>                concept_hits{0u};
    std::atomic<u64>                alias_hits{0u};
};

struct sema_snapshot_t {
    u64                                                      prefix_key       = 0;
    std::size_t                                              prefix_tok_count = 0;
    bool                                                     char_is_signed   = false;
    bool                                                     cpp_mode         = true;
    std::vector<token_t>                                     prefix_toks;
    interner_image_t                                         interner_img;
    std::unique_ptr<tu_t>                                    tu;
    u32                                                      decl_seq         = 1u;
    std::vector<u64>                                         known_tmpl_bits;
    std::vector<u64>                                         known_ns_decl_bits;
    std::vector<u64>                                         known_type_bits;
    std::vector<std::pair<sym_id_t, decl_t*>>                file_ord_decls;
    std::vector<std::pair<sym_id_t, decl_t*>>                file_tag_decls;
    std::vector<std::pair<const decl_t*, sema_t::decl_requires_t>> decl_requires;
    std::vector<std::pair<const record_decl_t*, std::vector<std::pair<sym_id_t, ns_decl_t*>>>> friend_tmpl_funcs;
    std::vector<std::pair<const record_decl_t*, std::vector<std::pair<sym_id_t, access_t>>>>   using_field_access;
    std::vector<std::pair<const void*, u32>>                 scoped_anon_next;
    std::vector<decl_t*>                                     pending_lazy_methods;
    std::vector<sema_t::pending_func_tmpl_t>                 pending_func_tmpls;
    std::vector<const record_decl_t*>                        extern_tmpl_records;
    std::vector<const decl_t*>                               extern_tmpl_funcs;
    std::vector<tu_t::extern_tmpl_decl_t>                    extern_tmpl_decls;
    std::vector<ns_decl_t*>                                  all_namespaces;
    std::vector<std::pair<u32, inst_cache_entry_t>>          saved_inst_cache;
    std::vector<std::pair<u32, concept_cache_entry_t>>       saved_concept_cache;
    mutable shared_tmpl_cache_t                              shared_tmpl_cache;
    bool                                                     valid            = false;

    sema_snapshot_t() = default;
    ~sema_snapshot_t();
    sema_snapshot_t(const sema_snapshot_t&)            = delete;
    sema_snapshot_t& operator=(const sema_snapshot_t&) = delete;
};

void link_snapshot_brackets(std::span<token_t> toks) noexcept;

// Build a read-only frozen Sema snapshot from a clean leading token prefix `[0, prefix_end)`.
// Returns nullptr if parsing fails or produces diagnostics.
std::shared_ptr<const sema_snapshot_t> build_sema_snapshot(
    u64                         prefix_key,
    std::span<const token_t>    prefix_toks_in,
    const interner_t&           src_interner,
    const interner_base_view_t* xfi_base,
    bool                        char_is_signed,
    bool                        cpp_mode);

} // namespace xf
