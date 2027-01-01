#pragma once

#include <atomic>
#include <deque>
#include <memory>
#include <mutex>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "xf/lex/token.hh"
#include "xf/lex/token_image.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/pod_vec.hh"
#include "xf/support/small_vec.hh"
#include "xf/support/source_map.hh"
#include "xf/support/types.hh"

namespace xf {

struct macro_def_t {
    sym_id_t              name               = sym_invalid;
    bool                  is_func_like       = false;
    bool                  is_variadic        = false;
    bool                  is_builtin         = false;
    bool                  has_hash_hash      = false;
    bool                  has_pragma_op      = false;
    bool                  body_all_non_ident = true;
    sym_id_t              va_param           = sym_invalid;
    std::vector<sym_id_t> params;
    std::vector<token_t>  body;
};

struct shared_pp_cache_t {
    struct disk_resolve_t {
        bool        found      = false;
        std::string path;
        std::string dir;
        int         search_idx = -1;
    };

    struct macro_delta_t {
        bool        is_undef = false;
        sym_id_t    name     = sym_invalid;
        macro_def_t def;
    };

    struct prefix_cand_t {
        std::size_t end_tok    = 0u;
        u64         key_hash   = 0u;
        u64         chain_hash = 0u;
    };

    struct xfi_replay_t {
        u64                        state_hash            = 0u;
        sym_id_t                   header_sym            = sym_invalid;
        std::string                disk_path;
        u32                        base_lim              = 0u;
        std::vector<std::string>   extra_syms;
        std::vector<token_t>       tokens;
        std::span<const token_t>   mmap_tokens;
        std::vector<macro_delta_t> macros;
        std::vector<sym_id_t>      pragma_once;
        std::vector<std::string>   pragma_once_paths;
        u64                        image_hits            = 0u;
        u64                        guard_skips           = 0u;
        u64                        end_state_hash        = 0u;
        u64                        end_prefix_chain_hash = 0u;
        std::vector<prefix_cand_t> rel_prefix_cands;
        std::size_t                stdlib_end_rel        = 0u;
        u64                        stdlib_state_hash     = 0u;
        bool                       emitted_non_sys       = false;

        std::span<const token_t> token_span() const noexcept {
            return !mmap_tokens.empty() ? mmap_tokens : std::span<const token_t>(tokens);
        }
    };

    struct lazy_replay_entry_t {
        u64                  state_hash     = 0u;
        sym_id_t             header_sym     = sym_invalid;
        std::span<const u8>  entry_blob;
        bool                 aligned_tokens = false;
    };

    bool                                                                 enable_disk_cache  = false;
    bool                                                                 enable_xfi_record  = true;
    bool                                                                 restrict_to_shared = false;
    std::unordered_set<u64>                                              shared_chains;
    std::unordered_set<std::string>                                      shared_top_disk_headers;
    std::mutex                                                           mu;
    std::unordered_map<std::string, disk_resolve_t>                      disk_resolve;
    std::unordered_map<std::string, std::shared_ptr<const std::string>>  file_texts;
    std::unordered_map<u64, std::shared_ptr<const xfi_replay_t>>         xfi_replays;
    std::unordered_map<u64, lazy_replay_entry_t>                         lazy_xfi_replays;
    std::unordered_map<u64, std::shared_ptr<const xfi_replay_t>>         disk_replays;
    std::atomic<u64>                                                     xfi_replay_hits{0u};
    std::atomic<u64>                                                     xfi_replay_misses{0u};
    std::atomic<u64>                                                     disk_replay_hits{0u};
    std::atomic<u64>                                                     disk_replay_misses{0u};

    bool should_record_chain(u64 chain_hash) const noexcept {
        return !restrict_to_shared || shared_chains.contains(chain_hash);
    }

    bool should_record_top_disk(const std::string& path) const noexcept {
        return !restrict_to_shared || shared_top_disk_headers.contains(path);
    }
};

// Serialize/hydrate pre-expanded clean stdlib replays for `.xfi` v4.
std::vector<u8> serialize_pp_replays(const shared_pp_cache_t& cache, u32& out_count);
u32             hydrate_pp_replays(std::span<const u8> blob, u64 target_seed, shared_pp_cache_t& cache);

struct pp_config_t {
    bool                                               cpp_mode              = true;
    u32                                                cpp_std_ver           = 202302u;
    bool                                               seed_host_predefines  = true;
    bool                                               link_brackets         = true;
    u32                                                expected_image_flags  = 0u;
    std::vector<std::string>                           include_dirs;
    std::vector<std::string>                           system_dirs;
    std::vector<std::pair<std::string, std::string>>   defines;
    std::vector<std::string>                           undefs;
    const token_image_file_t*                          header_image          = nullptr;
    shared_pp_cache_t*                                 shared_cache          = nullptr;
    u64                                                shared_state_seed     = 0u;
};

class preprocessor_t {
public:
    preprocessor_t(source_map_t&  sm,
                   interner_t&    interner,
                   diag_engine_t& diag,
                   pp_config_t    cfg = {});

    void define_object(std::string_view name, std::string_view value);
    void define_from_cli(std::string_view spec);
    void undef(std::string_view name);
    bool is_defined(sym_id_t sym) const noexcept;

    std::vector<token_t>     preprocess_file(file_id_t root_file);
    void                     preprocess_file_into(file_id_t root_file, std::vector<token_t>& out);
    std::span<const token_t> preprocess_file_view(file_id_t             root_file,
                                                  pod_vec_t<token_t>&   fast_buf,
                                                  std::vector<token_t>& slow_buf);

    u64 include_guard_skips() const noexcept { return m_guard_skips; }
    u64 header_cache_hits() const noexcept { return m_cache_hits; }
    u64 image_overlay_hits() const noexcept { return m_image_hits; }
    u64         image_fallback_count() const noexcept { return m_image_fallbacks; }
    bool        stdlib_state_clean() const noexcept { return !m_stdlib_state_dirty; }
    std::size_t stdlib_prefix_end_tok() const noexcept { return m_stdlib_prefix_end_tok; }
    u64         stdlib_prefix_hash() const noexcept { return m_stdlib_prefix_hash; }
    std::size_t first_include_end_tok() const noexcept { return m_first_include_end_tok; }
    u64         first_include_hash() const noexcept { return m_first_include_hash; }
    std::size_t all_includes_end_tok() const noexcept { return m_all_includes_end_tok; }
    u64         all_includes_hash() const noexcept { return m_all_includes_hash; }
    std::span<const shared_pp_cache_t::prefix_cand_t> prefix_candidates() const noexcept { return m_prefix_cands; }

private:
    struct cond_frame_t {
        bool parent_active = true;
        bool this_active   = true;
        bool branch_taken  = false;
        bool seen_else     = false;
    };

    struct cached_file_t {
        file_id_t          file_id        = file_invalid;
        pod_vec_t<token_t> tokens;
        bool               has_directives = false;
        sym_id_t           guard_sym      = sym_invalid;
        bool               pragma_once    = false;
    };

    struct active_file_t {
        file_id_t   file_id        = file_invalid;
        std::string canonical_path;
        std::string dir;
        std::string image_header_name;
        sym_id_t    image_name_sym = sym_invalid;
        int         search_idx     = -1; // index into search path for #include_next
        u32         line_bias      = 0;  // adjusted by #line
        std::string line_file;
        bool        from_image     = false;
    };

    struct resolved_header_t {
        bool                     found           = false;
        bool                     from_image      = false;
        sym_id_t                 image_name_sym  = sym_invalid;
        sym_id_t                 image_guard_sym = sym_invalid;
        std::string              path;
        std::string              dir;
        int                      search_idx      = -1;
        std::span<const token_t> image_tokens;
    };

    struct disk_resolve_entry_t {
        bool        found      = false;
        std::string path;
        std::string dir;
        int         search_idx = -1;
    };

    using hide_set_t = small_vec_t<sym_id_t, 4>;

    struct hs_union_slot_t {
        u32      hs_a    = 0u;
        u32      hs_b    = 0u;
        sym_id_t add_sym = sym_invalid;
        u32      res     = 0u;
    };

    void seed_predefined_macros();
    void register_macro(macro_def_t def);
    void unregister_macro(sym_id_t name);

    const macro_def_t* lookup_macro(sym_id_t sym) const noexcept {
        return sym < m_macro_table.size() ? m_macro_table[sym] : nullptr;
    }

    bool is_maybe_macro(sym_id_t sym) const noexcept {
        return lookup_macro(sym) != nullptr;
    }

    bool is_image_pragma_once(sym_id_t sym) const noexcept {
        return sym < m_image_pragma_once.size() && m_image_pragma_once[sym] != 0u;
    }

    u32  intern_hide_set(const hide_set_t& hs);
    u32  union_hide_set(u32 hs_a, u32 hs_b, sym_id_t add_sym);
    bool hidden_in(u32 hs_idx, sym_id_t sym) const noexcept;

    void process_token_stream(std::span<const token_t> toks,
                              active_file_t&           ctx,
                              std::vector<token_t>&    out);

    void handle_directive(std::span<const token_t>       line,
                          active_file_t&                 ctx,
                          small_vec_t<cond_frame_t, 16>& conds,
                          std::vector<token_t>&          out);

    bool cond_is_active(const small_vec_t<cond_frame_t, 16>& conds) const noexcept;

    void expand_stream(std::span<const token_t> input,
                       const active_file_t&     ctx,
                       std::vector<token_t>&    out,
                       bool                     in_if_expr = false);

    bool expand_one_macro(const token_t&           inv_tok,
                          const macro_def_t&       def,
                          small_vec_t<token_t, 16>& stream,
                          std::size_t&             pos,
                          const active_file_t&     ctx,
                          std::vector<token_t>&    produced);

    token_t stringify_tokens(std::span<const token_t> toks, u32 offset, u8 flags);
    token_t paste_tokens(const token_t& lhs, const token_t& rhs, u32 offset);

    bool eval_if_expr(std::span<const token_t> expr_toks, const active_file_t& ctx);
    void eval_special_if_ops(std::span<const token_t> raw,
                             const active_file_t&     ctx,
                             std::vector<token_t>&    out);

    resolved_header_t resolve_header(std::string_view     header_name,
                                     bool                 is_angled,
                                     bool                 is_next,
                                     const active_file_t& ctx);

    bool parse_include_target(std::span<const token_t> args,
                              const active_file_t&     ctx,
                              std::string&             out_name,
                              bool&                    out_angled);

    void handle_include(std::span<const token_t> args,
                        bool                     is_next,
                        const active_file_t&     ctx,
                        std::vector<token_t>&    out);

    void handle_embed(std::span<const token_t> args,
                      const active_file_t&     ctx,
                      std::vector<token_t>&    out);

    void handle_pragma_tokens(std::span<const token_t> toks,
                              const active_file_t&     ctx,
                              std::vector<token_t>*    out = nullptr);

    static sym_id_t detect_include_guard(std::span<const token_t> toks) noexcept;

    source_map_t&                                        m_sm;
    interner_t&                                          m_interner;
    diag_engine_t&                                       m_diag;
    pp_config_t                                          m_cfg;
    std::deque<macro_def_t>                              m_macro_pool;
    std::vector<const macro_def_t*>                      m_macro_table;
    std::vector<hide_set_t>                              m_hide_sets;
    std::vector<hs_union_slot_t>                         m_hs_union_cache;
    std::unordered_map<std::string, cached_file_t>       m_file_cache;
    std::unordered_map<std::string, disk_resolve_entry_t> m_disk_resolve_cache;
    std::vector<u8>                                      m_image_pragma_once;
    std::unordered_set<std::string>                      m_pragma_once;
    std::vector<token_t>                                 m_if_stage1;
    std::vector<token_t>                                 m_if_expanded;
    std::vector<token_t>                                 m_if_final;
    sym_id_t                                             m_sym_zero           = sym_invalid;
    sym_id_t                                             m_sym_one            = sym_invalid;
    std::string                                          m_base_file;
    u32                                                  m_include_depth      = 0;
    u64                                                  m_counter            = 0;
    u64                                                  m_guard_skips        = 0;
    u64                                                  m_cache_hits         = 0;
    u64                                                  m_image_hits         = 0;
    u64                                                  m_image_fallbacks    = 0;
    bool                                                 m_seeding_predefs    = false;
    bool                                                 m_stdlib_state_dirty = false;
    bool                                                 m_in_system_header   = false;
    bool                                                 m_clean_prefix_ok       = false;
    bool                                                 m_in_pure_stdlib_prefix = true;
    bool                                                 m_root_emitted_tok      = false;
    std::size_t                                          m_stdlib_prefix_end_tok = 0u;
    u64                                                  m_stdlib_prefix_hash    = 0u;
    std::size_t                                          m_first_include_end_tok = 0u;
    u64                                                  m_first_include_hash    = 0u;
    std::size_t                                          m_all_includes_end_tok  = 0u;
    u64                                                  m_all_includes_hash     = 0u;
    bool                                                 m_recording_replay      = false;
    std::size_t                                          m_rec_out_before        = 0u;
    bool                                                 m_replay_tainted        = false;
    bool                                                 m_replay_fatal          = false;
    u64                                                  m_clean_state_hash      = 0u;
    u64                                                  m_emitted_depth_mask    = 0u;
    u64                                                  m_prefix_chain_hash     = 0u;
    std::vector<shared_pp_cache_t::prefix_cand_t>        m_prefix_cands;
    std::shared_ptr<shared_pp_cache_t::xfi_replay_t>     m_rec_replay;

    void mark_macro_mutation(sym_id_t name, bool is_user_site) noexcept;
    void clear_child_emitted_depth() noexcept {
        if (m_include_depth + 1u < 64u)
            m_emitted_depth_mask &= ~(u64{1} << (m_include_depth + 1u));
    }
    void record_prefix_step(u64 step_hash, std::size_t out_size);
};

// Format a preprocessed token stream into valid C/C++ text (for `-E`).
std::string format_preprocessed(std::span<const token_t> tokens, const interner_t& interner);

} // namespace xf
