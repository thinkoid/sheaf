#pragma once

#include <expected>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "xf/lex/token.hh"
#include "xf/support/interner.hh"
#include "xf/support/types.hh"

namespace xf {

inline constexpr char xfi_magic[8] = {'X', 'F', 'I', '0', '0', '0', '0', '4'};
inline constexpr u32  xfi_version  = 4u;

enum xfi_dialect_flag_t : u32 {
    xfi_df_cpp     = 1u << 0,
    xfi_df_cxx17   = 1u << 1,
    xfi_df_cxx20   = 1u << 2,
    xfi_df_cxx23   = 1u << 3,
    xfi_df_aarch64 = 1u << 4,
    xfi_df_x86_64  = 1u << 5,
    xfi_df_libcxx  = 1u << 6,
    xfi_df_libstd  = 1u << 7,
};

struct xfi_header_t {
    char magic[8];
    u32  version;
    u32  flags; // xfi_dialect_flag_t
    u64  stdlib_hash;
    u64  blob_offset;
    u32  blob_size;
    u32  sym_count;
    u64  offsets_offset;
    u64  slots_offset;
    u32  slot_count;
    u32  header_count;
    u64  headers_offset;
    u64  tokens_offset;
    u64  total_tokens;
    u64  replays_offset;
    u64  replays_size;
    u32  replay_count;
    u32  reserved;
};

static_assert(sizeof(xfi_header_t) == 112);

struct xfi_header_entry_t {
    sym_id_t name_sym;
    u32      flags; // bit 0: has_directives
    u32      token_begin;
    u32      token_count;
    sym_id_t guard_sym; // canonical #ifndef/#define/#endif guard symbol, or sym_invalid
    u32      reserved;
};

static_assert(sizeof(xfi_header_entry_t) == 24);

class token_image_builder_t {
public:
    explicit token_image_builder_t(bool cpp_mode = true);

    void set_dialect_flags(u32 flags) noexcept { m_dialect_flags = flags; }
    void set_stdlib_hash(u64 h) noexcept { m_stdlib_hash = h; }
    void set_replay_blob(std::vector<u8> blob, u32 count) noexcept {
        m_replay_blob  = std::move(blob);
        m_replay_count = count;
    }
    void add_header(std::string_view logical_name, std::string_view source_text);
    std::expected<u32, std::string> add_stdlib_dir(std::string_view root_dir);

    std::expected<void, std::string> write_file(std::string_view path) const;

    u32 header_count() const noexcept { return static_cast<u32>(m_headers.size()); }
    u32 symbol_count() const noexcept { return m_interner.size(); }
    u64 token_count() const noexcept { return m_tokens.size(); }

private:
    bool                            m_cpp_mode      = true;
    u32                             m_dialect_flags = 0u;
    u64                             m_stdlib_hash   = 0u;
    interner_t                      m_interner;
    std::vector<xfi_header_entry_t> m_headers;
    std::vector<token_t>            m_tokens;
    std::vector<u8>                 m_replay_blob;
    u32                             m_replay_count = 0u;
};

class token_image_file_t {
public:
    token_image_file_t() noexcept = default;
    ~token_image_file_t() noexcept;

    token_image_file_t(const token_image_file_t&)            = delete;
    token_image_file_t& operator=(const token_image_file_t&) = delete;

    token_image_file_t(token_image_file_t&& other) noexcept;
    token_image_file_t& operator=(token_image_file_t&& other) noexcept;

    static std::expected<token_image_file_t, std::string> open(std::string_view path);

    void close() noexcept;

    bool                 is_open() const noexcept { return m_map != nullptr; }
    interner_base_view_t interner_base() const noexcept { return m_base; }

    struct header_slice_t {
        std::span<const token_t> tokens;
        sym_id_t                 name_sym       = sym_invalid;
        sym_id_t                 guard_sym      = sym_invalid;
        bool                     has_directives = false;
        bool                     found          = false;
    };

    header_slice_t find_header(sym_id_t name_sym) const noexcept;
    header_slice_t find_header(std::string_view name, const interner_t& interner) const noexcept;

    u32 header_count() const noexcept { return m_header_count; }
    u64 total_tokens() const noexcept { return m_total_tokens; }
    u32                dialect_flags() const noexcept { return m_dialect_flags; }
    u64                stdlib_hash() const noexcept { return m_stdlib_hash; }
    std::span<const u8> replay_blob() const noexcept { return {m_replays, m_replays_size}; }
    u32                replay_count() const noexcept { return m_replay_count; }

private:
    void*                     m_map           = nullptr;
    std::size_t               m_map_size      = 0;
    interner_base_view_t      m_base{};
    const xfi_header_entry_t* m_headers       = nullptr;
    u32                       m_header_count  = 0;
    const token_t*            m_tokens        = nullptr;
    u64                       m_total_tokens  = 0;
    const u8*                 m_replays       = nullptr;
    u64                       m_replays_size  = 0;
    u32                       m_replay_count  = 0;
    u32                       m_dialect_flags = 0;
    u64                       m_stdlib_hash   = 0;
};

} // namespace xf
