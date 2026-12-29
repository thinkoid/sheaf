#include "xf/lex/token_image.hh"

#include <cerrno>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#include "xf/lex/lexer.hh"

namespace xf {

namespace {

u64 align8(u64 v) noexcept {
    return (v + 7u) & ~u64{7};
}

void write_pad8(std::ofstream& out, u64& pos) {
    u64 aligned = align8(pos);
    u64 pad     = aligned - pos;
    if (pad > 0) {
        static constexpr char zeros[8]{};
        out.write(zeros, static_cast<std::streamsize>(pad));
        pos = aligned;
    }
}

} // namespace

token_image_builder_t::token_image_builder_t(bool cpp_mode)
    : m_cpp_mode(cpp_mode) {
    seed_known_symbols(m_interner);
}

void token_image_builder_t::add_header(std::string_view logical_name, std::string_view source_text) {
    sym_id_t name_sym = m_interner.intern(logical_name);

    lex_options_t opts;
    opts.link_brackets = true;
    opts.defer_bodies  = false;
    opts.emit_eof      = false;
    opts.cpp_mode      = m_cpp_mode;

    lex_result_t lex   = lex_buffer(source_text, 0u, m_interner, nullptr, opts);
    u32          begin = static_cast<u32>(m_tokens.size());
    u32          count = static_cast<u32>(lex.tokens.size());

    m_tokens.insert(m_tokens.end(), lex.tokens.begin(), lex.tokens.end());
    m_headers.push_back(xfi_header_entry_t{
        name_sym,
        lex.has_directives ? 1u : 0u,
        begin,
        count,
    });
}

std::expected<void, std::string> token_image_builder_t::write_file(std::string_view path) const {
    interner_image_t img = m_interner.export_image();

    u64 pos = sizeof(xfi_header_t);

    xfi_header_t hdr{};
    std::memcpy(hdr.magic, xfi_magic, sizeof(xfi_magic));
    hdr.version      = xfi_version;
    hdr.flags        = m_cpp_mode ? 1u : 0u;
    hdr.sym_count    = img.count;
    hdr.blob_size    = static_cast<u32>(img.blob.size());
    hdr.slot_count   = static_cast<u32>(img.slots.size());
    hdr.header_count = static_cast<u32>(m_headers.size());
    hdr.total_tokens = m_tokens.size();

    pos             = align8(pos);
    hdr.blob_offset = pos;
    pos            += img.blob.size();

    pos                = align8(pos);
    hdr.offsets_offset = pos;
    pos               += img.offsets.size() * sizeof(u32);

    pos              = align8(pos);
    hdr.slots_offset = pos;
    pos             += img.slots.size() * sizeof(u64);

    pos                = align8(pos);
    hdr.headers_offset = pos;
    pos               += m_headers.size() * sizeof(xfi_header_entry_t);

    pos               = align8(pos);
    hdr.tokens_offset = pos;

    std::string   path_str(path);
    std::ofstream out(path_str, std::ios::out | std::ios::binary | std::ios::trunc);
    if (!out)
        return std::unexpected("cannot open '" + path_str + "' for writing: " + std::strerror(errno));

    u64 cur = 0;
    out.write(reinterpret_cast<const char*>(&hdr), sizeof(hdr));
    cur += sizeof(hdr);

    write_pad8(out, cur);
    if (!img.blob.empty()) {
        out.write(img.blob.data(), static_cast<std::streamsize>(img.blob.size()));
        cur += img.blob.size();
    }

    write_pad8(out, cur);
    if (!img.offsets.empty()) {
        std::size_t bytes = img.offsets.size() * sizeof(u32);
        out.write(reinterpret_cast<const char*>(img.offsets.data()), static_cast<std::streamsize>(bytes));
        cur += bytes;
    }

    write_pad8(out, cur);
    if (!img.slots.empty()) {
        std::size_t bytes = img.slots.size() * sizeof(u64);
        out.write(reinterpret_cast<const char*>(img.slots.data()), static_cast<std::streamsize>(bytes));
        cur += bytes;
    }

    write_pad8(out, cur);
    if (!m_headers.empty()) {
        std::size_t bytes = m_headers.size() * sizeof(xfi_header_entry_t);
        out.write(reinterpret_cast<const char*>(m_headers.data()), static_cast<std::streamsize>(bytes));
        cur += bytes;
    }

    write_pad8(out, cur);
    if (!m_tokens.empty()) {
        std::size_t bytes = m_tokens.size() * sizeof(token_t);
        out.write(reinterpret_cast<const char*>(m_tokens.data()), static_cast<std::streamsize>(bytes));
        cur += bytes;
    }

    out.flush();
    if (!out)
        return std::unexpected("failed writing '" + path_str + "'");

    return {};
}

token_image_file_t::~token_image_file_t() noexcept {
    close();
}

token_image_file_t::token_image_file_t(token_image_file_t&& other) noexcept
    : m_map(other.m_map),
      m_map_size(other.m_map_size),
      m_base(other.m_base),
      m_headers(other.m_headers),
      m_header_count(other.m_header_count),
      m_tokens(other.m_tokens),
      m_total_tokens(other.m_total_tokens) {
    other.m_map          = nullptr;
    other.m_map_size     = 0;
    other.m_base         = {};
    other.m_headers      = nullptr;
    other.m_header_count = 0;
    other.m_tokens       = nullptr;
    other.m_total_tokens = 0;
}

token_image_file_t& token_image_file_t::operator=(token_image_file_t&& other) noexcept {
    if (this == &other)
        return *this;

    close();

    m_map          = other.m_map;
    m_map_size     = other.m_map_size;
    m_base         = other.m_base;
    m_headers      = other.m_headers;
    m_header_count = other.m_header_count;
    m_tokens       = other.m_tokens;
    m_total_tokens = other.m_total_tokens;

    other.m_map          = nullptr;
    other.m_map_size     = 0;
    other.m_base         = {};
    other.m_headers      = nullptr;
    other.m_header_count = 0;
    other.m_tokens       = nullptr;
    other.m_total_tokens = 0;

    return *this;
}

void token_image_file_t::close() noexcept {
    if (m_map != nullptr) {
        ::munmap(m_map, m_map_size);
        m_map          = nullptr;
        m_map_size     = 0;
        m_base         = {};
        m_headers      = nullptr;
        m_header_count = 0;
        m_tokens       = nullptr;
        m_total_tokens = 0;
    }
}

std::expected<token_image_file_t, std::string> token_image_file_t::open(std::string_view path) {
    std::string path_str(path);
    int         fd = ::open(path_str.c_str(), O_RDONLY);
    if (fd < 0)
        return std::unexpected("cannot open '" + path_str + "': " + std::strerror(errno));

    struct stat st{};
    if (::fstat(fd, &st) != 0) {
        int err = errno;
        ::close(fd);
        return std::unexpected("fstat failed on '" + path_str + "': " + std::strerror(err));
    }

    if (st.st_size < static_cast<off_t>(sizeof(xfi_header_t))) {
        ::close(fd);
        return std::unexpected("'" + path_str + "' is truncated");
    }

    std::size_t fsize = static_cast<std::size_t>(st.st_size);
    void*       mem   = ::mmap(nullptr, fsize, PROT_READ, MAP_PRIVATE, fd, 0);
    ::close(fd);

    if (mem == MAP_FAILED)
        return std::unexpected("mmap failed on '" + path_str + "': " + std::strerror(errno));

    token_image_file_t file;
    file.m_map      = mem;
    file.m_map_size = fsize;

    const auto* base_ptr = static_cast<const u8*>(mem);
    const auto* hdr      = reinterpret_cast<const xfi_header_t*>(base_ptr);

    if (std::memcmp(hdr->magic, xfi_magic, sizeof(xfi_magic)) != 0)
        return std::unexpected("'" + path_str + "' has invalid xfi magic");
    if (hdr->version != xfi_version)
        return std::unexpected("'" + path_str + "' has unsupported xfi version");

    auto check_range = [fsize](u64 off, u64 bytes) -> bool {
        return off <= fsize && bytes <= fsize - off;
    };

    if (!check_range(hdr->blob_offset, hdr->blob_size)
        || !check_range(hdr->offsets_offset, (static_cast<u64>(hdr->sym_count) + 1u) * sizeof(u32))
        || !check_range(hdr->slots_offset, static_cast<u64>(hdr->slot_count) * sizeof(u64))
        || !check_range(hdr->headers_offset, static_cast<u64>(hdr->header_count) * sizeof(xfi_header_entry_t))
        || !check_range(hdr->tokens_offset, hdr->total_tokens * sizeof(token_t))) {
        return std::unexpected("'" + path_str + "' has out-of-bounds section offsets");
    }

    if (hdr->sym_count > 0 && (hdr->slot_count == 0 || (hdr->slot_count & (hdr->slot_count - 1u)) != 0))
        return std::unexpected("'" + path_str + "' has non-power-of-two interner slot table");

    file.m_base = interner_base_view_t{
        reinterpret_cast<const char*>(base_ptr + hdr->blob_offset),
        hdr->blob_size,
        reinterpret_cast<const u32*>(base_ptr + hdr->offsets_offset),
        reinterpret_cast<const u64*>(base_ptr + hdr->slots_offset),
        hdr->slot_count > 0 ? hdr->slot_count - 1u : 0u,
        hdr->sym_count,
    };

    file.m_headers      = reinterpret_cast<const xfi_header_entry_t*>(base_ptr + hdr->headers_offset);
    file.m_header_count = hdr->header_count;
    file.m_tokens       = reinterpret_cast<const token_t*>(base_ptr + hdr->tokens_offset);
    file.m_total_tokens = hdr->total_tokens;

    return file;
}

token_image_file_t::header_slice_t token_image_file_t::find_header(sym_id_t name_sym) const noexcept {
    if (name_sym == sym_invalid || m_headers == nullptr)
        return {};

    for (u32 i = 0; i < m_header_count; ++i) {
        if (m_headers[i].name_sym == name_sym) {
            const xfi_header_entry_t& e = m_headers[i];
            if (static_cast<u64>(e.token_begin) + e.token_count <= m_total_tokens) {
                return header_slice_t{
                    std::span<const token_t>(m_tokens + e.token_begin, e.token_count),
                    (e.flags & 1u) != 0,
                    true,
                };
            }
            return {};
        }
    }

    return {};
}

token_image_file_t::header_slice_t token_image_file_t::find_header(
    std::string_view name, const interner_t& interner) const noexcept {
    sym_id_t id = interner.find(name);
    if (id == sym_invalid)
        return {};

    return find_header(id);
}

} // namespace xf
