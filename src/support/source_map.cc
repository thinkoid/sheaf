#include "xf/support/source_map.hh"

#include <algorithm>
#include <cassert>
#include <cerrno>
#include <cstring>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

namespace xf {

void source_map_t::ensure_lines_indexed(const file_entry_t& f) noexcept {
    if (f.lines_indexed)
        return;

    f.line_starts.clear();
    f.line_starts.push_back(0u);

    const char* data = f.content.data();
    std::size_t len  = f.content.size();
    for (std::size_t i = 0; i < len; ++i) {
        if (data[i] == '\n')
            f.line_starts.push_back(static_cast<u32>(i + 1u));
    }

    f.lines_indexed = true;
}

file_id_t source_map_t::add_buffer(std::string name, std::string content) {
    u32 base = m_next_offset;
    u32 len  = static_cast<u32>(content.size());

    file_entry_t entry;
    entry.name        = std::move(name);
    entry.content     = std::move(content);
    entry.base_offset = base;

    m_files.push_back(std::move(entry));
    m_next_offset = base + len + 1u;

    return static_cast<file_id_t>(m_files.size());
}

std::expected<file_id_t, std::string> source_map_t::load_file(std::string_view path) {
    std::string path_str(path);
    int         fd = ::open(path_str.c_str(), O_RDONLY);
    if (fd < 0)
        return std::unexpected("cannot open '" + path_str + "': " + std::strerror(errno));

    struct stat st {};
    if (::fstat(fd, &st) != 0) {
        int err = errno;
        ::close(fd);
        return std::unexpected("cannot stat '" + path_str + "': " + std::strerror(err));
    }

    std::string content;
    if (S_ISREG(st.st_mode) && st.st_size > 0) {
        content.resize(static_cast<std::size_t>(st.st_size));
        std::size_t off = 0u;
        while (off < content.size()) {
            ssize_t r = ::read(fd, content.data() + off, content.size() - off);
            if (r < 0) {
                if (errno == EINTR)
                    continue;
                int err = errno;
                ::close(fd);
                return std::unexpected("failed reading '" + path_str + "': " + std::strerror(err));
            }
            if (r == 0) {
                content.resize(off);
                break;
            }
            off += static_cast<std::size_t>(r);
        }
    } else if (!S_ISREG(st.st_mode)) {
        char buf[16384];
        for (;;) {
            ssize_t r = ::read(fd, buf, sizeof(buf));
            if (r < 0) {
                if (errno == EINTR)
                    continue;
                int err = errno;
                ::close(fd);
                return std::unexpected("failed reading '" + path_str + "': " + std::strerror(err));
            }
            if (r == 0)
                break;
            content.append(buf, static_cast<std::size_t>(r));
        }
    }

    ::close(fd);

    return add_buffer(std::move(path_str), std::move(content));
}

const source_map_t::file_entry_t* source_map_t::find_file_for_offset(
    u32 offset, file_id_t* out_id) const noexcept {
    if (offset == 0 || m_files.empty())
        return nullptr;

    auto it = std::upper_bound(
        m_files.begin(),
        m_files.end(),
        offset,
        [](u32 off, const file_entry_t& f) { return off < f.base_offset; });

    if (it == m_files.begin())
        return nullptr;

    --it;
    u32 rel = offset - it->base_offset;
    if (rel > static_cast<u32>(it->content.size()))
        return nullptr;

    if (out_id != nullptr)
        *out_id = static_cast<file_id_t>((it - m_files.begin()) + 1);

    return &(*it);
}

line_col_t source_map_t::resolve(u32 offset) const noexcept {
    file_id_t           fid = file_invalid;
    const file_entry_t* f   = find_file_for_offset(offset, &fid);
    if (f == nullptr)
        return line_col_t{};

    ensure_lines_indexed(*f);

    u32  rel = offset - f->base_offset;
    auto it  = std::upper_bound(f->line_starts.begin(), f->line_starts.end(), rel);
    assert(it != f->line_starts.begin());
    --it;

    u32 line = static_cast<u32>((it - f->line_starts.begin()) + 1);
    u32 col  = (rel - *it) + 1u;

    return line_col_t{fid, f->name, line, col};
}

std::string_view source_map_t::line_text(file_id_t id, u32 line) const noexcept {
    if (id == file_invalid || id > m_files.size() || line == 0)
        return {};

    const file_entry_t& f = m_files[id - 1u];
    ensure_lines_indexed(f);

    if (line > f.line_starts.size())
        return {};

    u32 start = f.line_starts[line - 1u];
    u32 end   = line < f.line_starts.size()
                    ? f.line_starts[line]
                    : static_cast<u32>(f.content.size());

    while (end > start && (f.content[end - 1u] == '\n' || f.content[end - 1u] == '\r'))
        --end;

    return std::string_view(f.content.data() + start, end - start);
}

std::string_view source_map_t::slice(span_t sp) const noexcept {
    file_id_t           fid = file_invalid;
    const file_entry_t* f   = find_file_for_offset(sp.begin, &fid);
    if (f == nullptr)
        return {};

    u32 start = sp.begin - f->base_offset;
    u32 end   = sp.end >= sp.begin ? sp.end - f->base_offset : start;
    u32 limit = static_cast<u32>(f->content.size());

    if (end > limit)
        end = limit;
    if (end < start)
        end = start;

    return std::string_view(f->content.data() + start, end - start);
}

std::string_view source_map_t::filename(file_id_t id) const noexcept {
    assert(id != file_invalid && id <= m_files.size());

    return m_files[id - 1u].name;
}

std::string_view source_map_t::content(file_id_t id) const noexcept {
    assert(id != file_invalid && id <= m_files.size());

    return m_files[id - 1u].content;
}

u32 source_map_t::base_offset(file_id_t id) const noexcept {
    assert(id != file_invalid && id <= m_files.size());

    return m_files[id - 1u].base_offset;
}

} // namespace xf
