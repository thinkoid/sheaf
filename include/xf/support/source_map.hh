#pragma once

#include <expected>
#include <string>
#include <string_view>
#include <vector>

#include "xf/support/types.hh"

namespace xf {

struct span_t {
    u32 begin = 0;
    u32 end   = 0;

    bool valid() const noexcept { return begin != 0; }
    u32  length() const noexcept { return end > begin ? end - begin : 0u; }
};

static_assert(sizeof(span_t) == 8, "span_t must remain 8 bytes");

struct line_col_t {
    file_id_t        file_id = file_invalid;
    std::string_view filename;
    u32              line = 0;
    u32              col  = 0;

    bool valid() const noexcept { return file_id != file_invalid; }
};

class source_map_t {
public:
    file_id_t add_buffer(std::string name, std::string content);
    std::expected<file_id_t, std::string> load_file(std::string_view path);

    line_col_t       resolve(u32 offset) const noexcept;
    std::string_view line_text(file_id_t id, u32 line) const noexcept;
    std::string_view slice(span_t sp) const noexcept;

    std::string_view filename(file_id_t id) const noexcept;
    std::string_view content(file_id_t id) const noexcept;
    u32              base_offset(file_id_t id) const noexcept;
    u32              file_count() const noexcept { return static_cast<u32>(m_files.size()); }

    void clear() noexcept {
        m_files.clear();
        m_files.shrink_to_fit();
        m_next_offset = 1u;
    }

private:
    struct file_entry_t {
        std::string              name;
        std::string              content;
        u32                      base_offset = 0;
        mutable std::vector<u32> line_starts;
        mutable bool             lines_indexed = false;
    };

    const file_entry_t* find_file_for_offset(u32 offset, file_id_t* out_id) const noexcept;
    static void         ensure_lines_indexed(const file_entry_t& f) noexcept;

    std::vector<file_entry_t> m_files;
    u32                       m_next_offset = 1u;
};

} // namespace xf
