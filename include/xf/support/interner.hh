#pragma once

#include <cstddef>
#include <string_view>
#include <vector>

#include "xf/support/arena.hh"
#include "xf/support/types.hh"

namespace xf {

struct interner_base_view_t {
    const char* blob      = nullptr;
    u32         blob_size = 0;
    const u32*  offsets   = nullptr; // count + 1 entries; each entry is NUL-terminated
    const u64*  slots     = nullptr; // power-of-two open-addressing table: (tag32 << 32) | sym_id
    u32         slot_mask = 0;
    u32         count     = 0;
};

struct interner_image_t {
    std::vector<char> blob;
    std::vector<u32>  offsets;
    std::vector<u64>  slots;
    u32               count = 0;

    interner_base_view_t view() const noexcept {
        return interner_base_view_t{
            blob.empty() ? nullptr : blob.data(),
            static_cast<u32>(blob.size()),
            offsets.empty() ? nullptr : offsets.data(),
            slots.empty() ? nullptr : slots.data(),
            slots.empty() ? 0u : static_cast<u32>(slots.size() - 1u),
            count,
        };
    }
};

class interner_t {
public:
    explicit interner_t(std::size_t initial_slots = 1024u);

    void attach_base(interner_base_view_t base);

    sym_id_t         intern(std::string_view sv);
    sym_id_t         find(std::string_view sv) const noexcept;
    std::string_view view(sym_id_t id) const noexcept;
    const char*      c_str(sym_id_t id) const noexcept;

    u32 size() const noexcept { return m_base.count + static_cast<u32>(m_entries.size()); }
    u32 base_size() const noexcept { return m_base.count; }
    u32 overlay_size() const noexcept { return static_cast<u32>(m_entries.size()); }

    interner_image_t export_image() const;

private:
    struct entry_t {
        const char* ptr;
        u32         len;
        u32         tag;
    };

    sym_id_t         find_in_base(std::string_view sv, u64 h, u32 tag) const noexcept;
    sym_id_t         find_in_overlay(std::string_view sv, u64 h, u32 tag) const noexcept;
    std::string_view view_in_base(sym_id_t id) const noexcept;
    void             grow_overlay();

    interner_base_view_t m_base{};
    arena_t              m_strings{64u * 1024u};
    std::vector<entry_t> m_entries;
    std::vector<u64>     m_slots;
    u32                  m_slot_mask = 0;
};

} // namespace xf
