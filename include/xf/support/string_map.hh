#pragma once

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstring>
#include <string_view>
#include <utility>
#include <vector>

#include "xf/support/arena.hh"
#include "xf/support/hash.hh"
#include "xf/support/types.hh"

namespace xf {

template <typename V>
class string_map_t {
public:
    struct entry_t {
        std::string_view key;
        V                value;
    };

    explicit string_map_t(std::size_t initial_slots = 64u, arena_t* key_arena = nullptr)
        : m_ext_arena(key_arena) {
        std::size_t cap = 16u;
        while (cap < initial_slots)
            cap <<= 1u;
        m_slots.assign(cap, 0u);
        m_slot_mask = static_cast<u32>(cap - 1u);
    }

    V* find(std::string_view key) noexcept {
        u32 idx = probe_existing(key, hash_str(key));
        if (idx == npos)
            return nullptr;

        return &m_entries[idx].value;
    }

    const V* find(std::string_view key) const noexcept {
        u32 idx = probe_existing(key, hash_str(key));
        if (idx == npos)
            return nullptr;

        return &m_entries[idx].value;
    }

    bool contains(std::string_view key) const noexcept {
        return find(key) != nullptr;
    }

    template <typename... Args>
    std::pair<V*, bool> emplace(std::string_view key, Args&&... args) {
        if ((m_entries.size() + 1u) * 2u > m_slots.size())
            rehash(m_slots.size() * 2u);

        u64 h    = hash_str(key);
        u32 tag  = hash_tag32(h);
        u32 mask = m_slot_mask;
        u32 pos  = static_cast<u32>(h) & mask;

        for (;;) {
            u64 slot = m_slots[pos];
            if (slot == 0)
                break;

            if (static_cast<u32>(slot >> 32) == tag) {
                u32      ei = static_cast<u32>(slot) - 1u;
                entry_t& e  = m_entries[ei];
                if (e.key.size() == key.size()
                    && (key.empty() || std::memcmp(e.key.data(), key.data(), key.size()) == 0)) {
                    return {&e.value, false};
                }
            }

            pos = (pos + 1u) & mask;
        }

        arena_t&         ka     = m_ext_arena != nullptr ? *m_ext_arena : m_own_arena;
        std::string_view stored = ka.copy_string(key);

        m_entries.push_back(entry_t{stored, V(std::forward<Args>(args)...)});
        u32 new_idx  = static_cast<u32>(m_entries.size());
        m_slots[pos] = (static_cast<u64>(tag) << 32) | new_idx;

        return {&m_entries.back().value, true};
    }

    std::pair<V*, bool> insert(std::string_view key, const V& val) {
        return emplace(key, val);
    }

    std::pair<V*, bool> insert(std::string_view key, V&& val) {
        return emplace(key, std::move(val));
    }

    void clear() noexcept {
        std::fill(m_slots.begin(), m_slots.end(), 0u);
        m_entries.clear();
        if (m_ext_arena == nullptr)
            m_own_arena.reset();
    }

    std::size_t size() const noexcept { return m_entries.size(); }
    bool        empty() const noexcept { return m_entries.empty(); }

    const std::vector<entry_t>& entries() const noexcept { return m_entries; }

private:
    static constexpr u32 npos = ~u32{0};

    u32 probe_existing(std::string_view key, u64 h) const noexcept {
        u32 tag  = hash_tag32(h);
        u32 mask = m_slot_mask;
        u32 pos  = static_cast<u32>(h) & mask;

        for (;;) {
            u64 slot = m_slots[pos];
            if (slot == 0)
                return npos;

            if (static_cast<u32>(slot >> 32) == tag) {
                u32            ei = static_cast<u32>(slot) - 1u;
                const entry_t& e  = m_entries[ei];
                if (e.key.size() == key.size()
                    && (key.empty() || std::memcmp(e.key.data(), key.data(), key.size()) == 0)) {
                    return ei;
                }
            }

            pos = (pos + 1u) & mask;
        }
    }

    void rehash(std::size_t new_cap) {
        u32              new_mask = static_cast<u32>(new_cap - 1u);
        std::vector<u64> new_slots(new_cap, 0u);

        for (std::size_t i = 0; i < m_entries.size(); ++i) {
            u64 h   = hash_str(m_entries[i].key);
            u32 tag = hash_tag32(h);
            u32 pos = static_cast<u32>(h) & new_mask;

            while (new_slots[pos] != 0)
                pos = (pos + 1u) & new_mask;
            new_slots[pos] = (static_cast<u64>(tag) << 32) | static_cast<u32>(i + 1u);
        }

        m_slots     = std::move(new_slots);
        m_slot_mask = new_mask;
    }

    arena_t*             m_ext_arena = nullptr;
    arena_t              m_own_arena;
    std::vector<entry_t> m_entries;
    std::vector<u64>     m_slots;
    u32                  m_slot_mask = 0;
};

} // namespace xf
