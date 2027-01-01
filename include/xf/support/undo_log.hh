#pragma once

#include <cassert>
#include <cstddef>
#include <cstring>
#include <type_traits>
#include <utility>
#include <vector>

#include "xf/support/types.hh"

namespace xf {

struct undo_entry_t {
    void* target;
    u64   payload;
    void (*restore)(void*, u64) noexcept;
};

static_assert(sizeof(undo_entry_t) == 24,
              "undo_entry_t must remain 24 bytes on LP64");

class undo_log_t {
public:
    class tx_guard_t {
    public:
        explicit tx_guard_t(undo_log_t& log) noexcept
            : m_log(&log),
              m_mark(log.m_entries.size()),
              m_active(true) {
            ++m_log->m_depth;
        }

        ~tx_guard_t() noexcept {
            if (m_active)
                rollback();
        }

        tx_guard_t(const tx_guard_t&)            = delete;
        tx_guard_t& operator=(const tx_guard_t&) = delete;

        tx_guard_t(tx_guard_t&& other) noexcept
            : m_log(other.m_log),
              m_mark(other.m_mark),
              m_active(other.m_active) {
            other.m_active = false;
        }

        tx_guard_t& operator=(tx_guard_t&&) = delete;

        void commit() noexcept {
            assert(m_active && "tx_guard_t already finalized");
            m_active = false;
            assert(m_log->m_depth > 0);
            --m_log->m_depth;
            if (m_log->m_depth == 0)
                m_log->m_entries.clear();
        }

        void rollback() noexcept {
            assert(m_active && "tx_guard_t already finalized");
            m_active = false;
            assert(m_log->m_depth > 0);
            --m_log->m_depth;
            m_log->replay_to(m_mark);
        }

        bool active() const noexcept { return m_active; }

    private:
        undo_log_t* m_log;
        std::size_t m_mark;
        bool        m_active;
    };

    tx_guard_t begin() noexcept {
        if (m_entries.capacity() == 0u)
            m_entries.reserve(256u);
        return tx_guard_t(*this);
    }

    template <typename T>
    void save(T& field) {
        static_assert(std::is_trivially_copyable_v<T> && sizeof(T) <= sizeof(u64),
                      "undo_log_t::save requires trivially copyable types <= 8 bytes");
        if (m_depth == 0) [[likely]]
            return;

        u64 raw = 0;
        std::memcpy(&raw, &field, sizeof(T));
        m_entries.push_back(undo_entry_t{&field, raw, &restore_scalar<T>});
    }

    template <typename T, typename U>
    void set(T& field, U&& new_value) {
        save(field);
        field = static_cast<T>(std::forward<U>(new_value));
    }

    template <typename Container>
    void save_size(Container& c) {
        if (m_depth == 0)
            return;

        m_entries.push_back(undo_entry_t{
            &c,
            static_cast<u64>(c.size()),
            &restore_container_size<Container>,
        });
    }

    void record_custom(void* target, u64 payload, void (*fn)(void*, u64) noexcept) {
        if (m_depth == 0)
            return;

        m_entries.push_back(undo_entry_t{target, payload, fn});
    }

    u32         depth() const noexcept { return m_depth; }
    std::size_t pending_entries() const noexcept { return m_entries.size(); }

private:
    template <typename T>
    static void restore_scalar(void* target, u64 payload) noexcept {
        std::memcpy(target, &payload, sizeof(T));
    }

    template <typename Container>
    static void restore_container_size(void* target, u64 old_size) noexcept {
        auto* c = static_cast<Container*>(target);
        c->resize(static_cast<std::size_t>(old_size));
    }

    void replay_to(std::size_t mark) noexcept {
        while (m_entries.size() > mark) {
            undo_entry_t e = m_entries.back();
            m_entries.pop_back();
            e.restore(e.target, e.payload);
        }
    }

    std::vector<undo_entry_t> m_entries;
    u32                       m_depth = 0;
};

} // namespace xf
