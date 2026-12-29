#pragma once

#include <algorithm>
#include <cstddef>
#include <vector>

#include "xf/support/types.hh"

namespace xf {

template <typename Tag = void>
class marks_t {
public:
    explicit marks_t(std::size_t initial_cap = 0)
        : m_stamps(initial_cap, 0u) {}

    void clear() noexcept {
        ++m_gen;
        if (m_gen == 0) {
            std::fill(m_stamps.begin(), m_stamps.end(), 0u);
            m_gen = 1u;
        }
    }

    void ensure(std::size_t id) {
        if (id >= m_stamps.size())
            m_stamps.resize(id + 1u, 0u);
    }

    bool mark(std::size_t id) {
        if (id >= m_stamps.size())
            m_stamps.resize(id + 1u, 0u);

        if (m_stamps[id] == m_gen)
            return false;

        m_stamps[id] = m_gen;

        return true;
    }

    void unmark(std::size_t id) noexcept {
        if (id < m_stamps.size())
            m_stamps[id] = 0u;
    }

    bool is_marked(std::size_t id) const noexcept {
        return id < m_stamps.size() && m_stamps[id] == m_gen;
    }

    u32 generation() const noexcept { return m_gen; }

private:
    std::vector<u32> m_stamps;
    u32              m_gen = 1u;
};

} // namespace xf
