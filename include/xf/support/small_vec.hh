#pragma once

#include <cassert>
#include <cstddef>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <span>
#include <type_traits>

#include "xf/support/slab.hh"
#include "xf/support/types.hh"

namespace xf {

template <typename T, std::size_t InlineCap>
class small_vec_t {
    static_assert(std::is_trivially_copyable_v<T>,
                  "small_vec_t requires trivially copyable element types");
    static_assert(InlineCap > 0, "small_vec_t InlineCap must be positive");

public:
    using value_type = T;

    small_vec_t() noexcept = default;

    ~small_vec_t() noexcept {
        release_heap();
    }

    small_vec_t(const small_vec_t& other) {
        if (other.m_size > 0) {
            reserve(other.m_size);
            std::memcpy(m_data, other.m_data, other.m_size * sizeof(T));
            m_size = other.m_size;
        }
    }

    small_vec_t& operator=(const small_vec_t& other) {
        if (this == &other)
            return *this;

        m_size = 0;
        if (other.m_size > 0) {
            reserve(other.m_size);
            std::memcpy(m_data, other.m_data, other.m_size * sizeof(T));
            m_size = other.m_size;
        }

        return *this;
    }

    small_vec_t(small_vec_t&& other) noexcept {
        move_from(other);
    }

    small_vec_t& operator=(small_vec_t&& other) noexcept {
        if (this == &other)
            return *this;

        release_heap();
        m_data = inline_ptr();
        m_size = 0;
        m_cap  = InlineCap;
        move_from(other);

        return *this;
    }

    void push_back(const T& val) {
        if (m_size == m_cap)
            grow(m_cap * 2u);
        m_data[m_size++] = val;
    }

    void pop_back() noexcept {
        assert(m_size > 0);
        --m_size;
    }

    void clear() noexcept { m_size = 0; }

    void reserve(std::size_t need) {
        if (need <= m_cap)
            return;

        std::size_t next_cap = m_cap;
        while (next_cap < need)
            next_cap *= 2u;
        grow(next_cap);
    }

    void resize(std::size_t new_size) {
        if (new_size > m_cap)
            reserve(new_size);
        if (new_size > m_size)
            std::memset(m_data + m_size, 0, (new_size - m_size) * sizeof(T));
        m_size = new_size;
    }

    void resize(std::size_t new_size, const T& fill) {
        if (new_size > m_cap)
            reserve(new_size);
        for (std::size_t i = m_size; i < new_size; ++i)
            m_data[i] = fill;
        m_size = new_size;
    }

    bool        empty() const noexcept { return m_size == 0; }
    std::size_t size() const noexcept { return m_size; }
    std::size_t capacity() const noexcept { return m_cap; }
    bool        is_inline() const noexcept { return m_data == inline_ptr(); }

    T*       data() noexcept { return m_data; }
    const T* data() const noexcept { return m_data; }

    T&       operator[](std::size_t i) noexcept { assert(i < m_size); return m_data[i]; }
    const T& operator[](std::size_t i) const noexcept { assert(i < m_size); return m_data[i]; }

    T&       front() noexcept { assert(m_size > 0); return m_data[0]; }
    const T& front() const noexcept { assert(m_size > 0); return m_data[0]; }
    T&       back() noexcept { assert(m_size > 0); return m_data[m_size - 1u]; }
    const T& back() const noexcept { assert(m_size > 0); return m_data[m_size - 1u]; }

    T*       begin() noexcept { return m_data; }
    T*       end() noexcept { return m_data + m_size; }
    const T* begin() const noexcept { return m_data; }
    const T* end() const noexcept { return m_data + m_size; }

    std::reverse_iterator<T*>       rbegin() noexcept { return std::reverse_iterator<T*>(end()); }
    std::reverse_iterator<T*>       rend() noexcept { return std::reverse_iterator<T*>(begin()); }
    std::reverse_iterator<const T*> rbegin() const noexcept { return std::reverse_iterator<const T*>(end()); }
    std::reverse_iterator<const T*> rend() const noexcept { return std::reverse_iterator<const T*>(begin()); }

    std::span<T>       span() noexcept { return std::span<T>(m_data, m_size); }
    std::span<const T> span() const noexcept { return std::span<const T>(m_data, m_size); }

private:
    T* inline_ptr() noexcept {
        return reinterpret_cast<T*>(m_inline);
    }

    const T* inline_ptr() const noexcept {
        return reinterpret_cast<const T*>(m_inline);
    }

    void release_heap() noexcept {
        if (m_data != inline_ptr())
            slab_free(m_data, m_cap * sizeof(T));
    }

    void grow(std::size_t new_cap) {
        std::size_t bytes = new_cap * sizeof(T);
        T*          mem   = static_cast<T*>(slab_alloc(bytes));
        if (mem == nullptr)
            std::abort();

        if (m_size > 0)
            std::memcpy(mem, m_data, m_size * sizeof(T));

        release_heap();
        m_data = mem;
        m_cap  = new_cap;
    }

    void move_from(small_vec_t& other) noexcept {
        if (other.is_inline()) {
            std::size_t n = other.m_size <= InlineCap ? other.m_size : InlineCap;
            if (n > 0)
                std::memcpy(inline_ptr(), other.inline_ptr(), n * sizeof(T));
            m_data = inline_ptr();
            m_size = n;
            m_cap  = InlineCap;
        } else {
            m_data       = other.m_data;
            m_size       = other.m_size;
            m_cap        = other.m_cap;
            other.m_data = other.inline_ptr();
            other.m_cap  = InlineCap;
        }
        other.m_size = 0;
    }

    alignas(T) u8 m_inline[sizeof(T) * InlineCap];
    T*          m_data = inline_ptr();
    std::size_t m_size = 0;
    std::size_t m_cap  = InlineCap;
};

} // namespace xf
