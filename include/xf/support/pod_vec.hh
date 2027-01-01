#pragma once

#include <cassert>
#include <cstddef>
#include <cstdlib>
#include <cstring>
#include <span>
#include <sys/mman.h>
#include <type_traits>
#include <unistd.h>

#include "xf/support/types.hh"

namespace xf {

// Uninitialized-growth contiguous buffer for trivially copyable compiler arrays
// (tokens, IR ops, symbol indices). Uses mmap + MADV_HUGEPAGE for large buffers
// to avoid 4 KiB page-fault storms and skips zero-initialization on growth.
template <typename T>
class pod_vec_t {
    static_assert(std::is_trivially_copyable_v<T>,
                  "pod_vec_t requires trivially copyable element types");

public:
    using value_type = T;

    pod_vec_t() noexcept = default;

    ~pod_vec_t() noexcept {
        release();
    }

    pod_vec_t(const pod_vec_t&)            = delete;
    pod_vec_t& operator=(const pod_vec_t&) = delete;

    pod_vec_t(pod_vec_t&& other) noexcept
        : m_data(other.m_data),
          m_size(other.m_size),
          m_cap(other.m_cap),
          m_mapped_bytes(other.m_mapped_bytes) {
        other.m_data         = nullptr;
        other.m_size         = 0;
        other.m_cap          = 0;
        other.m_mapped_bytes = 0;
    }

    pod_vec_t& operator=(pod_vec_t&& other) noexcept {
        if (this == &other)
            return *this;

        release();
        m_data               = other.m_data;
        m_size               = other.m_size;
        m_cap                = other.m_cap;
        m_mapped_bytes       = other.m_mapped_bytes;
        other.m_data         = nullptr;
        other.m_size         = 0;
        other.m_cap          = 0;
        other.m_mapped_bytes = 0;

        return *this;
    }

    void reserve(std::size_t need) {
        if (need <= m_cap)
            return;

        std::size_t next_cap = m_cap == 0 ? 64u : m_cap;
        while (next_cap < need)
            next_cap *= 2u;
        reallocate(next_cap);
    }

    void reserve_exact(std::size_t need) {
        if (need <= m_cap)
            return;

        reallocate(need);
    }

    void resize_uninit(std::size_t new_size) {
        if (new_size > m_cap)
            reserve(new_size);
        m_size = new_size;
    }

    void push_back(const T& val) {
        if (m_size == m_cap) [[unlikely]]
            reserve(m_cap == 0 ? 64u : m_cap * 2u);
        m_data[m_size++] = val;
    }

    void set_size_unchecked(std::size_t n) noexcept {
        assert(n <= m_cap);
        m_size = n;
    }

    void clear() noexcept { m_size = 0; }

    void release() noexcept {
        if (m_data != nullptr) {
            if (m_mapped_bytes > 0)
                ::munmap(m_data, m_mapped_bytes);
            else
                std::free(m_data);
            m_data         = nullptr;
            m_size         = 0;
            m_cap          = 0;
            m_mapped_bytes = 0;
        }
    }

    bool        empty() const noexcept { return m_size == 0; }
    std::size_t size() const noexcept { return m_size; }
    std::size_t capacity() const noexcept { return m_cap; }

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

    std::span<T>       span() noexcept { return std::span<T>(m_data, m_size); }
    std::span<const T> span() const noexcept { return std::span<const T>(m_data, m_size); }

    operator std::span<T>() noexcept { return span(); }
    operator std::span<const T>() const noexcept { return span(); }

private:
    static constexpr std::size_t mmap_threshold = 256u * 1024u;
    static constexpr std::size_t huge_size      = 2u * 1024u * 1024u;

    static bool has_thp() noexcept {
        static const bool thp = (::access("/sys/kernel/mm/transparent_hugepage/enabled", R_OK) == 0);
        return thp;
    }

    void reallocate(std::size_t new_cap) {
        std::size_t bytes     = new_cap * sizeof(T);
        T*          new_data  = nullptr;
        std::size_t new_mbyte = 0;

        if (bytes >= mmap_threshold) {
            std::size_t mapped = (bytes + 4095u) & ~std::size_t{4095};
#if defined(__linux__) && defined(MREMAP_MAYMOVE)
            if (m_mapped_bytes > 0u) {
                void* rem = ::mremap(m_data, m_mapped_bytes, mapped, MREMAP_MAYMOVE);
                if (rem != MAP_FAILED) {
                    m_data         = static_cast<T*>(rem);
                    m_mapped_bytes = mapped;
                    m_cap          = mapped / sizeof(T);
                    return;
                }
            }
#endif
            void* mem = nullptr;
            if (mapped >= huge_size && has_thp()) {
                mapped             = (mapped + huge_size - 1u) & ~(huge_size - 1u);
                std::size_t span   = mapped + huge_size;
                void*       raw    = ::mmap(nullptr, span, PROT_READ | PROT_WRITE,
                                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
                if (raw == MAP_FAILED)
                    std::abort();
                std::uintptr_t raddr   = reinterpret_cast<std::uintptr_t>(raw);
                std::uintptr_t aligned = (raddr + huge_size - 1u) & ~(huge_size - 1u);
                std::size_t    lead    = static_cast<std::size_t>(aligned - raddr);
                std::size_t    trail   = span - lead - mapped;
                if (lead > 0)
                    ::munmap(raw, lead);
                if (trail > 0)
                    ::munmap(reinterpret_cast<void*>(aligned + mapped), trail);
                mem = reinterpret_cast<void*>(aligned);
#ifdef MADV_HUGEPAGE
                ::madvise(mem, mapped, MADV_HUGEPAGE);
#endif
            } else {
                mem = ::mmap(nullptr, mapped, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
                if (mem == MAP_FAILED)
                    std::abort();
            }
            new_data  = static_cast<T*>(mem);
            new_mbyte = mapped;
            new_cap   = mapped / sizeof(T);
        } else {
            new_data = static_cast<T*>(std::malloc(bytes));
            if (new_data == nullptr)
                std::abort();
        }

        if (m_size > 0)
            std::memcpy(new_data, m_data, m_size * sizeof(T));

        if (m_data != nullptr) {
            if (m_mapped_bytes > 0)
                ::munmap(m_data, m_mapped_bytes);
            else
                std::free(m_data);
        }

        m_data         = new_data;
        m_cap          = new_cap;
        m_mapped_bytes = new_mbyte;
    }

    T*          m_data         = nullptr;
    std::size_t m_size         = 0;
    std::size_t m_cap          = 0;
    std::size_t m_mapped_bytes = 0;
};

} // namespace xf
