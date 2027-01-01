#pragma once

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <new>
#include <string_view>
#include <type_traits>
#include <utility>

#include "xf/support/types.hh"

namespace xf {

inline constexpr std::size_t arena_chunk_size = 2u * 1024u * 1024u;

class arena_t {
public:
    explicit arena_t(std::size_t chunk_size = arena_chunk_size) noexcept;
    ~arena_t() noexcept;

    arena_t(const arena_t&)            = delete;
    arena_t& operator=(const arena_t&) = delete;

    arena_t(arena_t&& other) noexcept;
    arena_t& operator=(arena_t&& other) noexcept;

    void* alloc(std::size_t size, std::size_t align = alignof(std::max_align_t)) noexcept {
        if (align < 1)
            align = 1;
        assert((align & (align - 1u)) == 0 && "arena alignment must be a power of two");

        std::size_t req = size == 0 ? 1u : size;

        if (m_cur != nullptr) {
            std::uintptr_t cur     = reinterpret_cast<std::uintptr_t>(m_cur);
            std::uintptr_t end     = reinterpret_cast<std::uintptr_t>(m_end);
            std::uintptr_t aligned = (cur + align - 1u) & ~(align - 1u);

            if (aligned >= cur && aligned <= end && req <= static_cast<std::size_t>(end - aligned)) {
                m_cur              = reinterpret_cast<u8*>(aligned + req);
                m_bytes_allocated += req;

                return reinterpret_cast<void*>(aligned);
            }
        }

        return alloc_slow(req, align);
    }

    void* alloc_zeroed(std::size_t size, std::size_t align = alignof(std::max_align_t)) noexcept {
        void* p = alloc(size, align);
        if (size > 0)
            std::memset(p, 0, size);

        return p;
    }

    template <typename T, typename... Args>
    T* make(Args&&... args) {
        static_assert(std::is_trivially_destructible_v<T>,
                      "arena_t::make requires trivially destructible types");
        void* mem = alloc(sizeof(T), alignof(T));

        return ::new (mem) T(std::forward<Args>(args)...);
    }

    template <typename T>
    T* alloc_array(std::size_t count) noexcept {
        static_assert(std::is_trivially_copyable_v<T>,
                      "arena_t::alloc_array requires trivially copyable types");
        if (count == 0)
            return nullptr;

        return static_cast<T*>(alloc(sizeof(T) * count, alignof(T)));
    }

    template <typename T>
    T* alloc_zeroed_array(std::size_t count) noexcept {
        static_assert(std::is_trivially_copyable_v<T>,
                      "arena_t::alloc_zeroed_array requires trivially copyable types");
        if (count == 0)
            return nullptr;

        return static_cast<T*>(alloc_zeroed(sizeof(T) * count, alignof(T)));
    }

    std::string_view copy_string(std::string_view sv) noexcept;

    void reset() noexcept;
    void release() noexcept;
    void protect_read_only() noexcept;
    void unprotect_read_write() noexcept;

    struct alignas(64) chunk_header_t {
        chunk_header_t* next;
        std::size_t     mapped_size;
        std::size_t     usable_size;
        bool            oversized;
    };

    static_assert(sizeof(chunk_header_t) == 64);

    struct mark_t {
        chunk_header_t* head            = nullptr;
        chunk_header_t* oversized       = nullptr;
        u8*             cur             = nullptr;
        u8*             end             = nullptr;
        std::size_t     bytes_allocated = 0;
    };

    mark_t mark() const noexcept {
        return mark_t{m_head, m_oversized, m_cur, m_end, m_bytes_allocated};
    }

    void rewind(mark_t m) noexcept {
        if (m_head == m.head && m_oversized == m.oversized) {
            m_cur             = m.cur;
            m_end             = m.end;
            m_bytes_allocated = m.bytes_allocated;
            return;
        }
        rewind_slow(m);
    }

    std::size_t bytes_allocated() const noexcept { return m_bytes_allocated; }
    std::size_t bytes_mapped() const noexcept { return m_bytes_mapped; }
    std::size_t chunk_count() const noexcept { return m_chunk_count; }

private:
    void* alloc_slow(std::size_t size, std::size_t align) noexcept;
    void  rewind_slow(mark_t m) noexcept;
    chunk_header_t* map_chunk(std::size_t min_bytes, bool oversized) noexcept;
    void unmap_chunk(chunk_header_t* c) noexcept;

    u8*             m_cur             = nullptr;
    u8*             m_end             = nullptr;
    chunk_header_t* m_head            = nullptr;
    chunk_header_t* m_oversized       = nullptr;
    std::size_t     m_chunk_size      = arena_chunk_size;
    std::size_t     m_bytes_allocated = 0;
    std::size_t     m_bytes_mapped    = 0;
    std::size_t     m_chunk_count     = 0;
    bool            m_read_only       = false;
};

// Flush calling thread's local arena chunk stash into the global pool.
void flush_thread_arena_stash() noexcept;

// Discard physical pages of pooled idle arena chunks (plus optional extra ranges) in parallel
// via coalesced MADV_DONTNEED spans before fast-exit so exit_group() does not tear down ~1 GiB
// single-threaded.
struct madvise_span_t {
    void*       addr = nullptr;
    std::size_t len  = 0u;
};
void release_arena_pool_parallel(u32 threads, const madvise_span_t* extra = nullptr,
                                 std::size_t extra_count = 0u) noexcept;

} // namespace xf
