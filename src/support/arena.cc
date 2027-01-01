#include "xf/support/arena.hh"
#include "xf/support/thread_pool.hh"

#include <algorithm>
#include <cstdlib>
#include <mutex>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>

namespace xf {

namespace {

// Bounded thread-safe free list + per-thread lock-free stash of 2 MiB hugepage-aligned chunks
// recycled across TUs without global mutex contention or munmap TLB shootdowns.
constexpr std::size_t g_chunk_pool_max    = 512u; // up to 1 GiB recycled across batch waves without munmap TLB shootdowns
constexpr std::size_t g_tls_chunk_max     = 4u;   // up to 8 MiB lock-free per worker thread

std::mutex               g_chunk_pool_mu;
arena_t::chunk_header_t* g_chunk_pool_head  = nullptr;
std::size_t              g_chunk_pool_count = 0u;

void push_global_chunks(arena_t::chunk_header_t* head) noexcept {
    arena_t::chunk_header_t* overflow = nullptr;
    {
        std::lock_guard<std::mutex> lk(g_chunk_pool_mu);
        while (head != nullptr) {
            arena_t::chunk_header_t* next = head->next;
            if (!head->oversized && head->mapped_size == arena_chunk_size
                && g_chunk_pool_count < g_chunk_pool_max) {
                head->next        = g_chunk_pool_head;
                g_chunk_pool_head = head;
                ++g_chunk_pool_count;
            } else {
                head->next = overflow;
                overflow   = head;
            }
            head = next;
        }
    }

    while (overflow != nullptr) {
        arena_t::chunk_header_t* next   = overflow->next;
        std::size_t              mapped = overflow->mapped_size;
        ::munmap(overflow, mapped);
        overflow = next;
    }
}

struct tls_chunk_stash_t {
    arena_t::chunk_header_t* head  = nullptr;
    std::size_t              count = 0u;

    ~tls_chunk_stash_t() noexcept {
        if (head != nullptr) {
            push_global_chunks(head);
            head  = nullptr;
            count = 0u;
        }
    }
};

tls_chunk_stash_t& tls_stash() noexcept {
    thread_local tls_chunk_stash_t stash;
    return stash;
}

arena_t::chunk_header_t* pop_pooled_chunk() noexcept {
    tls_chunk_stash_t& st = tls_stash();
    if (st.head != nullptr) {
        arena_t::chunk_header_t* c = st.head;
        st.head                    = c->next;
        --st.count;
        c->next = nullptr;
        return c;
    }

    std::lock_guard<std::mutex> lk(g_chunk_pool_mu);
    arena_t::chunk_header_t*    c = g_chunk_pool_head;
    if (c != nullptr) {
        g_chunk_pool_head = c->next;
        --g_chunk_pool_count;
        c->next = nullptr;
    }

    return c;
}

void push_pooled_chunks(arena_t::chunk_header_t* head) noexcept {
    tls_chunk_stash_t&       st   = tls_stash();
    arena_t::chunk_header_t* rest = nullptr;
    while (head != nullptr) {
        arena_t::chunk_header_t* next = head->next;
        if (!head->oversized && head->mapped_size == arena_chunk_size && st.count < g_tls_chunk_max) {
            head->next = st.head;
            st.head    = head;
            ++st.count;
        } else {
            head->next = rest;
            rest       = head;
        }
        head = next;
    }
    if (rest != nullptr)
        push_global_chunks(rest);
}

std::size_t os_page_size() noexcept {
    static const std::size_t ps = static_cast<std::size_t>(::sysconf(_SC_PAGESIZE));

    return ps > 0 ? ps : 4096u;
}

std::size_t round_up(std::size_t n, std::size_t align) noexcept {
    return (n + align - 1u) & ~(align - 1u);
}

bool kernel_has_thp() noexcept {
    static const bool has = (::access("/sys/kernel/mm/transparent_hugepage/enabled", R_OK) == 0);
    return has;
}

void* map_hugepage_aligned(std::size_t bytes) noexcept {
    std::size_t span = bytes * 2u;
    void*       raw  = ::mmap(nullptr, span, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED)
        return nullptr;

    std::uintptr_t raw_addr     = reinterpret_cast<std::uintptr_t>(raw);
    std::uintptr_t aligned_addr = (raw_addr + bytes - 1u) & ~(bytes - 1u);
    std::size_t    lead         = static_cast<std::size_t>(aligned_addr - raw_addr);
    std::size_t    trail        = span - lead - bytes;

    if (lead > 0)
        ::munmap(raw, lead);
    if (trail > 0)
        ::munmap(reinterpret_cast<void*>(aligned_addr + bytes), trail);

    void* aligned = reinterpret_cast<void*>(aligned_addr);
#ifdef MADV_HUGEPAGE
    if (kernel_has_thp())
        ::madvise(aligned, bytes, MADV_HUGEPAGE);
#endif

    return aligned;
}

void* map_pages(std::size_t bytes) noexcept {
    void* p = ::mmap(nullptr, bytes, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED)
        return nullptr;

#ifdef MADV_HUGEPAGE
    if (bytes >= arena_chunk_size && kernel_has_thp())
        ::madvise(p, bytes, MADV_HUGEPAGE);
#endif

    return p;
}

} // namespace

arena_t::arena_t(std::size_t chunk_size) noexcept
    : m_chunk_size(chunk_size >= os_page_size()
                       ? round_up(chunk_size, os_page_size())
                       : os_page_size()) {}

arena_t::~arena_t() noexcept {
    release();
}

arena_t::arena_t(arena_t&& other) noexcept
    : m_cur(other.m_cur),
      m_end(other.m_end),
      m_head(other.m_head),
      m_oversized(other.m_oversized),
      m_chunk_size(other.m_chunk_size),
      m_bytes_allocated(other.m_bytes_allocated),
      m_bytes_mapped(other.m_bytes_mapped),
      m_chunk_count(other.m_chunk_count) {
    other.m_cur             = nullptr;
    other.m_end             = nullptr;
    other.m_head            = nullptr;
    other.m_oversized       = nullptr;
    other.m_bytes_allocated = 0;
    other.m_bytes_mapped    = 0;
    other.m_chunk_count     = 0;
}

arena_t& arena_t::operator=(arena_t&& other) noexcept {
    if (this == &other)
        return *this;

    release();

    m_cur             = other.m_cur;
    m_end             = other.m_end;
    m_head            = other.m_head;
    m_oversized       = other.m_oversized;
    m_chunk_size      = other.m_chunk_size;
    m_bytes_allocated = other.m_bytes_allocated;
    m_bytes_mapped    = other.m_bytes_mapped;
    m_chunk_count     = other.m_chunk_count;

    other.m_cur             = nullptr;
    other.m_end             = nullptr;
    other.m_head            = nullptr;
    other.m_oversized       = nullptr;
    other.m_bytes_allocated = 0;
    other.m_bytes_mapped    = 0;
    other.m_chunk_count     = 0;

    return *this;
}

arena_t::chunk_header_t* arena_t::map_chunk(std::size_t min_bytes, bool oversized) noexcept {
    std::size_t mapped = 0;
    void*       mem    = nullptr;

    if (!oversized && m_chunk_size == arena_chunk_size && min_bytes <= arena_chunk_size) {
        if (chunk_header_t* pooled = pop_pooled_chunk()) {
            pooled->next        = nullptr;
            pooled->mapped_size = arena_chunk_size;
            pooled->usable_size = arena_chunk_size;
            pooled->oversized   = false;
            m_bytes_mapped     += arena_chunk_size;
            ++m_chunk_count;

            return pooled;
        }
        mapped = arena_chunk_size;
        mem    = map_hugepage_aligned(mapped);
    } else {
        std::size_t target = oversized ? min_bytes : (min_bytes > m_chunk_size ? min_bytes : m_chunk_size);
        mapped             = round_up(target, os_page_size());
        mem                = map_pages(mapped);
    }

    if (mem == nullptr)
        std::abort();

    auto* hdr        = static_cast<chunk_header_t*>(mem);
    hdr->next        = nullptr;
    hdr->mapped_size = mapped;
    hdr->usable_size = mapped;
    hdr->oversized   = oversized;

    m_bytes_mapped += mapped;
    ++m_chunk_count;

    return hdr;
}

void arena_t::unmap_chunk(chunk_header_t* c) noexcept {
    std::size_t mapped = c->mapped_size;
    ::munmap(c, mapped);
}

void* arena_t::alloc_slow(std::size_t size, std::size_t align) noexcept {
    std::size_t pad_need = sizeof(chunk_header_t) + (align > 64u ? align : 0u) + size;
    bool        oversize = pad_need > m_chunk_size;

    if (oversize) {
        chunk_header_t* c = map_chunk(pad_need, true);
        c->next           = m_oversized;
        m_oversized       = c;

        std::uintptr_t base    = reinterpret_cast<std::uintptr_t>(c) + sizeof(chunk_header_t);
        std::uintptr_t aligned = (base + align - 1u) & ~(align - 1u);

        m_bytes_allocated += size;

        return reinterpret_cast<void*>(aligned);
    }

    chunk_header_t* c = map_chunk(pad_need, false);
    c->next           = m_head;
    m_head            = c;

    u8* base = reinterpret_cast<u8*>(c) + sizeof(chunk_header_t);
    m_cur    = base;
    m_end    = reinterpret_cast<u8*>(c) + c->usable_size;

    std::uintptr_t cur     = reinterpret_cast<std::uintptr_t>(m_cur);
    std::uintptr_t aligned = (cur + align - 1u) & ~(align - 1u);

    m_cur              = reinterpret_cast<u8*>(aligned + size);
    m_bytes_allocated += size;

    return reinterpret_cast<void*>(aligned);
}

std::string_view arena_t::copy_string(std::string_view sv) noexcept {
    char* dst = static_cast<char*>(alloc(sv.size() + 1u, 1u));
    if (!sv.empty())
        std::memcpy(dst, sv.data(), sv.size());
    dst[sv.size()] = '\0';

    return std::string_view(dst, sv.size());
}

void arena_t::protect_read_only() noexcept {
    if (m_read_only)
        return;
    m_read_only = true;
#ifdef XF_VERIFY_MEMO
    for (chunk_header_t* c = m_head; c != nullptr; c = c->next)
        ::mprotect(c, c->mapped_size, PROT_READ);
    for (chunk_header_t* c = m_oversized; c != nullptr; c = c->next)
        ::mprotect(c, c->mapped_size, PROT_READ);
#endif
}

void arena_t::unprotect_read_write() noexcept {
    if (!m_read_only)
        return;
#ifdef XF_VERIFY_MEMO
    for (chunk_header_t* c = m_head; c != nullptr; c = c->next)
        ::mprotect(c, c->mapped_size, PROT_READ | PROT_WRITE);
    for (chunk_header_t* c = m_oversized; c != nullptr; c = c->next)
        ::mprotect(c, c->mapped_size, PROT_READ | PROT_WRITE);
#endif
    m_read_only = false;
}

void arena_t::reset() noexcept {
    unprotect_read_write();
    while (m_oversized != nullptr) {
        chunk_header_t* next = m_oversized->next;
        m_bytes_mapped      -= m_oversized->mapped_size;
        --m_chunk_count;
        unmap_chunk(m_oversized);
        m_oversized = next;
    }

    if (m_head != nullptr) {
        chunk_header_t* extra = m_head->next;
        m_head->next          = nullptr;

        for (chunk_header_t* c = extra; c != nullptr; c = c->next) {
            m_bytes_mapped -= c->mapped_size;
            --m_chunk_count;
        }
        if (extra != nullptr)
            push_pooled_chunks(extra);

        m_cur = reinterpret_cast<u8*>(m_head) + sizeof(chunk_header_t);
        m_end = reinterpret_cast<u8*>(m_head) + m_head->usable_size;
    } else {
        m_cur = nullptr;
        m_end = nullptr;
    }

    m_bytes_allocated = 0;
}

void arena_t::rewind_slow(mark_t m) noexcept {
    while (m_oversized != m.oversized) {
        chunk_header_t* next = m_oversized->next;
        m_bytes_mapped      -= m_oversized->mapped_size;
        --m_chunk_count;
        unmap_chunk(m_oversized);
        m_oversized = next;
    }

    chunk_header_t* reclaim_head = nullptr;
    while (m_head != m.head) {
        chunk_header_t* next = m_head->next;
        m_bytes_mapped      -= m_head->mapped_size;
        --m_chunk_count;
        m_head->next = reclaim_head;
        reclaim_head = m_head;
        m_head       = next;
    }
    if (reclaim_head != nullptr)
        push_pooled_chunks(reclaim_head);

    m_cur             = m.cur;
    m_end             = m.end;
    m_bytes_allocated = m.bytes_allocated;
}

void arena_t::release() noexcept {
    unprotect_read_write();
    while (m_oversized != nullptr) {
        chunk_header_t* next = m_oversized->next;
        unmap_chunk(m_oversized);
        m_oversized = next;
    }

    chunk_header_t* chunks = m_head;
    m_head                 = nullptr;
    if (chunks != nullptr)
        push_pooled_chunks(chunks);

    m_cur             = nullptr;
    m_end             = nullptr;
    m_bytes_allocated = 0;
    m_bytes_mapped    = 0;
    m_chunk_count     = 0;
}

void flush_thread_arena_stash() noexcept {
    tls_chunk_stash_t& st = tls_stash();
    if (st.head != nullptr) {
        arena_t::chunk_header_t* h = st.head;
        st.head                    = nullptr;
        st.count                   = 0u;
        push_global_chunks(h);
    }
}

void release_arena_pool_parallel(u32 threads, const madvise_span_t* extra,
                                 std::size_t extra_count) noexcept {
    flush_thread_arena_stash();

    struct raw_span_t {
        std::uintptr_t addr = 0u;
        std::size_t    len  = 0u;
    };
    std::vector<raw_span_t> raw;
    {
        std::lock_guard<std::mutex> lk(g_chunk_pool_mu);
        raw.reserve(g_chunk_pool_count + extra_count);
        while (g_chunk_pool_head != nullptr) {
            raw.push_back(raw_span_t{reinterpret_cast<std::uintptr_t>(g_chunk_pool_head),
                                     g_chunk_pool_head->mapped_size});
            g_chunk_pool_head = g_chunk_pool_head->next;
        }
        g_chunk_pool_count = 0u;
    }
    for (std::size_t i = 0u; i < extra_count; ++i) {
        if (extra[i].addr != nullptr && extra[i].len > 0u)
            raw.push_back(raw_span_t{reinterpret_cast<std::uintptr_t>(extra[i].addr), extra[i].len});
    }
    if (raw.empty())
        return;

    // Sort and coalesce contiguous chunks so we issue ~16-24 large madvise() calls instead of ~400,
    // cutting cross-core TLB shootdowns while still giving every live worker a ~32 MiB slice.
    std::sort(raw.begin(), raw.end(), [](const raw_span_t& a, const raw_span_t& b) {
        return a.addr < b.addr;
    });

    constexpr std::size_t   k_slice_max = 32u * 1024u * 1024u;
    std::vector<raw_span_t> slices;
    slices.reserve(32u);
    std::size_t i = 0u;
    while (i < raw.size()) {
        std::uintptr_t start = raw[i].addr;
        std::uintptr_t end   = start + raw[i].len;
        ++i;
        while (i < raw.size() && raw[i].addr == end) {
            end += raw[i].len;
            ++i;
        }
        while (start < end) {
            std::size_t take = std::min<std::size_t>(end - start, k_slice_max);
            slices.push_back(raw_span_t{start, take});
            start += take;
        }
    }

    thread_pool_t::global().parallel_for(slices.size(), threads, [&](std::size_t idx) {
#ifdef MADV_DONTNEED
        ::madvise(reinterpret_cast<void*>(slices[idx].addr), slices[idx].len, MADV_DONTNEED);
#endif
    });
}

} // namespace xf
