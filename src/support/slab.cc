#include "xf/support/slab.hh"

#include <cstdlib>
#include <new>
#include <sys/mman.h>

#if defined(__SANITIZE_ADDRESS__)
#    define XF_HAS_ASAN 1
#elif defined(__has_feature)
#    if __has_feature(address_sanitizer)
#        define XF_HAS_ASAN 1
#    endif
#endif

#ifdef XF_HAS_ASAN
#    include <sanitizer/asan_interface.h>
#endif

namespace xf {

namespace {

inline constexpr std::size_t slab_chunk_size = 2u * 1024u * 1024u;
inline constexpr std::size_t slab_refill_cap = 4096u;

void poison_region(void* p, std::size_t n) noexcept {
#ifdef XF_HAS_ASAN
    __asan_poison_memory_region(p, n);
#else
    (void)p;
    (void)n;
#endif
}

void unpoison_region(void* p, std::size_t n) noexcept {
#ifdef XF_HAS_ASAN
    __asan_unpoison_memory_region(p, n);
#else
    (void)p;
    (void)n;
#endif
}

struct free_node_t {
    free_node_t* next;
};

struct slab_chunk_t {
    slab_chunk_t* next;
    std::size_t   mapped_size;
};

struct alignas(64) slab_pool_t {
    free_node_t*  free_lists[slab_class_count]{};
    slab_chunk_t* chunks        = nullptr;
    u8*           cur           = nullptr;
    u8*           end           = nullptr;
    std::size_t   active_allocs = 0;
    std::size_t   chunk_count   = 0;
    std::size_t   bytes_mapped  = 0;

    ~slab_pool_t() noexcept {
        while (chunks != nullptr) {
            slab_chunk_t* next = chunks->next;
            std::size_t   sz   = chunks->mapped_size;
            unpoison_region(chunks, sz);
            ::munmap(chunks, sz);
            chunks = next;
        }
    }

    void map_new_chunk() noexcept {
        void* mem = ::mmap(nullptr, slab_chunk_size, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (mem == MAP_FAILED)
            std::abort();

#ifdef MADV_HUGEPAGE
        ::madvise(mem, slab_chunk_size, MADV_HUGEPAGE);
#endif

        auto* c        = static_cast<slab_chunk_t*>(mem);
        c->next        = chunks;
        c->mapped_size = slab_chunk_size;
        chunks         = c;

        cur = reinterpret_cast<u8*>(c) + 64u;
        end = reinterpret_cast<u8*>(c) + slab_chunk_size;
        poison_region(cur, static_cast<std::size_t>(end - cur));

        ++chunk_count;
        bytes_mapped += slab_chunk_size;
    }

    void refill(std::size_t cls) noexcept {
        std::size_t slot_size = (cls + 1u) * slab_step;
        std::size_t batch     = slab_refill_cap / slot_size;
        if (batch < 4u)
            batch = 4u;

        std::size_t bytes = batch * slot_size;
        if (cur == nullptr || static_cast<std::size_t>(end - cur) < slot_size)
            map_new_chunk();

        std::size_t avail = static_cast<std::size_t>(end - cur);
        if (bytes > avail)
            batch = avail / slot_size;

        u8*          p    = cur;
        free_node_t* head = free_lists[cls];

        for (std::size_t i = 0; i < batch; ++i) {
            unpoison_region(p, slot_size);
            auto* node = reinterpret_cast<free_node_t*>(p);
            node->next = head;
            poison_region(p, slot_size);
            head = node;
            p   += slot_size;
        }

        cur             = p;
        free_lists[cls] = head;
    }

    void* alloc_small(std::size_t size) noexcept {
        std::size_t req = size == 0 ? 1u : size;
        std::size_t cls = (req - 1u) / slab_step;

        if (free_lists[cls] == nullptr)
            refill(cls);

        std::size_t  slot_size = (cls + 1u) * slab_step;
        free_node_t* node      = free_lists[cls];

        unpoison_region(node, slot_size);
        free_lists[cls] = node->next;
        ++active_allocs;

        return node;
    }

    void free_small(void* ptr, std::size_t size) noexcept {
        std::size_t req       = size == 0 ? 1u : size;
        std::size_t cls       = (req - 1u) / slab_step;
        std::size_t slot_size = (cls + 1u) * slab_step;

        auto* node      = static_cast<free_node_t*>(ptr);
        node->next      = free_lists[cls];
        free_lists[cls] = node;
        poison_region(node, slot_size);

        if (active_allocs > 0)
            --active_allocs;
    }
};

slab_pool_t& thread_pool() noexcept {
    thread_local slab_pool_t pool;

    return pool;
}

} // namespace

void* slab_alloc(std::size_t size) noexcept {
    if (size > slab_max_size)
        return ::operator new(size, std::nothrow);

    return thread_pool().alloc_small(size);
}

void slab_free(void* ptr, std::size_t size) noexcept {
    if (ptr == nullptr)
        return;

    if (size > slab_max_size) {
        ::operator delete(ptr);
        return;
    }

    thread_pool().free_small(ptr, size);
}

slab_stats_t slab_thread_stats() noexcept {
    slab_pool_t& pool = thread_pool();

    return slab_stats_t{
        pool.active_allocs,
        pool.chunk_count,
        pool.bytes_mapped,
    };
}

} // namespace xf
