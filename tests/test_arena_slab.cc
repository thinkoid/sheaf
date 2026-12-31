#include <cassert>
#include <cstdint>
#include <cstring>
#include <thread>
#include <vector>

#include "xf/support/arena.hh"
#include "xf/support/slab.hh"

namespace {

struct alignas(64) node64_t {
    xf::u64 words[8];
};

void test_arena_basic() {
    xf::arena_t a;
    assert(a.bytes_allocated() == 0);
    assert(a.bytes_mapped() == 0);
    assert(a.chunk_count() == 0);

    auto* first = a.make<node64_t>();
    assert(first != nullptr);
    assert(reinterpret_cast<std::uintptr_t>(first) % 64u == 0);
    assert(a.chunk_count() == 1);
    assert(a.bytes_mapped() == xf::arena_chunk_size);

    // Chunk base must be 2 MiB aligned for THP.
    std::uintptr_t chunk_base = reinterpret_cast<std::uintptr_t>(first) - 64u;
    assert(chunk_base % xf::arena_chunk_size == 0);

    first->words[0] = 0x1122334455667788ULL;

    // Force multiple 2 MiB chunks and check pointer stability of earlier allocations.
    std::vector<xf::u64*> ptrs;
    ptrs.reserve(40000);
    for (xf::u64 i = 0; i < 40000; ++i) {
        auto* p = a.make<xf::u64>(i * 7u + 3u);
        assert(reinterpret_cast<std::uintptr_t>(p) % alignof(xf::u64) == 0);
        ptrs.push_back(p);
    }

    // Allocate across chunk boundary (> 4 MiB total).
    for (int i = 0; i < 4000; ++i) {
        void* z = a.alloc_zeroed(1024u, 16u);
        auto* b = static_cast<xf::u8*>(z);
        assert(b[0] == 0 && b[511] == 0 && b[1023] == 0);
    }

    assert(a.chunk_count() >= 3);
    assert(first->words[0] == 0x1122334455667788ULL);
    for (xf::u64 i = 0; i < ptrs.size(); ++i)
        assert(*ptrs[i] == i * 7u + 3u);

    // Copy string is NUL-terminated and pointer-stable.
    std::string_view s = a.copy_string("sheaf-arena");
    assert(s == "sheaf-arena");
    assert(s.data()[s.size()] == '\0');

    // Oversized allocation (> 2 MiB) lands in dedicated oversized list.
    std::size_t before_chunks = a.chunk_count();
    void*       big           = a.alloc_zeroed(3u * 1024u * 1024u, 64u);
    assert(big != nullptr);
    assert(reinterpret_cast<std::uintptr_t>(big) % 64u == 0);
    assert(a.chunk_count() == before_chunks + 1u);

    // Reset keeps one base chunk mapped and unmaps secondary + oversized chunks.
    a.reset();
    assert(a.bytes_allocated() == 0);
    assert(a.chunk_count() == 1);
    assert(a.bytes_mapped() == xf::arena_chunk_size);

    // Release unmaps everything (or returns standard chunks to pool).
    a.release();
    assert(a.bytes_allocated() == 0);
    assert(a.chunk_count() == 0);
    assert(a.bytes_mapped() == 0);

    // Mark/rewind across multiple chunks and oversized allocations.
    auto* keep = a.make<xf::u64>(0xdeadbeefULL);
    auto  m1   = a.mark();
    std::size_t bytes_at_m1  = a.bytes_allocated();
    std::size_t chunks_at_m1 = a.chunk_count();
    for (int i = 0; i < 4000; ++i)
        (void)a.alloc(1024u, 16u);
    (void)a.alloc(3u * 1024u * 1024u, 64u);
    assert(a.chunk_count() > chunks_at_m1);
    a.rewind(m1);
    assert(a.bytes_allocated() == bytes_at_m1);
    assert(a.chunk_count() == chunks_at_m1);
    assert(*keep == 0xdeadbeefULL);
    auto* next = a.make<xf::u64>(0xcafebabeULL);
    assert(*keep == 0xdeadbeefULL && *next == 0xcafebabeULL);
    a.release();
}

void test_arena_move() {
    xf::arena_t a;
    int*        p = a.make<int>(42);

    xf::arena_t b(std::move(a));
    assert(a.chunk_count() == 0);
    assert(a.bytes_mapped() == 0);
    assert(*p == 42);
    assert(b.chunk_count() == 1);

    xf::arena_t c;
    c = std::move(b);
    assert(b.chunk_count() == 0);
    assert(*p == 42);
    assert(c.chunk_count() == 1);
}

void test_slab_single_thread() {
    // Exercise every size class from 1 to 1024 plus large fallback.
    std::vector<std::pair<void*, std::size_t>> live;
    for (std::size_t sz = 1; sz <= xf::slab_max_size; sz += 7) {
        void* p = xf::slab_alloc(sz);
        assert(p != nullptr);
        std::memset(p, static_cast<int>(sz & 0xffu), sz);
        live.emplace_back(p, sz);
    }

    // Large fallback (> slab_max_size).
    void* large = xf::slab_alloc(4096u);
    assert(large != nullptr);
    std::memset(large, 0x5a, 4096u);
    xf::slab_free(large, 4096u);

    for (auto [p, sz] : live) {
        auto* bytes = static_cast<xf::u8*>(p);
        assert(bytes[0] == static_cast<xf::u8>(sz & 0xffu));
        assert(bytes[sz - 1u] == static_cast<xf::u8>(sz & 0xffu));
        xf::slab_free(p, sz);
    }

    xf::slab_stats_t st = xf::slab_thread_stats();
    assert(st.active_allocs == 0);
    assert(st.chunk_count >= 1);

    // Freed slot should be recycled immediately in LIFO order.
    void* a = xf::slab_alloc(48u);
    xf::slab_free(a, 48u);
    void* b = xf::slab_alloc(48u);
    assert(a == b);
    xf::slab_free(b, 48u);
}

void test_slab_multithreaded() {
    constexpr int            num_threads = 4;
    std::vector<std::thread> workers;

    for (int t = 0; t < num_threads; ++t) {
        workers.emplace_back([t]() {
            std::vector<std::pair<void*, std::size_t>> ptrs;
            ptrs.reserve(1000);

            for (int iter = 0; iter < 5; ++iter) {
                for (int i = 0; i < 200; ++i) {
                    std::size_t sz = static_cast<std::size_t>(((i * 13 + t * 7) % 1024) + 1);
                    void*       p  = xf::slab_alloc(sz);
                    assert(p != nullptr);
                    std::memset(p, (t + i) & 0xff, sz);
                    ptrs.emplace_back(p, sz);
                }

                for (auto [p, sz] : ptrs)
                    xf::slab_free(p, sz);
                ptrs.clear();
            }

            xf::slab_stats_t st = xf::slab_thread_stats();
            assert(st.active_allocs == 0);
        });
    }

    for (auto& w : workers)
        w.join();
}

} // namespace

int main() {
    test_arena_basic();
    test_arena_move();
    test_slab_single_thread();
    test_slab_multithreaded();

    return 0;
}
