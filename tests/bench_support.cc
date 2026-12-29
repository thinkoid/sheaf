#include <chrono>
#include <cstdio>
#include <string>
#include <string_view>
#include <vector>

#include "xf/support/arena.hh"
#include "xf/support/interner.hh"
#include "xf/support/slab.hh"

namespace {

using clock_t = std::chrono::steady_clock;

double elapsed_ns(clock_t::time_point t0, clock_t::time_point t1) {
    return std::chrono::duration<double, std::nano>(t1 - t0).count();
}

void bench_arena(std::size_t iters) {
    xf::arena_t a;
    auto        t0   = clock_t::now();
    std::size_t sink = 0;

    for (std::size_t i = 0; i < iters; ++i) {
        void* p = a.alloc(64u, 8u);
        sink   ^= reinterpret_cast<std::uintptr_t>(p);
    }

    auto   t1    = clock_t::now();
    double ns    = elapsed_ns(t0, t1);
    double ns_op = ns / static_cast<double>(iters);
    double gbps  = (static_cast<double>(iters) * 64.0) / ns;

    std::printf("arena_64B:       iters=%zu  %.2f ns/alloc  %.2f GB/s  chunks=%zu (sink=%zu)\n",
                iters, ns_op, gbps, a.chunk_count(), sink & 1u);
}

void bench_slab(std::size_t iters) {
    auto        t0   = clock_t::now();
    std::size_t sink = 0;

    for (std::size_t i = 0; i < iters; ++i) {
        void* p = xf::slab_alloc(48u);
        sink   ^= reinterpret_cast<std::uintptr_t>(p);
        xf::slab_free(p, 48u);
    }

    auto   t1    = clock_t::now();
    double ns_op = elapsed_ns(t0, t1) / static_cast<double>(iters);

    std::printf("slab_48B_pair:   iters=%zu  %.2f ns/pair   (sink=%zu)\n",
                iters, ns_op, sink & 1u);
}

void bench_interner(std::size_t unique_count, std::size_t lookup_rounds) {
    std::vector<std::string> corpus;
    corpus.reserve(unique_count);
    for (std::size_t i = 0; i < unique_count; ++i)
        corpus.push_back("identifier_symbol_" + std::to_string(i));

    xf::interner_t in(unique_count * 2u);
    auto           t0 = clock_t::now();
    xf::u64        s1 = 0;

    for (const std::string& str : corpus)
        s1 += in.intern(str);

    auto   t1        = clock_t::now();
    double intern_ns = elapsed_ns(t0, t1) / static_cast<double>(unique_count);

    auto    t2 = clock_t::now();
    xf::u64 s2 = 0;
    for (std::size_t r = 0; r < lookup_rounds; ++r) {
        for (const std::string& str : corpus)
            s2 += in.find(str);
    }
    auto   t3      = clock_t::now();
    double find_ns = elapsed_ns(t2, t3) / static_cast<double>(unique_count * lookup_rounds);

    xf::interner_image_t img = in.export_image();
    xf::interner_t       overlaid;
    overlaid.attach_base(img.view());

    auto    t4 = clock_t::now();
    xf::u64 s3 = 0;
    for (std::size_t r = 0; r < lookup_rounds; ++r) {
        for (const std::string& str : corpus)
            s3 += overlaid.find(str);
    }
    auto   t5      = clock_t::now();
    double base_ns = elapsed_ns(t4, t5) / static_cast<double>(unique_count * lookup_rounds);

    std::printf("interner_insert: n=%zu  %.2f ns/sym  (sum=%llu)\n",
                unique_count, intern_ns, static_cast<unsigned long long>(s1));
    std::printf("interner_find:   n=%zu  %.2f ns/lookup (sum=%llu)\n",
                unique_count * lookup_rounds, find_ns, static_cast<unsigned long long>(s2));
    std::printf("interner_base:   n=%zu  %.2f ns/lookup (sum=%llu)\n",
                unique_count * lookup_rounds, base_ns, static_cast<unsigned long long>(s3));
}

} // namespace

int main(int argc, char** argv) {
    bool smoke = false;
    for (int i = 1; i < argc; ++i) {
        if (std::string_view(argv[i]) == "--smoke")
            smoke = true;
    }

#ifdef XF_VERIFY_MEMO
    smoke = true;
#endif

    if (smoke) {
        bench_arena(100000u);
        bench_slab(100000u);
        bench_interner(500u, 2u);
    } else {
        bench_arena(2000000u);
        bench_slab(2000000u);
        bench_interner(50000u, 10u);
    }

    return 0;
}
