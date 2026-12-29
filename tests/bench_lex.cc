#include <chrono>
#include <cstdio>
#include <string>
#include <string_view>

#include "xf/lex/lexer.hh"
#include "xf/support/interner.hh"

namespace {

using clock_t = std::chrono::steady_clock;

std::string build_corpus(std::size_t target_bytes) {
    static constexpr std::string_view unit =
        "namespace xf_bench {\n"
        "struct node_t { int kind; unsigned flags; long value; const char* name; };\n"
        "static inline long eval_node(const node_t* n, long acc) {\n"
        "    if (n == nullptr) return acc;\n"
        "    for (int i = 0; i < 16; ++i) {\n"
        "        acc = (acc * 33) ^ (n->value + i);\n"
        "        if ((n->flags & 0x3u) == 1u) acc += n->kind;\n"
        "    }\n"
        "    return acc;\n"
        "}\n"
        "} // namespace xf_bench\n";

    std::string out;
    out.reserve(target_bytes + unit.size());
    while (out.size() < target_bytes)
        out.append(unit);

    return out;
}

void run_bench(const std::string& corpus, xf::u32 jobs, int rounds) {
    double                best_cold = 1e9;
    double                best_warm = 1e9;
    std::size_t           tok_count = 0;
    xf::pod_vec_t<xf::token_t> reusable;

    for (int r = 0; r < rounds; ++r) {
        xf::interner_t in(4096u);
        xf::seed_known_symbols(in);

        xf::lex_options_t opts;
        opts.jobs          = jobs;
        opts.link_brackets = true;

        auto             t0  = clock_t::now();
        xf::lex_result_t res = xf::lex_buffer(corpus, 1u, in, nullptr, opts);
        auto             t1  = clock_t::now();

        double sec = std::chrono::duration<double>(t1 - t0).count();
        if (sec < best_cold)
            best_cold = sec;
        tok_count = res.tokens.size();
    }

    for (int r = 0; r < rounds; ++r) {
        xf::interner_t in(4096u);
        xf::seed_known_symbols(in);

        xf::lex_options_t opts;
        opts.jobs          = jobs;
        opts.link_brackets = true;

        auto t0 = clock_t::now();
        xf::lex_buffer_into(corpus, 1u, in, reusable, nullptr, opts);
        auto t1 = clock_t::now();

        double sec = std::chrono::duration<double>(t1 - t0).count();
        if (sec < best_warm)
            best_warm = sec;
    }

    double mb = static_cast<double>(corpus.size()) / (1024.0 * 1024.0);
    std::printf("lex_jobs=%u:  %.2f MiB  cold=%.2f MB/s (%.2f Mtok/s)  warm=%.2f MB/s (%.2f Mtok/s)  tokens=%zu\n",
                jobs, mb,
                mb / best_cold, (static_cast<double>(tok_count) / 1e6) / best_cold,
                mb / best_warm, (static_cast<double>(tok_count) / 1e6) / best_warm,
                tok_count);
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

    std::string corpus = build_corpus(smoke ? 512u * 1024u : 8u * 1024u * 1024u);
    int         rounds = smoke ? 1 : 5;

    run_bench(corpus, 1u, rounds);
    run_bench(corpus, 4u, rounds);

    return 0;
}
