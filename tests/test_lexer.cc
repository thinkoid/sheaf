#include <cassert>
#include <string>
#include <vector>

#include "xf/lex/lexer.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"

namespace {

void test_tokens_punctuators_and_literals() {
    xf::interner_t in;
    xf::seed_known_symbols(in);

    assert(xf::known_name_class(xf::sym_kw_int) == xf::nc_keyword);
    assert(xf::known_name_class(xf::sym_pp_define) == xf::nc_pp_special);

    std::string src =
        "int x = 1'000'000;\n"
        "auto cmp = (a <=> b) && (p->*m) || (o.*f);\n"
        "const char* raw = R\"tag(hello )\" world)tag\";\n"
        "const char* u8s = u8\"abc\";\n"
        "int spliced = foo\\\nbar;\n"
        "// line comment\n"
        "/* block * comment */ a >>= 2; b <<= 1; ... :: ##\n";

    xf::source_map_t  sm;
    xf::file_id_t     fid = sm.add_buffer("lex.cc", src);
    xf::diag_engine_t diag(sm);

    xf::lex_result_t res = xf::lex_buffer(sm.content(fid), sm.base_offset(fid), in, &diag);
    assert(!diag.has_errors());
    assert(!res.has_directives);
    assert(!res.tokens.empty());
    assert(res.tokens.back().kind == xf::tok_kind_t::eof);

    auto find_kind = [&](xf::tok_kind_t k) -> bool {
        for (const auto& t : res.tokens) {
            if (t.kind == k)
                return true;
        }
        return false;
    };

    assert(find_kind(xf::tok_kind_t::spaceship));
    assert(find_kind(xf::tok_kind_t::arrow_star));
    assert(find_kind(xf::tok_kind_t::dot_star));
    assert(find_kind(xf::tok_kind_t::greater_greater_eq));
    assert(find_kind(xf::tok_kind_t::less_less_eq));
    assert(find_kind(xf::tok_kind_t::ellipsis));
    assert(find_kind(xf::tok_kind_t::colon_colon));
    assert(find_kind(xf::tok_kind_t::hash_hash));

    // Verify spliced identifier "foobar", digit-separated number, and raw string.
    assert(in.find("foobar") != xf::sym_invalid);
    assert(in.find("1'000'000") != xf::sym_invalid);
    assert(in.find("R\"tag(hello )\" world)tag\"") != xf::sym_invalid);
    assert(in.find("u8\"abc\"") != xf::sym_invalid);
}

void test_bracket_linking() {
    xf::interner_t in;
    xf::seed_known_symbols(in);

    std::string      src = "void f(int a[10]) { if ((a[0] + 1)) { return; } }\n";
    xf::lex_result_t res = xf::lex_buffer(src, 1u, in);

    std::size_t linked_opens = 0;
    for (std::size_t i = 0; i < res.tokens.size(); ++i) {
        const xf::token_t& t = res.tokens[i];
        if (xf::is_open_bracket(t.kind)) {
            assert(t.ival > 0);
            std::size_t        close_i = static_cast<std::size_t>(static_cast<xf::i64>(i) + t.ival);
            const xf::token_t& c       = res.tokens[close_i];
            assert(c.kind == xf::matching_close(t.kind));
            assert(c.ival == -t.ival);
            ++linked_opens;
        }
    }
    assert(linked_opens == 7u);
}

void test_lazy_body_and_materialize() {
    xf::interner_t    in;
    xf::seed_known_symbols(in);
    xf::source_map_t  sm;
    xf::diag_engine_t diag(sm);

    std::string src =
        "struct S {\n"
        "    int foo(int x) { const char* s = \"}\"; return x + 1; }\n"
        "};\n";
    xf::file_id_t fid = sm.add_buffer("lazy.cc", src);

    xf::lex_options_t opts;
    opts.defer_bodies    = true;
    opts.defer_min_depth = 1u;

    xf::lex_result_t res = xf::lex_buffer(sm.content(fid), sm.base_offset(fid), in, &diag, opts);
    assert(!diag.has_errors());

    std::size_t lazy_count = 0;
    for (const auto& t : res.tokens) {
        if (t.kind == xf::tok_kind_t::lazy_body) {
            ++lazy_count;
            auto mat = xf::materialize_lazy_body(t, sm, in, &diag, true);
            assert(!diag.has_errors());
            assert(!mat.empty());
            assert(mat.front().kind == xf::tok_kind_t::l_brace);
            assert(mat.back().kind == xf::tok_kind_t::r_brace);
            assert(mat.front().ival == static_cast<xf::i64>(mat.size() - 1u));
            assert(in.find("return") == xf::sym_kw_return);
        }
    }
    assert(lazy_count == 1u);
}

void test_parallel_chunk_equivalence() {
    std::string big;
    big.reserve(400u * 1024u);
    for (int i = 0; i < 6000; ++i) {
        big += "int func_" + std::to_string(i) + "(int a, int b) { return a + b + "
             + std::to_string(i) + "; }\n";
    }
    assert(big.size() >= 256u * 1024u);

    xf::interner_t in_serial;
    xf::seed_known_symbols(in_serial);
    xf::lex_options_t o1;
    o1.jobs = 1u;
    xf::lex_result_t r1 = xf::lex_buffer(big, 1u, in_serial, nullptr, o1);

    xf::interner_t in_par;
    xf::seed_known_symbols(in_par);
    xf::lex_options_t o4;
    o4.jobs = 4u;
    xf::lex_result_t r4 = xf::lex_buffer(big, 1u, in_par, nullptr, o4);

    assert(r1.tokens.size() == r4.tokens.size());
    for (std::size_t i = 0; i < r1.tokens.size(); ++i) {
        assert(r1.tokens[i].kind == r4.tokens[i].kind);
        assert(r1.tokens[i].offset == r4.tokens[i].offset);
        assert(r1.tokens[i].ival == r4.tokens[i].ival);
        assert(xf::token_spelling(r1.tokens[i], in_serial)
               == xf::token_spelling(r4.tokens[i], in_par));
    }
}

} // namespace

int main() {
    test_tokens_punctuators_and_literals();
    test_bracket_linking();
    test_lazy_body_and_materialize();
    test_parallel_chunk_equivalence();

    return 0;
}
