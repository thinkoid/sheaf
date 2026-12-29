#include <cassert>
#include <string>

#include "xf/support/diag.hh"
#include "xf/support/source_map.hh"

namespace {

void test_source_map_multiline_and_files() {
    xf::source_map_t sm;

    xf::file_id_t f1 = sm.add_buffer("a.cc", "int x = 1;\nint y = foo + 2;\n");
    xf::file_id_t f2 = sm.add_buffer("b.cc", "line1\r\nline2\r\nlast");

    assert(f1 == 1 && f2 == 2);
    assert(sm.file_count() == 2);

    xf::u32 b1 = sm.base_offset(f1);
    xf::u32 b2 = sm.base_offset(f2);
    assert(b2 > b1 + sm.content(f1).size());

    // Resolve "foo" on line 2 of a.cc ("int y = foo + 2;").
    xf::u32        foo_off = b1 + 11u + 8u;
    xf::line_col_t loc     = sm.resolve(foo_off);
    assert(loc.valid());
    assert(loc.file_id == f1);
    assert(loc.filename == "a.cc");
    assert(loc.line == 2);
    assert(loc.col == 9);
    assert(sm.slice(xf::span_t{foo_off, foo_off + 3u}) == "foo");

    // EOF offset of f1 still resolves inside f1.
    xf::line_col_t eof1 = sm.resolve(b1 + static_cast<xf::u32>(sm.content(f1).size()));
    assert(eof1.valid() && eof1.file_id == f1 && eof1.line == 3 && eof1.col == 1);

    // CRLF handling in b.cc.
    assert(sm.line_text(f2, 1) == "line1");
    assert(sm.line_text(f2, 2) == "line2");
    assert(sm.line_text(f2, 3) == "last");

    xf::line_col_t b2_l2 = sm.resolve(b2 + 7u);
    assert(b2_l2.file_id == f2 && b2_l2.line == 2 && b2_l2.col == 1);

    // Missing file returns std::unexpected.
    auto missing = sm.load_file("/nonexistent/sheaf/missing.cc");
    assert(!missing.has_value());
}

void test_diag_formatting_and_counts() {
    xf::source_map_t  sm;
    xf::file_id_t     f1 = sm.add_buffer("test.cc", "int x = undeclared;\n");
    xf::u32           b1 = sm.base_offset(f1);
    xf::diag_engine_t diag(sm);
    diag.set_capture(true);

    xf::span_t sp{b1 + 8u, b1 + 18u};
    diag.error(sp, "use of undeclared identifier 'undeclared'");

    assert(diag.has_errors());
    assert(diag.error_count() == 1);
    assert(diag.warning_count() == 0);

    std::string expected =
        "test.cc:1:9: error: use of undeclared identifier 'undeclared'\n"
        "    int x = undeclared;\n"
        "            ^~~~~~~~~~\n";
    assert(diag.captured_text() == expected);

    // Test -Werror upgrade and locationless diagnostic.
    diag.clear();
    diag.set_warnings_as_errors(true);
    diag.warning(xf::span_t{}, "unused option");
    assert(diag.error_count() == 1);
    assert(diag.warning_count() == 0);
    assert(diag.captured_text() == "xf: error: unused option\n");
}

} // namespace

int main() {
    test_source_map_multiline_and_files();
    test_diag_formatting_and_counts();

    return 0;
}
