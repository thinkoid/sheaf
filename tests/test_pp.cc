#include <cassert>
#include <filesystem>
#include <fstream>
#include <string>

#include "xf/lex/pp.hh"
#include "xf/lex/token_image.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"

namespace {

std::string run_pp(const std::string& src, xf::pp_config_t cfg = {}) {
    xf::source_map_t  sm;
    xf::interner_t    in;
    xf::diag_engine_t diag(sm);
    diag.set_capture(true);

    xf::file_id_t       fid = sm.add_buffer("input.cc", src);
    xf::preprocessor_t  pp(sm, in, diag, std::move(cfg));
    auto                toks = pp.preprocess_file(fid);

    assert(!diag.has_errors() && diag.captured_text().c_str());

    return xf::format_preprocessed(toks, in);
}

void test_macros_hideset_paste_va_opt() {
    std::string src =
        "#define SELF SELF + 1\n"
        "#define A B\n"
        "#define B A\n"
        "#define CAT2(x, y) x##y\n"
        "#define CAT(x, y) CAT2(x, y)\n"
        "#define STR(x) #x\n"
        "#define EMPTY\n"
        "#define CALL_OPT(fn, ...) fn(1 __VA_OPT__(,) __VA_ARGS__)\n"
        "#define CALL_GNU(fn, ...) fn(1, ##__VA_ARGS__)\n"
        "int v1 = SELF;\n"
        "int v2 = A;\n"
        "int CAT(foo_, 42) = 7;\n"
        "const char* s1 = STR(hello   \"world\" + 1);\n"
        "int c1 = CALL_OPT(g);\n"
        "int c2 = CALL_OPT(g, EMPTY);\n"
        "int c3 = CALL_OPT(g, 2, 3);\n"
        "int c4 = CALL_GNU(g);\n"
        "int c5 = CALL_GNU(g, 9);\n";

    std::string out = run_pp(src);
    assert(out.find("int v1 = SELF + 1;") != std::string::npos);
    assert(out.find("int v2 = A;") != std::string::npos);
    assert(out.find("int foo_42 = 7;") != std::string::npos);
    assert(out.find("const char* s1 = \"hello \\\"world\\\" + 1\";") != std::string::npos);
    assert(out.find("int c1 = g(1 );") != std::string::npos
           || out.find("int c1 = g(1);") != std::string::npos);
    assert(out.find("int c2 = g(1 );") != std::string::npos
           || out.find("int c2 = g(1);") != std::string::npos);
    assert(out.find("int c3 = g(1 , 2, 3);") != std::string::npos
           || out.find("int c3 = g(1, 2, 3);") != std::string::npos);
    assert(out.find("int c4 = g(1);") != std::string::npos);
    assert(out.find("int c5 = g(1, 9);") != std::string::npos);
}

void test_if_expr_and_c23_elifdef() {
    std::string src =
        "#define X 10\n"
        "#if (0 && (1 / 0)) || (1 ? (X * 2 == 20 && 'A' == 0x41) : (1 / 0))\n"
        "int ok1 = 1;\n"
        "#endif\n"
        "#if -1 < 0U\n"
        "int bad_unsigned = 1;\n"
        "#else\n"
        "int ok_unsigned = 1;\n"
        "#endif\n"
        "#ifdef NOPE\n"
        "int bad2 = 1;\n"
        "#elifdef X\n"
        "int ok_elifdef = 1;\n"
        "#endif\n"
        "#ifdef X\n"
        "#undef X\n"
        "#endif\n"
        "#ifdef X\n"
        "int bad3 = 1;\n"
        "#elifndef X\n"
        "int ok_elifndef = 1;\n"
        "#endif\n";

    std::string out = run_pp(src);
    assert(out.find("int ok1 = 1;") != std::string::npos);
    assert(out.find("int ok_unsigned = 1;") != std::string::npos);
    assert(out.find("bad_unsigned") == std::string::npos);
    assert(out.find("int ok_elifdef = 1;") != std::string::npos);
    assert(out.find("int ok_elifndef = 1;") != std::string::npos);
}

void test_includes_guards_embed_and_xfi() {
    std::filesystem::path tmp = std::filesystem::temp_directory_path() / "xf_test_pp_tmp";
    std::filesystem::remove_all(tmp);
    std::filesystem::create_directories(tmp / "inc1");
    std::filesystem::create_directories(tmp / "inc2");

    // Guarded header.
    {
        std::ofstream f(tmp / "inc1" / "guarded.h");
        f << "#ifndef GUARD_H\n#define GUARD_H\nint guarded_decl;\n#endif\n";
    }
    // #pragma once via _Pragma.
    {
        std::ofstream f(tmp / "inc1" / "once.h");
        f << "_Pragma(\"once\")\nint once_decl;\n";
    }
    // Shadowed header for #include_next.
    {
        std::ofstream f(tmp / "inc1" / "chain.h");
        f << "int first_chain;\n#include_next \"chain.h\"\n";
    }
    {
        std::ofstream f(tmp / "inc2" / "chain.h");
        f << "int second_chain;\n";
    }
    // Unguarded X-macro header (tests header token cache replay).
    {
        std::ofstream f(tmp / "inc1" / "xitem.h");
        f << "ITEM(val)\n";
    }
    // Binary resource for #embed (4 bytes: 0x41, 0x42, 0x00, 0xff) and empty file.
    {
        std::ofstream f(tmp / "inc1" / "blob.bin", std::ios::binary);
        const char    raw[4] = {'A', 'B', '\0', static_cast<char>(0xff)};
        f.write(raw, 4);
    }
    {
        std::ofstream f(tmp / "inc1" / "empty.bin", std::ios::binary);
    }

    // Build a binary .xfi token image containing a virtual header.
    std::filesystem::path xfi_path = tmp / "std.xfi";
    {
        xf::token_image_builder_t builder(true);
        builder.add_header("xf_virtual.hh",
                           "#pragma once\n"
                           "namespace xf_virt { constexpr int magic = 777; }\n");
        auto wr = builder.write_file(xfi_path.string());
        assert(wr.has_value());
    }

    auto opened = xf::token_image_file_t::open(xfi_path.string());
    assert(opened.has_value());

    xf::source_map_t  sm;
    xf::interner_t    in;
    in.attach_base(opened->interner_base());
    xf::diag_engine_t diag(sm);

    xf::pp_config_t cfg;
    cfg.include_dirs.push_back((tmp / "inc1").string());
    cfg.include_dirs.push_back((tmp / "inc2").string());
    cfg.header_image = &(*opened);

    std::string main_src =
        "#include <xf_virtual.hh>\n"
        "#include <xf_virtual.hh>\n"
        "#include \"guarded.h\"\n"
        "#include \"guarded.h\"\n"
        "#include \"once.h\"\n"
        "#include \"once.h\"\n"
        "#include \"chain.h\"\n"
        "#define ITEM(n) int n = __COUNTER__;\n"
        "#include \"xitem.h\"\n"
        "#include \"xitem.h\"\n"
        "#if __has_include(\"guarded.h\") && __has_embed(\"blob.bin\") == 1 && __has_embed(\"empty.bin\") == 2\n"
        "unsigned char data[] = {\n"
        "#embed \"blob.bin\" limit(3) prefix(9,) suffix(, 8)\n"
        "};\n"
        "unsigned char empty_data[] = {\n"
        "#embed \"empty.bin\" if_empty(0)\n"
        "};\n"
        "#endif\n";

    xf::file_id_t      fid = sm.add_buffer((tmp / "main.cc").string(), main_src);
    xf::preprocessor_t pp(sm, in, diag, std::move(cfg));
    auto               toks = pp.preprocess_file(fid);
    assert(!diag.has_errors());

    std::string out = xf::format_preprocessed(toks, in);

    // Virtual header served from .xfi once, skipped on second #include via #pragma once.
    assert(pp.image_overlay_hits() == 1u);
    assert(pp.include_guard_skips() >= 3u); // guarded.h, once.h, xf_virtual.hh
    assert(pp.header_cache_hits() >= 1u);   // second xitem.h replayed from cache

    assert(out.find("constexpr int magic = 777;") != std::string::npos);
    assert(out.find("int first_chain;") != std::string::npos);
    assert(out.find("int second_chain;") != std::string::npos);
    assert(out.find("int val = 0;") != std::string::npos);
    assert(out.find("int val = 1;") != std::string::npos);
    assert(out.find("65, 66, 0") != std::string::npos);
    assert(out.find("unsigned char empty_data[] =") != std::string::npos);

    std::filesystem::remove_all(tmp);
}

} // namespace

int main() {
    test_macros_hideset_paste_va_opt();
    test_if_expr_and_c23_elifdef();
    test_includes_guards_embed_and_xfi();

    return 0;
}
