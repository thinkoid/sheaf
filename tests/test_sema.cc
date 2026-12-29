#include <cassert>
#include <memory>
#include <string>

#include "xf/front/parser.hh"
#include "xf/front/sema.hh"
#include "xf/lex/pp.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"
#include "xf/support/undo_log.hh"

namespace {

struct parse_outcome_t {
    std::unique_ptr<xf::tu_t> tu;
    bool                      ok;
    std::string               errors;
};

parse_outcome_t check_c(const std::string& src) {
    xf::source_map_t  sm;
    xf::interner_t    in;
    xf::diag_engine_t diag(sm);
    diag.set_capture(true);

    xf::pp_config_t cfg;
    cfg.cpp_mode = false;

    xf::file_id_t      fid = sm.add_buffer("unit.c", src);
    xf::preprocessor_t pp(sm, in, diag, std::move(cfg));
    auto               toks = pp.preprocess_file(fid);

    auto           tu = std::make_unique<xf::tu_t>();
    xf::undo_log_t undo;
    xf::sema_t     sema(*tu, in, diag, undo);
    xf::parser_t   parser(toks, sema);

    parser.parse_translation_unit();

    return parse_outcome_t{std::move(tu), !diag.has_errors(), diag.captured_text()};
}

void test_canonical_types_and_release_ast() {
    auto res = check_c(
        "typedef const int cint;\n"
        "int f(int x) { int y = x + 1; return y * 2; }\n"
    );
    assert(res.ok && res.errors.c_str());

    // Intrusive canonical pointer & qualifier identity.
    xf::type_system_t& ts  = res.tu->types;
    xf::type_t*        ci1 = ts.qual_of(ts.int_ty(), xf::qual_const);
    xf::type_t*        ci2 = ts.qual_of(ts.int_ty(), xf::qual_const);
    assert(ci1 == ci2);
    assert(ts.unqual(ci1) == ts.int_ty());
    assert(ts.ptr_of(ci1) == ts.ptr_of(ci2));
    assert(ts.ptr_of(ts.int_ty()) != ts.ptr_of(ci1));

    // Bulk AST release frees AST arena chunks while keeping sema declarations alive.
    assert(res.tu->ast_bytes() > 0);
    assert(res.tu->sema_bytes() > 0);
    res.tu->release_ast();
    assert(res.tu->ast_bytes() == 0);
    assert(res.tu->ast_arena.bytes_mapped() == 0);
    assert(res.tu->decls.size() == 2u);
    assert(res.tu->decls[1]->type->is_func());
}

void test_lp64_layout_bitfields_and_static_assert() {
    auto res = check_c(
        "struct S {\n"
        "    char a;\n"
        "    int b;\n"
        "    short c;\n"
        "    long d;\n"
        "};\n"
        "_Static_assert(sizeof(struct S) == 24, \"S size\");\n"
        "_Static_assert(_Alignof(struct S) == 8, \"S align\");\n"
        "_Static_assert(__builtin_offsetof(struct S, b) == 4, \"S.b\");\n"
        "_Static_assert(__builtin_offsetof(struct S, c) == 8, \"S.c\");\n"
        "_Static_assert(__builtin_offsetof(struct S, d) == 16, \"S.d\");\n"
        "\n"
        "struct __attribute__((packed)) Packed {\n"
        "    char a;\n"
        "    long b;\n"
        "};\n"
        "_Static_assert(sizeof(struct Packed) == 9, \"Packed size\");\n"
        "_Static_assert(__builtin_offsetof(struct Packed, b) == 1, \"Packed.b\");\n"
        "\n"
        "struct Bits {\n"
        "    unsigned a : 3;\n"
        "    unsigned b : 5;\n"
        "    unsigned : 0;\n"
        "    unsigned c : 4;\n"
        "};\n"
        "_Static_assert(sizeof(struct Bits) == 8, \"Bits size\");\n"
        "\n"
        "struct Anon {\n"
        "    int tag;\n"
        "    union {\n"
        "        int iv;\n"
        "        double dv;\n"
        "    };\n"
        "};\n"
        "_Static_assert(sizeof(struct Anon) == 16, \"Anon size\");\n"
        "_Static_assert(__builtin_offsetof(struct Anon, dv) == 8, \"Anon.dv\");\n"
        "double get_d(struct Anon *p) { return p->dv + (double)p->iv; }\n"
    );
    assert(res.ok && res.errors.c_str());
}

void test_spiral_declarators_generic_and_undo_disambiguation() {
    auto res = check_c(
        "typedef int myint;\n"
        "void (*signal(int sig, void (*func)(int)))(int);\n"
        "int (*arr_of_fn[4])(int, int);\n"
        "struct Pair { int x; int y; };\n"
        "enum Color { RED = 1, GREEN, BLUE = 10 };\n"
        "_Static_assert(GREEN == 2 && BLUE == 10, \"enum values\");\n"
        "int test(int a, int b) {\n"
        "    myint v = (myint)(a + b);\n"
        "    int parens = (a) + (b);\n"
        "    struct Pair p = { .y = 20, .x = 10 };\n"
        "    int cl = (struct Pair){ .x = v, .y = parens }.x;\n"
        "    int g = _Generic(1.0, int: 1, double: 2, default: 3);\n"
        "    int sz1 = (int)sizeof(struct Pair);\n"
        "    int sz2 = (int)sizeof(a + b);\n"
        "    int arr[] = { 1, 2, 3, 4 };\n"
        "    _Static_assert(sizeof(arr) == 16, \"deduced array\");\n"
        "    return p.x + cl + g + sz1 + sz2 + arr[2];\n"
        "}\n"
    );
    assert(res.ok && res.errors.c_str());
}

void test_sema_diagnostics_bite() {
    // 1. Undeclared identifier.
    auto r1 = check_c("int f(void) { return nope; }\n");
    assert(!r1.ok && r1.errors.find("undeclared identifier 'nope'") != std::string::npos);

    // 2. Non-lvalue assignment.
    auto r2 = check_c("void f(int a) { (a + 1) = 2; }\n");
    assert(!r2.ok && r2.errors.find("not assignable") != std::string::npos);

    // 3. Incompatible pointer/struct assignment.
    auto r3 = check_c("struct A { int x; }; struct B { int x; }; void f(struct A a, struct B b) { a = b; }\n");
    assert(!r3.ok && r3.errors.find("incompatible type in assignment") != std::string::npos);

    // 4. Failed _Static_assert.
    auto r4 = check_c("_Static_assert(2 + 2 == 5, \"math\");\n");
    assert(!r4.ok && r4.errors.find("static assertion failed") != std::string::npos);

    // 5. Missing struct member.
    auto r5 = check_c("struct S { int x; }; int f(struct S s) { return s.missing; }\n");
    assert(!r5.ok && r5.errors.find("no member named 'missing'") != std::string::npos);

    // 6. Invalid bitfield width.
    auto r6 = check_c("struct B { int x : 64; };\n");
    assert(!r6.ok && r6.errors.find("invalid bit-field width") != std::string::npos);

    // 7. Duplicate local variable in same scope.
    auto r7 = check_c("void f(void) { int x = 1; int x = 2; }\n");
    assert(!r7.ok && r7.errors.find("redefinition of 'x'") != std::string::npos);
}

} // namespace

int main() {
    test_canonical_types_and_release_ast();
    test_lp64_layout_bitfields_and_static_assert();
    test_spiral_declarators_generic_and_undo_disambiguation();
    test_sema_diagnostics_bite();

    return 0;
}
