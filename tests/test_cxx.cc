#include <cassert>
#include <iostream>
#include <sstream>
#include <string>

#include "xf/backend/llvm_emit.hh"
#include "xf/front/constexpr.hh"
#include "xf/front/mangle.hh"
#include "xf/front/parser.hh"
#include "xf/front/sema.hh"
#include "xf/ir/ir.hh"
#include "xf/ir/lower.hh"
#include "xf/lex/pp.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"
#include "xf/support/undo_log.hh"

namespace {

struct parse_res_t {
    xf::source_map_t   sm;
    std::ostringstream err_stream;
    xf::diag_engine_t  diag;
    xf::interner_t     interner;
    xf::tu_t           tu;
    xf::undo_log_t     undo;

    parse_res_t()
        : diag(sm, &err_stream),
          tu(false, true) {}

    bool parse(std::string_view src) {
        xf::file_id_t   fid = sm.add_buffer("<test.cc>", std::string(src));
        xf::pp_config_t cfg;
        cfg.cpp_mode = true;
        xf::preprocessor_t pp(sm, interner, diag, std::move(cfg));
        auto               toks = pp.preprocess_file(fid);
        xf::sema_t         sema(tu, interner, diag, undo);
        xf::parser_t       parser(toks, sema);
        parser.parse_translation_unit();
        return !diag.has_errors();
    }
};

void test_mangling_and_layout() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        namespace math {
            int add(int a, int b) { return a + b; }
            double add(double a, double b) { return a + b; }
        }
        struct A {
            int a;
            virtual int f() { return a; }
            virtual ~A() {}
        };
        struct B : virtual A {
            int b;
            int f() override { return a + b; }
        };
        struct C : virtual A {
            int c;
        };
        struct D : B, C {
            int d;
            int f() override { return a + b + c + d; }
        };
        int call_mp(A* ptr, int (A::*mp)()) { return (ptr->*mp)(); }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);

    // Check mangling of overloaded namespace functions and member-pointer substitution.
    bool saw_add_i = false, saw_add_d = false, saw_call_mp = false;
    for (xf::decl_t* d : p.tu.decls) {
        if (d->kind != xf::decl_kind_t::func_decl)
            continue;
        std::string m = xf::mangle_decl(d, p.interner);
        if (m == "_ZN4math3addEii") saw_add_i = true;
        if (m == "_ZN4math3addEdd") saw_add_d = true;
        if (m == "_Z7call_mpP1AMS_FivE") saw_call_mp = true;
    }
    assert(saw_add_i);
    assert(saw_add_d);
    assert(saw_call_mp);

    // Check diamond layout matches Itanium ABI (sizeof(A)=16, sizeof(B)=32, sizeof(D)=48, d at offset 28).
    xf::record_decl_t* recA = nullptr;
    xf::record_decl_t* recB = nullptr;
    xf::record_decl_t* recD = nullptr;
    for (xf::record_decl_t* r : p.tu.records) {
        std::string_view n = p.interner.view(r->name);
        if (n == "A") recA = r;
        if (n == "B") recB = r;
        if (n == "D") recD = r;
    }
    assert(recA && recB && recD);
    assert(recA->size == 16u && recA->nvsize == 12u);
    assert(recB->size == 32u && recB->nvsize == 12u);
    assert(recD->size == 48u);
    assert(recD->fields[0].byte_offset == 28u); // tail-padding reuse into C.base!
    assert(recD->vbase_count == 1u && recD->vbases[0].complete_offset == 32u);
    assert(recD->vtable != nullptr && recD->vtable->section_count == 3u);
    assert(xf::mangle_vtable(recD, p.interner) == "_ZTV1D");
    assert(xf::mangle_vtt(recD, p.interner) == "_ZTT1D");
    assert(xf::mangle_rtti(recD->self_type, p.interner) == "_ZTI1D");
    assert(xf::mangle_rtti_name(recD->self_type, p.interner) == "_ZTS1D");
}

void test_access_control() {
    // Private member access outside class must fail.
    {
        parse_res_t p;
        bool        ok = p.parse(R"(
            class Secret {
                int x;
            public:
                int get() const { return x; }
            };
            int leak(Secret& s) { return s.x; }
        )");
        assert(!ok);
        assert(p.err_stream.str().find("private") != std::string::npos);
    }

    // Friend function and derived protected access must succeed.
    {
        parse_res_t p;
        bool        ok = p.parse(R"(
            class Base {
            protected:
                int p = 7;
            private:
                int s = 9;
                friend int read_secret(const Base& b) { return b.s; }
            };
            class Sub : public Base {
            public:
                int get_p() const { return p; }
            };
        )");
        if (!ok)
            std::cerr << p.err_stream.str() << "\n";
        assert(ok);
    }
}

void test_method_index_and_overload_cache() {
    // >= 10 methods engages MethodIndex hash table + bloom filters + OverloadCache (verified by XF_VERIFY_MEMO).
    parse_res_t p;
    bool        ok = p.parse(R"(
        struct Big {
            int f0(int x) { return x; }
            int f1(int x) { return x + 1; }
            int f2(int x) { return x + 2; }
            int f3(int x) { return x + 3; }
            int f4(int x) { return x + 4; }
            int f5(int x) { return x + 5; }
            int f6(int x) { return x + 6; }
            int f7(int x) { return x + 7; }
            int f8(int x) { return x + 8; }
            int f8(double x) { return (int)x + 80; }
            int f9(int x = 10, int y = 20) { return x + y; }
        };
        int use_big(Big& b) {
            return b.f0(1) + b.f8(2) + b.f8(3.5) + b.f8(4) + b.f9() + b.f9(5);
        }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

void test_constexpr_and_consteval() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        constexpr int fact(int n) {
            int acc = 1;
            for (int i = 2; i <= n; ++i)
                acc *= i;
            return acc;
        }
        consteval int sq(int x) { return x * x; }
        struct Pair {
            int a;
            int b;
            constexpr Pair(int x, int y) : a(x), b(y) {}
            constexpr int sum() const { return a + b; }
        };
        constexpr int test_ce() {
            Pair pr(3, 4);
            auto add = [](int x, int y) { return x + y; };
            return add(pr.sum(), fact(5));
        }
        static_assert(fact(6) == 720);
        static_assert(sq(9) == 81);
        static_assert(test_ce() == 127);

        int branch_test() {
            if constexpr (fact(4) == 24) {
                return 1;
            } else {
                return nonexistent_symbol_skipped_by_if_constexpr;
            }
        }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

void test_ir_verify_cxx() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        struct Base {
            int v;
            Base(int x) : v(x) {}
            virtual ~Base() {}
            virtual int calc(int a) const { return v + a; }
        };
        struct Derived : Base {
            int w;
            Derived(int x, int y) : Base(x), w(y) {}
            int calc(int a) const override { return v + w + a; }
        };
        int run_eh(int x) {
            try {
                Derived d(x, 10);
                if (x < 0)
                    throw d.calc(1);
                return d.calc(2);
            } catch (int e) {
                return e;
            } catch (...) {
                return -999;
            }
        }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);

    xf::ir::module_t mod = xf::ir::lower_tu(p.tu, p.interner, p.diag);
    assert(!p.diag.has_errors());

    xf::ir::verify_result_t vr = xf::ir::verify(mod);
    if (!vr.ok)
        std::cerr << "IR verify error: " << vr.error << "\n";
    assert(vr.ok);

    std::string ll = xf::backend::emit_llvm_ir(mod);
    assert(ll.find("personality ptr @__gxx_personality_v0") != std::string::npos);
    assert(ll.find("landingpad { ptr, i32 }") != std::string::npos);
    assert(ll.find("@_ZTV7Derived") != std::string::npos);
    assert(ll.find("@_ZTI7Derived") != std::string::npos);
}

void test_odr_reachable_lowering() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        // Dead header inline/static/constexpr/polymorphic declarations must not be emitted.
        inline int dead_inline_fn(int x) { return x + 1; }
        static int dead_static_fn(int x) { return x + 2; }
        struct DeadTag { constexpr DeadTag() = default; };
        inline constexpr DeadTag dead_tag{};

        struct DeadPoly {
            virtual ~DeadPoly() {}
            virtual int ping() const { return 7; }
        };

        // Key-function-anchored polymorphic class MUST emit vtable/RTTI even if unconstructed.
        struct AnchoredPoly {
            virtual ~AnchoredPoly();
            virtual int ping() const { return 11; }
        };
        AnchoredPoly::~AnchoredPoly() {}

        // Forward-declared static helper and referenced static constexpr table MUST be emitted.
        static int live_fwd_static(int x);
        static constexpr int live_tbl[2] = {10, 32};
        inline int live_inline_fn(int x) { return live_fwd_static(x) + live_tbl[1]; }

        int live_entry(int x) { return live_inline_fn(x); }

        static int live_fwd_static(int x) { return x + live_tbl[0]; }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);

    xf::ir::module_t mod = xf::ir::lower_tu(p.tu, p.interner, p.diag);
    assert(!p.diag.has_errors());

    std::string ll = xf::backend::emit_llvm_ir(mod);
    // Dead entities eliminated.
    assert(ll.find("dead_inline_fn") == std::string::npos);
    assert(ll.find("dead_static_fn") == std::string::npos);
    assert(ll.find("dead_tag") == std::string::npos);
    assert(ll.find("DeadPoly") == std::string::npos);
    assert(ll.find("_GLOBAL__sub_I_sheaf") == std::string::npos);
    // Live reachable entities & key-function-anchored vtable retained.
    assert(ll.find("live_entry") != std::string::npos);
    assert(ll.find("live_inline_fn") != std::string::npos);
    assert(ll.find("live_fwd_static") != std::string::npos);
    assert(ll.find("live_tbl") != std::string::npos);
    assert(ll.find("@_ZTV12AnchoredPoly") != std::string::npos);
    assert(ll.find("@_ZTI12AnchoredPoly") != std::string::npos);
}

} // namespace

int main() {
    test_mangling_and_layout();
    test_access_control();
    test_method_index_and_overload_cache();
    test_constexpr_and_consteval();
    test_ir_verify_cxx();
    test_odr_reachable_lowering();
    std::cout << "test_cxx: all assertions passed\n";
    return 0;
}
