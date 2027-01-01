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
        xf::file_id_t   fid = sm.add_buffer("<test_tmpl.cc>", std::string(src));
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

void test_class_func_var_alias_templates() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        template <class T, int N = 4>
        struct FixedArr {
            T data[N];
            constexpr int size() const { return N; }
            constexpr T get(int i) const { return data[i]; }
        };

        template <class T>
        using Ptr = T*;

        template <class T>
        inline constexpr int type_size_v = sizeof(T);

        template <class T>
        constexpr T add_vals(T a, T b) { return a + b; }

        template <class T>
        constexpr T add_vals(T a, T b, T c) { return a + b + c; }

        static_assert(type_size_v<int> == 4);
        static_assert(type_size_v<double> == 8);
        static_assert(__is_same(Ptr<int>, int*));
        static_assert(add_vals(10, 20) == 30);
        static_assert(add_vals(1, 2, 3) == 6);
        static_assert(add_vals<long>(100, 200) == 300);

        int use_arr() {
            FixedArr<int> a = {{1, 2, 3, 4}};
            FixedArr<int, 2> b = {{10, 20}};
            return a.size() + a.get(2) + b.size() + b.get(1);
        }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);

    // Check Itanium ABI template mangling on FixedArr<int, 4>::size() const
    bool found_box_size = false;
    for (xf::record_decl_t* r : p.tu.records) {
        if (r->tmpl_info != nullptr) {
            std::string rn = xf::mangle_record_name(r, p.interner);
            if (rn == "8FixedArrIiLi4EE")
                found_box_size = true;
        }
    }
    assert(found_box_size);
}

void test_specializations_and_packs() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        template <class T>
        struct Trait { static constexpr int kind = 0; };

        template <class T>
        struct Trait<T*> { static constexpr int kind = 1; };

        template <class T>
        struct Trait<const T> { static constexpr int kind = 2; };

        template <class T, int N>
        struct Trait<T[N]> { static constexpr int kind = 3; static constexpr int len = N; };

        template <>
        struct Trait<int> { static constexpr int kind = 99; };

        static_assert(Trait<double>::kind == 0);
        static_assert(Trait<double*>::kind == 1);
        static_assert(Trait<const double>::kind == 2);
        static_assert(Trait<char[7]>::kind == 3);
        static_assert(Trait<char[7]>::len == 7);
        static_assert(Trait<int>::kind == 99);

        // Variadic pack + sizeof... + fold expressions!
        template <class... Ts>
        struct PackCount {
            static constexpr int value = sizeof...(Ts);
        };
        static_assert(PackCount<>::value == 0);
        static_assert(PackCount<int, double, char>::value == 3);

        template <class... Ts>
        constexpr int sum_all(Ts... xs) {
            return (0 + ... + xs);
        }

        template <class... Ts>
        constexpr bool all_pos(Ts... xs) {
            return (... && (xs > 0));
        }

        static_assert(sum_all() == 0);
        static_assert(sum_all(1, 2, 3, 4, 5) == 15);
        static_assert(all_pos(1, 2, 3));
        static_assert(!all_pos(1, -2, 3));
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

void test_ctad_and_sfinae() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        template <bool B, class T = void>
        struct my_enable_if {};
        template <class T>
        struct my_enable_if<true, T> { using type = T; };

        template <class T>
        constexpr typename my_enable_if<__is_integral(T), int>::type classify(T) {
            return 1;
        }
        template <class T>
        constexpr typename my_enable_if<__is_floating_point(T), int>::type classify(T) {
            return 2;
        }
        template <class T>
        constexpr typename my_enable_if<__is_pointer(T), int>::type classify(T) {
            return 3;
        }

        static_assert(classify(42) == 1);
        static_assert(classify(3.14) == 2);
        static_assert(classify(static_cast<int*>(nullptr)) == 3);

        // CTAD: implicit constructor guide + explicit deduction guide!
        template <class T>
        struct Wrap {
            T val;
            constexpr Wrap(T v) : val(v) {}
            constexpr Wrap(const int* p) : val(static_cast<T>(*p)) {}
        };
        template <class T>
        Wrap(T*) -> Wrap<long>;

        int check_ctad() {
            Wrap w1(123);
            static_assert(__is_same(decltype(w1), Wrap<int>));
            int x = 5;
            Wrap w2(&x);
            static_assert(__is_same(decltype(w2), Wrap<long>));
            return w1.val + static_cast<int>(w2.val);
        }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

void test_two_phase_and_adl() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        // Phase-1 name lookup: non-dependent call binds to declaration visible at template definition point!
        constexpr int helper(double) { return 10; }

        template <class T>
        constexpr int call_phase1(T x) {
            return helper(1) + static_cast<int>(x);
        }

        // Declared AFTER template definition: must NOT hijack Phase-1 non-dependent call `helper(1)`!
        constexpr int helper(int) { return 999; }

        static_assert(call_phase1(5) == 15);

        // ADL: unqualified call finds function in associated namespace & hidden friend!
        namespace geom {
            struct Pt {
                int x;
                friend constexpr int pt_tag(const Pt& p) { return p.x * 10; }
            };
            constexpr int measure(const Pt& p) { return p.x + 7; }
        }

        constexpr int use_adl() {
            geom::Pt p{4};
            return measure(p) + pt_tag(p);
        }
        static_assert(use_adl() == 51);
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

void test_concepts_and_subsumption() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        template <class T>
        concept Integral = __is_integral(T);

        template <class T>
        concept SignedIntegral = Integral<T> && __is_signed(T);

        template <class T>
        concept Addable = requires(T a, T b) {
            { a + b };
        };

        struct NoAdd { int v; };

        static_assert(Integral<int>);
        static_assert(!Integral<double>);
        static_assert(SignedIntegral<int>);
        static_assert(!SignedIntegral<unsigned int>);
        static_assert(Addable<int>);
        static_assert(!Addable<NoAdd>);

        // Subsumption: SignedIntegral subsumes Integral -> unambiguous for `int`!
        template <class T> requires Integral<T>
        constexpr int pick(T) { return 1; }

        template <class T> requires SignedIntegral<T>
        constexpr int pick(T) { return 2; }

        static_assert(pick(42u) == 1);
        static_assert(pick(42) == 2);
        // Repeat calls to exercise ConceptCache + InstCache under XF_VERIFY_MEMO!
        static_assert(pick(7u) == 1);
        static_assert(pick(-3) == 2);
        static_assert(SignedIntegral<long>);
        static_assert(SignedIntegral<int>);
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

void test_spaceship_and_cxx23_features() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        struct Ver {
            int major;
            int minor;
            constexpr bool operator==(const Ver& o) const = default;
            constexpr auto operator<=>(const Ver& o) const = default;
        };

        static_assert(Ver{1, 2} == Ver{1, 2});
        static_assert(Ver{1, 2} != Ver{1, 3});
        static_assert(Ver{1, 2} < Ver{1, 3});
        static_assert(Ver{2, 0} > Ver{1, 9});
        static_assert(Ver{1, 2} <= Ver{1, 2});
        static_assert(Ver{1, 3} >= Ver{1, 2});

        // C++23 if consteval / if !consteval + __builtin_is_constant_evaluated!
        constexpr int mode_val() {
            if consteval {
                return 100;
            } else {
                return 200;
            }
        }
        constexpr int neg_mode_val() {
            if !consteval {
                return 1;
            } else {
                return 2;
            }
        }
        static_assert(mode_val() == 100);
        static_assert(neg_mode_val() == 2);
        static_assert(__builtin_is_constant_evaluated());

        // C++23 static operator()!
        struct StaticAdd {
            static constexpr int operator()(int a, int b) { return a + b; }
        };
        constexpr StaticAdd sadd{};
        static_assert(sadd(12, 30) == 42);

        // C++23 deducing this!
        struct Box {
            int v;
            template <class Self>
            constexpr int get(this Self&& self, int bonus) {
                return self.v + bonus;
            }
        };
        constexpr Box bx{35};
        static_assert(bx.get(7) == 42);

        // C++20 generic lambda!
        constexpr auto mul = [](auto a, auto b) { return a * b; };
        static_assert(mul(6, 7) == 42);

        // IR verification of lowered C++23 constructs!
        int run_runtime(int x) {
            Ver a{x, 1}, b{x, 2};
            int cmp = (a < b) ? 1 : 0;
            Box box{x};
            return mode_val() + sadd(cmp, box.get(3));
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
}

void test_compiler_builtins() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        struct Empty {};
        struct Base { virtual ~Base() {} virtual int f() = 0; };
        struct Der final : Base { int x; int f() override { return x; } };
        enum class Color : unsigned short { Red = 1, Blue = 2 };
        union U { int a; double b; };

        static_assert(__is_void(void));
        static_assert(!__is_void(int));
        static_assert(__is_integral(int));
        static_assert(__is_floating_point(double));
        static_assert(__is_array(int[4]));
        static_assert(__is_bounded_array(int[4]));
        static_assert(__is_unbounded_array(int[]));
        static_assert(__is_pointer(int*));
        static_assert(__is_lvalue_reference(int&));
        static_assert(__is_rvalue_reference(int&&));
        static_assert(__is_enum(Color));
        static_assert(__is_scoped_enum(Color));
        static_assert(__is_union(U));
        static_assert(__is_class(Empty));
        static_assert(!__is_class(U));
        static_assert(__is_empty(Empty));
        static_assert(!__is_empty(Der));
        static_assert(__is_polymorphic(Base));
        static_assert(__is_abstract(Base));
        static_assert(!__is_abstract(Der));
        static_assert(__is_final(Der));
        static_assert(__has_virtual_destructor(Base));
        static_assert(__is_base_of(Base, Der));
        static_assert(!__is_base_of(Der, Base));
        static_assert(__is_trivially_copyable(Empty));
        static_assert(!__is_trivially_copyable(Der));
        static_assert(__is_same(__remove_cv(const volatile int), int));
        static_assert(__is_same(__remove_cvref(const int&), int));
        static_assert(__is_same(__decay(int[5]), int*));
        static_assert(__is_same(__underlying_type(Color), unsigned short));
        static_assert(__is_same(__make_unsigned(short), unsigned short));
        static_assert(__is_same(__make_signed(unsigned long), long));
        static_assert(__array_rank(int[2][3][4]) == 3);
        static_assert(__array_extent(int[2][3][4], 1) == 3);
        static_assert(__is_same(__type_pack_element<1, char, double, int>, double));

        template <class T, T... Is>
        struct int_seq { static constexpr int count = sizeof...(Is); };
        using seq5 = __make_integer_seq<int_seq, int, 5>;
        static_assert(seq5::count == 5);
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

void test_extern_template_suppression() {
    parse_res_t p;
    bool        ok = p.parse(R"(
        template <class T>
        struct Holder {
            T v;
            virtual ~Holder();
            T heavy(T a);
            inline T light(T a) { return v + a; }
        };
        template <class T>
        Holder<T>::~Holder() {}
        template <class T>
        T Holder<T>::heavy(T a) { return v + a * 2; }

        template <class T>
        T free_fn(T a) { return a + 1; }

        extern template struct Holder<int>;
        template long free_fn<long>(long);

        int use_int(Holder<int>& h) { return h.heavy(3) + h.light(4); }
    )");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);

    xf::ir::module_t mod = xf::ir::lower_tu(p.tu, p.interner, p.diag);
    assert(!p.diag.has_errors());
    assert(xf::ir::verify(mod).ok);

    bool found_int_heavy_decl = false;
    bool found_int_light_def  = false;
    bool found_long_free_w    = false;
    for (const xf::ir::func_t& f : mod.funcs) {
        if (f.name.find("HolderIiE5heavy") != std::string::npos) {
            assert(f.is_declaration);
            found_int_heavy_decl = true;
        }
        if (f.name.find("HolderIiE5light") != std::string::npos) {
            assert(!f.is_declaration);
            found_int_light_def = true;
        }
        if (f.name.find("free_fnIlE") != std::string::npos) {
            assert(!f.is_declaration && f.linkage == xf::ir::linkage_t::weak_odr);
            found_long_free_w = true;
        }
    }
    assert(found_int_heavy_decl && found_int_light_def && found_long_free_w);

    for (const xf::ir::global_t& g : mod.globals) {
        if (g.name.find("_ZTV6HolderIiE") != std::string::npos)
            assert(g.is_declaration);
    }
}

void test_friend_func_redefinition() {
    // 1. Uninstantiated template body referencing S<int>: S<int> is deferred, so void f(int) {} is valid.
    {
        parse_res_t r;
        assert(r.parse(R"cpp(
            template <typename> struct S { friend void f(int) {} };
            template <typename> void f() { S<int> s = {}; }
            void f(int) {}
        )cpp"));
    }

    auto expect_err = [](std::string_view src) {
        parse_res_t r;
        assert(!r.parse(src));
        assert(r.err_stream.str().find("redefinition of function 'f'") != std::string::npos);
    };

    // 2. Instantiating f<int>() instantiates S<int>, colliding with namespace-scope void f(int) {}.
    expect_err(R"cpp(
        template <typename> struct S { friend void f(int) {} };
        template <typename> void f() { S<int> s = {}; }
        void f(int) {}
        void g() { f<int>(); }
    )cpp");

    // 3. Reverse order: friend defined first, then namespace-scope definition (even with template f<> in scope).
    expect_err(R"cpp(
        template <typename> void f();
        struct S { friend void f(int) {} };
        void f(int) {}
    )cpp");

    // 4. Two instantiations of S<T> injecting duplicate non-dependent friend void f(int) {}.
    expect_err(R"cpp(
        template <typename> struct S { friend void f(int) {} };
        S<int> a;
        S<double> b;
    )cpp");
}

void test_two_phase_non_dependent_adl() {
    parse_res_t p;
    bool        ok = p.parse(R"cpp(
        namespace adl2 {
            struct S {};
            constexpr int pre_adl(S) { return 10; }
        }
        constexpr int e1(const adl2::S&) { return 1; }

        template <typename T>
        constexpr int call_nondep() {
            adl2::S local{};
            return e1(adl2::S{}) + e1(local) + pre_adl(adl2::S{});
        }

        template <typename T>
        constexpr int call_dep_arg(T&& x) {
            return e1(static_cast<T&&>(x));
        }

        template <typename T>
        constexpr int call_dep_local() {
            T local{};
            return e1(static_cast<T&&>(local));
        }

        namespace adl2 {
            constexpr int e1(S&&) { return 2; }
        }

        static_assert(call_nondep<int>() == 12);
        static_assert(call_dep_arg(adl2::S{}) == 2);
        static_assert(call_dep_local<adl2::S>() == 2);
    )cpp");
    if (!ok)
        std::cerr << p.err_stream.str() << "\n";
    assert(ok);
}

} // namespace

int main() {
    test_class_func_var_alias_templates();
    test_specializations_and_packs();
    test_ctad_and_sfinae();
    test_two_phase_and_adl();
    test_concepts_and_subsumption();
    test_spaceship_and_cxx23_features();
    test_compiler_builtins();
    test_extern_template_suppression();
    test_friend_func_redefinition();
    test_two_phase_non_dependent_adl();
    std::cout << "test_templates: all assertions passed\n";
    return 0;
}
