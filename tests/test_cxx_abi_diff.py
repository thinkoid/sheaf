#!/usr/bin/env python3
"""Phase 4 differential execution & bidirectional cross-TU Itanium C++ ABI oracle."""

import argparse
import os
import subprocess
import sys
import tempfile


def run_cmd(cmd, cwd=None):
    res = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res.stdout


STANDALONE_CXX_SRC = r"""
#include <stdio.h>
#include <stdint.h>

namespace core {
    int compute(int x) { return x * 2; }
    int compute(int x, int y) { return x + y; }
    int compute(double x) { return static_cast<int>(x * 10.0); }
    int with_defaults(int a, int b = 10, int c = 100) { return a + b + c; }

    inline namespace v1 {
        int tagged() { return 77; }
    }
}

namespace {
    int anon_helper(int v) { return v + 3; }
}

constexpr int fact(int n) {
    int r = 1;
    for (int i = 2; i <= n; ++i)
        r *= i;
    return r;
}

consteval int cube(int x) { return x * x * x; }

static_assert(fact(6) == 720);
static_assert(cube(4) == 64);

struct Vec2 {
    int x;
    int y;
    constexpr Vec2(int a, int b) : x(a), y(b) {}
    constexpr Vec2 operator+(const Vec2& o) const { return Vec2(x + o.x, y + o.y); }
    constexpr int dot(const Vec2& o) const { return x * o.x + y * o.y; }
    int operator[](int i) const { return i == 0 ? x : y; }
    bool operator==(const Vec2& o) const { return x == o.x && y == o.y; }
};

static_assert(Vec2(2, 3).dot(Vec2(4, 5)) == 23);

// RAII trace logger
static int g_log[64];
static int g_log_n = 0;
static void log_ev(int code) {
    if (g_log_n < 64)
        g_log[g_log_n++] = code;
}

struct Guard {
    int id;
    Guard(int i) : id(i) { log_ev(i); }
    ~Guard() { log_ev(-id); }
};

// Global constructor / destructor ordering
static int g_init_val = 0;
struct GlobalObj {
    int v;
    GlobalObj(int x) : v(x) { g_init_val = x * 3; }
    ~GlobalObj() {}
};
GlobalObj g_global_obj(14);

// Guarded local static with exception-on-first-init retry
static int g_ls_attempts = 0;
struct LocalStaticObj {
    int val;
    LocalStaticObj(int v) : val(v) {
        ++g_ls_attempts;
        if (g_ls_attempts == 1)
            throw 901;
    }
    ~LocalStaticObj() {}
};

int get_local_static(int v) {
    static LocalStaticObj obj(v);
    return obj.val;
}

// Single, multiple, and diamond virtual inheritance + covariant return
struct VBase {
    int vb;
    VBase(int x = 1) : vb(x) {}
    virtual ~VBase() {}
    virtual int eval() const { return vb; }
    virtual VBase* self() { return this; }
};

struct Left : virtual VBase {
    int l;
    Left(int a = 2, int b = 3) : VBase(a), l(b) {}
    int eval() const override { return vb + l * 10; }
};

struct Right : virtual VBase {
    int r;
    Right(int a = 4, int b = 5) : VBase(a), r(b) {}
};

struct Diamond : Left, Right {
    int d;
    Diamond(int a, int b, int c, int e) : VBase(a), Left(a, b), Right(a, c), d(e) {}
    int eval() const override { return vb + l * 10 + r * 100 + d * 1000; }
    Diamond* self() override { return this; }
};

// Custom iterable class for range-for
struct IntRange {
    int data[4];
    const int* begin() const { return &data[0]; }
    const int* end() const { return &data[4]; }
};

// Exception hierarchy & unwinding
struct MyErr {
    int code;
    MyErr(int c) : code(c) {}
    virtual ~MyErr() {}
    virtual int value() const { return code; }
};

struct SubErr : MyErr {
    int extra;
    SubErr(int c, int e) : MyErr(c), extra(e) {}
    int value() const override { return code + extra; }
};

static void may_throw(int mode) {
    Guard g1(10);
    if (mode == 1) {
        Guard g2(20);
        throw SubErr(100, 23);
    }
    if (mode == 2) {
        Guard g3(30);
        throw 42;
    }
    log_ev(99);
}

static int rethrow_wrapper(int mode) {
    try {
        try {
            may_throw(mode);
            return 0;
        } catch (const MyErr& e) {
            log_ev(e.value());
            throw;
        }
    } catch (const MyErr& e2) {
        return e2.value() + 1;
    } catch (int x) {
        return x + 1000;
    } catch (...) {
        return -1;
    }
}

int main() {
    using namespace core;
    printf("ov: %d %d %d %d %d %d\n",
           compute(5), compute(3, 4), compute(2.5),
           with_defaults(1), with_defaults(1, 2), anon_helper(tagged()));

    Vec2 v1(2, 5), v2(3, 7);
    Vec2 v3 = v1 + v2;
    printf("op: %d %d %d %d\n", v3[0], v3[1], v1.dot(v2), (v3 == Vec2(5, 12)) ? 1 : 0);

    // Structured bindings (record & array)
    auto [sx, sy] = v3;
    int arr3[3] = {10, 20, 30};
    auto& [a0, a1, a2] = arr3;
    a1 += 5;
    printf("sb: %d %d %d %d %d\n", sx, sy, a0, arr3[1], a2);

    // Range-for on array and custom class
    int sum_arr = 0;
    for (int x : arr3)
        sum_arr += x;
    IntRange rng = {{1, 2, 3, 4}};
    int sum_rng = 0;
    for (const auto& x : rng)
        sum_rng += x * x;
    printf("rf: %d %d\n", sum_arr, sum_rng);

    // Lambdas: captureless, value, ref, [=], [&], mutable
    int base = 10;
    int acc = 0;
    auto l1 = [](int a, int b) { return a * b; };
    auto l2 = [base, &acc](int k) { acc += base + k; return acc; };
    auto l3 = [=](int k) mutable { base += k; return base; };
    auto l4 = [&](int k) { acc += k; };
    int r_l2 = l2(5);
    int r_l3a = l3(3);
    int r_l3b = l3(4);
    l4(7);
    printf("lam: %d %d %d %d %d %d\n", l1(6, 7), r_l2, r_l3a, r_l3b, base, acc);

    // Diamond inheritance, virtual dispatch, dynamic_cast, covariant return
    Diamond* dp = new Diamond(1, 2, 3, 4);
    VBase* vbp = dp;
    Left* lp = dp;
    Right* rp = dp;
    Diamond* back_from_vb = dynamic_cast<Diamond*>(vbp);
    Right* cross_from_l = dynamic_cast<Right*>(lp);
    Left* cross_from_r = dynamic_cast<Left*>(rp);
    void* most_derived = dynamic_cast<void*>(rp);
    printf("dia: %d %d %d %d %d %d %d\n",
           vbp->eval(), lp->eval(), rp->eval(),
           back_from_vb != nullptr ? back_from_vb->d : -1,
           cross_from_l != nullptr ? cross_from_l->r : -1,
           cross_from_r != nullptr ? cross_from_r->l : -1,
           most_derived == static_cast<void*>(dp) ? 1 : 0);
    delete vbp;

    // Member data & function pointers
    int Vec2::* dm = &Vec2::y;
    int (VBase::*vm)() const = &VBase::eval;
    Diamond d_stack(2, 3, 4, 5);
    VBase* vb2 = &d_stack;
    printf("mp: %d %d\n", v3.*dm, (vb2->*vm)());

    // Global init & guarded local static retry
    int ls_err = 0;
    try {
        get_local_static(55);
    } catch (int e) {
        ls_err = e;
    }
    int ls_ok1 = get_local_static(55);
    int ls_ok2 = get_local_static(99);
    printf("init: %d %d %d %d %d\n", g_init_val, ls_err, ls_ok1, ls_ok2, g_ls_attempts);

    // Exceptions + RAII unwind log
    int e1 = rethrow_wrapper(1);
    int e2 = rethrow_wrapper(2);
    int e0 = rethrow_wrapper(0);
    printf("eh: %d %d %d |", e1, e2, e0);
    for (int i = 0; i < g_log_n; ++i)
        printf(" %d", g_log[i]);
    printf("\n");

    // new[] / delete[] with non-trivial dtor
    g_log_n = 0;
    {
        Guard* arr = new Guard[3];
        (void)arr;
        delete[] arr;
    }
    // Wait: Guard has no default ctor; use separate default-constructible type below.
    return 0;
}
"""

# Clean up the final snippet so Guard doesn't need default ctor.
STANDALONE_CXX_SRC = STANDALONE_CXX_SRC.replace(
    r"""    // new[] / delete[] with non-trivial dtor
    g_log_n = 0;
    {
        Guard* arr = new Guard[3];
        (void)arr;
        delete[] arr;
    }
    // Wait: Guard has no default ctor; use separate default-constructible type below.""",
    r"""    // new[] / delete[] with non-trivial dtor
    struct ArrItem {
        int tag;
        ArrItem() : tag(5) { log_ev(5); }
        ~ArrItem() { log_ev(-5); }
    };
    g_log_n = 0;
    ArrItem* arr = new ArrItem[3];
    delete[] arr;
    printf("arr:");
    for (int i = 0; i < g_log_n; ++i)
        printf(" %d", g_log[i]);
    printf("\n");""",
)

CROSS_TU_HEADER = r"""
#pragma once
#include <stdint.h>
#include <stddef.h>

namespace abi {

struct Empty {};

struct DerivedEmpty : Empty {
    int x;
};

struct Base1 {
    int b1;
    Base1(int v);
    virtual ~Base1();
    virtual int f1(int a) const;
};

struct Base2 {
    int b2;
    Base2(int v);
    virtual ~Base2();
    virtual int f2(int a) const;
};

struct Multi : Base1, Base2 {
    int m;
    Multi(int a, int b, int c);
    ~Multi() override;
    int f1(int a) const override;
    int f2(int a) const override;
};

struct VRoot {
    int vr;
    VRoot(int v = 10) : vr(v) {}
    virtual ~VRoot() {}
    virtual int score() const { return vr; }
};

struct VLeft : virtual VRoot {
    int vl;
    VLeft(int a = 1, int b = 2) : VRoot(a), vl(b) {}
    int score() const override { return vr + vl * 10; }
};

struct VRight : virtual VRoot {
    int vri;
    VRight(int a = 1, int b = 3) : VRoot(a), vri(b) {}
};

struct VDiamond : VLeft, VRight {
    int vd;
    VDiamond(int a, int b, int c, int d) : VRoot(a), VLeft(a, b), VRight(a, c), vd(d) {}
    int score() const override { return vr + vl * 10 + vri * 100 + vd * 1000; }
};

struct NonTrivial {
    int x;
    int y;
    NonTrivial(int a, int b);
    NonTrivial(const NonTrivial& o);
    ~NonTrivial();
};

extern int g_nt_dtors;

struct CrossExn {
    int code;
    CrossExn(int c) : code(c) {}
    virtual ~CrossExn() {}
    virtual int payload() const { return code * 2; }
};

struct CrossSubExn : CrossExn {
    int bonus;
    CrossSubExn(int c, int b) : CrossExn(c), bonus(b) {}
    int payload() const override { return code * 2 + bonus; }
};

// Implemented in TU A (compiled by compiler 1)
Base1*       make_base1_only(int a);
Base1*       make_multi_as_b1(int a, int b, int c);
Base2*       make_multi_as_b2(int a, int b, int c);
VRoot*       make_diamond_as_root(int a, int b, int c, int d);
int          call_through_b2(Base2* p, int x);
int          call_member_ptr(Base1* p, int (Base1::*mp)(int) const, int x);
int (Base1::*get_virtual_mp())(int) const;
int Base1::* get_data_mp();
NonTrivial   make_nontrivial(int a, int b);
int          consume_nontrivial(NonTrivial nt);
void         throw_from_a(int kind);
int          catch_in_a(void (*fn)(int), int kind);
void         report_layout_a(int* out);

// Implemented in TU B (compiled by compiler 2)
void         throw_from_b(int kind);
} // namespace abi
"""

CROSS_TU_A = r"""
#include "abi_shared.hh"

namespace abi {

Base1::Base1(int v) : b1(v) {}
Base1::~Base1() {}
int Base1::f1(int a) const { return b1 + a; }

Base2::Base2(int v) : b2(v) {}
Base2::~Base2() {}
int Base2::f2(int a) const { return b2 + a * 2; }

Multi::Multi(int a, int b, int c) : Base1(a), Base2(b), m(c) {}
Multi::~Multi() {}
int Multi::f1(int a) const { return b1 + b2 + m + a; }
int Multi::f2(int a) const { return b2 * 10 + m + a; }

int g_nt_dtors = 0;

NonTrivial::NonTrivial(int a, int b) : x(a), y(b) {}
NonTrivial::NonTrivial(const NonTrivial& o) : x(o.x + 1), y(o.y + 2) {}
NonTrivial::~NonTrivial() { ++g_nt_dtors; }

Base1* make_base1_only(int a) { return new Base1(a); }
Base1* make_multi_as_b1(int a, int b, int c) { return new Multi(a, b, c); }
Base2* make_multi_as_b2(int a, int b, int c) { return new Multi(a, b, c); }
VRoot* make_diamond_as_root(int a, int b, int c, int d) { return new VDiamond(a, b, c, d); }

int call_through_b2(Base2* p, int x) { return p->f2(x); }

int call_member_ptr(Base1* p, int (Base1::*mp)(int) const, int x) {
    return (p->*mp)(x);
}

int (Base1::*get_virtual_mp())(int) const {
    return &Base1::f1;
}

int Base1::* get_data_mp() {
    return &Base1::b1;
}

NonTrivial make_nontrivial(int a, int b) {
    return NonTrivial(a, b);
}

int consume_nontrivial(NonTrivial nt) {
    return nt.x * 100 + nt.y;
}

void throw_from_a(int kind) {
    if (kind == 1) throw CrossSubExn(21, 5);
    if (kind == 2) throw 777;
}

int catch_in_a(void (*fn)(int), int kind) {
    try {
        fn(kind);
        return 0;
    } catch (const CrossExn& e) {
        return e.payload();
    } catch (int x) {
        return x + 10;
    } catch (...) {
        return -1;
    }
}

void report_layout_a(int* out) {
    out[0] = static_cast<int>(sizeof(Empty));
    out[1] = static_cast<int>(sizeof(DerivedEmpty));
    out[2] = static_cast<int>(sizeof(Base1));
    out[3] = static_cast<int>(sizeof(Multi));
    out[4] = static_cast<int>(sizeof(VRoot));
    out[5] = static_cast<int>(sizeof(VLeft));
    out[6] = static_cast<int>(sizeof(VDiamond));
    out[7] = static_cast<int>(offsetof(VDiamond, vd));
}

} // namespace abi
"""

CROSS_TU_B = r"""
#include <stdio.h>
#include "abi_shared.hh"

namespace abi {

void throw_from_b(int kind) {
    if (kind == 1) throw CrossSubExn(33, 7);
    if (kind == 2) throw 888;
}

} // namespace abi

int main() {
    using namespace abi;

    // 1. Layout agreement across compilers
    int la[8], lb[8];
    report_layout_a(la);
    lb[0] = static_cast<int>(sizeof(Empty));
    lb[1] = static_cast<int>(sizeof(DerivedEmpty));
    lb[2] = static_cast<int>(sizeof(Base1));
    lb[3] = static_cast<int>(sizeof(Multi));
    lb[4] = static_cast<int>(sizeof(VRoot));
    lb[5] = static_cast<int>(sizeof(VLeft));
    lb[6] = static_cast<int>(sizeof(VDiamond));
    lb[7] = static_cast<int>(offsetof(VDiamond, vd));
    int layout_match = 1;
    for (int i = 0; i < 8; ++i) {
        if (la[i] != lb[i])
            layout_match = 0;
    }
    printf("layout: %d (%d %d %d %d %d %d %d %d)\n",
           layout_match, lb[0], lb[1], lb[2], lb[3], lb[4], lb[5], lb[6], lb[7]);

    // 2. Multiple inheritance virtual calls, thunks, dynamic_cast (ok & null), and cross-TU delete
    Base1* b1 = make_multi_as_b1(1, 2, 3);
    Base2* b2 = dynamic_cast<Base2*>(b1);
    Multi* mp = dynamic_cast<Multi*>(b2);
    void*  md = dynamic_cast<void*>(b2);
    Base2* b2_direct = make_multi_as_b2(4, 5, 6);
    Base1* b1_from_b2 = dynamic_cast<Base1*>(b2_direct);
    Base1* plain_b1 = make_base1_only(9);
    Base2* null_cast = dynamic_cast<Base2*>(plain_b1);
    printf("multi: %d %d %d %d %d | %d %d %d\n",
           b1->f1(5), b2->f2(5), call_through_b2(b2, 5),
           mp != nullptr ? mp->m : -1,
           md == static_cast<void*>(b1) ? 1 : 0,
           b2_direct->f2(3),
           b1_from_b2 != nullptr ? b1_from_b2->b1 : -1,
           null_cast == nullptr ? 1 : 0);
    delete b2; // virtual deleting dtor via secondary-base thunk!
    delete b2_direct;
    delete plain_b1;

    // 3. Diamond virtual inheritance across TUs
    VRoot* vr = make_diamond_as_root(2, 3, 4, 5);
    VLeft* vl = dynamic_cast<VLeft*>(vr);
    VRight* vri = dynamic_cast<VRight*>(vl);
    VDiamond* vd = dynamic_cast<VDiamond*>(vri);
    printf("diamond: %d %d %d\n",
           vr->score(),
           vri != nullptr ? vri->vri : -1,
           vd != nullptr ? vd->vd : -1);
    delete vr;

    // 4. Member pointers bidirectional across TUs
    Multi m_local(10, 20, 30);
    int (Base1::*vmp_from_a)(int) const = get_virtual_mp();
    int (Base1::*vmp_from_b)(int) const = &Base1::f1;
    int Base1::* dmp_from_a = get_data_mp();
    printf("mptr: %d %d %d\n",
           (m_local.*vmp_from_a)(7),
           call_member_ptr(&m_local, vmp_from_b, 7),
           m_local.*dmp_from_a);

    // 5. Non-trivial sret / indirect pass + guaranteed copy elision + caller dtor across TUs
    int nt_x = 0, nt_y = 0, nt_res = 0, nt_elided = 0;
    {
        NonTrivial nt = make_nontrivial(4, 9);
        nt_x = nt.x;
        nt_y = nt.y;
        nt_res = consume_nontrivial(nt);
        nt_elided = consume_nontrivial(make_nontrivial(2, 3));
    }
    printf("nt: %d %d %d %d %d\n", nt_x, nt_y, nt_res, nt_elided, g_nt_dtors);

    // 6. Exceptions thrown in A caught in B, AND thrown in B caught in A!
    int a_to_b_1 = 0, a_to_b_2 = 0;
    try { throw_from_a(1); } catch (const CrossExn& e) { a_to_b_1 = e.payload(); }
    try { throw_from_a(2); } catch (int x) { a_to_b_2 = x; }

    int b_to_a_1 = catch_in_a(&throw_from_b, 1);
    int b_to_a_2 = catch_in_a(&throw_from_b, 2);
    printf("eh_cross: %d %d %d %d\n", a_to_b_1, a_to_b_2, b_to_a_1, b_to_a_2);

    return 0;
}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xf", required=True)
    args = ap.parse_args()
    xf = os.path.abspath(args.xf)

    with tempfile.TemporaryDirectory(prefix="xf-cxx-diff-") as td:
        # 1. Standalone C++ core execution diff: sheaf vs clang++
        standalone_src = os.path.join(td, "standalone.cc")
        with open(standalone_src, "w") as f:
            f.write(STANDALONE_CXX_SRC)

        clang_bin = os.path.join(td, "standalone_clang")
        sheaf_bin = os.path.join(td, "standalone_sheaf")
        run_cmd(["clang++", "-std=c++23", "-O0", standalone_src, "-o", clang_bin])
        run_cmd([xf, "-std=c++23", "-O0", standalone_src, "-o", sheaf_bin])

        out_clang = run_cmd([clang_bin])
        out_sheaf = run_cmd([sheaf_bin])
        if out_clang != out_sheaf:
            raise AssertionError(
                f"standalone C++ output mismatch!\n--- clang++ ---\n{out_clang}\n--- sheaf ---\n{out_sheaf}"
            )
        print("standalone C++ diff OK:\n" + out_sheaf.strip())

        # 2. 4-way bidirectional cross-TU Itanium C++ ABI oracle:
        #    (clang++ A + clang++ B), (sheaf A + clang++ B), (clang++ A + sheaf B), (sheaf A + sheaf B)
        hdr = os.path.join(td, "abi_shared.hh")
        tu_a = os.path.join(td, "tu_a.cc")
        tu_b = os.path.join(td, "tu_b.cc")
        with open(hdr, "w") as f:
            f.write(CROSS_TU_HEADER)
        with open(tu_a, "w") as f:
            f.write(CROSS_TU_A)
        with open(tu_b, "w") as f:
            f.write(CROSS_TU_B)

        a_clang = os.path.join(td, "a_clang.o")
        b_clang = os.path.join(td, "b_clang.o")
        a_sheaf = os.path.join(td, "a_sheaf.o")
        b_sheaf = os.path.join(td, "b_sheaf.o")

        run_cmd(["clang++", "-std=c++23", "-O0", "-c", "-I" + td, tu_a, "-o", a_clang])
        run_cmd(["clang++", "-std=c++23", "-O0", "-c", "-I" + td, tu_b, "-o", b_clang])
        run_cmd([xf, "-std=c++23", "-O0", "-c", "-I" + td, tu_a, "-o", a_sheaf])
        run_cmd([xf, "-std=c++23", "-O0", "-c", "-I" + td, tu_b, "-o", b_sheaf])

        combos = [
            ("clang+clang", a_clang, b_clang),
            ("sheaf+clang", a_sheaf, b_clang),
            ("clang+sheaf", a_clang, b_sheaf),
            ("sheaf+sheaf", a_sheaf, b_sheaf),
        ]

        ref_out = None
        for label, oa, ob in combos:
            exe = os.path.join(td, f"cross_{label}")
            run_cmd(["clang++", "-fuse-ld=mold", oa, ob, "-o", exe])
            out = run_cmd([exe])
            if ref_out is None:
                ref_out = out
                if "layout: 1 " not in out:
                    raise AssertionError(f"layout check failed in reference:\n{out}")
            elif out != ref_out:
                raise AssertionError(
                    f"cross-TU mismatch for {label}!\n--- clang+clang ---\n{ref_out}\n--- {label} ---\n{out}"
                )
            print(f"cross-TU {label} OK")

        # 3. Cross-target x86-64 LLVM IR + llc object generation check
        x86_ll = os.path.join(td, "a_x86.ll")
        x86_obj = os.path.join(td, "a_x86.o")
        run_cmd([xf, "-std=c++23", "--target=x86_64", "--emit-llvm", "-I" + td, tu_a, "-o", x86_ll])
        run_cmd(["llc", "-mtriple=x86_64-unknown-linux-gnu", "-filetype=obj", x86_ll, "-o", x86_obj])
        print("cross-target x86_64 Itanium C++ ABI llc OK")

    return 0


if __name__ == "__main__":
    sys.exit(main())
