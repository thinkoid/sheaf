#!/usr/bin/env python3
"""Phase 5 differential execution, cross-TU Itanium template ABI, and x86-64 IR oracle."""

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


STANDALONE_TMPL_SRC = r"""
#include <stdio.h>
#include <stdint.h>
#include <compare>

// 1. Class, function, variable, and alias templates + default template args.
template <class T, int N = 4>
struct FixedArr {
    T data[N];
    constexpr int size() const { return N; }
    constexpr T sum() const {
        T acc = 0;
        for (int i = 0; i < N; ++i)
            acc += data[i];
        return acc;
    }
};

template <class T>
using PairArr = FixedArr<T, 2>;

template <class T>
constexpr int type_weight_v = 1;

template <>
constexpr int type_weight_v<long> = 10;

template <class T>
constexpr int type_weight_v<T*> = 100;

template <class T>
constexpr T add_vals(T a, T b) {
    return a + b;
}

// 2. Partial and explicit class template specializations.
template <class T>
struct KindOf { static constexpr int id = 1; };

template <class T>
struct KindOf<T*> { static constexpr int id = 2; };

template <class T>
struct KindOf<const T*> { static constexpr int id = 3; };

template <>
struct KindOf<int> { static constexpr int id = 99; };

static_assert(KindOf<double>::id == 1);
static_assert(KindOf<int*>::id == 2);
static_assert(KindOf<const int*>::id == 3);
static_assert(KindOf<int>::id == 99);
static_assert(type_weight_v<int> == 1);
static_assert(type_weight_v<long> == 10);
static_assert(type_weight_v<double*> == 100);

// 3. Variadic parameter packs, sizeof..., and unary/binary fold expressions.
template <class... Ts>
constexpr int count_types() {
    return sizeof...(Ts);
}

template <class... Ts>
constexpr int sum_right(Ts... xs) {
    return (xs + ...);
}

template <class... Ts>
constexpr int sum_left_init(Ts... xs) {
    return (100 + ... + xs);
}

template <class... Ts>
constexpr int sub_left(Ts... xs) {
    return (... - xs);
}

template <class... Ts>
constexpr int sub_right(Ts... xs) {
    return (xs - ...);
}

static_assert(count_types<int, long, double>() == 3);
static_assert(sum_right(1, 2, 3, 4) == 10);
static_assert(sum_left_init(1, 2, 3) == 106);
static_assert(sub_left(10, 3, 2) == 5);
static_assert(sub_right(10, 3, 2) == 9);

// 4. CTAD (implicit constructor + explicit deduction guide + aggregate).
template <class T, class U>
struct Duo {
    T first;
    U second;
    constexpr Duo(T a, U b) : first(a), second(b) {}
};

template <class T>
struct Wrapper {
    T val;
    constexpr Wrapper(T v) : val(v) {}
};

Wrapper(double) -> Wrapper<long>;

// 5. SFINAE via RAII UndoLog rollback.
template <bool Cond, class T = void>
struct EnableIf {};

template <class T>
struct EnableIf<true, T> {
    using type = T;
};

template <class T, class = typename EnableIf<__is_integral(T)>::type>
constexpr int classify(T) { return 10; }

template <class T, class = typename EnableIf<__is_floating_point(T)>::type, int = 0>
constexpr int classify(T) { return 20; }

static_assert(classify(42) == 10);
static_assert(classify(3.14) == 20);

// 6. Two-phase lookup (decl_seq) and ADL (including hidden friends).
namespace adl_ns {
    struct Tag {
        int v;
        friend constexpr int hidden_score(const Tag& t) { return t.v * 3; }
    };
    constexpr int tag_val(const Tag& t) { return t.v + 5; }
}

constexpr int phase_target(double) { return 11; }

template <class T>
constexpr int two_phase_call(T x) {
    return phase_target(1) + tag_val(x);
}

constexpr int phase_target(int) { return 99; }

// 6b. ISO C++ [temp.dep.res]: non-dependent call must NOT pick up post-definition ADL overload.
namespace adl_late {
    struct Box {};
    constexpr int pre_fn(Box) { return 10; }
}
constexpr int late_e1(const adl_late::Box&) { return 1; }

template <class T>
constexpr int nondep_adl_call() {
    return late_e1(adl_late::Box{}) + pre_fn(adl_late::Box{});
}

template <class T>
constexpr int dep_adl_call() {
    return late_e1(T{});
}

namespace adl_late {
    constexpr int late_e1(Box&&) { return 2; }
}

static_assert(nondep_adl_call<int>() == 11);
static_assert(dep_adl_call<adl_late::Box>() == 2);

// 7. C++20 concepts, requires-expressions, DNF normalization, and subsumption.
template <class T>
concept Integral = __is_integral(T);

template <class T>
concept SignedIntegral = Integral<T> && __is_signed(T);

template <class T>
concept HasValue = requires(const T& x) {
    { x.val };
};

template <class T> requires Integral<T>
constexpr int pick_concept(T) { return 1; }

template <class T> requires SignedIntegral<T>
constexpr int pick_concept(T) { return 2; }

static_assert(HasValue<Wrapper<int>>);
static_assert(!HasValue<int>);
static_assert(pick_concept(42u) == 1);
static_assert(pick_concept(42) == 2);

// 8. C++20 <=> + defaulted/rewritten comparisons.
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

// 9. C++23 features: if consteval, deducing this, static operator(), multi-arg [], auto(x), generic lambda, bit_cast, noexcept(expr).
constexpr int ce_branch() {
    if consteval {
        return 100;
    } else {
        return 200;
    }
}

constexpr int ce_neg_branch() {
    if !consteval {
        return 50;
    } else {
        return 75;
    }
}

static_assert(ce_branch() == 100);
static_assert(ce_neg_branch() == 75);

struct StaticMul {
    static constexpr int operator()(int a, int b) { return a * b; }
};

struct Grid {
    int cells[4];
    constexpr int operator[](int r, int c) const { return cells[r * 2 + c]; }
};

struct SelfBox {
    int x;
    template <class Self>
    constexpr int compute(this Self&& self, int k) {
        return self.x * k;
    }
};

static_assert(noexcept(1 + 2));
static_assert(__builtin_bit_cast(uint32_t, 1.0f) == 0x3f800000u);

int main() {
    FixedArr<int, 4> fa{{1, 2, 3, 4}};
    PairArr<int> pa{{7, 8}};
    Duo d(10, 25);
    Wrapper w(9.75);
    adl_ns::Tag tg{6};
    SelfBox sb{7};
    Grid gr{{11, 22, 33, 44}};
    StaticMul sm{};
    auto gl = [](auto a, auto b) { return a + b * 2; };

    int x = 15;
    int dc = auto(x);

    Ver v1{2, 1}, v2{2, 5};
    int cmp_bits = ((v1 == v2) ? 1 : 0)
                 | ((v1 != v2) ? 2 : 0)
                 | ((v1 < v2)  ? 4 : 0)
                 | ((v1 > v2)  ? 8 : 0)
                 | ((v1 <= v2) ? 16 : 0)
                 | ((v1 >= v2) ? 32 : 0);

    uint32_t bits = __builtin_bit_cast(uint32_t, 2.5f);

    printf("arr=%d,%d add=%ld kind=%d,%d,%d\n",
           fa.sum(), pa.sum(), add_vals<long>(100, 200),
           KindOf<double>::id, KindOf<const int*>::id, KindOf<int>::id);
    printf("pack=%d,%d,%d,%d\n",
           sum_right(2, 4, 6, 8), sum_left_init(5, 6), sub_left(20, 7, 3), sub_right(20, 7, 3));
    printf("ctad=%d,%d,%ld sfinae=%d,%d\n",
           d.first, d.second, w.val, classify(1), classify(1.5));
    printf("adl=%d,%d,%d,%d concept=%d,%d\n",
           two_phase_call(tg), hidden_score(tg),
           nondep_adl_call<int>(), dep_adl_call<adl_late::Box>(),
           pick_concept(9u), pick_concept(-9));
    printf("cxx23=%d,%d,%d,%d,%d,%d,%d,%u\n",
           ce_branch(), ce_neg_branch(), sm(6, 7), sb.compute(5),
           gr[1, 0], gl(3, 4), dc, bits);
    printf("cmp=%d\n", cmp_bits);
    return 0;
}
"""

SHARED_TMPL_ABI_HDR = r"""
#pragma once
#include <stdint.h>

namespace abi_tmpl {

template <class T, int N>
struct Accum {
    T vals[N];
    T scale;

    Accum(T s) : scale(s) {
        for (int i = 0; i < N; ++i)
            vals[i] = static_cast<T>(i + 1) * s;
    }

    T total() const {
        T r = 0;
        for (int i = 0; i < N; ++i)
            r += vals[i];
        return r;
    }
};

template <class T>
T combine(T a, T b) {
    return a * 3 + b;
}

template <class T>
struct PolyTmpl {
    T base_v;
    PolyTmpl(T v) : base_v(v) {}
    virtual ~PolyTmpl() {}
    virtual T eval(T x) const { return base_v + x; }
};

int      host_use_accum(const Accum<int, 4>& a);
int64_t  host_use_combine(int64_t a, int64_t b);
int      host_call_poly(const PolyTmpl<int>* p, int x);

} // namespace abi_tmpl
"""

ABI_PROVIDER_SRC = r"""
#include "shared_tmpl_abi.hh"

namespace abi_tmpl {

int host_use_accum(const Accum<int, 4>& a) {
    return a.total() + a.scale;
}

int64_t host_use_combine(int64_t a, int64_t b) {
    return combine<int64_t>(a, b);
}

int host_call_poly(const PolyTmpl<int>* p, int x) {
    return p->eval(x);
}

} // namespace abi_tmpl
"""

ABI_DRIVER_SRC = r"""
#include <stdio.h>
#include "shared_tmpl_abi.hh"

struct DerivedPoly : abi_tmpl::PolyTmpl<int> {
    int mult;
    DerivedPoly(int b, int m) : abi_tmpl::PolyTmpl<int>(b), mult(m) {}
    int eval(int x) const override { return base_v + x * mult; }
};

int main() {
    abi_tmpl::Accum<int, 4> a(5);
    int     r1 = abi_tmpl::host_use_accum(a);
    int64_t r2 = abi_tmpl::host_use_combine(12, 7);
    int64_t r3 = abi_tmpl::combine<int64_t>(12, 7);
    DerivedPoly dp(10, 4);
    int     r4 = abi_tmpl::host_call_poly(&dp, 8);
    printf("abi=%d,%lld,%lld,%d\n", r1, (long long)r2, (long long)r3, r4);
    return (r1 == 55 && r2 == 43 && r3 == 43 && r4 == 42) ? 0 : 1;
}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xf", required=True)
    args = ap.parse_args()
    xf = args.xf

    with tempfile.TemporaryDirectory(prefix="xf_tmpl_diff_") as td:
        # 1. Standalone C++23 template + concepts + spaceship + C++23 differential execution vs clang++.
        src_path = os.path.join(td, "standalone_tmpl.cc")
        with open(src_path, "w") as f:
            f.write(STANDALONE_TMPL_SRC)

        bin_xf = os.path.join(td, "standalone_xf")
        bin_cl = os.path.join(td, "standalone_cl")
        run_cmd([xf, "-stdlib=libc++", src_path, "-o", bin_xf])
        run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", src_path, "-o", bin_cl])

        out_xf = run_cmd([bin_xf])
        out_cl = run_cmd([bin_cl])
        if out_xf != out_cl:
            print("MISMATCH in standalone template/C++23 differential test!", file=sys.stderr)
            print("--- sheaf ---\n" + out_xf, file=sys.stderr)
            print("--- clang++ ---\n" + out_cl, file=sys.stderr)
            return 1

        # 2. Cross-target x86-64 LLVM IR + llc verification.
        ll_x64 = os.path.join(td, "standalone_x64.ll")
        obj_x64 = os.path.join(td, "standalone_x64.o")
        run_cmd([xf, "-stdlib=libc++", "--target=x86_64", "--emit-llvm", "-o", ll_x64, src_path])
        run_cmd(["llc", "-mtriple=x86_64-unknown-linux-gnu", "-filetype=obj", ll_x64, "-o", obj_x64])

        # 3. Bidirectional cross-TU Itanium template ABI interop (sheaf <-> clang++).
        hdr = os.path.join(td, "shared_tmpl_abi.hh")
        prov = os.path.join(td, "provider.cc")
        drv = os.path.join(td, "driver.cc")
        with open(hdr, "w") as f:
            f.write(SHARED_TMPL_ABI_HDR)
        with open(prov, "w") as f:
            f.write(ABI_PROVIDER_SRC)
        with open(drv, "w") as f:
            f.write(ABI_DRIVER_SRC)

        prov_xf = os.path.join(td, "prov_xf.o")
        prov_cl = os.path.join(td, "prov_cl.o")
        drv_xf = os.path.join(td, "drv_xf.o")
        drv_cl = os.path.join(td, "drv_cl.o")

        run_cmd([xf, "-c", "-I", td, prov, "-o", prov_xf])
        run_cmd(["clang++", "-std=c++23", "-c", "-I", td, prov, "-o", prov_cl])
        run_cmd([xf, "-c", "-I", td, drv, "-o", drv_xf])
        run_cmd(["clang++", "-std=c++23", "-c", "-I", td, drv, "-o", drv_cl])

        # Direction A: provider compiled by sheaf, driver compiled by clang++.
        bin_ab = os.path.join(td, "mix_xf_cl")
        run_cmd(["clang++", prov_xf, drv_cl, "-o", bin_ab])
        out_ab = run_cmd([bin_ab])

        # Direction B: provider compiled by clang++, driver compiled by sheaf.
        bin_ba = os.path.join(td, "mix_cl_xf")
        run_cmd(["clang++", prov_cl, drv_xf, "-o", bin_ba])
        out_ba = run_cmd([bin_ba])

        # Reference: both compiled by clang++.
        bin_cc = os.path.join(td, "ref_cl_cl")
        run_cmd(["clang++", prov_cl, drv_cl, "-o", bin_cc])
        out_cc = run_cmd([bin_cc])

        if out_ab != out_cc or out_ba != out_cc:
            print("MISMATCH in cross-TU template ABI interop!", file=sys.stderr)
            print(f"ref={out_cc!r} xf+cl={out_ab!r} cl+xf={out_ba!r}", file=sys.stderr)
            return 1

    print("test_templates_diff: all differential, x86-64 IR, and bidirectional template ABI checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
