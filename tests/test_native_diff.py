#!/usr/bin/env python3
"""Phase 6 differential oracle: Stage 2 native backend (-O0/-O1/-O2) vs Stage 1 LLVM & Clang."""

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
    return res.stdout, res.stderr


STRESS_CXX_SRC = r"""
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdarg>
#include <string>
#include <vector>
#include <set>
#include <variant>
#include <optional>
#include <sstream>

// 1. High register pressure across calls + loop-carried phi swap cycles.
static int64_t ping(int64_t x) { return (x * 3) ^ 0x55aa; }

static int64_t high_pressure_and_swap(int64_t seed, int n) {
    int64_t v0 = seed + 1, v1 = seed + 2, v2 = seed + 3, v3 = seed + 4;
    int64_t v4 = seed + 5, v5 = seed + 6, v6 = seed + 7, v7 = seed + 8;
    int64_t v8 = seed + 9, v9 = seed + 10, v10 = seed + 11, v11 = seed + 12;
    int64_t v12 = seed + 13, v13 = seed + 14, v14 = seed + 15, v15 = seed + 16;
    int64_t p = ping(seed);
    int64_t sum = p + v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7
                + v8 + v9 + v10 + v11 + v12 + v13 + v14 + v15;

    // 3-way and 2-way phi swap cycles inside a loop.
    int64_t a = sum, b = seed * 7, c = 13;
    for (int i = 0; i < n; ++i) {
        int64_t na = b;
        int64_t nb = c;
        int64_t nc = a + i;
        a = na; b = nb; c = nc;
    }
    return a - b + c;
}

// 2. __int128 / unsigned __int128 arithmetic, shifts, div/rem, comparisons, phi loops.
__extension__ using i128 = __int128;
__extension__ using u128 = unsigned __int128;

static u128 gcd128(u128 a, u128 b) {
    while (b != 0) {
        u128 r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static void test_i128() {
    i128 a = (static_cast<i128>(0x123456789abcdef0ULL) << 40) + 12345;
    i128 b = -((static_cast<i128>(0x1111222233334444ULL) << 32) + 77);
    i128 s = a + b;
    i128 d = a - b;
    i128 m = (static_cast<i128>(1000000000000LL) * static_cast<i128>(9876543210123LL));
    i128 q = m / static_cast<i128>(123456789LL);
    i128 r = m % static_cast<i128>(123456789LL);
    u128 g = gcd128(static_cast<u128>(480000000000000ULL), static_cast<u128>(180000000000000ULL));
    u128 shl = (static_cast<u128>(1) << 95) | (static_cast<u128>(0xabcd) << 12);
    u128 shr = shl >> 80;
    printf("i128: %lld %lld %lld %lld %llu %llu cmp=%d%d%d%d\n",
           static_cast<long long>(s >> 32),
           static_cast<long long>(d >> 32),
           static_cast<long long>(q),
           static_cast<long long>(r),
           static_cast<unsigned long long>(g),
           static_cast<unsigned long long>(shr),
           (a > b) ? 1 : 0, (b < a) ? 1 : 0, (a == a) ? 1 : 0, (a != b) ? 1 : 0);
}

// 3. C++11 atomics (load, store, rmw, cas, fence).
static void test_atomics() {
    int64_t x = 100;
    __atomic_store_n(&x, 200, __ATOMIC_SEQ_CST);
    int64_t a = __atomic_fetch_add(&x, 25, __ATOMIC_SEQ_CST);
    int64_t b = __atomic_fetch_sub(&x, 5, __ATOMIC_SEQ_CST);
    int64_t c = __atomic_exchange_n(&x, 300, __ATOMIC_SEQ_CST);
    int64_t exp1 = 300;
    bool ok1 = __atomic_compare_exchange_n(&x, &exp1, 400, false, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    int64_t exp2 = 999;
    bool ok2 = __atomic_compare_exchange_n(&x, &exp2, 500, false, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    int64_t fin = __atomic_load_n(&x, __ATOMIC_SEQ_CST);
    printf("atom: %lld %lld %lld %d %d %lld %lld\n",
           (long long)a, (long long)b, (long long)c, ok1 ? 1 : 0, ok2 ? 1 : 0, (long long)exp2, (long long)fin);
}

// 4. Variadics spilling past both GP (8) and FP (8) arg registers + va_copy.
static double va_mix(int n_int, int n_fp, ...) {
    va_list ap, cp;
    va_start(ap, n_fp);
    va_copy(cp, ap);
    long long isum = 0;
    for (int i = 0; i < n_int; ++i)
        isum += va_arg(ap, long long);
    double fsum = 0.0;
    for (int i = 0; i < n_fp; ++i)
        fsum += va_arg(ap, double);
    long long first_copy = va_arg(cp, long long);
    va_end(cp);
    va_end(ap);
    return static_cast<double>(isum + first_copy) + fsum;
}

// 5. IEEE-754 floating-point comparisons.
static void test_fp_cmp(double x, double y) {
    printf("fp: %d%d%d%d%d%d %d%d%d%d%d%d\n",
           (x == x) ? 1 : 0, (x != x) ? 1 : 0, (x < 3.0) ? 1 : 0,
           (x <= 2.5) ? 1 : 0, (x > 2.0) ? 1 : 0, (x >= 2.5) ? 1 : 0,
           (y == x) ? 1 : 0, (y != x) ? 1 : 0,
           (y < x) ? 1 : 0, (y <= x) ? 1 : 0,
           (y > x) ? 1 : 0, (y >= x) ? 1 : 0);
}

// 6. Nested C++ exceptions, RAII cleanups, catch hierarchy, catch(...), rethrow, libc++ containers.
static std::vector<int> g_trace;

struct ScopeLog {
    int id;
    explicit ScopeLog(int i) : id(i) { g_trace.push_back(i); }
    ~ScopeLog() { g_trace.push_back(-id); }
};

struct BaseErr {
    int code;
    explicit BaseErr(int c) : code(c) {}
    virtual ~BaseErr() = default;
    virtual int val() const { return code; }
};

struct DerivedErr : BaseErr {
    int extra;
    DerivedErr(int c, int e) : BaseErr(c), extra(e) {}
    int val() const override { return code + extra; }
};

static void throw_deep(int kind) {
    ScopeLog s1(10);
    if (kind == 1) {
        ScopeLog s2(20);
        throw DerivedErr(100, 42);
    }
    if (kind == 2) {
        ScopeLog s3(30);
        throw std::string("boom_string_exceeding_sso_buffer_size");
    }
    throw 777;
}

static int run_eh_cases() {
    int acc = 0;
    try {
        ScopeLog outer(1);
        throw_deep(1);
    } catch (const BaseErr& e) {
        acc += e.val();
    }
    try {
        try {
            ScopeLog mid(2);
            throw_deep(2);
        } catch (int) {
            acc += 9999;
        }
    } catch (const std::string& s) {
        acc += static_cast<int>(s.size());
    }
    try {
        throw_deep(3);
    } catch (...) {
        acc += 5;
    }
    return acc;
}

// 6. Tail recursion (direct + associative accumulator) and empty countable loops.
__attribute__((noinline)) static int fib_rec(int n) {
    if (n <= 1) return n;
    return fib_rec(n - 1) + fib_rec(n - 2);
}

__attribute__((noinline)) static int64_t fact_tail(int n, int64_t acc) {
    if (n <= 1) return acc;
    return fact_tail(n - 1, acc * n);
}

__attribute__((noinline)) static int64_t fact_assoc(int n) {
    if (n <= 1) return 1;
    return static_cast<int64_t>(n) * fact_assoc(n - 1);
}

__attribute__((noinline)) static int gcd_tail(int a, int b) {
    if (b == 0) return a;
    return gcd_tail(b, a % b);
}

__attribute__((noinline)) static int empty_loops(int n, int* b, int* e) {
    for (int i = 0; i < n; ++i) {}
    for (int* p = b; p != e; ++p) {}
    return n + static_cast<int>(e - b);
}

int main() {
    printf("hp: %lld\n", (long long)high_pressure_and_swap(17, 11));
    test_i128();
    test_atomics();
    double vres = va_mix(10, 10,
                         1LL, 2LL, 3LL, 4LL, 5LL, 6LL, 7LL, 8LL, 9LL, 10LL,
                         1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, 9.5, 10.5);
    printf("va: %.2f\n", vres);
    test_fp_cmp(2.5, 3.5);
    volatile double z = 0.0;
    double nan_v = z / z;
    volatile float zf = 0.0f;
    float nan_f = zf / zf;
    printf("nan: %d%d%d%d%d%d%d%d %d%d %.2f\n",
           (nan_v == nan_v) ? 1 : 0, (nan_v != nan_v) ? 1 : 0,
           (nan_v != 1.0) ? 1 : 0, nan_v ? 1 : 0,
           (nan_v < 1.0) ? 1 : 0, (nan_v <= 1.0) ? 1 : 0,
           (nan_v > 1.0) ? 1 : 0, (nan_v >= 1.0) ? 1 : 0,
           (nan_f != nan_f) ? 1 : 0, std::isnan(nan_v) ? 1 : 0,
           std::sqrt(4.0));

    int eh_acc = run_eh_cases();
    printf("eh: %d trace=", eh_acc);
    for (int t : g_trace) printf("%d,", t);
    printf("\n");

    // libc++ containers + std::variant + std::optional + sstream.
    std::set<std::string> ss = {"delta", "alpha", "gamma", "beta"};
    std::ostringstream oss;
    for (const auto& s : ss) oss << s << ";";
    std::variant<int, std::string> var = std::string("native_backend_ok_long_payload");
    std::optional<int> opt = 42;
    printf("std: %s var=%zu opt=%d\n", oss.str().c_str(), std::get<std::string>(var).size(), *opt);

    int arr4[4] = {1, 2, 3, 4};
    printf("opt: fib=%d ft=%lld fa=%lld gcd=%d el=%d\n",
           fib_rec(22),
           (long long)fact_tail(18, 1),
           (long long)fact_assoc(18),
           gcd_tail(1071, 462),
           empty_loops(100000, arr4, arr4 + 4));
    return 0;
}
"""


CROSS_TU_A = r"""
#include <cmath>
#include <cstdint>
struct SmallPair { int64_t a; int64_t b; };
struct Hfa3 { double x, y, z; };
struct ErrObj { int v; explicit ErrObj(int x) : v(x) {} virtual ~ErrObj() = default; };

extern SmallPair make_pair_b(int64_t x, int64_t y);
extern Hfa3 scale_hfa_b(Hfa3 h, double s);
extern void throw_from_b(int v);

SmallPair make_pair_a(int64_t x, int64_t y) { return SmallPair{x + 10, y + 20}; }
void throw_from_a(int v) { throw ErrObj(v * 3); }

int run_cross_a() {
    SmallPair p = make_pair_b(7, 9);
    Hfa3 h = scale_hfa_b(Hfa3{1.0, 2.0, 3.0}, 2.5);
    int caught = 0;
    try { throw_from_b(19); } catch (const ErrObj& e) { caught = e.v; }
    return static_cast<int>(p.a + p.b + h.x + h.y + h.z) + caught;
}
"""

CROSS_TU_B = r"""
#include <cstdio>
#include <cmath>
#include <cstdint>
struct SmallPair { int64_t a; int64_t b; };
struct Hfa3 { double x, y, z; };
struct ErrObj { int v; explicit ErrObj(int x) : v(x) {} virtual ~ErrObj() = default; };

extern SmallPair make_pair_a(int64_t x, int64_t y);
extern void throw_from_a(int v);
extern int run_cross_a();

SmallPair make_pair_b(int64_t x, int64_t y) { return SmallPair{x * 2, y * 3}; }
Hfa3 scale_hfa_b(Hfa3 h, double s) { return Hfa3{h.x * s, h.y * s, h.z * s}; }
void throw_from_b(int v) { throw ErrObj(v + 100); }

// 6. Tail recursion (direct + associative accumulator) and empty countable loops.
__attribute__((noinline)) static int fib_rec(int n) {
    if (n <= 1) return n;
    return fib_rec(n - 1) + fib_rec(n - 2);
}

__attribute__((noinline)) static int64_t fact_tail(int n, int64_t acc) {
    if (n <= 1) return acc;
    return fact_tail(n - 1, acc * n);
}

__attribute__((noinline)) static int64_t fact_assoc(int n) {
    if (n <= 1) return 1;
    return static_cast<int64_t>(n) * fact_assoc(n - 1);
}

__attribute__((noinline)) static int gcd_tail(int a, int b) {
    if (b == 0) return a;
    return gcd_tail(b, a % b);
}

__attribute__((noinline)) static int empty_loops(int n, int* b, int* e) {
    for (int i = 0; i < n; ++i) {}
    for (int* p = b; p != e; ++p) {}
    return n + static_cast<int>(e - b);
}

int main() {
    SmallPair p = make_pair_a(5, 6);
    int caught = 0;
    try { throw_from_a(11); } catch (const ErrObj& e) { caught = e.v; }
    printf("cross: %lld %lld %d %d\n", (long long)p.a, (long long)p.b, caught, run_cross_a());
    return 0;
}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xf", required=True)
    args = ap.parse_args()

    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "stress.cc")
        with open(src, "w") as f:
            f.write(STRESS_CXX_SRC)

        # 1. Compile and execute with Stage 1 LLVM oracle (-O2) and host clang++ (-O2).
        ref_clang = os.path.join(td, "stress_clang")
        run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", src, "-o", ref_clang])
        out_clang, _ = run_cmd([ref_clang])

        ref_llvm = os.path.join(td, "stress_llvm")
        run_cmd([args.xf, "-std=c++23", "-O2", "--backend=llvm", src, "-o", ref_llvm])
        out_llvm, _ = run_cmd([ref_llvm])
        assert out_llvm == out_clang, f"LLVM vs Clang mismatch:\n{out_llvm}\nvs\n{out_clang}"
        assert "nan: 01110000 11 2.00" in out_llvm, f"unexpected NaN/cmath output: {out_llvm}"

        # 2. Verify Stage 2 native backend bit-for-bit against oracle at -O0, -O1, -O2!
        for opt in ["-O0", "-O1", "-O2"]:
            exe = os.path.join(td, f"stress_nat_{opt[1:]}")
            run_cmd([args.xf, "-std=c++23", opt, "--backend=native", src, "-o", exe])
            out_nat, _ = run_cmd([exe])
            assert out_nat == out_llvm, (
                f"native {opt} vs LLVM oracle mismatch!\n"
                f"--- native {opt} ---\n{out_nat}\n--- llvm oracle ---\n{out_llvm}"
            )

        # 3. 4-way bidirectional cross-TU ABI + exception test at -O2 (sheaf native <-> clang++).
        sa = os.path.join(td, "cross_a.cc")
        sb = os.path.join(td, "cross_b.cc")
        open(sa, "w").write(CROSS_TU_A)
        open(sb, "w").write(CROSS_TU_B)

        oa_clang = os.path.join(td, "a_clang.o")
        ob_clang = os.path.join(td, "b_clang.o")
        oa_nat   = os.path.join(td, "a_nat.o")
        ob_nat   = os.path.join(td, "b_nat.o")

        run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", sa, "-o", oa_clang])
        run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", sb, "-o", ob_clang])
        run_cmd([args.xf, "-std=c++23", "-O2", "--backend=native", "-c", sa, "-o", oa_nat])
        run_cmd([args.xf, "-std=c++23", "-O2", "--backend=native", "-c", sb, "-o", ob_nat])

        cross_outs = []
        for tag, oa, ob in [
            ("cc", oa_clang, ob_clang),
            ("nc", oa_nat, ob_clang),
            ("cn", oa_clang, ob_nat),
            ("nn", oa_nat, ob_nat),
        ]:
            exe = os.path.join(td, f"cross_{tag}")
            run_cmd(["clang++", "-stdlib=libc++", "-fuse-ld=mold", oa, ob, "-o", exe])
            o, _ = run_cmd([exe])
            cross_outs.append((tag, o))
        for tag, o in cross_outs[1:]:
            assert o == cross_outs[0][1], f"cross-TU {tag} mismatch: {o!r} != {cross_outs[0][1]!r}"

        # 4. Cross-target x86_64 ELF + DWARF + EH + disassembly verification (0 bad opcodes!).
        x64_o = os.path.join(td, "stress_x64.o")
        run_cmd([args.xf, "-std=c++23", "-O2", "-g", "--target=x86_64", "--backend=native", "-c", src, "-o", x64_o])
        re_h, _ = run_cmd(["readelf", "-h", x64_o])
        assert "Advanced Micro Devices X86-64" in re_h
        run_cmd(["readelf", "-wf", x64_o])
        run_cmd(["readelf", "-wi", x64_o])
        od, _ = run_cmd(["llvm-objdump", "-dr", x64_o])
        bad = [l for l in od.splitlines() if "<unknown>" in l or "(bad)" in l]
        assert not bad, f"bad x86_64 disassembly lines: {bad[:5]}"

        # 5. Native -S smoke test.
        asm_s = os.path.join(td, "cross_a.s")
        run_cmd([args.xf, "-std=c++23", "-O2", "--backend=native", "-S", sa, "-o", asm_s])
        assert os.path.getsize(asm_s) > 0

    print("test_native_diff: OK")


if __name__ == "__main__":
    main()
