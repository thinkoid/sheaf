#!/usr/bin/env python3
"""Differential execution and bidirectional cross-TU psABI oracle for Phase 3."""

import argparse
import os
import shutil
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


CORE_C_SRC = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct Bits {
    unsigned a : 3;
    int      b : 5;
    unsigned c : 12;
    int      d : 12;
};

static struct Bits g_bits = { 5, -9, 0x3ab, -123 };

typedef int (*binop_fn)(int, int);

static int op_add(int x, int y) { return x + y; }
static int op_sub(int x, int y) { return x - y; }
static int op_mul(int x, int y) { return x * y; }

static binop_fn g_ops[3] = { op_add, op_sub, op_mul };

extern const int g_fwd_tbl[];
const int g_fwd_tbl[4] = { 11, 22, 33, 44 };

static const char* func_name_probe(void) { return __func__; }

static int counter_next(int step) {
    static int acc = 10;
    acc += step;
    return acc;
}

static int cmp_ints(const void* pa, const void* pb) {
    int a = *(const int*)pa;
    int b = *(const int*)pb;
    return (a > b) - (a < b);
}

static int fib(int n) {
    if (n <= 1)
        return n;
    return fib(n - 1) + fib(n - 2);
}

static int switch_probe(int x) {
    int r = 0;
    switch (x) {
    case -2:
        r += 100;
        /* fallthrough */
    case -1:
        r += 10;
        break;
    case 0:
    case 1:
        r = 7;
        break;
    default:
        r = x * 3;
        break;
    }
    return r;
}

int main(void) {
    /* 1. Control flow, recursion, short-circuit, ternary, goto */
    int sc = 0;
    int a = (0 && (++sc)) ? 1 : 2;
    int b = (1 || (++sc)) ? 3 : 4;
    int sum = 0;
    for (int i = 0; i < 10; ++i) {
        if (i == 3) continue;
        if (i == 8) break;
        sum += i;
    }
    int w = 5, dw = 0;
    do { dw += w; --w; } while (w > 0);

    int gv = 0;
    if (dw == 15) goto skip_bad;
    gv = 999;
skip_bad:
    gv += 42;
    printf("cf: %d %d %d %d %d %d %d\n", sc, a, b, sum, dw, gv, fib(10));

    /* 2. Switch with fallthrough & negative cases */
    printf("sw: %d %d %d %d %d\n",
           switch_probe(-2), switch_probe(-1), switch_probe(0),
           switch_probe(1), switch_probe(5));

    /* 3. Bitfields (static init + dynamic mutation + signed wrap) */
    printf("bf0: %u %d %u %d\n", g_bits.a, g_bits.b, g_bits.c, g_bits.d);
    struct Bits lb = { .a = 7, .b = -16, .c = 4095, .d = 2047 };
    lb.a += 2; /* wraps 3-bit unsigned: 9 -> 1 */
    lb.b += 1; /* -15 */
    lb.d += 1; /* wraps 12-bit signed: 2048 -> -2048 */
    printf("bf1: %u %d %u %d\n", lb.a, lb.b, lb.c, lb.d);

    /* 4. Global function-pointer table + local static + compound literal */
    int res_ops = g_ops[0](7, 5) + g_ops[1](20, 4) + g_ops[2](3, 9);
    int st0 = counter_next(3);
    int st1 = counter_next(5);
    int cl  = (struct { int x; int y; }){ .y = 30, .x = 12 }.x
            + (struct { int x; int y; }){ .y = 30, .x = 12 }.y;
    printf("fn: %d %d %d %d\n", res_ops, st0, st1, cl);
    printf("fwd: %d %d %s\n", g_fwd_tbl[0] + g_fwd_tbl[3], g_fwd_tbl[1] + g_fwd_tbl[2], func_name_probe());

    /* 5. Floating point arithmetic and casts */
    float  f1 = 1.5f, f2 = 2.25f;
    double d1 = (double)f1 * 3.0 + (double)f2;
    int    di = (int)(d1 * 4.0);
    unsigned du = (unsigned)(d1 + 10.0);
    printf("fp: %.4f %.4f %d %u\n", (double)(f1 + f2), d1, di, du);

    /* 6. Pointer arithmetic, qsort callback, heap alloc, string ops */
    int arr[8] = { 42, -7, 19, 0, 100, -99, 19, 3 };
    int* p0 = &arr[2];
    int* p1 = &arr[6];
    long diff = p1 - p0;
    qsort(arr, 8, sizeof(arr[0]), cmp_ints);
    printf("qs(%ld):", diff);
    for (int i = 0; i < 8; ++i)
        printf(" %d", arr[i]);
    printf("\n");

    char buf[64];
    snprintf(buf, sizeof(buf), "hi:%s:%d:%ld", "sheaf", 23, -123456789L);
    char* dup = (char*)malloc(strlen(buf) + 1);
    memcpy(dup, buf, strlen(buf) + 1);
    printf("str: %s len=%zu cmp=%d\n", dup, strlen(dup), strcmp(buf, dup));
    free(dup);

    return 0;
}
"""


ABI_HEADER = r"""
#ifndef ABI_TEST_H
#define ABI_TEST_H

#include <stdarg.h>
#include <stdint.h>

struct S1  { unsigned char a; };
struct S3  { unsigned char a, b, c; };
struct S8  { int32_t x, y; };
struct S12 { int32_t a, b, c; };
struct S16 { int64_t a; double b; };
struct S24 { int64_t a, b, c; };
struct S40 { int64_t v[5]; };

struct HFA1f { float x; };
struct HFA2f { float x, y; };
struct HFA3f { float x, y, z; };
struct HFA4f { float x, y, z, w; };
struct HFA2d { double x, y; };
struct HFA3d { double x, y, z; };
struct HFA4d { double x, y, z, w; };
struct HFA5f { float a, b, c, d, e; };

struct S1    pass_s1(struct S1 v, int tag);
struct S3    pass_s3(struct S3 v, int tag);
struct S8    pass_s8(struct S8 v, int tag);
struct S12   pass_s12(struct S12 v, int tag);
struct S16   pass_s16(struct S16 v, int tag);
struct S24   pass_s24(struct S24 v, int tag);
struct S40   pass_s40(struct S40 v, int tag);

struct HFA1f pass_hfa1f(struct HFA1f v, float s);
struct HFA2f pass_hfa2f(struct HFA2f v, float s);
struct HFA3f pass_hfa3f(struct HFA3f v, float s);
struct HFA4f pass_hfa4f(struct HFA4f v, float s);
struct HFA2d pass_hfa2d(struct HFA2d v, double s);
struct HFA3d pass_hfa3d(struct HFA3d v, double s);
struct HFA4d pass_hfa4d(struct HFA4d v, double s);
struct HFA5f pass_hfa5f(struct HFA5f v, float s);

int64_t many_args(int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7,
                  int a8, int a9, int a10,
                  double d0, double d1, double d2, double d3, double d4,
                  double d5, double d6, double d7, double d8, double d9);

int64_t sum_varargs(const char* spec, ...);

#endif
"""


ABI_CALLEE = r"""
#include "abi_test.h"

struct S1 pass_s1(struct S1 v, int tag) {
    v.a = (unsigned char)(v.a + tag);
    return v;
}

struct S3 pass_s3(struct S3 v, int tag) {
    struct S3 r;
    r.a = (unsigned char)(v.a + tag);
    r.b = (unsigned char)(v.b + tag * 2);
    r.c = (unsigned char)(v.c + tag * 3);
    return r;
}

struct S8 pass_s8(struct S8 v, int tag) {
    struct S8 r;
    r.x = v.x + tag;
    r.y = v.y - tag * 2;
    return r;
}

struct S12 pass_s12(struct S12 v, int tag) {
    struct S12 r;
    r.a = v.a + tag;
    r.b = v.b + tag * 2;
    r.c = v.c + tag * 3;
    return r;
}

struct S16 pass_s16(struct S16 v, int tag) {
    struct S16 r;
    r.a = v.a + (int64_t)tag * 100;
    r.b = v.b + (double)tag * 0.5;
    return r;
}

struct S24 pass_s24(struct S24 v, int tag) {
    struct S24 r;
    r.a = v.a + tag;
    r.b = v.b + tag * 10;
    r.c = v.c + tag * 100;
    return r;
}

struct S40 pass_s40(struct S40 v, int tag) {
    struct S40 r;
    for (int i = 0; i < 5; ++i)
        r.v[i] = v.v[i] + (int64_t)(i + 1) * tag;
    return r;
}

struct HFA1f pass_hfa1f(struct HFA1f v, float s) {
    v.x += s;
    return v;
}

struct HFA2f pass_hfa2f(struct HFA2f v, float s) {
    v.x += s;
    v.y += s * 2.0f;
    return v;
}

struct HFA3f pass_hfa3f(struct HFA3f v, float s) {
    v.x += s;
    v.y += s * 2.0f;
    v.z += s * 3.0f;
    return v;
}

struct HFA4f pass_hfa4f(struct HFA4f v, float s) {
    v.x += s;
    v.y += s * 2.0f;
    v.z += s * 3.0f;
    v.w += s * 4.0f;
    return v;
}

struct HFA2d pass_hfa2d(struct HFA2d v, double s) {
    v.x += s;
    v.y += s * 2.0;
    return v;
}

struct HFA3d pass_hfa3d(struct HFA3d v, double s) {
    v.x += s;
    v.y += s * 2.0;
    v.z += s * 3.0;
    return v;
}

struct HFA4d pass_hfa4d(struct HFA4d v, double s) {
    v.x += s;
    v.y += s * 2.0;
    v.z += s * 3.0;
    v.w += s * 4.0;
    return v;
}

struct HFA5f pass_hfa5f(struct HFA5f v, float s) {
    v.a += s;
    v.b += s * 2.0f;
    v.c += s * 3.0f;
    v.d += s * 4.0f;
    v.e += s * 5.0f;
    return v;
}

int64_t many_args(int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7,
                  int a8, int a9, int a10,
                  double d0, double d1, double d2, double d3, double d4,
                  double d5, double d6, double d7, double d8, double d9) {
    int64_t isum = (int64_t)a0 * 1 + (int64_t)a1 * 2 + (int64_t)a2 * 3 + (int64_t)a3 * 4
                 + (int64_t)a4 * 5 + (int64_t)a5 * 6 + (int64_t)a6 * 7 + (int64_t)a7 * 8
                 + (int64_t)a8 * 9 + (int64_t)a9 * 10 + (int64_t)a10 * 11;
    double dsum = d0 + d1 * 2.0 + d2 * 3.0 + d3 * 4.0 + d4 * 5.0
                + d5 * 6.0 + d6 * 7.0 + d7 * 8.0 + d8 * 9.0 + d9 * 10.0;
    return isum + (int64_t)(dsum * 10.0);
}

int64_t sum_varargs(const char* spec, ...) {
    va_list ap;
    va_list ap2;
    va_start(ap, spec);
    va_copy(ap2, ap);

    int64_t total = 0;
    for (const char* p = spec; *p != '\0'; ++p) {
        if (*p == 'i') {
            total += (int64_t)va_arg(ap, int);
        } else if (*p == 'l') {
            total += va_arg(ap, int64_t);
        } else if (*p == 'd') {
            total += (int64_t)(va_arg(ap, double) * 10.0);
        } else if (*p == 's') {
            const char* s = va_arg(ap, const char*);
            while (*s) total += (unsigned char)*s++;
        }
    }

    /* Verify va_copy yields identical first integer arg */
    if (spec[0] == 'i')
        total += (int64_t)va_arg(ap2, int) * 1000;

    va_end(ap2);
    va_end(ap);
    return total;
}
"""


ABI_CALLER = r"""
#include <stdio.h>
#include "abi_test.h"

int main(void) {
    struct S1  r1  = pass_s1((struct S1){ 10 }, 5);
    struct S3  r3  = pass_s3((struct S3){ 1, 2, 3 }, 4);
    struct S8  r8  = pass_s8((struct S8){ 100, -50 }, 7);
    struct S12 r12 = pass_s12((struct S12){ 10, 20, 30 }, 3);
    struct S16 r16 = pass_s16((struct S16){ 1000, 1.25 }, 6);
    struct S24 r24 = pass_s24((struct S24){ 1, 2, 3 }, 9);
    struct S40 r40 = pass_s40((struct S40){ { 10, 20, 30, 40, 50 } }, 2);

    printf("S1: %u\n", r1.a);
    printf("S3: %u %u %u\n", r3.a, r3.b, r3.c);
    printf("S8: %d %d\n", r8.x, r8.y);
    printf("S12: %d %d %d\n", r12.a, r12.b, r12.c);
    printf("S16: %lld %.2f\n", (long long)r16.a, r16.b);
    printf("S24: %lld %lld %lld\n", (long long)r24.a, (long long)r24.b, (long long)r24.c);
    printf("S40: %lld %lld %lld %lld %lld\n",
           (long long)r40.v[0], (long long)r40.v[1], (long long)r40.v[2],
           (long long)r40.v[3], (long long)r40.v[4]);

    struct HFA1f h1f = pass_hfa1f((struct HFA1f){ 1.0f }, 0.5f);
    struct HFA2f h2f = pass_hfa2f((struct HFA2f){ 1.0f, 2.0f }, 0.5f);
    struct HFA3f h3f = pass_hfa3f((struct HFA3f){ 1.0f, 2.0f, 3.0f }, 0.5f);
    struct HFA4f h4f = pass_hfa4f((struct HFA4f){ 1.0f, 2.0f, 3.0f, 4.0f }, 0.5f);
    struct HFA2d h2d = pass_hfa2d((struct HFA2d){ 10.0, 20.0 }, 0.25);
    struct HFA3d h3d = pass_hfa3d((struct HFA3d){ 10.0, 20.0, 30.0 }, 0.25);
    struct HFA4d h4d = pass_hfa4d((struct HFA4d){ 10.0, 20.0, 30.0, 40.0 }, 0.25);
    struct HFA5f h5f = pass_hfa5f((struct HFA5f){ 1.0f, 2.0f, 3.0f, 4.0f, 5.0f }, 0.5f);

    printf("HFA1f: %.2f\n", (double)h1f.x);
    printf("HFA2f: %.2f %.2f\n", (double)h2f.x, (double)h2f.y);
    printf("HFA3f: %.2f %.2f %.2f\n", (double)h3f.x, (double)h3f.y, (double)h3f.z);
    printf("HFA4f: %.2f %.2f %.2f %.2f\n", (double)h4f.x, (double)h4f.y, (double)h4f.z, (double)h4f.w);
    printf("HFA2d: %.2f %.2f\n", h2d.x, h2d.y);
    printf("HFA3d: %.2f %.2f %.2f\n", h3d.x, h3d.y, h3d.z);
    printf("HFA4d: %.2f %.2f %.2f %.2f\n", h4d.x, h4d.y, h4d.z, h4d.w);
    printf("HFA5f: %.2f %.2f %.2f %.2f %.2f\n",
           (double)h5f.a, (double)h5f.b, (double)h5f.c, (double)h5f.d, (double)h5f.e);

    int64_t ma = many_args(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
                           0.5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, 9.5);
    int64_t va = sum_varargs("ildsi", 7, (int64_t)10000000000LL, 3.5, "xf", -4);
    int64_t va_spill = sum_varargs("iiiiiiiiiidddddddddds",
                                   1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
                                   0.5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, 9.5,
                                   "overflow");
    printf("many: %lld var: %lld spill: %lld\n", (long long)ma, (long long)va, (long long)va_spill);

    return 0;
}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xf", required=True, help="path to xf compiler binary")
    args = ap.parse_args()

    xf = os.path.abspath(args.xf)
    clang = shutil.which("clang")
    llc = shutil.which("llc")
    if not clang:
        print("clang not found in PATH", file=sys.stderr)
        return 1

    with tempfile.TemporaryDirectory(prefix="xf-abi-") as td:
        # 1. Core C execution oracle (xf -O0 and -O2 vs clang).
        core_c = os.path.join(td, "core.c")
        with open(core_c, "w", encoding="utf-8") as f:
            f.write(CORE_C_SRC)

        clang_core = os.path.join(td, "core_clang")
        xf_core_o0 = os.path.join(td, "core_xf_o0")
        xf_core_o2 = os.path.join(td, "core_xf_o2")

        run_cmd([clang, "-O2", core_c, "-o", clang_core])
        run_cmd([xf, "-O0", core_c, "-o", xf_core_o0])
        run_cmd([xf, "-O2", core_c, "-o", xf_core_o2])

        ref_core = run_cmd([clang_core])
        out_o0 = run_cmd([xf_core_o0])
        out_o2 = run_cmd([xf_core_o2])
        if out_o0 != ref_core:
            raise AssertionError(f"core -O0 mismatch:\n--- ref ---\n{ref_core}\n--- got ---\n{out_o0}")
        if out_o2 != ref_core:
            raise AssertionError(f"core -O2 mismatch:\n--- ref ---\n{ref_core}\n--- got ---\n{out_o2}")

        # 2. Bidirectional cross-TU psABI oracle.
        hdr_p = os.path.join(td, "abi_test.h")
        callee_c = os.path.join(td, "callee.c")
        caller_c = os.path.join(td, "caller.c")
        with open(hdr_p, "w", encoding="utf-8") as f:
            f.write(ABI_HEADER)
        with open(callee_c, "w", encoding="utf-8") as f:
            f.write(ABI_CALLEE)
        with open(caller_c, "w", encoding="utf-8") as f:
            f.write(ABI_CALLER)

        clang_callee_o = os.path.join(td, "callee_clang.o")
        clang_caller_o = os.path.join(td, "caller_clang.o")
        xf_callee_o = os.path.join(td, "callee_xf.o")
        xf_caller_o = os.path.join(td, "caller_xf.o")

        run_cmd([clang, "-O2", "-c", callee_c, "-I", td, "-o", clang_callee_o])
        run_cmd([clang, "-O2", "-c", caller_c, "-I", td, "-o", clang_caller_o])
        run_cmd([xf, "-O2", "-c", callee_c, "-I", td, "-o", xf_callee_o])
        run_cmd([xf, "-O2", "-c", caller_c, "-I", td, "-o", xf_caller_o])

        combos = [
            ("clang+clang", clang_caller_o, clang_callee_o),
            ("xf+xf", xf_caller_o, xf_callee_o),
            ("xf_caller+clang_callee", xf_caller_o, clang_callee_o),
            ("clang_caller+xf_callee", clang_caller_o, xf_callee_o),
        ]

        ref_abi = None
        for label, o_caller, o_callee in combos:
            exe = os.path.join(td, f"abi_{label}")
            run_cmd([xf, o_caller, o_callee, "-o", exe])
            out = run_cmd([exe])
            if ref_abi is None:
                ref_abi = out
            elif out != ref_abi:
                raise AssertionError(
                    f"ABI mismatch for {label}:\n--- clang+clang ---\n{ref_abi}\n--- {label} ---\n{out}"
                )

        # 3. Cross-target x86-64 LLVM IR verification via llc.
        x64_ll = os.path.join(td, "callee_x64.ll")
        run_cmd([xf, "--target=x86_64", "--emit-llvm", callee_c, "-I", td, "-o", x64_ll])
        with open(x64_ll, "r", encoding="utf-8") as f:
            ll_text = f.read()
        for expected in (
            'target triple = "x86_64-unknown-linux-gnu"',
            "sret([24 x i8])",
            "byval([24 x i8])",
            "{ i64, double }",
            "{ i64, i32 }",
        ):
            if expected not in ll_text:
                raise AssertionError(f"missing expected x86-64 ABI fragment: {expected!r}")

        if llc:
            x64_obj = os.path.join(td, "callee_x64.o")
            run_cmd([llc, "-mtriple=x86_64-unknown-linux-gnu", "-filetype=obj", x64_ll, "-o", x64_obj])
            if os.path.getsize(x64_obj) == 0:
                raise AssertionError("llc produced empty x86_64 object")

    print("test_abi_diff: core + 4-way bidirectional ABI + x86_64 cross-target passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
