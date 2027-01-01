#!/usr/bin/env python3
"""C++23 conformance & Itanium ABI differential regression suite (sheaf native -O2 vs clang++)."""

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


CONFORMANCE_SRC = r"""
#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <expected>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

using namespace std::literals;

// 1. Itanium ABI §2.4: [[no_unique_address]] tail-padding reuse (struct + union + POD-for-layout).
struct PodLayout {
    uint64_t a;
    uint32_t b;
};

struct NonPodDmi {
    uint64_t a;
    uint32_t b = 7;
};

struct NonPodBuf {
    std::string_view data;
    const void*      owner = nullptr;
    uint32_t         id    = 0;
};

struct WrapPod {
    [[no_unique_address]] PodLayout p;
    bool                            flag;
};

struct WrapNonPodDmi {
    [[no_unique_address]] NonPodDmi p;
    bool                            flag;
};

union NuaUnion {
    [[no_unique_address]] NonPodBuf val;
    std::error_code                 err;
    constexpr NuaUnion() : err() {}
    constexpr ~NuaUnion() {}
};

struct WrapNuaUnion {
    [[no_unique_address]] NuaUnion u;
    bool                           has_val;
};

// 2. Empty [[no_unique_address]] guaranteed copy-elision return slot must not clobber offset 0.
struct EmptyAlloc {};
EmptyAlloc make_empty_alloc() { return EmptyAlloc{}; }

struct PackedAllocHolder {
    uint64_t                         head = 0x1122334455667788ULL;
    [[no_unique_address]] EmptyAlloc alloc;
    PackedAllocHolder() : head(0x1122334455667788ULL), alloc(make_empty_alloc()) {}
};

// 3. #pragma pack(push/pop/N) layout clamping.
#pragma pack(push, 4)
struct Packed4 {
    uint64_t a;
    uint32_t b;
};
#pragma pack(pop)
struct Unpacked8 {
    uint64_t a;
    uint32_t b;
};

// 4. decltype(auto) unparenthesized id-expression ([dcl.type.decltype]/1.3) with move-only RAII guard.
template <class Fn>
struct ScopeGuard {
    Fn   fn;
    bool valid = true;
    explicit ScopeGuard(Fn&& f) : fn(std::move(f)) {}
    ScopeGuard(const ScopeGuard&) = delete;
    ScopeGuard(ScopeGuard&& o) noexcept : fn(std::move(o.fn)), valid(o.valid) { o.valid = false; }
    ~ScopeGuard() {
        if (valid)
            fn();
    }
};

static int test_decltype_auto_guard() {
    bool active = true;
    auto clear_flag = [&]() -> decltype(auto) {
        auto g = ScopeGuard([&]() { active = true; });
        active = false;
        return g;
    };
    int seen_inside = -1;
    {
        auto guard  = clear_flag();
        seen_inside = active ? 1 : 0;
    }
    int seen_after = active ? 1 : 0;
    return seen_inside * 10 + seen_after;
}

// 5. Inherited constructor templates (`using Base::Base;`) with derived NSDMIs.
struct ArgTokens : public std::span<const int> {
    using std::span<const int>::span;
    bool is_expanded = false;
    int  magic       = 42;
};

// 6. Wide / UTF-16 / UTF-32 string literals, adjacent concatenation, and \u/\U char escapes.
constexpr uint32_t u16_table(int idx) {
    return (uint32_t(u"\x9999\x828f\x8041\x8006"[idx]) << 16u) |
           uint32_t(u"\x999a\x5c29\x8938\x8db9"[idx]);
}
static_assert(u16_table(2) == 0x80418938u);
static_assert((U"tr" "ue"sv).size() == 4);
static_assert((U"tr" "ue"sv)[0] == U't' && (U"tr" "ue"sv)[3] == U'e');
static_assert(U'\u001F' == 0x1Fu);
static_assert(U'\U0001F600' == 0x1F600u);

// 7. Implicit move on return must NOT move out of const T& / lvalue reference.
struct TrackedCopy {
    int  val;
    bool moved_from = false;
    TrackedCopy(int v) : val(v) {}
    TrackedCopy(const TrackedCopy& o) : val(o.val) {}
    TrackedCopy(TrackedCopy&& o) noexcept : val(o.val) {
        o.val        = -1;
        o.moved_from = true;
    }
};

TrackedCopy return_from_const_ref(const TrackedCopy& ref) { return ref; }

// 8. Function-type NTTP overload resolution without `(*)`.
template <double Func(double, double)>
double call_math2(double a, double b) {
    return Func(a, b);
}

// 9. Local arrays of non-trivial records (default-ctor + reverse-order dtor) and `new T[n]()` value-init.
static int g_arr_trace[8];
static int g_arr_trace_n = 0;

struct ArrElem {
    int id;
    ArrElem() : id(10 + g_arr_trace_n) { g_arr_trace[g_arr_trace_n++] = id; }
    explicit ArrElem(int x) : id(x) { g_arr_trace[g_arr_trace_n++] = id; }
    ~ArrElem() { g_arr_trace[g_arr_trace_n++] = -id; }
};

// 10. Nested member class template mangling + function-local struct mangling uniqueness.
template <class Sig>
struct SmallFn {
    template <class F>
    struct Model {
        static int call(int x) { return F{}(x); }
    };
    template <class F>
    static int invoke(int x) {
        return Model<F>::call(x);
    }
};

struct Add3 { int operator()(int x) const { return x + 3; } };
struct Mul5 { int operator()(int x) const { return x * 5; } };

static int local_struct_a() {
    struct Result { int v() const { return 111; } };
    return Result{}.v();
}
static int local_struct_b() {
    struct Result { int v() const { return 222; } };
    return Result{}.v();
}

// 11. Brace-elided std::array aggregate init + reinterpret_cast<T&> aliasing + clzg/ctzg zero fallback.
static constexpr std::array<uint64_t, 4> kSecret = {
    0x1111111111111111ULL,
    0x2222222222222222ULL,
    0x3333333333333333ULL,
    0x4444444444444444ULL,
};

// 12. std::variant non-trivial dtor tracking.
static int g_var_dtors = 0;
struct VarPayload {
    int x;
    explicit VarPayload(int v) : x(v) {}
    ~VarPayload() { ++g_var_dtors; }
};

int main() {
    // 1. [[no_unique_address]] layout + std::expected<NonPodBuf, std::error_code>.
    std::expected<NonPodBuf, std::error_code> exp_ok(NonPodBuf{"hello", nullptr, 77});
    auto                                      exp_copy = exp_ok;
    std::expected<NonPodBuf, std::error_code> exp_err  = std::unexpected(std::make_error_code(std::errc::no_such_file_or_directory));
    std::printf("nua=%zu,%zu,%zu,%zu,%zu,%zu,%d,%u,%d\n",
                sizeof(WrapPod), offsetof(WrapPod, flag),
                sizeof(WrapNonPodDmi), offsetof(WrapNonPodDmi, flag),
                sizeof(WrapNuaUnion), sizeof(exp_ok),
                exp_copy.has_value() ? 1 : 0, exp_copy->id,
                exp_err.has_value() ? 1 : 0);

    // 2. Empty [[no_unique_address]] return-slot elision + std::map copy ctor.
    PackedAllocHolder pah;
    std::map<int, int> m1;
    m1[1] = 10;
    m1[2] = 20;
    std::map<int, int> m2 = m1;
    std::printf("ebo=%llx,%zu,%d\n", (unsigned long long)pah.head, m2.size(), m2.at(2));

    // 3. #pragma pack.
    std::printf("pack=%zu,%zu,%zu,%zu\n",
                sizeof(Packed4), alignof(Packed4), sizeof(Unpacked8), alignof(Unpacked8));

    // 4. decltype(auto) guard.
    std::printf("guard=%d\n", test_decltype_auto_guard());

    // 5. Inherited constructor template + NSDMI.
    std::vector<int> vec;
    vec.push_back(5);
    vec.push_back(6);
    vec.push_back(7);
    ArgTokens        toks(vec);
    std::printf("inh=%zu,%d,%d,%d\n", toks.size(), toks[1], toks.is_expanded ? 1 : 0, toks.magic);

    // 6. Wide / UTF-16 / UTF-32 string literals (runtime + constexpr).
    volatile int     idx  = 2;
    uint32_t         rt16 = u16_table(idx);
    std::u32string_view sv32 = U"true"sv;
    std::printf("str=%08x,%zu,%u,%u,%u,%u\n",
                rt16, sv32.size(), (unsigned)sv32[0], (unsigned)sv32[1], (unsigned)sv32[2], (unsigned)sv32[3]);

    // 7. Const lvalue ref return (no move).
    TrackedCopy orig(99);
    TrackedCopy copy = return_from_const_ref(orig);
    std::printf("cref=%d,%d,%d\n", orig.val, orig.moved_from ? 1 : 0, copy.val);

    // 8. Function-type NTTP overload resolution.
    double a2 = call_math2<std::atan2>(1.0, 1.0);
    std::printf("nttp=%.4f\n", a2);

    // 9. Local arrays of non-trivial records + new T[n]() value-init.
    {
        ArrElem a[2];
        ArrElem b[2] = {ArrElem(99)};
        (void)a;
        (void)b;
    }
    auto* heap_z = new uint64_t[4]();
    uint64_t zsum = heap_z[0] + heap_z[1] + heap_z[2] + heap_z[3];
    delete[] heap_z;
    std::printf("arr=%d,%d,%d,%d,%d,%d,%d,%d,%llu\n",
                g_arr_trace[0], g_arr_trace[1], g_arr_trace[2], g_arr_trace[3],
                g_arr_trace[4], g_arr_trace[5], g_arr_trace[6], g_arr_trace[7],
                (unsigned long long)zsum);

    // 10. Nested member class template + local struct mangling.
    std::printf("mangle=%d,%d,%d,%d\n",
                SmallFn<int(int)>::invoke<Add3>(10),
                SmallFn<int(int)>::invoke<Mul5>(10),
                local_struct_a(), local_struct_b());

    // 11. Brace-elided std::array + reinterpret_cast<T&> aliasing + clz/ctz zero fallback.
    uint32_t word = 0x12345678u;
    const volatile char* rawp = &reinterpret_cast<const volatile char&>(word);
    uint64_t zero64 = 0;
    std::printf("misc=%llx,%02x,%d,%d\n",
                (unsigned long long)(kSecret[0] ^ kSecret[3]),
                (unsigned)(unsigned char)rawp[0],
                std::countl_zero(zero64),
                std::countr_zero(zero64));

    // 12. std::variant non-trivial dtor.
    {
        std::variant<int, VarPayload> v(std::in_place_type<VarPayload>, 123);
        v = 456;
    }
    std::printf("var=%d\n", g_var_dtors);

    // 13. Direct-list-initialization `std::initializer_list` constructor selection ([over.match.list]/1).
    {
        std::vector<int>   v{5, 6, 7};
        std::vector<int>   vp(3, 9);
        std::map<int, int> m{{1, 10}, {2, 20}};
        auto*              hv = new std::vector<int>{11, 22};
        auto               tv = std::vector<int>{30, 40, 50};
        std::printf("dlist=%zu,%d,%d,%zu,%d,%zu,%d,%d,%zu,%d,%zu,%d\n",
                    v.size(), v[0], v[2],
                    vp.size(), vp[2],
                    m.size(), m.at(1), m.at(2),
                    hv->size(), (*hv)[1],
                    tv.size(), tv[1]);
        delete hv;
    }
    return 0;
}
"""

CROSS_TU_HDR = r"""
#pragma once
#include <cstdint>
#include <expected>
#include <string_view>
#include <system_error>
#include <utility>

#pragma pack(push, 4)
struct CrossPacked {
    uint64_t a;
    uint32_t b;
};
#pragma pack(pop)

struct CrossBuf {
    std::string_view data;
    const void*      owner = nullptr;
    uint32_t         id    = 0;
};

template <class T>
inline const void* type_token_addr() {
    static const int token = 0;
    return &token;
}

std::pair<uint32_t, uint32_t>                  provider_make_pair(uint32_t a, uint32_t b);
std::expected<CrossBuf, std::error_code>       provider_make_expected(bool ok, uint32_t id);
uint64_t                                       provider_sum_packed(CrossPacked p);
const void*                                    provider_token_int();
"""

CROSS_TU_PROV = r"""
#include "cross_abi.hh"

std::pair<uint32_t, uint32_t> provider_make_pair(uint32_t a, uint32_t b) {
    return {a + 1u, b + 2u};
}

std::expected<CrossBuf, std::error_code> provider_make_expected(bool ok, uint32_t id) {
    if (!ok)
        return std::unexpected(std::make_error_code(std::errc::invalid_argument));
    return CrossBuf{"ok", nullptr, id};
}

uint64_t provider_sum_packed(CrossPacked p) {
    return p.a + p.b;
}

const void* provider_token_int() {
    return type_token_addr<int>();
}
"""

CROSS_TU_DRV = r"""
#include <cstdio>
#include "cross_abi.hh"

int main() {
    auto p   = provider_make_pair(10u, 20u);
    auto e1  = provider_make_expected(true, 55u);
    auto e2  = provider_make_expected(false, 0u);
    auto sum = provider_sum_packed(CrossPacked{1000ULL, 234u});
    bool same_tok = (provider_token_int() == type_token_addr<int>());
    std::printf("cross=%u,%u,%d,%u,%d,%llu,%d\n",
                p.first, p.second,
                e1.has_value() ? 1 : 0, e1.has_value() ? e1->id : 0u,
                e2.has_value() ? 1 : 0,
                (unsigned long long)sum,
                same_tok ? 1 : 0);
    return 0;
}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xf", required=True)
    args = ap.parse_args()
    xf = args.xf

    with tempfile.TemporaryDirectory(prefix="xf_cxx23_conf_") as td:
        # 1. Standalone C++23 conformance & ABI differential execution (native -O2 vs clang++).
        src = os.path.join(td, "conformance.cc")
        with open(src, "w") as f:
            f.write(CONFORMANCE_SRC)

        bin_xf = os.path.join(td, "conf_xf")
        bin_cl = os.path.join(td, "conf_cl")
        run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--backend=native", "-O2", src, "-o", bin_xf])
        run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", src, "-o", bin_cl])

        out_xf = run_cmd([bin_xf])
        out_cl = run_cmd([bin_cl])
        if out_xf != out_cl:
            print("MISMATCH in C++23 conformance differential test!", file=sys.stderr)
            print("--- sheaf ---\n" + out_xf, file=sys.stderr)
            print("--- clang++ ---\n" + out_cl, file=sys.stderr)
            return 1

        # 2. Bidirectional cross-TU Itanium ABI interop (std::pair §3.1.1, std::expected §2.4,
        #    #pragma pack, and inline function-local static vague linkage).
        hdr = os.path.join(td, "cross_abi.hh")
        prov = os.path.join(td, "prov.cc")
        drv = os.path.join(td, "drv.cc")
        with open(hdr, "w") as f:
            f.write(CROSS_TU_HDR)
        with open(prov, "w") as f:
            f.write(CROSS_TU_PROV)
        with open(drv, "w") as f:
            f.write(CROSS_TU_DRV)

        prov_xf = os.path.join(td, "prov_xf.o")
        prov_cl = os.path.join(td, "prov_cl.o")
        drv_xf = os.path.join(td, "drv_xf.o")
        drv_cl = os.path.join(td, "drv_cl.o")

        run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--backend=native", "-O2", "-c", "-I", td, prov, "-o", prov_xf])
        run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", "-I", td, prov, "-o", prov_cl])
        run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--backend=native", "-O2", "-c", "-I", td, drv, "-o", drv_xf])
        run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", "-I", td, drv, "-o", drv_cl])

        bin_cc = os.path.join(td, "cross_cc")
        bin_xc = os.path.join(td, "cross_xc")
        bin_cx = os.path.join(td, "cross_cx")
        bin_xx = os.path.join(td, "cross_xx")
        run_cmd(["clang++", "-stdlib=libc++", prov_cl, drv_cl, "-o", bin_cc])
        run_cmd(["clang++", "-stdlib=libc++", prov_xf, drv_cl, "-o", bin_xc])
        run_cmd(["clang++", "-stdlib=libc++", prov_cl, drv_xf, "-o", bin_cx])
        run_cmd(["clang++", "-stdlib=libc++", prov_xf, drv_xf, "-o", bin_xx])

        out_cc = run_cmd([bin_cc])
        for label, b in [("xf+cl", bin_xc), ("cl+xf", bin_cx), ("xf+xf", bin_xx)]:
            got = run_cmd([b])
            if got != out_cc:
                print(f"MISMATCH in cross-TU ABI interop ({label})!", file=sys.stderr)
                print(f"ref={out_cc!r}\ngot={got!r}", file=sys.stderr)
                return 1

        # 3. AArch64 NEON SIMD intrinsics, generic vector_size, AAPCS64 HVA/v128 ABI,
        #    and 4-way cross-TU boost::unordered_flat_map interop (when host Boost is installed).
        if os.uname().machine == "aarch64":
            neon_hdr = os.path.join(td, "neon_abi.hh")
            neon_prov = os.path.join(td, "neon_prov.cc")
            neon_drv = os.path.join(td, "neon_drv.cc")
            with open(neon_hdr, "w") as f:
                f.write(
                    "#pragma once\n"
                    "#include <arm_neon.h>\n"
                    "typedef uint32_t v4u32 __attribute__((vector_size(16)));\n"
                    "uint8x16_t  neon_add16(uint8x16_t a, uint8x16_t b);\n"
                    "uint8x8x2_t neon_zip8(uint8x8_t a, uint8x8_t b);\n"
                    "v4u32       neon_vec_add(v4u32 a, v4u32 b);\n"
                )
            with open(neon_prov, "w") as f:
                f.write(
                    '#include "neon_abi.hh"\n'
                    "uint8x16_t neon_add16(uint8x16_t a, uint8x16_t b) { return vaddq_u8(a, b); }\n"
                    "uint8x8x2_t neon_zip8(uint8x8_t a, uint8x8_t b) { return vzip_u8(a, b); }\n"
                    "v4u32 neon_vec_add(v4u32 a, v4u32 b) { return a + b; }\n"
                )
            with open(neon_drv, "w") as f:
                f.write(
                    '#include "neon_abi.hh"\n'
                    "#include <cstdio>\n"
                    "static int movemask(uint8x16_t a) {\n"
                    "    static constexpr uint8_t md[16] = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};\n"
                    "    uint8x16_t masked = vandq_u8(vld1q_u8(md), a);\n"
                    "    uint8x8x2_t tmp = neon_zip8(vget_low_u8(masked), vget_high_u8(masked));\n"
                    "    uint16x8_t x = vreinterpretq_u16_u8(vcombine_u8(tmp.val[0], tmp.val[1]));\n"
                    "    return (int)vaddvq_u16(x);\n"
                    "}\n"
                    "int main() {\n"
                    "    alignas(16) uint8_t a[16] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};\n"
                    "    alignas(16) uint8_t b[16] = {15,1,2,99,4,0,6,7,8,0,10,11,0,13,14,15};\n"
                    "    uint8x16_t va = vld1q_u8(a), vb = vld1q_u8(b);\n"
                    "    int m1 = movemask(vceqq_u8(va, vb));\n"
                    "    int m2 = movemask(vcgtq_u8(vb, vdupq_n_u8(5)));\n"
                    "    uint8x16_t s = neon_add16(va, vb);\n"
                    "    uint8_t out[16]; vst1q_u8(out, s);\n"
                    "    uint64x2_t p64 = vpaddlq_u32(vpaddlq_u16(vpaddlq_u8(va)));\n"
                    "    uint64_t tot = vgetq_lane_u64(p64, 0) + vgetq_lane_u64(p64, 1);\n"
                    "    v4u32 ga = {10,20,30,40}, gb = {1,2,3,4};\n"
                    "    v4u32 gc = neon_vec_add(ga, gb);\n"
                    '    std::printf("neon=%x,%x,%u,%u,%llu,%u,%u\\n", m1, m2, (unsigned)out[0], (unsigned)out[3], (unsigned long long)tot, gc[0], gc[3]);\n'
                    "    return 0;\n"
                    "}\n"
                )
            np_xf = os.path.join(td, "np_xf.o")
            np_cl = os.path.join(td, "np_cl.o")
            nd_xf = os.path.join(td, "nd_xf.o")
            nd_cl = os.path.join(td, "nd_cl.o")
            run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--backend=native", "-O2", "-c", "-I", td, neon_prov, "-o", np_xf])
            run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", "-I", td, neon_prov, "-o", np_cl])
            run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--backend=native", "-O2", "-c", "-I", td, neon_drv, "-o", nd_xf])
            run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", "-I", td, neon_drv, "-o", nd_cl])
            nb_cc = os.path.join(td, "nb_cc")
            nb_xc = os.path.join(td, "nb_xc")
            nb_cx = os.path.join(td, "nb_cx")
            nb_xx = os.path.join(td, "nb_xx")
            run_cmd(["clang++", "-stdlib=libc++", np_cl, nd_cl, "-o", nb_cc])
            run_cmd(["clang++", "-stdlib=libc++", np_xf, nd_cl, "-o", nb_xc])
            run_cmd(["clang++", "-stdlib=libc++", np_cl, nd_xf, "-o", nb_cx])
            run_cmd(["clang++", "-stdlib=libc++", np_xf, nd_xf, "-o", nb_xx])
            n_cc = run_cmd([nb_cc])
            for label, b in [("xf+cl", nb_xc), ("cl+xf", nb_cx), ("xf+xf", nb_xx)]:
                got = run_cmd([b])
                if got != n_cc:
                    print(f"MISMATCH in NEON cross-TU ABI ({label}): ref={n_cc!r} got={got!r}", file=sys.stderr)
                    return 1

            if os.path.exists("/usr/include/boost/unordered/unordered_flat_map.hpp"):
                bhdr = os.path.join(td, "bmap.hh")
                bprov = os.path.join(td, "bprov.cc")
                bdrv = os.path.join(td, "bdrv.cc")
                with open(bhdr, "w") as f:
                    f.write(
                        "#pragma once\n"
                        "#include <boost/unordered/unordered_flat_map.hpp>\n"
                        "using BMap = boost::unordered_flat_map<int, int>;\n"
                        "void bmap_fill(BMap& m, int n);\n"
                        "int  bmap_get(const BMap& m, int k);\n"
                    )
                with open(bprov, "w") as f:
                    f.write(
                        '#include "bmap.hh"\n'
                        "void bmap_fill(BMap& m, int n) { for (int i = 0; i < n; ++i) m.emplace(i, i * 7 + 1); }\n"
                        "int  bmap_get(const BMap& m, int k) { auto it = m.find(k); return it == m.end() ? -1 : it->second; }\n"
                    )
                with open(bdrv, "w") as f:
                    f.write(
                        '#include "bmap.hh"\n'
                        "#include <cstdio>\n"
                        "int main() {\n"
                        "    BMap m; bmap_fill(m, 200);\n"
                        "    for (int i = 200; i < 400; ++i) m[i] = i * 7 + 1;\n"
                        "    int s = 0;\n"
                        "    for (int i = 0; i < 400; ++i) { s += bmap_get(m, i); }\n"
                        "    m.erase(100);\n"
                        '    std::printf("boost=%zu,%d,%d,%d\\n", m.size(), s, bmap_get(m, 100), bmap_get(m, 399));\n'
                        "    return 0;\n"
                        "}\n"
                    )
                bp_xf = os.path.join(td, "bp_xf.o")
                bp_cl = os.path.join(td, "bp_cl.o")
                bd_xf = os.path.join(td, "bd_xf.o")
                bd_cl = os.path.join(td, "bd_cl.o")
                run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--backend=native", "-O2", "-c", "-I", td, bprov, "-o", bp_xf])
                run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", "-I", td, bprov, "-o", bp_cl])
                run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--backend=native", "-O2", "-c", "-I", td, bdrv, "-o", bd_xf])
                run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-O2", "-c", "-I", td, bdrv, "-o", bd_cl])
                bb_cc = os.path.join(td, "bb_cc")
                bb_xc = os.path.join(td, "bb_xc")
                bb_cx = os.path.join(td, "bb_cx")
                bb_xx = os.path.join(td, "bb_xx")
                run_cmd(["clang++", "-stdlib=libc++", bp_cl, bd_cl, "-o", bb_cc])
                run_cmd(["clang++", "-stdlib=libc++", bp_xf, bd_cl, "-o", bb_xc])
                run_cmd(["clang++", "-stdlib=libc++", bp_cl, bd_xf, "-o", bb_cx])
                run_cmd(["clang++", "-stdlib=libc++", bp_xf, bd_xf, "-o", bb_xx])
                b_cc = run_cmd([bb_cc])
                for label, b in [("xf+cl", bb_xc), ("cl+xf", bb_cx), ("xf+xf", bb_xx)]:
                    got = run_cmd([b])
                    if got != b_cc:
                        print(f"MISMATCH in boost::unordered_flat_map NEON cross-TU ({label}): ref={b_cc!r} got={got!r}", file=sys.stderr)
                        return 1

    print("test_cxx23_conformance_diff: standalone + 4-way cross-TU C++23/Itanium ABI checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
