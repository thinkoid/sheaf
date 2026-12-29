#!/usr/bin/env python3
"""Phase 5 host stdlib (libc++ & libstdc++) and pre-tokenized .xfi image overlay/fallback test."""

import argparse
import os
import re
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


HOST_LIBCXX_PROG = r"""
#include <cstddef>
#include <cstdint>
#include <limits>
#include <type_traits>
#include <concepts>
#include <cstring>
#include <compare>
#include <utility>
#include <new>
#include <optional>
#include <span>
#include <array>
#include <bit>

static_assert(std::is_same_v<std::remove_cvref_t<const int&>, int>);
static_assert(std::is_integral_v<std::int64_t>);
static_assert(!std::is_integral_v<double>);
static_assert(std::same_as<std::conditional_t<true, int, double>, int>);
static_assert(std::integral<int>);
static_assert(!std::integral<float>);
static_assert(std::numeric_limits<int>::max() == 2147483647);
static_assert(std::numeric_limits<unsigned char>::digits == 8);
static_assert(std::endian::native == std::endian::little);

extern "C" int printf(const char*, ...);

int main() {
    int a = 42;
    int b = std::move(a);
    auto ord = (1 <=> 2);
    int mx = std::numeric_limits<int>::max();
    std::size_t n = std::strlen("sheaf");
    printf("b=%d mx=%d ord=%d len=%zu\n", b, mx, (ord < 0) ? 1 : 0, n);
    return (b == 42 && mx == 2147483647 && (ord < 0) && n == 5) ? 0 : 1;
}
"""

HOST_LIBSTDCXX_PROG = r"""
#include <cstddef>
#include <cstdint>
#include <limits>
#include <type_traits>
#include <concepts>
#include <cstring>

static_assert(std::is_same_v<std::remove_cvref_t<const long&>, long>);
static_assert(std::is_same_v<std::conditional_t<true, int, double>, int>);
static_assert(!std::is_same_v<int, double>);

int main() {
    return std::strlen("ok") == 2 ? 0 : 1;
}
"""


def parse_pp_stats(stderr_text):
    m = re.search(r"image_hits=(\d+)\s+image_fallbacks=(\d+)\s+guard_skips=(\d+)\s+state_clean=(\d+)", stderr_text)
    if not m:
        raise RuntimeError(f"missing --pp-stats line in stderr:\n{stderr_text}")
    return {
        "image_hits": int(m.group(1)),
        "image_fallbacks": int(m.group(2)),
        "guard_skips": int(m.group(3)),
        "state_clean": int(m.group(4)),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xf", required=True)
    ap.add_argument("--xf-img", required=True)
    args = ap.parse_args()
    xf = args.xf
    xf_img = args.xf_img

    has_libcxx = os.path.isdir("/usr/include/c++/v1")
    has_libstdcxx = os.path.isdir("/usr/include/c++")

    with tempfile.TemporaryDirectory(prefix="xf_stdlib_xfi_") as td:
        if has_libcxx:
            # 1. Build pre-tokenized .xfi v2 image from unmodified host /usr/include/c++/v1.
            img_path = os.path.join(td, "libcxx.xfi")
            run_cmd([xf_img, "--stdlib-dir", "/usr/include/c++/v1", "-o", img_path])
            if not os.path.isfile(img_path) or os.path.getsize(img_path) < 1024 * 1024:
                raise RuntimeError("generated libcxx.xfi image unexpectedly small or missing")

            src = os.path.join(td, "host_libcxx.cc")
            with open(src, "w") as f:
                f.write(HOST_LIBCXX_PROG)

            # 2. Clean-preprocessor-state compilation via .xfi overlay.
            bin_clean = os.path.join(td, "host_libcxx_clean")
            out_s_clean, err_clean = run_cmd([xf, "-stdlib=libc++", "--image", img_path, "--pp-stats", "-o", bin_clean, src])
            st_clean = parse_pp_stats(out_s_clean + "\n" + err_clean)
            if st_clean["state_clean"] != 1 or st_clean["image_hits"] < 100 or st_clean["image_fallbacks"] != 0:
                raise RuntimeError(f"unexpected clean-state .xfi stats: {st_clean}")

            # 3. Dirty-preprocessor-state automatic fallback to disk text parsing.
            bin_dirty = os.path.join(td, "host_libcxx_dirty")
            out_s_dirty, err_dirty = run_cmd([
                xf, "-stdlib=libc++", "--image", img_path, "--pp-stats",
                "-D_LIBCPP_ENABLE_CXX20_REMOVED_TYPE_TRAITS=1", "-o", bin_dirty, src
            ])
            st_dirty = parse_pp_stats(out_s_dirty + "\n" + err_dirty)
            if st_dirty["state_clean"] != 0 or st_dirty["image_fallbacks"] < 10:
                raise RuntimeError(f"dirty-state fallback did not trigger cleanly: {st_dirty}")

            # 4. Differential execution against host clang++ -std=c++23 -stdlib=libc++.
            bin_cl = os.path.join(td, "host_libcxx_cl")
            run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-o", bin_cl, src])

            out_clean, _ = run_cmd([bin_clean])
            out_dirty, _ = run_cmd([bin_dirty])
            out_cl, _ = run_cmd([bin_cl])
            if out_clean != out_cl or out_dirty != out_cl:
                raise RuntimeError(f"host libc++ output mismatch: clean={out_clean!r} dirty={out_dirty!r} cl={out_cl!r}")

            # 5. Also verify host libc++ <exception> via .xfi overlay.
            exc_src = os.path.join(td, "host_exc.cc")
            exc_ll = os.path.join(td, "host_exc.ll")
            with open(exc_src, "w") as f:
                f.write("#include <exception>\nint ok_exc() { return 0; }\n")
            run_cmd([xf, "-stdlib=libc++", "--image", img_path, "--emit-llvm", "-o", exc_ll, exc_src])

        if has_libstdcxx:
            gsrc = os.path.join(td, "host_libstdcxx.cc")
            with open(gsrc, "w") as f:
                f.write(HOST_LIBSTDCXX_PROG)
            gbin = os.path.join(td, "host_libstdcxx_xf")
            run_cmd([xf, "-stdlib=libstdc++", "-o", gbin, gsrc])
            run_cmd([gbin])

    print("test_stdlib_and_xfi: host libc++ (.xfi clean + dirty fallback) and libstdc++ checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
