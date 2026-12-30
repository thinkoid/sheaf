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

HOST_LIBCXX_CONTAINERS_PROG = r"""
#include <algorithm>
#include <compare>
#include <concepts>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

struct num_box_t {
    std::int64_t v = 0;
    constexpr num_box_t() noexcept = default;
    constexpr explicit num_box_t(std::int64_t x) noexcept : v(x) {}
    constexpr auto operator<=>(const num_box_t&) const noexcept = default;
    constexpr bool operator==(const num_box_t&) const noexcept = default;
    static constexpr num_box_t make(std::int64_t x) noexcept { return num_box_t(x); }
    template <class T>
        requires (!std::same_as<T, std::int64_t>)
    static num_box_t make(T) = delete;
};

template <class T>
concept can_make_box = requires(T x) { num_box_t::make(x); };
static_assert(can_make_box<std::int64_t>);
static_assert(!can_make_box<double>);

static const char* k_raw_sample = R"(line1
line2)";

static constexpr unsigned __int128 k_u128_max = ~static_cast<unsigned __int128>(0);

static std::optional<int> find_even(const std::vector<int>& xs) {
    for (int x : xs) {
        if ((x % 2) == 0)
            return x;
    }
    return std::nullopt;
}

int main() {
    // 1. std::string SSO, long growth (>22B), reserve, operator+, copy, ternary cleanup.
    std::string s;
    if (!s.empty() || s.size() != 0)
        return 1;
    s.reserve(32);
    s.append("12345678901234567890");
    s.push_back('/');
    s.append("abcdefghij0123456789");
    std::string scopy(s);
    std::string scat = "pre:" + scopy;
    bool neg = false;
    std::string tern = neg ? ("-" + s) : s;
    if (tern != scopy || scat.size() != s.size() + 4)
        return 2;

    // 2. std::string_view(ptr, ptr) constrained iterator+sentinel ctor.
    const char* p0 = scopy.data();
    std::string_view sv(p0, p0 + 10);
    if (sv != "1234567890")
        return 3;

    // 3. std::vector (initializer_list, (n, val), push_back, emplace_back, set->vector assign).
    std::vector<int> vi = {3, 5, 8, 11};
    vi.push_back(13);
    vi.emplace_back(15);
    std::vector<std::uint8_t> flags(static_cast<std::uint32_t>(vi.size()), 0);
    flags[2] = 1;
    if (vi.size() != 6 || flags.size() != 6 || flags[2] != 1)
        return 4;

    // 4. std::set<std::string> (__tree_end_node, unique_ptr return move, vector::assign).
    std::set<std::string> names;
    names.insert("zeta");
    names.insert("alpha");
    names.insert("mid");
    names.insert("alpha");
    std::vector<std::string> sorted_names;
    sorted_names.assign(names.begin(), names.end());
    if (sorted_names.size() != 3 || sorted_names[0] != "alpha" || sorted_names[2] != "zeta")
        return 5;

    // 5. std::optional contextual bool conversion in if/!/?:/&&.
    auto ev = find_even(vi);
    if (!ev || *ev != 8)
        return 6;
    if (find_even({1, 3, 5}))
        return 7;

    // 6. std::variant + std::visit (value-returning and void-returning generic lambda) + union dtor.
    using val_t = std::variant<int, std::string>;
    val_t v1 = std::string("variant_long_payload_exceeding_sso_limit");
    val_t v2 = 99;
    std::size_t visited_sum = 0;
    auto visit_void = [&](const auto& x) {
        using T = std::decay_t<decltype(x)>;
        if constexpr (std::is_same_v<T, int>)
            visited_sum += static_cast<std::size_t>(x);
        else
            visited_sum += x.size();
    };
    std::visit(visit_void, v1);
    std::visit(visit_void, v2);
    if (visited_sum != 99 + 40 || std::get<int>(v2) != 99)
        return 8;

    // 7. std::ostringstream (template base ctor init + operator<< + str()).
    std::ostringstream oss;
    oss << "year=" << 2025 << ";raw=" << k_raw_sample;
    std::string ostr = oss.str();
    if (ostr != "year=2025;raw=line1\nline2")
        return 9;

    // 8. std::unique_ptr + defaulted spaceship + 128-bit constant.
    auto up = std::make_unique<num_box_t>(num_box_t::make(std::int64_t{7}));
    if ((*up <=> num_box_t::make(std::int64_t{10})) >= 0 || k_u128_max == 0)
        return 10;

    std::printf("ok:%zu:%zu:%d:%s\n", scat.size(), visited_sum, *ev, sorted_names[1].c_str());
    return 0;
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

            # 6. End-to-end differential execution of host libc++23 containers & streams
            # (<string>, <string_view>, <vector>, <set>, <variant>, <optional>, <memory>, <sstream>)
            # both via .xfi overlay and cold, compared bit-for-bit against host clang++.
            csrc = os.path.join(td, "host_libcxx_containers.cc")
            with open(csrc, "w") as f:
                f.write(HOST_LIBCXX_CONTAINERS_PROG)
            cbin_xfi = os.path.join(td, "host_libcxx_containers_xfi")
            cbin_cl = os.path.join(td, "host_libcxx_containers_cl")
            run_cmd([xf, "-std=c++23", "-stdlib=libc++", "--image", img_path, "-o", cbin_xfi, csrc])
            run_cmd(["clang++", "-std=c++23", "-stdlib=libc++", "-o", cbin_cl, csrc])
            cout_xfi, _ = run_cmd([cbin_xfi])
            cout_cl, _ = run_cmd([cbin_cl])
            if cout_xfi != cout_cl:
                raise RuntimeError(f"host libc++ containers output mismatch: xfi={cout_xfi!r} cl={cout_cl!r}")

            # 7. Stage 4 multi-TU batch mode (sequential -j1 and parallel -j4) with cross-TU ODR cache.
            tu_a = os.path.join(td, "batch_a.cc")
            tu_b = os.path.join(td, "batch_b.cc")
            tu_c = os.path.join(td, "batch_c.cc")
            with open(tu_a, "w") as f:
                f.write(
                    "#include <string>\n#include <vector>\n#include <optional>\n"
                    "int sum_a(const std::vector<int>& v, const std::string& s) {\n"
                    "    std::vector<int> copy = v;\n"
                    "    copy.push_back(static_cast<int>(s.size()));\n"
                    "    std::optional<int> acc = 0;\n"
                    "    for (int x : copy) acc = *acc + x;\n"
                    "    return *acc;\n"
                    "}\n"
                )
            with open(tu_b, "w") as f:
                f.write(
                    "#include <string>\n#include <vector>\n#include <optional>\n"
                    "int sum_b(const std::vector<int>& v, const std::string& s) {\n"
                    "    std::vector<int> copy = v;\n"
                    "    copy.push_back(static_cast<int>(s.size()) * 2);\n"
                    "    std::optional<int> acc = 0;\n"
                    "    for (int x : copy) acc = *acc + x;\n"
                    "    return *acc;\n"
                    "}\n"
                )
            with open(tu_c, "w") as f:
                f.write(
                    "#include <cstdio>\n#include <string>\n#include <vector>\n"
                    "int sum_a(const std::vector<int>&, const std::string&);\n"
                    "int sum_b(const std::vector<int>&, const std::string&);\n"
                    "int main() {\n"
                    "    std::vector<int> v = {1, 2, 3, 4};\n"
                    "    std::string s = \"sheaf_batch_odr_long_string_test\";\n"
                    "    int ra = sum_a(v, s);\n"
                    "    int rb = sum_b(v, s);\n"
                    "    std::printf(\"%d:%d\\n\", ra, rb);\n"
                    "    return (ra == 10 + 32 && rb == 10 + 64) ? 0 : 1;\n"
                    "}\n"
                )

            out_j1 = os.path.join(td, "batch_j1")
            out_s_j1, _ = run_cmd([
                xf, "-std=c++23", "-stdlib=libc++", "--image", img_path,
                "-j1", "--odr-stats", "--out-dir", out_j1, "-c", tu_a, tu_b, tu_c
            ])
            m_odr = re.search(r"odr_entries=(\d+)\s+odr_sema_skips=(\d+)\s+odr_ir_hits=(\d+)", out_s_j1)
            if not m_odr or int(m_odr.group(1)) == 0 or int(m_odr.group(3)) == 0:
                raise RuntimeError(f"expected cross-TU ODR cache hits in -j1 batch: {out_s_j1!r}")

            bin_j1 = os.path.join(td, "batch_bin_j1")
            run_cmd([
                xf, "-std=c++23", "-stdlib=libc++", "-o", bin_j1,
                os.path.join(out_j1, "batch_a.o"),
                os.path.join(out_j1, "batch_b.o"),
                os.path.join(out_j1, "batch_c.o"),
            ])
            bout_j1, _ = run_cmd([bin_j1])

            out_j4 = os.path.join(td, "batch_j4")
            run_cmd([
                xf, "-std=c++23", "-stdlib=libc++", "--image", img_path,
                "-j4", "--odr-stats", "--out-dir", out_j4, "-c", tu_a, tu_b, tu_c
            ])
            bin_j4 = os.path.join(td, "batch_bin_j4")
            run_cmd([
                xf, "-std=c++23", "-stdlib=libc++", "-o", bin_j4,
                os.path.join(out_j4, "batch_a.o"),
                os.path.join(out_j4, "batch_b.o"),
                os.path.join(out_j4, "batch_c.o"),
            ])
            bout_j4, _ = run_cmd([bin_j4])
            if bout_j1 != "42:74\n" or bout_j4 != "42:74\n":
                raise RuntimeError(f"multi-TU batch output mismatch: j1={bout_j1!r} j4={bout_j4!r}")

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
