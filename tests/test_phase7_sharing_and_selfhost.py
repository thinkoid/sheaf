#!/usr/bin/env python3
"""Phase 7 verification: persistent ODR cache, Unix-socket daemon, stdlib fast-paths, and self-host determinism."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def run(cmd, env=None, cwd=None, check=True):
    res = subprocess.run(cmd, env=env, cwd=cwd, text=True, capture_output=True)
    if check and res.returncode != 0:
        raise RuntimeError(
            f"command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res


def parse_stats(text, prefix):
    stats = {}
    for k, v in re.findall(rf"({prefix}[a-z_]+)=(\d+)", text):
        stats[k] = int(v)
    return stats


def parse_odr_stats(text):
    return parse_stats(text, "odr_")


def test_persistent_odr_and_daemon(xf: str, tmp: Path):
    tu1 = tmp / "tu1.cc"
    tu2 = tmp / "tu2.cc"
    tu_dirty = tmp / "tu_dirty.cc"

    tu1.write_text(
        "#include <vector>\n"
        "#include <string>\n"
        "int tu1_sum(int n) {\n"
        "    std::vector<int> v;\n"
        "    for (int i = 0; i < n; ++i) v.push_back(i * 3);\n"
        "    std::string s = \"abc\";\n"
        "    s += \"def\";\n"
        "    int acc = static_cast<int>(s.size());\n"
        "    for (std::size_t i = 0; i < v.size(); ++i) acc += v[i];\n"
        "    return acc;\n"
        "}\n"
    )
    tu2.write_text(
        "#include <vector>\n"
        "#include <string>\n"
        "int tu1_sum(int n);\n"
        "int main() {\n"
        "    std::vector<int> v;\n"
        "    v.push_back(10);\n"
        "    v.push_back(20);\n"
        "    std::string s = \"xyz\";\n"
        "    int r = tu1_sum(4) + static_cast<int>(v.size()) + v[1] + static_cast<int>(s.size());\n"
        "    return r == (6 + 0 + 3 + 6 + 9 + 2 + 20 + 3) ? 0 : 1;\n"
        "}\n"
    )
    tu_dirty.write_text(
        "#define _LIBCPP_ENABLE_CXX20_REMOVED_FEATURES 1\n"
        "#include <vector>\n"
        "int dirty_fn() { std::vector<int> v; v.push_back(7); return v[0]; }\n"
    )

    # 1. Persistent --odr-cache-dir across separate invocations.
    cache_dir = tmp / "odr_cache"
    o1_disk = tmp / "tu1_disk.o"
    o2_disk = tmp / "tu2_disk.o"
    o2_nocache = tmp / "tu2_nocache.o"

    r1 = run([xf, "-c", "-O2", "-std=c++23", f"--odr-cache-dir={cache_dir}", "--odr-stats", str(tu1), "-o", str(o1_disk)])
    st1 = parse_odr_stats(r1.stdout)
    assert st1.get("odr_published", 0) > 0, f"expected published ODR entries, got {st1}"
    shards = list(cache_dir.glob("odr_*.bin"))
    assert len(shards) == 1, f"expected 1 ODR shard file, got {shards}"
    sema_shards = list(cache_dir.glob("sema_*.bin"))
    assert len(sema_shards) == 1, f"expected 1 persisted Sema shard file, got {sema_shards}"

    r2 = run([xf, "-c", "-O2", "-std=c++23", f"--odr-cache-dir={cache_dir}", "--odr-stats", str(tu2), "-o", str(o2_disk)])
    st2 = parse_odr_stats(r2.stdout)
    assert st2.get("odr_ir_hits", 0) > 0, f"expected persistent ODR IR hits on TU 2, got {st2}"
    sst2 = parse_stats(r2.stdout, "sema_")
    assert sst2.get("sema_concept_hits", 0) > 0, f"expected persistent Sema concept hits on TU 2, got {sst2}"

    # Multi-TU -fsyntax-only cross-TU concept & ODR body skipping via shared_tmpl_eval_cache_t.
    rsyn = run([xf, "-fsyntax-only", "-std=c++23", "-j1", "--no-sema-snapshot", "--odr-stats", str(tu1), str(tu2)])
    ssyn = parse_stats(rsyn.stdout, "sema_")
    assert ssyn.get("sema_concept_hits", 0) > 0, f"expected syntax-only Sema concept hits, got {ssyn}"
    if st2.get("odr_sema_skips", 0) > 0:
        assert ssyn.get("sema_odr_hits", 0) > 0, f"expected syntax-only cross-TU Sema ODR hits, got {ssyn}"

    run([xf, "-c", "-O2", "-std=c++23", "--no-odr-cache", str(tu2), "-o", str(o2_nocache)])
    assert o2_disk.read_bytes() == o2_nocache.read_bytes(), "persistent ODR .o differs from uncached .o"

    # Dirty-macro TU must not reuse clean ODR entries blindly (compiles cleanly with isolated state).
    o_dirty = tmp / "tu_dirty.o"
    run([xf, "-c", "-O2", "-std=c++23", f"--odr-cache-dir={cache_dir}", str(tu_dirty), "-o", str(o_dirty)])

    # 2. Resident Unix-socket compile daemon (--daemon / --use-daemon / XF_DAEMON / --daemon-stop).
    sock = tmp / "xf.sock"
    daemon = subprocess.Popen([xf, "--daemon", str(sock)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        for _ in range(100):
            if sock.exists():
                break
            time.sleep(0.02)
        assert sock.exists(), "daemon socket was not created"

        o1_d = tmp / "tu1_daemon.o"
        o2_d = tmp / "tu2_daemon.o"
        rd1 = run([xf, f"--use-daemon={sock}", "-c", "-O2", "-std=c++23", "--odr-stats", str(tu1), "-o", str(o1_d)])
        std1 = parse_odr_stats(rd1.stdout)
        assert std1.get("odr_published", 0) > 0, f"daemon TU 1 published=0: {std1}"

        env = os.environ.copy()
        env["XF_DAEMON"] = str(sock)
        rd2 = run([xf, "-c", "-O2", "-std=c++23", "--odr-stats", str(tu2), "-o", str(o2_d)], env=env)
        std2 = parse_odr_stats(rd2.stdout)
        assert std2.get("odr_ir_hits", 0) > 0, f"daemon TU 2 ir_hits=0: {std2}"
        assert o2_d.read_bytes() == o2_nocache.read_bytes(), "daemon ODR .o differs from uncached .o"

        # Link and execute the daemon-compiled objects.
        exe = tmp / "daemon_prog"
        run(["clang++", "-stdlib=libc++", str(o1_d), str(o2_d), "-o", str(exe), "-lc++", "-lc++abi"])
        run([str(exe)])

        # Clean shutdown.
        run([xf, "--daemon-stop", str(sock)])
        daemon.wait(timeout=5)
        assert daemon.returncode == 0, f"daemon exited with {daemon.returncode}"
        assert not sock.exists(), "daemon did not unlink socket on stop"
    finally:
        if daemon.poll() is None:
            daemon.kill()
            daemon.wait()


def test_stdlib_fast_paths(xf: str, tmp: Path):
    src = tmp / "fast_paths.cc"
    src.write_text(
        "#include <cstdint>\n"
        "#include <span>\n"
        "#include <string>\n"
        "#include <type_traits>\n"
        "#include <vector>\n"
        "\n"
        "struct Base {};\n"
        "struct Derived : Base {};\n"
        "struct Tri12 { int a; int b; int c; };\n"
        "static_assert(sizeof(Tri12) == 12);\n"
        "\n"
        "static_assert(std::is_same<int, int>::value);\n"
        "static_assert(!std::is_same<int, long>::value);\n"
        "static_assert(std::is_base_of<std::true_type, std::is_same<int, int>>::value);\n"
        "static_assert(std::is_base_of<std::false_type, std::is_same<int, long>>::value);\n"
        "static_assert(std::is_const<const int>::value && !std::is_const<int>::value);\n"
        "static_assert(std::is_integral<unsigned long>::value && !std::is_integral<double>::value);\n"
        "static_assert(std::is_floating_point<double>::value);\n"
        "static_assert(std::is_base_of<Base, Derived>::value && !std::is_base_of<Derived, Base>::value);\n"
        "static_assert(std::is_convertible<Derived*, Base*>::value);\n"
        "static_assert(std::is_empty<Base>::value && !std::is_empty<Tri12>::value);\n"
        "static_assert(std::is_trivially_copyable<Tri12>::value);\n"
        "static_assert(std::is_trivially_destructible<Tri12>::value);\n"
        "\n"
        "int main() {\n"
        "    // std::vector: power-of-2 and non-power-of-2 element sizes.\n"
        "    std::vector<char> vc;\n"
        "    if (!vc.empty() || vc.size() != 0) return 1;\n"
        "    vc.push_back('a'); vc.push_back('b'); vc.push_back('c');\n"
        "    if (vc.empty() || vc.size() != 3 || vc.capacity() < 3) return 2;\n"
        "    if (vc.front() != 'a' || vc.back() != 'c' || vc[1] != 'b' || vc.data()[2] != 'c') return 3;\n"
        "\n"
        "    std::vector<Tri12> vt;\n"
        "    vt.push_back(Tri12{1, 2, 3});\n"
        "    vt.push_back(Tri12{4, 5, 6});\n"
        "    vt.push_back(Tri12{7, 8, 9});\n"
        "    if (vt.size() != 3 || vt.capacity() < 3 || vt.front().a != 1 || vt.back().c != 9 || vt[1].b != 5) return 4;\n"
        "\n"
        "    // std::span: dynamic and static extent.\n"
        "    std::span<const Tri12> dyn_sp(vt);\n"
        "    if (dyn_sp.empty() || dyn_sp.size() != 3 || dyn_sp.size_bytes() != 36) return 5;\n"
        "    if (dyn_sp.data() != vt.data() || dyn_sp.front().a != 1 || dyn_sp.back().c != 9 || dyn_sp[1].b != 5) return 6;\n"
        "\n"
        "    int arr4[4] = {11, 22, 33, 44};\n"
        "    std::span<int, 4> fix_sp(arr4);\n"
        "    if (fix_sp.empty() || fix_sp.size() != 4 || fix_sp.size_bytes() != 16) return 7;\n"
        "    if (fix_sp.data() != arr4 || fix_sp.front() != 11 || fix_sp.back() != 44 || fix_sp[2] != 33) return 8;\n"
        "\n"
        "    // std::string: empty, short SSO, max SSO (22 chars), and long heap (64 chars).\n"
        "    std::string s0;\n"
        "    if (!s0.empty() || s0.size() != 0 || s0.length() != 0 || s0.c_str()[0] != '\\0') return 9;\n"
        "\n"
        "    std::string s_short = \"hello\";\n"
        "    if (s_short.empty() || s_short.size() != 5 || s_short.length() != 5) return 10;\n"
        "    if (s_short[0] != 'h' || s_short[4] != 'o' || s_short.data()[1] != 'e' || s_short.c_str()[5] != '\\0') return 11;\n"
        "\n"
        "    std::string s_max22(22, 'M');\n"
        "    if (s_max22.size() != 22 || s_max22[0] != 'M' || s_max22[21] != 'M' || s_max22.c_str()[22] != '\\0') return 12;\n"
        "\n"
        "    std::string s_long(64, 'Z');\n"
        "    s_long[0] = 'A'; s_long[63] = 'B';\n"
        "    if (s_long.empty() || s_long.size() != 64 || s_long.length() != 64) return 13;\n"
        "    if (s_long[0] != 'A' || s_long[32] != 'Z' || s_long[63] != 'B' || s_long.data()[63] != 'B') return 14;\n"
        "\n"
        "    return 0;\n"
        "}\n"
    )

    for opt in ("-O0", "-O2"):
        exe = tmp / f"fast_paths_{opt[1:]}"
        run([xf, opt, "-std=c++23", str(src), "-o", str(exe)])
        run([str(exe)])


def test_selfhost_determinism(xf: str, src_root: Path, tmp: Path):
    tus = [
        src_root / "src" / "support" / "arena.cc",
        src_root / "src" / "support" / "slab.cc",
        src_root / "src" / "support" / "diag.cc",
    ]
    d1 = tmp / "det_batch"
    d2 = tmp / "det_nocache"
    d1.mkdir()
    d2.mkdir()
    inc = f"-I{src_root / 'include'}"
    run([xf, "-c", "-O2", "-std=c++23", "-j0", inc, f"--out-dir={d1}"] + [str(t) for t in tus])
    run([xf, "-c", "-O2", "-std=c++23", "--no-odr-cache", "-j1", inc, f"--out-dir={d2}"] + [str(t) for t in tus])
    for t in tus:
        name = t.stem + ".o"
        assert (d1 / name).read_bytes() == (d2 / name).read_bytes(), f"non-deterministic object for {name}"


def test_sema_snapshot_cow(xf: str, xf_img: str, tmp: Path):
    """Verify frozen CoW sema_snapshot_t in batch and warm daemon modes with 0 bailouts and 0 diffs."""
    # Build a libc++ .xfi image so sema snapshots activate.
    if not os.path.isdir("/usr/include/c++/v1"):
        return
    xfi = tmp / "mini_std.xfi"
    run([xf_img, "--stdlib-dir", "/usr/include/c++/v1", "-o", str(xfi)])

    # Shared header exercising:
    #  - forward-declared class completed in consumer TU (frozen incomplete record CoW)
    #  - class template instantiated incomplete in snapshot, completed in consumer TU
    #  - default-arg `{}` init_list on a frozen function (must clone, not mutate frozen AST)
    #  - frozen overload chain (`using ::ceil;` / namespace overload extension)
    hdr = tmp / "shared_hdr.hh"
    hdr.write_text(
        "#pragma once\n"
        "#include <cmath>\n"
        "#include <string>\n"
        "#include <vector>\n"
        "namespace demo {\n"
        "struct Fwd;\n"
        "enum class Color : int;\n"
        "struct Span { int lo = 0; int hi = 0; };\n"
        "inline int use_span(Span s = {}) { return s.lo + s.hi; }\n"
        "template <typename T> struct Box { T* ptr = nullptr; int tag = 0; };\n"
        "struct Holder {\n"
        "    std::vector<Fwd*> items;\n"
        "    Box<Fwd>* box = nullptr;\n"
        "    std::string label;\n"
        "};\n"
        "int helper_fn(int x);\n"
        "}\n"
    )

    tu_a = tmp / "snap_a.cc"
    tu_b = tmp / "snap_b.cc"
    tu_c = tmp / "snap_c.cc"
    tu_a.write_text(
        "#include \"shared_hdr.hh\"\n"
        "namespace demo {\n"
        "using ::ceil;\n"
        "enum class Color : int { red = 3, blue = 7 };\n"
        "struct Fwd { int a; int b; int sum() const { return a + b; } };\n"
        "int helper_fn(int x) {\n"
        "    Holder h;\n"
        "    Fwd f{x, static_cast<int>(Color::blue)};\n"
        "    h.items.push_back(&f);\n"
        "    Box<Fwd> b{&f, use_span()};\n"
        "    h.box = &b;\n"
        "    return h.items[0]->sum() + h.box->tag + static_cast<int>(ceil(1.2));\n"
        "}\n"
        "}\n"
    )
    tu_b.write_text(
        "#include \"shared_hdr.hh\"\n"
        "namespace demo {\n"
        "using ::ceil;\n"
        "enum class Color : int { red = 3, blue = 7 };\n"
        "struct Fwd { int a; int b; int sum() const { return a + b; } };\n"
        "int run_b(int x) {\n"
        "    Fwd f{x + 1, static_cast<int>(Color::red)};\n"
        "    std::vector<Fwd> vf;\n"
        "    vf.push_back(f);\n"
        "    return helper_fn(x) + vf[0].sum() + use_span() + static_cast<int>(ceil(2.3));\n"
        "}\n"
        "}\n"
    )
    tu_c.write_text(
        "#include \"shared_hdr.hh\"\n"
        "namespace demo {\n"
        "int run_c(int x) { return helper_fn(x) + use_span(); }\n"
        "}\n"
    )

    d_off = tmp / "snap_off"
    d_j1 = tmp / "snap_j1"
    d_j0 = tmp / "snap_j0"
    d_dm = tmp / "snap_dm"
    for d in (d_off, d_j1, d_j0, d_dm):
        d.mkdir()

    tus = [str(tu_a), str(tu_b), str(tu_c)]
    common = ["-std=c++23", "-stdlib=libc++", "-O0", f"-I{tmp}", "--image", str(xfi)]
    run([xf, "-c", "--no-sema-snapshot", "-j1", f"--out-dir={d_off}"] + common + tus)
    r_j1 = run([xf, "-c", "-j1", "--pp-stats", f"--out-dir={d_j1}"] + common + tus)
    st_j1 = parse_stats(r_j1.stdout.strip().splitlines()[-1], "sema_snap_")
    assert st_j1.get("sema_snap_hits", 0) >= 1, f"expected batch snapshot hit, got {st_j1}"
    assert st_j1.get("sema_snap_bailouts", 0) == 0, f"unexpected batch snapshot bailout: {st_j1}"

    run([xf, "-c", "-j0", f"--out-dir={d_j0}"] + common + tus)

    for name in ("snap_a.o", "snap_b.o", "snap_c.o"):
        ref = (d_off / name).read_bytes()
        assert (d_j1 / name).read_bytes() == ref, f"batch -j1 snapshot .o mismatch for {name}"
        assert (d_j0 / name).read_bytes() == ref, f"batch -j0 snapshot .o mismatch for {name}"

    # Warm daemon mode (all_includes snapshots): cold + warm passes must have 0 bailouts and 0 diffs.
    sock = tmp / "snap_daemon.sock"
    daemon = subprocess.Popen([xf, "--daemon", str(sock)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        for _ in range(100):
            if sock.exists():
                break
            time.sleep(0.02)
        assert sock.exists(), "snapshot daemon socket was not created"

        last_st = {}
        for _pass in range(2):
            for tu in (tu_a, tu_b, tu_c):
                out_o = d_dm / (tu.stem + ".o")
                rd = run([xf, f"--use-daemon={sock}", "-c", "--pp-stats", str(tu), "-o", str(out_o)] + common)
                last_st = parse_stats(rd.stdout.strip().splitlines()[-1], "sema_snap_")
        assert last_st.get("sema_snap_hits", 0) >= 2, f"expected warm daemon snapshot hits, got {last_st}"
        assert last_st.get("sema_snap_bailouts", 0) == 0, f"unexpected daemon snapshot bailout: {last_st}"

        for name in ("snap_a.o", "snap_b.o", "snap_c.o"):
            assert (d_dm / name).read_bytes() == (d_off / name).read_bytes(), f"daemon snapshot .o mismatch for {name}"

        run([xf, "--daemon-stop", str(sock)])
        daemon.wait(timeout=5)
        assert daemon.returncode == 0
    finally:
        if daemon.poll() is None:
            daemon.kill()
            daemon.wait()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xf", required=True)
    ap.add_argument("--xf-img", required=True)
    ap.add_argument("--src-root", required=True)
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="xf_phase7_") as td:
        tmp = Path(td)
        test_persistent_odr_and_daemon(args.xf, tmp)
        test_stdlib_fast_paths(args.xf, tmp)
        test_selfhost_determinism(args.xf, Path(args.src_root), tmp)
        test_sema_snapshot_cow(args.xf, args.xf_img, tmp)

    print("phase7 sharing, fast-paths, sema snapshots, and self-host determinism: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
