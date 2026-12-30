#!/usr/bin/env python3
"""Self-test verifying xf CLI stub and diff_harness.py pass and bite."""

from __future__ import annotations

import argparse
import pathlib
import stat
import subprocess
import sys
import tempfile


def make_exec(path: pathlib.Path, body: str) -> None:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--xf", required=True)
    args = parser.parse_args()

    # 1. Verify xf Phase 0 CLI stub.
    ver = subprocess.run([args.xf, "--version"], capture_output=True, text=True, check=False)
    assert ver.returncode == 0, f"xf --version failed: {ver.stderr}"
    assert "xf (sheaf)" in ver.stdout, f"unexpected version string: {ver.stdout!r}"

    bad = subprocess.run([args.xf, "--bogus-flag"], capture_output=True, text=True, check=False)
    assert bad.returncode == 1, f"expected rc=1 on bad flag, got {bad.returncode}"
    assert "xf: error: unknown option: --bogus-flag" in bad.stderr, bad.stderr

    harness = pathlib.Path(__file__).resolve().parent / "diff_harness.py"

    with tempfile.TemporaryDirectory(prefix="xf_harness_selftest_") as tmp:
        td = pathlib.Path(tmp)
        src = td / "probe.c"
        src.write_text("int main(void) { return 0; }\n", encoding="utf-8")

        # Verify --time-phases telemetry prints phase lines to stderr without polluting --emit-llvm.
        tp = subprocess.run(
            [args.xf, "--time-phases", "--emit-llvm", str(src), "-o", "-"],
            capture_output=True, text=True, check=False,
        )
        assert tp.returncode == 0, tp.stderr
        assert "define i32 @main()" in tp.stdout, tp.stdout
        for label in ("lex+pp", "parse+sema", "ir_lower", "ir_verify", "ir_emit", "total", "ir_stats"):
            assert label in tp.stderr, f"missing {label!r} in --time-phases output:\n{tp.stderr}"

        good_cc = td / "good_cc.sh"
        bad_stdout_cc = td / "bad_stdout_cc.sh"
        bad_exit_cc = td / "bad_exit_cc.sh"
        fail_build_cc = td / "fail_build_cc.sh"

        make_exec(
            good_cc,
            "#!/bin/sh\n"
            "out=''\n"
            "while [ $# -gt 0 ]; do\n"
            "  if [ \"$1\" = '-o' ]; then out=\"$2\"; shift 2; else shift; fi\n"
            "done\n"
            "printf '#!/bin/sh\\necho 42\\nexit 0\\n' > \"$out\"\n"
            "chmod +x \"$out\"\n",
        )
        make_exec(
            bad_stdout_cc,
            "#!/bin/sh\n"
            "out=''\n"
            "while [ $# -gt 0 ]; do\n"
            "  if [ \"$1\" = '-o' ]; then out=\"$2\"; shift 2; else shift; fi\n"
            "done\n"
            "printf '#!/bin/sh\\necho 99\\nexit 0\\n' > \"$out\"\n"
            "chmod +x \"$out\"\n",
        )
        make_exec(
            bad_exit_cc,
            "#!/bin/sh\n"
            "out=''\n"
            "while [ $# -gt 0 ]; do\n"
            "  if [ \"$1\" = '-o' ]; then out=\"$2\"; shift 2; else shift; fi\n"
            "done\n"
            "printf '#!/bin/sh\\necho 42\\nexit 7\\n' > \"$out\"\n"
            "chmod +x \"$out\"\n",
        )
        make_exec(fail_build_cc, "#!/bin/sh\nexit 2\n")

        # Matching pair must pass.
        p_ok = subprocess.run(
            [sys.executable, str(harness), "--mode", "compile-run",
             "--xf", str(good_cc), "--ref", str(good_cc), str(src)],
            capture_output=True, text=True, check=False,
        )
        assert p_ok.returncode == 0, p_ok.stdout + p_ok.stderr

        # Stdout divergence must bite with exact reason.
        p_out = subprocess.run(
            [sys.executable, str(harness), "--mode", "compile-run",
             "--xf", str(bad_stdout_cc), "--ref", str(good_cc), str(src)],
            capture_output=True, text=True, check=False,
        )
        assert p_out.returncode == 1 and "stdout mismatch" in p_out.stdout, p_out.stdout

        # Exit code divergence must bite with exact reason.
        p_rc = subprocess.run(
            [sys.executable, str(harness), "--mode", "compile-run",
             "--xf", str(bad_exit_cc), "--ref", str(good_cc), str(src)],
            capture_output=True, text=True, check=False,
        )
        assert p_rc.returncode == 1 and "run exit mismatch" in p_rc.stdout, p_rc.stdout

        # Compile failure divergence must bite with exact reason.
        p_bld = subprocess.run(
            [sys.executable, str(harness), "--mode", "compile-run",
             "--xf", str(fail_build_cc), "--ref", str(good_cc), str(src)],
            capture_output=True, text=True, check=False,
        )
        assert p_bld.returncode == 1 and "compile exit mismatch" in p_bld.stdout, p_bld.stdout

    return 0


if __name__ == "__main__":
    sys.exit(main())
