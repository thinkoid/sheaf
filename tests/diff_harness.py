#!/usr/bin/env python3
"""Differential test runner comparing sheaf (xf) against a reference compiler."""

from __future__ import annotations

import argparse
import pathlib
import shlex
import subprocess
import sys
import tempfile
from dataclasses import dataclass


@dataclass
class CaseResult:
    name: str
    passed: bool
    detail: str


def run_cmd(cmd: list[str], timeout: float) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        check=False,
    )


def compare_preprocess(
    src: pathlib.Path,
    xf_cmd: list[str],
    ref_cmd: list[str],
    extra_flags: list[str],
    timeout: float,
) -> CaseResult:
    xf_res = run_cmd(xf_cmd + ["-E", "-P", *extra_flags, str(src)], timeout)
    ref_res = run_cmd(ref_cmd + ["-E", "-P", *extra_flags, str(src)], timeout)

    if xf_res.returncode != ref_res.returncode:
        return CaseResult(
            src.name,
            False,
            f"preprocess exit mismatch: xf={xf_res.returncode} ref={ref_res.returncode}",
        )

    if xf_res.stdout != ref_res.stdout:
        return CaseResult(
            src.name,
            False,
            f"preprocess stdout mismatch ({len(xf_res.stdout)}B vs {len(ref_res.stdout)}B)",
        )

    return CaseResult(src.name, True, "ok")


def compare_compile_run(
    src: pathlib.Path,
    xf_cmd: list[str],
    ref_cmd: list[str],
    extra_flags: list[str],
    timeout: float,
) -> CaseResult:
    with tempfile.TemporaryDirectory(prefix="xf_diff_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        xf_bin = tmp_dir / "xf_out"
        ref_bin = tmp_dir / "ref_out"

        xf_build = run_cmd(xf_cmd + [*extra_flags, str(src), "-o", str(xf_bin)], timeout)
        ref_build = run_cmd(ref_cmd + [*extra_flags, str(src), "-o", str(ref_bin)], timeout)

        if xf_build.returncode != ref_build.returncode:
            return CaseResult(
                src.name,
                False,
                f"compile exit mismatch: xf={xf_build.returncode} ref={ref_build.returncode}",
            )

        if xf_build.returncode != 0:
            return CaseResult(src.name, True, "both rejected")

        xf_run = run_cmd([str(xf_bin)], timeout)
        ref_run = run_cmd([str(ref_bin)], timeout)

        if xf_run.returncode != ref_run.returncode:
            return CaseResult(
                src.name,
                False,
                f"run exit mismatch: xf={xf_run.returncode} ref={ref_run.returncode}",
            )

        if xf_run.stdout != ref_run.stdout:
            return CaseResult(
                src.name,
                False,
                f"stdout mismatch: xf={xf_run.stdout!r} ref={ref_run.stdout!r}",
            )

        if xf_run.stderr != ref_run.stderr:
            return CaseResult(
                src.name,
                False,
                f"stderr mismatch: xf={xf_run.stderr!r} ref={ref_run.stderr!r}",
            )

        return CaseResult(src.name, True, "ok")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Differential oracle runner for sheaf.")
    parser.add_argument("--mode", choices=["compile-run", "preprocess"], required=True)
    parser.add_argument("--xf", required=True, help="Command line for compiler under test")
    parser.add_argument("--ref", default="clang", help="Command line for reference compiler")
    parser.add_argument("--flag", action="append", default=[], help="Extra compiler flag")
    parser.add_argument("--timeout", type=float, default=30.0)
    parser.add_argument("sources", nargs="+", type=pathlib.Path)
    args = parser.parse_args(argv)

    xf_cmd = shlex.split(args.xf)
    ref_cmd = shlex.split(args.ref)

    failures = 0
    for src in args.sources:
        if args.mode == "preprocess":
            res = compare_preprocess(src, xf_cmd, ref_cmd, args.flag, args.timeout)
        else:
            res = compare_compile_run(src, xf_cmd, ref_cmd, args.flag, args.timeout)

        status = "PASS" if res.passed else "FAIL"
        print(f"{status}: {res.name} ({res.detail})")
        if not res.passed:
            failures += 1

    print(f"summary: {len(args.sources) - failures}/{len(args.sources)} passed")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
