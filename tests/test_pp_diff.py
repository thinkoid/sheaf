#!/usr/bin/env python3
"""Differential -E tests comparing xf against host Clang on macro torture cases and system headers."""

from __future__ import annotations

import argparse
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile


def normalize_tokens(text: str) -> str:
    """Collapse whitespace runs so token-level semantics compare cleanly."""
    tokens = re.findall(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|\d+(?:\'\d+)*|[<>=!+\-*/%&|^~:;,.(){}\[\]?#]+', text)
    return " ".join(tokens)


def run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, capture_output=True, text=True, check=False)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--xf", required=True)
    parser.add_argument("--xf-img", required=True)
    args = parser.parse_args()

    clang = shutil.which("clang++") or shutil.which("clang")
    assert clang is not None, "clang not found in PATH"

    with tempfile.TemporaryDirectory(prefix="xf_pp_diff_") as tmp:
        td = pathlib.Path(tmp)

        # 1. Macro torture suite: exact token-stream parity with clang++ -std=c++23 -E -P.
        (td / "inc").mkdir()
        (td / "inc" / "sub.h").write_text(
            "#ifndef SUB_H\n"
            "#define SUB_H\n"
            "#define SUB_VAL 123\n"
            "int from_sub = SUB_VAL;\n"
            "#endif\n",
            encoding="utf-8",
        )
        (td / "raw.bin").write_bytes(b"XYZ")

        torture = td / "torture.cc"
        torture.write_text(
            '#include "sub.h"\n'
            '#include "sub.h"\n'
            "#define ADD(a, b) ((a) + (b))\n"
            "#define NEST(x) ADD(x, ADD(x, 1))\n"
            "#define REC REC + 1\n"
            "#define PING PONG\n"
            "#define PONG PING\n"
            "#define PASTE2(a, b) a##b\n"
            "#define PASTE(a, b) PASTE2(a, b)\n"
            "#define STR(x) #x\n"
            "#define EMPTY\n"
            "#define OPT(f, ...) f(0 __VA_OPT__(,) __VA_ARGS__)\n"
            "#define MULTI(a, b) (a * b)\n"
            "int a = NEST(5);\n"
            "int b = REC;\n"
            "int c = PING;\n"
            "int PASTE(var_, 99) = 99;\n"
            "const char* s = STR(alpha   beta);\n"
            "int o1 = OPT(fn);\n"
            "int o2 = OPT(fn, EMPTY);\n"
            "int o3 = OPT(fn, 10, 20);\n"
            "int m = MULTI(\n"
            "    3,\n"
            "    4\n"
            ");\n"
            "#if (1 << 4) == 16 && (0 || (1 && !0)) && ('B' - 'A' == 1)\n"
            "int cond_ok = 1;\n"
            "#endif\n"
            "#if -1 < 0U\n"
            "int bad_sign = 1;\n"
            "#else\n"
            "int good_sign = 1;\n"
            "#endif\n"
            "#ifdef NO_SUCH_MACRO\n"
            "int bad_elif = 1;\n"
            "#elifdef SUB_VAL\n"
            "int good_elif = 1;\n"
            "#endif\n"
            "const unsigned char emb[] = {\n"
            '#embed "raw.bin" limit(2)\n'
            "};\n",
            encoding="utf-8",
        )

        xf_res = run_cmd([args.xf, "-E", "-P", "-std=c++23", f"-I{td / 'inc'}", str(torture)])
        assert xf_res.returncode == 0, f"xf -E failed:\n{xf_res.stderr}"

        cl_res = run_cmd([clang, "-E", "-P", "-std=c++23", f"-I{td / 'inc'}", str(torture)])
        assert cl_res.returncode == 0, f"clang -E failed:\n{cl_res.stderr}"

        xf_norm = normalize_tokens(xf_res.stdout)
        cl_norm = normalize_tokens(cl_res.stdout)
        assert xf_norm == cl_norm, f"token mismatch:\nXF:\n{xf_norm}\nCLANG:\n{cl_norm}"

        # 2. Real system headers (<stdint.h>, <stddef.h>, <limits.h>, <stdio.h>):
        #    preprocess with xf -E (C mode) and feed output to clang -x c -fsyntax-only.
        sys_test = td / "sys_hdrs.c"
        sys_test.write_text(
            "#include <stdint.h>\n"
            "#include <limits.h>\n"
            "#include <stdio.h>\n"
            "int check(uint64_t x) { return printf(\"%lu\\n\", (unsigned long)x); }\n",
            encoding="utf-8",
        )
        # Query clang's builtin resource include dir (for <stdarg.h>, <stddef.h>, etc.).
        res_dir = run_cmd([clang, "-print-resource-dir"]).stdout.strip()
        clang_inc = str(pathlib.Path(res_dir) / "include")

        xf_sys = run_cmd([
            args.xf, "-E", "-P", "-std=c23",
            "-isystem", clang_inc,
            "-isystem", "/usr/include",
            str(sys_test),
        ])
        assert xf_sys.returncode == 0, f"xf -E on system headers failed:\n{xf_sys.stderr}"

        preproc_c = td / "sys_hdrs.i"
        preproc_c.write_text(xf_sys.stdout, encoding="utf-8")
        cc_check = run_cmd([shutil.which("clang") or clang, "-x", "c", "-std=c23", "-fsyntax-only", str(preproc_c)])
        assert cc_check.returncode == 0, f"clang rejected xf -E output for system headers:\n{cc_check.stderr}"

        # 3. End-to-end xf-img CLI -> xf --image test.
        hdr_src = td / "virt.hh"
        hdr_src.write_text("#define VIRT_NUM 4242\nint virt_fn(void);\n", encoding="utf-8")
        xfi_out = td / "virt.xfi"
        mk = run_cmd([args.xf_img, "-o", str(xfi_out), f"virt_hdr.hh={hdr_src}"])
        assert mk.returncode == 0, f"xf-img failed:\n{mk.stderr}"

        use_img = td / "use_img.cc"
        use_img.write_text("#include <virt_hdr.hh>\nint x = VIRT_NUM;\n", encoding="utf-8")
        xf_img_run = run_cmd([args.xf, "-E", "-P", "--image", str(xfi_out), str(use_img)])
        assert xf_img_run.returncode == 0, f"xf --image failed:\n{xf_img_run.stderr}"
        assert "int virt_fn(void);" in xf_img_run.stdout and "int x = 4242;" in xf_img_run.stdout, xf_img_run.stdout

    return 0


if __name__ == "__main__":
    sys.exit(main())
