#!/usr/bin/env python3
"""Phase 2 exit-gate verification: system C headers, differential LP64 layout, C11 corpus & AST budget."""

from __future__ import annotations

import argparse
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile


def run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, capture_output=True, text=True, check=False)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--xf", required=True)
    args = parser.parse_args()

    clang = shutil.which("clang")
    assert clang is not None, "clang not found in PATH"

    res_dir = run_cmd([clang, "-print-resource-dir"]).stdout.strip()
    clang_inc = str(pathlib.Path(res_dir) / "include")

    with tempfile.TemporaryDirectory(prefix="xf_c_corpus_") as tmp:
        td = pathlib.Path(tmp)

        # 1. Host system C headers (<stdio.h>, <stdlib.h>, <stdint.h>, <stddef.h>, <string.h>, <limits.h>, <ctype.h>, <errno.h>, <float.h>, <stdarg.h>).
        sys_c = td / "sys_all.c"
        sys_c.write_text(
            "#include <stdio.h>\n"
            "#include <stdlib.h>\n"
            "#include <stdint.h>\n"
            "#include <stddef.h>\n"
            "#include <string.h>\n"
            "#include <limits.h>\n"
            "#include <ctype.h>\n"
            "#include <errno.h>\n"
            "#include <float.h>\n"
            "#include <stdarg.h>\n"
            "\n"
            "int sum_va(int count, ...) {\n"
            "    va_list ap;\n"
            "    va_start(ap, count);\n"
            "    int total = 0;\n"
            "    for (int i = 0; i < count; ++i) total += va_arg(ap, int);\n"
            "    va_end(ap);\n"
            "    return total;\n"
            "}\n"
            "\n"
            "int use_libc(const char *s, size_t n) {\n"
            "    double limit = DBL_MAX;\n"
            "    char *buf = (char *)malloc(n + 1);\n"
            "    if (!buf) return -1;\n"
            "    memcpy(buf, s, n);\n"
            "    buf[n] = '\\0';\n"
            "    int r = printf(\"%s (%zu, %g)\\n\", buf, strlen(buf), limit);\n"
            "    free(buf);\n"
            "    return r + sum_va(2, 10, 20);\n"
            "}\n",
            encoding="utf-8",
        )

        xf_sys = run_cmd([
            args.xf, "-fsyntax-only", "-std=c23", "--ast-stats",
            "-isystem", clang_inc, "-isystem", "/usr/include",
            str(sys_c),
        ])
        assert xf_sys.returncode == 0, f"xf rejected system headers:\n{xf_sys.stderr}"

        # 2. Differential LP64 struct/union/bitfield layout probe verified identically by Clang and xf.
        layout_c = td / "lp64_layout.c"
        layout_c.write_text(
            "struct Mix {\n"
            "    char c0;\n"
            "    short s1;\n"
            "    char c2;\n"
            "    int i3;\n"
            "    char c4;\n"
            "    long l5;\n"
            "    double d6;\n"
            "    char tail;\n"
            "};\n"
            "_Static_assert(sizeof(struct Mix) == 40, \"Mix size\");\n"
            "_Static_assert(_Alignof(struct Mix) == 8, \"Mix align\");\n"
            "_Static_assert(__builtin_offsetof(struct Mix, s1) == 2, \"s1\");\n"
            "_Static_assert(__builtin_offsetof(struct Mix, c2) == 4, \"c2\");\n"
            "_Static_assert(__builtin_offsetof(struct Mix, i3) == 8, \"i3\");\n"
            "_Static_assert(__builtin_offsetof(struct Mix, c4) == 12, \"c4\");\n"
            "_Static_assert(__builtin_offsetof(struct Mix, l5) == 16, \"l5\");\n"
            "_Static_assert(__builtin_offsetof(struct Mix, d6) == 24, \"d6\");\n"
            "_Static_assert(__builtin_offsetof(struct Mix, tail) == 32, \"tail\");\n"
            "\n"
            "struct BitPack {\n"
            "    unsigned a : 5;\n"
            "    unsigned b : 11;\n"
            "    unsigned c : 16;\n"
            "    unsigned d : 1;\n"
            "    unsigned : 0;\n"
            "    unsigned e : 7;\n"
            "};\n"
            "_Static_assert(sizeof(struct BitPack) == 12, \"BitPack size\");\n"
            "_Static_assert(_Alignof(struct BitPack) == 4, \"BitPack align\");\n"
            "\n"
            "struct Flex {\n"
            "    int len;\n"
            "    double data[];\n"
            "};\n"
            "_Static_assert(sizeof(struct Flex) == 8, \"Flex size\");\n"
            "_Static_assert(_Alignof(struct Flex) == 8, \"Flex align\");\n"
            "_Static_assert(__builtin_offsetof(struct Flex, data) == 8, \"Flex.data\");\n"
            "\n"
            "union U {\n"
            "    char b[13];\n"
            "    long w;\n"
            "};\n"
            "_Static_assert(sizeof(union U) == 16, \"U size\");\n"
            "_Static_assert(_Alignof(union U) == 8, \"U align\");\n",
            encoding="utf-8",
        )

        cl_lay = run_cmd([clang, "-fsyntax-only", "-std=c23", str(layout_c)])
        assert cl_lay.returncode == 0, f"clang rejected layout probe:\n{cl_lay.stderr}"

        xf_lay = run_cmd([args.xf, "-fsyntax-only", "-std=c23", str(layout_c)])
        assert xf_lay.returncode == 0, f"xf rejected layout probe:\n{xf_lay.stderr}"

        # 3. Realistic multi-thousand-line C11 corpus (headers + records + functions) checking 0 false rejects and AST memory <= 4x source size.
        header_part = (
            "#include <stdio.h>\n"
            "#include <stdlib.h>\n"
            "#include <stdint.h>\n"
            "#include <string.h>\n\n"
        )
        unit = (
            "/* Record and evaluator unit {i}: exercises structs, bitfields, loops, and switches. */\n"
            "struct sample_record_{i} {{\n"
            "    int32_t  primary_counter;\n"
            "    int64_t  accumulated_total;\n"
            "    double   scale_factor;\n"
            "    unsigned mode_bits : 3;\n"
            "    unsigned flag_bits : 5;\n"
            "}};\n"
            "static int64_t evaluate_record_{i}(const struct sample_record_{i} *record, int count) {{\n"
            "    int64_t accumulator = record != NULL ? record->accumulated_total : 0;\n"
            "    for (int index = 0; index < count; ++index) {{\n"
            "        if ((index & 3) == 0)\n"
            "            accumulator += record->primary_counter + index;\n"
            "        else\n"
            "            accumulator ^= (int64_t)index * 31L;\n"
            "    }}\n"
            "    switch (count & 3) {{\n"
            "    case 0: return accumulator + 1;\n"
            "    case 1: return accumulator + 2;\n"
            "    default: return accumulator;\n"
            "    }}\n"
            "}}\n\n"
        )
        corpus_text = header_part + "".join(unit.format(i=i) for i in range(250))
        corpus_c = td / "corpus.c"
        corpus_c.write_text(corpus_text, encoding="utf-8")

        cl_corp = run_cmd([clang, "-fsyntax-only", "-std=c11", str(corpus_c)])
        assert cl_corp.returncode == 0, f"clang rejected C11 corpus:\n{cl_corp.stderr}"

        xf_corp = run_cmd([
            args.xf, "-fsyntax-only", "-std=c11", "--ast-stats",
            "-isystem", clang_inc, "-isystem", "/usr/include",
            str(corpus_c),
        ])
        assert xf_corp.returncode == 0, f"xf rejected C11 corpus:\n{xf_corp.stderr}"

        m = re.search(r"ast_bytes=(\d+)\s+sema_bytes=(\d+)\s+src_bytes=(\d+)", xf_corp.stdout)
        assert m is not None, f"missing ast-stats output: {xf_corp.stdout!r}"
        ast_bytes = int(m.group(1))
        src_bytes = int(m.group(3))
        ratio = ast_bytes / src_bytes
        print(f"corpus AST ratio: ast_bytes={ast_bytes} src_bytes={src_bytes} ({ratio:.2f}x)")
        assert ratio <= 4.0, f"AST memory ratio {ratio:.2f}x exceeds 4.0x budget"

    return 0


if __name__ == "__main__":
    sys.exit(main())
