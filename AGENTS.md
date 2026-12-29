# sheaf

Clean-room ISO C++23 compiler targeting Linux LP64 ELF (AArch64 / AAPCS64 and
x86-64 / System V AMD64) with Itanium C++ ABI and host library interop.

## Boundaries and hygiene

- **Clean-room implementation**: design and write all code independently. Never
  copy source code from FTLC, Clang/LLVM, GCC, or other compilers.
- **Public-safe tree**: never commit hostnames, IP addresses, personal names,
  local workstation paths, or discussion meta. State design decisions as
  impersonal facts.
- **Build system**: Meson and Ninja only (no CMake). Implementation language is
  ISO C++23. Root namespace is `xf` (pronounced *sheaf*); macro prefix is `XF_`.
- **Git hygiene**: default branch is `master`, fast-forward only. Stage by
  explicit path. Commit or push only on explicit instruction.

## Engineering invariants

- Preserve the frontend memory and representation invariants specified in
  `docs/architecture.md` §3 (hugepage bump arenas, zero-copy `Interner`,
  `<= 24 B` bracket-linked `Token`, flat `<= 64 B` `Expr` / `<= 56 B` `Stmt`,
  RAII `UndoLog` rollback with no `setjmp`/`longjmp`). Enforce size and layout
  budgets with `static_assert`.
- Every memoization table and fast-path cache must support a differential
  verification mode (`XF_VERIFY_MEMO`) that cross-checks cached results
  against uncached recomputation.
- Every `xf::ir` producer and transformation pass must satisfy
  `IR::verify()` (SSA dominance, types, terminators, ABI signatures).
- Keep `TODO` structured, terse, and phase-gated; place extended design
  rationale in `docs/`.

## Verification

Once Phase 0 scaffolds the build:

```sh
meson compile -C build
meson test -C build --print-errorlogs
```

- Differential ABI and execution tests compare `sheaf` output against host
  Clang/GCC.
- Stage 2 native codegen must pass bit-for-bit behavioral equivalence against
  the Stage 1 LLVM IR backend oracle across all test suites and real-world
  corpora.
