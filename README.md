# sheaf

Clean-room, fast, conforming ISO C++23 compiler targeting Linux LP64 ELF
(AArch64 / AAPCS64 and x86-64 / System V AMD64) with full Itanium C++ ABI
and host C/C++ library interoperability.

`sheaf` aims for an order-of-magnitude compile-time speedup over traditional
toolchains without abandoning ISO C++23 conformance, standard `.o`/`.a`/`.so`
objects, host C/C++ libraries (`libc`, `libc++`, `libstdc++`), or external
linkers (`mold`, `lld`, `ld`).

## Architecture at a glance

- **Frontend**: flat hugepage-arena AST, zero-copy symbol interning, compact
  bracket-linked tokens, demand-driven parsing and instantiation, RAII undo-log
  rollback, pre-tokenized stdlib header images, and cross-TU ODR instantiation
  sharing.
- **Middle-end**: target-neutral, value-typed SSA IR (`sheaf::ir`) designed
  from day one for Itanium C++ ABI, real function addresses, psABI signatures,
  variadics, exception handling, and C++11 atomics.
- **Tiered backend**:
  - **Stage 1 (Oracle / Release tier)**: thin `sheaf::ir` → LLVM IR emitter
    piped into the LLVM backend for early ELF/DWARF/LSDA bring-up, peak `-O2`/
    `-O3` release codegen, and bit-for-bit behavioral verification.
  - **Stage 2 (Native fast tier)**: parallel per-function SSA optimizer and
    linear-scan native codegen (AArch64 and x86-64) emitting ELF `.o` directly,
    verified against Stage 1.
- **Linking**: delegated to `mold` or `lld`.

See [docs/architecture.md](docs/architecture.md) for the full design
specification and [TODO](TODO) for the phase-gated build runway.

## Build and test

Implementation language is ISO C++23 built with Meson and Ninja (scaffolded in
Phase 0 of [TODO](TODO)):

```sh
meson setup build
meson compile -C build
meson test -C build --print-errorlogs
```
