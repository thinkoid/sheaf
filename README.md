# sheaf

Clean-room, fast, conforming ISO C++23 compiler targeting Linux LP64 ELF
(AArch64 / AAPCS64 and x86-64 / System V AMD64) with full Itanium C++ ABI
and host C/C++ library interoperability.

`sheaf` delivers an order-of-magnitude compile-time speedup over traditional
toolchains without abandoning ISO C++23 conformance, standard `.o`/`.a`/`.so`
objects, unmodified host C/C++ libraries (`libc`, `libc++`, `libstdc++`), or
external linkers (`mold`, `lld`, `ld`).

## Status and milestones

All initial bring-up and compile-speed closure phases (Phases 0–8 in
[TODO](TODO)) are complete across ~83k lines of ISO C++23:

- **Language and ABI**: ISO C11/C23 and ISO C++20/23 core — namespaces,
  single/multiple/virtual inheritance, templates (partial specialization,
  variadic packs, CTAD, SFINAE, `decl_seq`-timestamped two-phase lookup and
  ADL), concepts/constraints, `<=>`, lambdas, structured bindings,
  `constexpr`/`consteval`, `deducing this`, `if consteval`, `thread_local`,
  C++11 atomics, variadics, and AArch64 NEON intrinsics (`<arm_neon.h>`).
  Full Itanium C++ ABI (`_Z` mangling, `_ZTV`/`_ZTT` vtables, thunks, 16-byte
  member-function pointers, RTTI + `__dynamic_cast`, `__cxa_guard_*`,
  `.init_array`/`__cxa_atexit`, and zero-cost DWARF `.eh_frame`/LSDA
  exceptions).
- **Tiered backend and self-hosting**: Stage 1 (`--backend=llvm`) emits
  verified LLVM IR as bring-up oracle and `-O3` release tier; Stage 2
  (`--backend=native`, default at `-O0`/`-O1`/`-O2`) runs a parallel
  per-function SSA optimizer, linear-scan register allocator, and direct
  ELF `.o` emitter. Reaches a byte-identical 3-stage AArch64 `-O2`
  self-hosting fixed point (`stage2 == stage3`, `0/33` `.o` diffs,
  `5.18 MB` linked `xf` binary) and cross-compiles all 33 TUs cleanly for
  `--target=x86_64 -O2`.
- **Compile speed and sharing**: pre-tokenized stdlib header images
  (`xf-img`, `.xfi` v4), cross-TU ODR instantiation and compiled-code caching
  (`--odr-cache-dir`, resident `--daemon`), and zero-pointer persisted Sema
  caches — all differentially verified under `XF_VERIFY_MEMO=1`. On its own
  33-TU C++23 `libc++` self-build (~67k LOC, 12-core AArch64 `-c -O2 -j0`),
  `sheaf` compiles in `764 ms` median wall / `8.06 s` CPU (**`10.7x` wall /
  `10.0x–10.7x` CPU** vs. Clang 23, **`~20x`** vs. GCC 16), with native `-O2`
  scalar kernels within `1.16x–1.75x` of Clang `-O2`.
- **Verification and real-world corpora**: 24/24 unit and differential test
  suites pass under GCC 16 (`debugoptimized`, 0 warnings) and Clang 23
  (`address,undefined` + `XF_VERIFY_MEMO=1` + `mprotect(PROT_READ)` +
  `-Dwerror=true`, 0 warnings); 5-way `-O2` output determinism across serial,
  parallel, disk-cached, and daemon modes; bidirectional `sheaf` ↔ `clang++`
  C and Itanium C++ ABI cross-linking; C libraries (`libccittfax`,
  `libfaxtiff`); `taks` (7/7 core tests); `MikePopoloski/slang` (140 C++23
  TUs / ~215k LOC, passing 3,162/3,162 Catch2 test cases and 33,583/33,583
  assertions natively at `-O2`); and `boost::unordered_flat_map` with NEON
  enabled.

## Architecture at a glance

- **Frontend**: flat `2 MiB` hugepage-arena AST (`<= 64 B` `Expr`, `<= 56 B`
  `Stmt`), zero-copy `Interner`, `<= 24 B` bracket-linked tokens,
  demand-driven parsing and template instantiation, RAII `UndoLog` rollback
  (no `setjmp`/`longjmp`), pre-tokenized stdlib `.xfi` overlays, and cross-TU
  ODR instantiation sharing.
- **Middle-end**: target-neutral, value-typed SSA IR (`xf::ir`, `48 B`
  `inst_t`, mandatory `IR::verify()`) designed from day one for Itanium C++
  ABI, real function addresses, psABI signatures, variadics, exception
  handling, and C++11 atomics.
- **Tiered backend**: Stage 1 thin LLVM IR emitter (`--backend=llvm`) plus
  Stage 2 parallel native SSA + linear-scan ELF backend (`--backend=native`)
  verified bit-for-bit against Stage 1.
- **Linking**: delegated to `mold` or `lld`.

See [docs/architecture.md](docs/architecture.md) for the design specification,
[docs/perf-plan.md](docs/perf-plan.md) for controlled benchmarks and
optimization history, and [TODO](TODO) for phase gates and open work.

## Work ahead and current limits

### Explicit non-goals

- **No C++20 modules**: header-based codebases stay fast via pre-tokenized
  `.xfi` overlays and cross-TU ODR sharing without forcing module-interface
  build-graph rewrites.
- **No custom linker**, **no IDE/LSP AST retention**, and **no closed-world
  ABI shortcuts** (`docs/architecture.md` §1.2).

### Planned work

- **Native x86-64 execution and self-hosting**: run the full differential
  suite, corpus builds, and 3-stage self-hosting natively on an x86-64 host,
  and add x86-64 SIMD lowering (`op_t::simd` currently targets AArch64
  AdvSIMD).
- **Broader `libstdc++` coverage**: expand `-stdlib=libstdc++` from the core
  header set to full unmodified GCC `libstdc++` parity alongside `libc++`.
- **Remaining ISO C++20/23 features**: coroutines (`co_await`, `co_yield`,
  `co_return`), `constexpr` dynamic allocation (`new`/`delete`), and real
  inline assembly lowering (currently parsed and dropped).
- **ABI and shared-library edges**: full IEEE binary128 / x87 80-bit
  `long double` (currently lowered as `f64`) and General-Dynamic / TLSDESC
  `thread_local` for `-fPIC -shared` objects (currently Local-Exec).
- **Corpus expansion and codegen tightening**: bring up additional real-world
  C++23 codebases, reduce `-O2` object-file density (`10.33 MB` vs. `4.78 MB`
  Clang on the 33-TU self-build), and narrow the remaining Stage 2 scalar loop
  gap.

## Build and test

Implementation language is ISO C++23 built with Meson and Ninja:

```sh
meson setup build
meson compile -C build
meson test -C build --print-errorlogs
```

To build a pre-tokenized host `libc++` overlay and compile C++23 sources:

```sh
./build/xf-img --stdlib-dir /usr/include/c++/v1 --precompile -o libcxx_v4.xfi
./build/xf -std=c++23 -O2 --image libcxx_v4.xfi -c foo.cc -o foo.o
```
