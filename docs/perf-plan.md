# sheaf — Performance & Bottleneck Closure Plan

This document records the measured baseline profile of `sheaf` after Phase 7
(3-stage self-hosting fixed point, daemon/ODR sharing, stdlib fast-paths) and
Phase 6b (targeted `sret`/`coerce` inlining, dead-function stripping, AArch64
addressing modes, jump tables, `fmov` immediates), along with the ordered
five-stage plan (Stages A–E) to close the remaining compile-time, RSS, and
generated-code gaps.

---

## 1. Measured Baseline (AArch64, 12-core Oryon 3.42 GHz, `653d038`)

### 1.1 Compile Throughput & Memory

| Workload | Wall | CPU (`user / sys`) | LOC/wall-s | LOC/CPU-s | Peak RSS |
|---|---:|---:|---:|---:|---:|
| Pure C++23 (10k LOC, no stdlib) `-O0` | `23.0 ms` | `28.7 ms` (`2.4 / 26.3`) | `434,783` | `313,285` | `23 MB` |
| Pure C++23 (10k LOC, no stdlib) `-O2` | `32.4 ms` | `94.3 ms` (`77.0 / 17.3`) | `308,642` | `95,453` | `27 MB` |
| 18 host `libc++` headers only (`-O2 --image`) | `105.4 ms` | `97.1 ms` (`68.0 / 29.1`) | — | — | `73 MB` |
| 18 host `libc++` headers only (`-O2`, no `.xfi`) | `177.8 ms` | `140.9 ms` (`77.7 / 63.1`) | — | — | `80 MB` |
| `src/driver/main.cc` alone (1,590 LOC + `libc++`, `-O2 --image`) | `642.1 ms` | `752.0 ms` (`523.1 / 228.9`) | `2,476` | `2,114` | `288 MB` |
| All 32 `sheaf` TUs (`59,572` LOC) `-j1 -O0 --image` | `6.945 s` | `7.17 s` (`5.87 / 1.30`) | `8,578` | `8,309` | `348 MB` |
| All 32 `sheaf` TUs `-j1 -O2 --image` (ODR cache on) | `7.997 s` | `10.20 s` (`7.99 / 2.21`) | `7,449` | `5,840` | `400 MB` |
| All 32 `sheaf` TUs `-j1 -O2 --image --no-odr-cache` | `7.754 s` | `9.86 s` (`7.70 / 2.16`) | `7,683` | `6,042` | `352 MB` |
| All 32 `sheaf` TUs `-j0 -O0 --image` (+`0.059 s` `mold`) | `1.133 s` | `8.31 s` (`6.68 / 1.64`) | `52,599` | `7,167` | `1,641 MB` |
| All 32 `sheaf` TUs `-j0 -O2 --image` (+`0.055 s` `mold`) | `1.399 s` | `10.60 s` (`8.96 / 1.64`) | `42,597` | `5,619` | `1,940 MB` |
| Self-hosted `stage2/xf` `-j0 -O2 --image` (+`0.055 s` `mold`) | `7.886 s` | `41.15 s` (`33.12 / 8.03`) | `7,554` | `1,448` | `9,502 MB` |
| Host `clang++ -O0` (`-P $(nproc)`, 32 `sheaf` TUs) | `3.803 s` | `33.07 s` (`30.40 / 2.68`) | `15,663` | `1,801` | `282 MB` |
| Host `clang++ -O2` (`-P $(nproc)`, 32 `sheaf` TUs) | `6.529 s` | `60.17 s` (`57.17 / 3.00`) | `9,124` | `990` | `297 MB` |

Object and binary sizes on the 32-TU `sheaf` build:
- `xf -O0`: `39.15 MB` `.o` total, `10.56 MB` linked `xf`.
- `xf -O2`: `20.10 MB` `.o` total, `7.00 MB` linked `xf`.
- `clang++ -O0`: `24.85 MB` `.o` total; `clang++ -O2`: `3.60 MB` `.o` total.

### 1.2 Non-Contended Per-Phase Breakdown (`-j1 -O2 --image`, 32 `sheaf` TUs)

Total CPU: `10.20 s` (`7.99 s` user + `2.21 s` sys).

| Phase | Wall | User CPU | Share of User | Notes |
|---|---:|---:|---:|---|
| `parse+sema` | `4,629.6 ms` | `3,957.8 ms` | `50.4%` | `61.1%` of single-thread wall |
| `backend` | `1,293.1 ms` | `2,504.9 ms` | `31.9%` | `-O0` is `573 ms`; `-O2` opt+regalloc = `1,932 ms` |
| `lex+pp` | `1,013.3 ms` | `806.9 ms` | `10.3%` | `.xfi` already cuts header `lex+pp` ~2x |
| `ir_lower` | `546.3 ms` | `489.1 ms` | `6.2%` | — |
| `ir_verify` | `93.2 ms` | `89.1 ms` | `1.1%` | — |
| Kernel `sys` | — | `2,210 ms` sys | `21.7%` of total CPU | `mmap`/`munmap` + page faults of `SemaArena` |

### 1.3 Generated-Code Runtime Baseline (`-O2`, ms, best of 3)

| Compiler | `fib(38)` | `sieve(2M)` | `matmul(256)` | `qsort(200k)` | `nbody(400k)` | `switch(20M)` |
|---|---:|---:|---:|---:|---:|---:|
| `xf --backend=native -O2` | `216.6` | `4.8` | `10.8` | `13.5` | `17.2` | `46.9` |
| `xf --backend=llvm -O2` | `106.7` | `2.8` | `3.1` | `10.3` | `17.8` | `35.2` |
| `clang++ -O2` | `106.7` | `2.1` | `2.8` | `10.8` | `23.0` | `35.2` |
| `g++ -O2` | `105.4` | `3.4` | `3.4` | `10.8` | `16.4` | `2.9` |

`xf --backend=native -O2` matches `xf --backend=llvm -O2` bit-for-bit on all 6
kernels.

### 1.4 Root-Cause Findings (`gprof` on 6 Representative TUs + `--ast-stats`)

1. **`SemaArena` hemorrhage (`170 MB` on `main.cc` alone; `2.21 s` kernel `sys` time; `1.94 GB` `-j0` RSS)**:
   - On 6 TUs (`main.cc`, `sema.cc`, `template.cc`, `lower.cc`, `opt.cc`, `a64_codegen.cc`): `2.64 M` `make_decl` calls, `960 k` `instantiate_class_or_alias` calls, `405 k` `instantiate_func_template` calls, `88.5 k` `instantiate_var_template` calls, `2.86 M` `parse_decl_specs` calls.
   - Failed SFINAE and tentative parses leak `decl_t`, `binding_t`, `token_t[]`, `template_inst_info_t`, and `type_t` permanently into `SemaArena`.
   - `src/front/template.cc` copies expanded function-template token arrays into `sema_arena` before checking trailing `requires`/SFINAE and retains them even for non-lazy bodies.
   - `src/support/arena.cc` calls `mmap(4 MiB) + 2x munmap + madvise(MADV_HUGEPAGE)` per `2 MiB` chunk and unmaps every chunk between TUs instead of recycling chunks across TUs.
2. **Cross-TU ODR cache is currently a net negative (`10.20 s` on vs `9.86 s` off)**:
   - Only `1,342` of `14,859` ODR hits skip body parsing in Sema (`odr_sema_skips=1342`, `odr_ir_hits=14859`, `odr_ir_misses=28883`).
   - Caching *unoptimized* IR still runs the full `-O2` backend (`opt` + `regalloc` + `codegen`) on all `14,859` hit functions in every TU, while deep-copying/remapping unoptimized IR (`489 ms`) costs slightly more than lowering fresh (`479 ms`).
3. **Repeated host `libc++` AST/Sema parsing across TUs**:
   - `.xfi` cuts `lex+pp` in half (`120 -> 55 ms`), but each of the 32 TUs still parses 662k stdlib tokens into AST/Sema and re-runs hundreds of thousands of `std::` template/SFINAE lookups.
4. **IR & backend data-structure overhead (`opt.cc` = `1.93 s` user at `-O2`)**:
   - `inst_t` embeds three `std::vector`s (`phi_in`, `cases`, `catch_globals`) causing `5.20 M` `inst_t::~inst_t()` calls and fat cache lines.
   - `block_succs()` heap-allocates a `std::vector<u32>` `623 k` times.
   - `insert_inst_before(fn, 0, 0, ...)` performs `178 k` O(N²) front-insertions.
   - `compact_func` (`15.2 k` calls, #3 hottest function) and `apply_replacements` (`183 k` calls, `11.5 M` `resolve_rep` calls) run unconditionally even when a pass made no changes.
   - `compile_native` and `optimize_module` spawn and join worker threads twice per TU in `-j1` mode.
5. **Generated-code quality (`stage2/xf` `3.70x` slower than GCC `-O2`) and `9.5 GB` RSS anomaly**:
   - Every function — including 3-instruction leaf helpers — allocates a 192-byte `m_abi_tmp` and saves `(x29, x30)`.
   - Targeted inlining runs only *before* `mem2reg`, so unoptimized C++ accessors (`vector::operator[]`, `arena_t::alloc`, `parser_t::cur()`/`advance()`, `small_vec_t`) exceed the 48-inst raw-IR budget and remain out-of-line calls.
   - No tail-call optimization, no loop-depth-weighted spill costs in `regalloc.cc`, and missing AArch64 `cbz`/`cbnz`/`tbz`/`tbnz`/`madd`/`cmn` peepholes.
   - Self-hosted `stage2/xf` peaked at `9,502 MB` RSS vs `build/xf`'s `1,940 MB` (`4.9x` higher), which requires root-cause diagnosis before relying on self-hosted RSS numbers.

---

## 2. Five-Stage Execution Plan

Every stage must keep `23/23` tests green under GCC 16 (`debugoptimized`, 0
warnings) and Clang 23 (`address,undefined` + `XF_VERIFY_MEMO=1` +
`-Dwerror=true`, 0 warnings), preserve `IR::verify()`, maintain byte-identical
3-stage `-O2` self-hosting (`stage2 == stage3` on AArch64 and x86-64), and
record before/after measurements.

### Stage A — `SemaArena` Reclamation, Chunk Pooling, and Sema Hot-Spot Cuts
- **Arena chunk pool (`src/support/arena.cc`)**: recycle `2 MiB` mapped chunks
  in a bounded thread-safe free list across TUs in batch/daemon mode instead of
  repeated `mmap`/`munmap` + kernel page-faulting.
- **Speculative arena rollback (`include/xf/support/arena.hh`, `src/front/template.cc`, `src/front/cxx_parser.cc`)**:
  add `arena_t::mark()` / `rewind()` (or a dedicated speculative arena) tied to
  failed SFINAE / tentative parse rollback so rejected `decl_t`, `binding_t`,
  `token_t[]`, and `template_inst_info_t` allocations are immediately reclaimed.
- **Scratch token expansion (`src/front/template.cc`)**: stop copying non-lazy
  function-template token expansions into `sema_arena` before trailing
  `requires`/SFINAE checks; keep in reusable scratch unless retained by a lazy
  body.
- **Sema hot-spot audit (`src/front/sema.cc`, `src/front/cxx_sema.cc`, `src/front/template.cc`, `src/front/mangle.cc`)**:
  instrument hit/miss rates on `m_inst_cache`, `m_overload_cache`,
  `m_concept_cache` to find why `main.cc` runs `~160k` class/alias and `~67k`
  function-template instantiations; shrink `decl_t`; optimize `lookup_template`,
  `ns_hash_find`, `same_param_sig`, and `mangler_t::hash_scoped_parent`.
- **Target**: `main.cc` `sema_bytes` `170 MB -> < 40 MB`; `-j0` peak RSS
  `1,940 MB -> < 700 MB`; `-j1` `sys` CPU `2.21 s -> < 0.4 s`.

### Stage B — Compiled-Code ODR Cache & Early Sema Body Skipping
- **Cache `compiled_func_t` in `odr_cache_t` (`include/xf/ir/odr_cache.hh`, `src/ir/odr_cache.cc`, `src/backend/native.cc`, `src/backend/elf_emit.cc`)**:
  key by `(odr_key, arch, opt_level, pic, debug_info)` so ODR hits bypass
  `ir_lower`, `ir_verify`, `opt.cc`, `regalloc.cc`, and machine codegen
  entirely, remapping relocations deterministically into `elf_emit` (preserving
  byte-identical `stage2 == stage3`).
- **Hoist ODR probe to Sema (`src/front/cxx_sema.cc`, `src/front/template.cc`)**:
  raise `odr_sema_skips` from `1,342` to `> 12,000` of `14,859` hits by probing
  before template method/function body instantiation and skipping tiny leaf
  bodies (`< 8` tokens) where lowering is cheaper than ODR lookup.
- **Target**: ODR cache shifts from `-0.34 s` net loss to `-2.5 to -3.5 s` CPU
  win across 32 TUs (`-O2` wall `< 1.0 s`, CPU `< 7.0 s`).

### Stage C — Compact `xf::ir` & Low-Overhead `-O2` Optimizer
- **Trivially copyable `inst_t` (`<= 48 B`) (`include/xf/ir/ir.hh`, `src/ir/*.cc`, `src/backend/*.cc`)**:
  move `phi_in`, `cases`, and `catch_globals` out of `inst_t` into flat pooled
  side-tables on `func_t`, eliminating `5.2 M` vector destructors and shrinking
  IR working set ~3x.
- **Eliminate O(N²) and heap-allocation hot spots (`src/ir/opt.cc`, `src/backend/native.cc`)**:
  - Replace `block_succs()` returning `std::vector<u32>` with a stack-allocated
    fixed struct / iterator (`623 k` heap allocs -> 0).
  - Replace `insert_inst_before(fn, 0, 0, ...)` (`178 k` front-shifts) with an
    entry-prefix buffer spliced once.
  - Skip `compact_func` and `apply_replacements` when no instructions changed;
    path-compress `resolve_rep`.
  - Reuse a persistent thread pool across TUs instead of per-TU thread spawn/join.
- **Target**: `-O2` backend user CPU on 32 TUs `2,505 ms -> < 800 ms`;
  `pure10k -O2` `95,453 -> > 180,000 LOC/CPU-s`.

### Stage D — Generated-Code Quality & Self-Hosted `stage2/xf` Parity
- **Diagnose and fix `stage2/xf` `9.5 GB` RSS anomaly**: isolate why the
  self-hosted binary consumes `4.9x` more RAM than `build/xf` (`1.94 GB`) on
  the exact same workload.
- **Frameless leaf functions & conditional `m_abi_tmp` (`src/backend/a64_codegen.cc`, `src/backend/x64_codegen.cc`)**:
  only reserve `m_abi_tmp` when the function uses indirect/coerce calls, `i128`,
  or atomics; elide `(x29, x30)` save and `sp` adjustment on leaf functions with
  no spills/allocas.
- **Tail-call optimization**: lower direct/self tail calls (`call` immediately
  followed by `ret` with matching/void return and no stack args) to epilogue +
  `b callee` (`jmp callee` on x86-64).
- **Post-`mem2reg` inlining round (`src/ir/opt.cc`)**: run lightweight
  `sroa + mem2reg + dce` on small functions before a second targeted inlining
  pass so C++ helpers (`vector::operator[]`, `arena_t::alloc`, `cur()`/`advance()`,
  `small_vec_t`) collapse to ~8–15 SSA insts and inline into hot loops.
- **Loop-weighted linear scan & AArch64 peepholes (`src/backend/regalloc.cc`, `src/backend/a64_codegen.cc`)**:
  weight interval spill costs by loop nesting depth; add `cbz`/`cbnz`,
  `tbz`/`tbnz`, `madd`/`msub`, `cmn`, and immediate logical ops.
- **Target**: self-hosted `stage2/xf` user CPU `33.12 s -> < 14 s` (`<= 1.5x`
  GCC `-O2`), `stage2/xf` RSS aligned with `build/xf`; `fib` `2.03x -> ~1.1x`,
  `sieve` `2.28x -> ~1.2x`, `qsort` `1.25x -> ~1.05x` vs `clang++ -O2`.

### Stage E — Pre-Parsed Stdlib Sema Snapshot (Clean-Prefix Overlay / `.xfi` v4)
- **Motivation**: after Stages A–D, re-parsing the same ~662k unmodified
  `libc++` tokens into AST/Sema 32 times remains a `~1.0–1.3 s` CPU floor.
- **Stage E1 (in-memory batch/daemon clean-prefix Sema overlay)**: parse the
  common leading clean `#include <...>` stdlib prefix once into a frozen base
  `Sema` layer and mount per-TU copy-on-write overlays (mirroring `Interner`'s
  two-layer design, guarded by `XF_VERIFY_MEMO`).
- **Stage E2 (optional `.xfi` v4 disk persistence)**: serialize the frozen
  stdlib Sema prefix alongside the token image so cold single-TU invocations
  skip stdlib parsing too.
- **Target**: full 32-TU `sheaf` `-O2` clean build reaches **`>= 15,000 LOC/CPU-s`**
  (`< 4.0 s` CPU, `< 0.65 s` wall including `mold` link — ~10x faster wall and
  ~15x less CPU than `clang++ -O2`).

---

## 3. Irreducible Floors & Architectural Tradeoffs

Any target that cannot match a closed-world or custom-stdlib compiler has an
explicit contract or hardware reason documented here:

| Dimension | Irreducible Floor | Reason |
|---|---|---|
| Cold single-TU C++23 with unmodified host `libc++` (no `.xfi`/daemon/snapshot) | `~50–80 ms` one-time header parse | Consuming unmodified host `libc++`/`libstdc++` (660k–1M tokens of C++20 concepts & SFINAE) is required for 100% host ABI compatibility (`docs/architecture.md` §1.1). Amortized away by `.xfi`/daemon/Stage E, not on a cold raw single invocation. |
| External `mold` link + ELF64/Itanium ABI emission | `~55 ms` link + `~5–8%` backend | Standard relocatable `.o` files with COMDAT `SHT_GROUP`, `_ZTV`/`_ZTT`, RTTI, GOT/PIC, and DWARF `.eh_frame`/LSDA zero-cost exceptions are non-negotiable for bidirectional Clang/GCC link interop (`docs/architecture.md` §1.2). |
| Dense SIMD-bound numeric loops (`matmul`) under `--backend=native -O2` | `~2.5x–3.5x` vs Clang `-O2` NEON | A fast linear-scan scalar backend cannot match 128-bit NEON 2-lane `fmla` without an auto-vectorizer. Tiered by design: `--backend=native -O2` targets `<= 1.2–1.5x` on scalar/branchy C++ code; `--backend=llvm -O3` provides auto-vectorized release codegen (`3.1 ms` vs Clang `2.8 ms` on `matmul`). |
| Full ISO C++23 SFINAE & two-phase lookup conformance | Small per-lookup `decl_seq` / `UndoLog` overhead | Required to compile unmodified host stdlibs and real C++23 corpora without false accepts. Header-free throughput (`313k` `-O0` / `95k` `-O2` LOC/CPU-s) demonstrates this overhead is tiny once speculative arena leaks are fixed in Stage A. |

---

## 4. Measured Results After Stages A–E

Verified under GCC 16 (`debugoptimized`, 23/23 tests, 0 warnings), Clang 23
(`address,undefined` + `XF_VERIFY_MEMO=1` + `-Dwerror=true`, 23/23 tests, 0
warnings), and 3-stage self-hosting (`0/33` `.o` diffs across AArch64 `-O2`,
AArch64 `-O0`, cross-target `--target=x86_64 -O2`, and `-j0 == -j1 ==
--no-odr-cache`). Note: the `sheaf` codebase grew slightly during Stages A–E
(`32 -> 33` source files / `~61.6k` LOC).

### 4.1 Implemented Changes by Stage

- **Stage A (`SemaArena` & `sys` CPU)**:
  - Bounded thread-safe `2 MiB` hugepage chunk pool + inline-fast-path `arena_t::mark()`/`rewind()` (`arena.hh`, `arena.cc`).
  - Epoch-guarded speculative arena rollback in `parse_tx_t`, `requires`, and SFINAE; canonical `type_system_t::func_of()`, non-rewound `m_scratch_pool` for bindings/transient decls with `tx_depth`, lazy trailing param scopes, scratch token expansion in `template.cc`, inline `m_scope_head_inline[256]` in `sema.hh`, `O(P)` `encode_scoped_name` in `mangle.cc`, deduped `finalize_lazy_special_members`, direct `open`/`fstat`/`read` in `source_map.cc`, and `mallopt(M_MMAP_THRESHOLD, 32 MiB)` in `main.cc`.
- **Stage B (Compiled-Code ODR Cache & Sema Body Skipping)**:
  - Added `odr_compiled_key_t` / `lookup_compiled` / `publish_compiled` (128-bit post-inline IR hash + codegen flags, `XF_VERIFY_MEMO`-checked) in `odr_cache.hh`/`.cc` and `native.cc`.
  - Hoisted ODR probe into `sema_t::try_odr_skip_func` with on-demand `materialize_odr_cached` across `constexpr.cc`, `template.cc`, and `lower_cxx.cc` (`odr_sema_skips` `1,342 -> 11,849`).
- **Stage C (Compact `xf::ir` & Fast `-O2` Opt)**:
  - Shrunk `inst_t` from `176 B` (3 embedded `std::vector`s) to **`48 B` trivially copyable** (`static_assert`) with 3 inline operand slots and flat pooled side-tables on `func_t`; simplified `odr_func_t` to bulk-copy `inst_t` directly (`k_odr_version = 2`).
  - Replaced heap-allocating `block_succs()` with stack-only `for_each_succ`, batched O(N²) `insert_inst_before(fn, 0, 0, ...)` loops into `prepend_block_insts`, added single-block fast paths, fixed `run_licm` `O(L * B)` loop-block scan, and added persistent `thread_pool_t` (`thread_pool.hh`).
- **Stage D (Generated-Code Quality & `stage2/xf` Parity)**:
  - Diagnosed and fixed the `stage2/xf` `9.5 GB` RSS anomaly: (1) `is_cxx_decl_stmt_start()` misparsed `libc++`'s `~vector() { __destroy_vector (*this)(); }` as a local function-pointer declaration, turning `~vector()` into a no-op; (2) implemented real ISO C++23 ELF64 Local-Exec `thread_local` TLS (`.tdata`/`.tbss`, `SHF_TLS`, `STT_TLS`, `R_AARCH64_TLSLE_ADD_TPREL_HI12`/`LO12_NC`, `R_X86_64_TPOFF32`, per-thread init guard + `__cxa_thread_atexit`) so `thread_local slab_pool_t` stopped `mmap`-ing `2 MiB` per call; (3) fixed non-trivial by-value class argument construction/cleanup in `lower_construct_at`/`lower_member_ptr_call`, unified parallel phi-copy cycle lowering for mixed reg+spill cycles in `a64_codegen.cc`/`x64_codegen.cc`, and completed deferred class templates before `p->~T()` no-op checks in `parser.cc`.
  - Added conditional exact `m_abi_tmp`, frameless leaf functions, paired `stp`/`ldp` callee-saved spills, direct tail-call optimization (`b`/`jmp`), post-`sroa`/`mem2reg` 2-wave targeted inlining, loop-depth-weighted linear scan (`regalloc.cc`), and AArch64 `cbz`/`cbnz`, `tbz`/`tbnz`, `cmn`, `madd`/`msub`, and logical bitmask immediates.
- **Stage E (Shared Preprocessor & Clean-Prefix `.xfi` Replay)**:
  - Added `shared_pp_cache_t` (shared batch disk-header path resolution + raw file text cache, plus `XF_VERIFY_MEMO`-verified clean-prefix `.xfi` stdlib header replay cache with `extra_syms` remapping for batch and daemon modes) and reusable `thread_local` token buffers (`preprocess_file_into`).

### 4.2 Before / After Comparison (`653d038` Baseline vs. Post Stages A–E)

| Workload / Metric | Baseline (`653d038`) | Post Stages A–E | Delta |
|---|---:|---:|---:|
| `main.cc -O2 --image` `sema_bytes` | `170 MB` | `81.0 MB` | **`-52%`** |
| `main.cc -O2 --image` peak RSS | `288 MB` | `196.6 MB` | **`-32%`** |
| `32-TU -j1 -O2` wall | `7.997 s` | `6.344 s` | **`-21%`** |
| `32-TU -j1 -O2` CPU (`user / sys`) | `10.20 s` (`7.99 / 2.21`) | `8.96 s` (`8.38 / 0.58`) | **`-12%` CPU (`-74%` sys)** |
| `32-TU -j1 -O2` ODR cache net delta | `-0.34 s` (loss) | `+0.30 s` (win: `8.96` vs `9.26 s`) | **Flipped to net win** |
| `32-TU -j1 -O2` `lex+pp` wall | `1,013 ms` (`1,406 ms` pre-E) | `793 ms` | **`-22%`** |
| `32-TU -j0 -O2` wall / `sys` / RSS | `1.399 s` / `1.64 s` / `1,940 MB` | `1.226 s` / `0.61 s` / `1,268 MB` | **`-12%` wall, `-63%` sys, `-35%` RSS** |
| `32-TU -j0 -O0` wall / `sys` / RSS | `1.133 s` / `1.64 s` / `1,641 MB` | `0.933 s` / `0.55 s` / `1,221 MB` | **`-18%` wall, `-66%` sys, `-26%` RSS** |
| `-O2` total `.o` size (32/33 TUs) | `20.10 MB` | `17.56 MB` | **`-13%`** |
| Self-hosted `stage2/xf -j0 -O2` wall | `7.886 s` | `3.488 s` | **`2.26x` faster** |
| Self-hosted `stage2/xf -j0 -O2` CPU (`u / s`) | `41.15 s` (`33.12 / 8.03`) | `31.77 s` (`31.19 / 0.59`) | **`-23%` CPU (`-93%` sys)** |
| Self-hosted `stage2/xf -j0 -O2` peak RSS | `9,502 MB` | `1,218 MB` | **`-87%` (aligned with `build/xf`)** |

### 4.3 Stage E2 Results (Frozen CoW `sema_snapshot_t`, `.xfi` v4 Precompile, & Scalar IR Passes)

Verified under GCC 16 (`debugoptimized`, 24/24 tests, 0 warnings), Clang 23
(`address,undefined` + `XF_VERIFY_MEMO=1` + `mprotect(PROT_READ)` + `-Dwerror=true`,
24/24 tests, 0 warnings), and 3-stage self-hosting (`stage2 == stage3`, `0/33`
`.o` diffs and byte-identical `7,873,072 B` linked binary at `-O2`; codebase
`33` TUs / `66,966` LOC).

#### Implemented in Stage E2
- **Frozen CoW `sema_snapshot_t` & `.xfi` v4 (`sema_snapshot.hh/.cc`, `type.hh/.cc`, `ast.hh`, `sema.hh/.cc`, `cxx_sema.cc`, `parser.cc`, `cxx_parser.cc`, `template.cc`, `mangle.cc`, `constexpr.cc`, `interner.cc`, `lower.cc/.hh`, `abi.hh/.cc`, `main.cc`)**:
  - `.xfi` v4 precompiled stdlib token + replay image (`--precompile`) and disk-header PP replay.
  - Copy-on-write completion for frozen incomplete classes, enums, and deferred class templates (`m_frozen_rec_defs` / `m_frozen_enum_defs`, `frozen_orig`, `resolve_record`/`resolve_type`), frozen `decl_t` side-tables (`fn_type`, `decl_storage`, `record_default_ctor`), frozen overload/template-chain extension, `ool_statics`/`ool_methods` local+frozen lookup, canonical mangling across frozen/mutable record pairs, cloning of frozen default-argument `init_list` nodes before mutation, and fast base-slot copying in `interner_t::export_image()`.
  - Eliminated all snapshot bailouts across all 33 TUs (`0` bailouts in `-j1`, `-j0`, cold `--daemon`, and warm `--daemon`; `0/33` `.o` diffs vs `--no-sema-snapshot` in every mode; hardware-enforced `mprotect(PROT_READ)` under `XF_VERIFY_MEMO=1`).
- **Scalar IR optimization passes (`include/xf/ir/opt.hh`, `src/ir/opt.cc`)**:
  - **Empty countable loop deletion (`run_empty_loop_elim`)**: deletes side-effect-free natural loops with a proven monotonic integer/pointer induction variable (`i < n`, `p != end` with `add`/`sub`/`gep_bytes` constant step) and no escaping SSA values (collapses trivial-dtor `~vector` / empty loops to 2 instructions).
  - **Tail-recursion-to-loop lowering (`run_tail_rec_elim`)**: lowers both direct self-tail-recursion (`gcd`, tail-recursive `fact`) and associative-accumulator integer self-recursion (`fact(n) = n * fact(n-1)`, `fib(n) = fib(n-1) + fib(n-2)`, including ternary `phi; ret` merges) into entry-split header loops with no escaping allocas.
  - **Register-pressure-aware GVN, LICM, and inlining**: keeps cheap small immediates (`const_int`, `const_null`) and addressing-mode `gep_bytes` local across calls/loops so backend immediate and `[base, #imm]` folding fire without spilling; caps LICM hoisting by live-in + header-phi GP/FP register pressure; scales caller inlining `growth_budget` and cold-site callee limits by caller size/alloca pressure while preserving hot loop inlining.

#### Measured Stage E2 Throughput & Runtime (`33` TUs, `66,966` LOC, `--image libcxx_v4.xfi`)

| Workload / Mode | Wall | CPU (`user / sys`) | LOC/CPU-s | Peak RSS | Notes |
|---|---:|---:|---:|---:|---|
| `build/xf -j1 -O0` (`--no-sema-snapshot`) | `8.206 s` | `8.39 s` (`8.06 / 0.33`) | `7,984` | `794 MB` | — |
| `build/xf -j1 -O0` (snapshot ON) | `7.519 s` | `7.67 s` (`7.25 / 0.42`) | `8,728` | `970 MB` | **`-8.4%` wall / `-8.6%` CPU**, `0` bailouts, `0/33` diffs |
| `build/xf -j1 -O2` (`--no-sema-snapshot`) | `8.343 s` | `10.99 s` (`10.05 / 0.94`) | `6,095` | `800 MB` | — |
| `build/xf -j1 -O2` (snapshot ON) | `8.300 s` | `10.92 s` (`9.97 / 0.95`) | `6,133` | `982 MB` | Net win, `0` bailouts, `0/33` diffs |
| `build/xf -j0 -O0` (snapshot ON) | `1.511 s` | `10.44 s` (`9.57 / 0.87`) | `6,415` | `1,986 MB` | `-2.3%` CPU vs OFF (`10.69 s`), `0/33` diffs |
| `build/xf -j0 -O2` (snapshot ON) | `1.750 s` | `12.58 s` (`11.75 / 0.84`) | `5,322` | `1,891 MB` | `-2.3%` CPU vs OFF (`12.88 s`), `0/33` diffs |
| `build/xf --daemon -O0` (33 seq clients) | `7.342 s` warm | — | — | — | Cold `9.421 s` -> warm **`7.342 s`** (`-22%`), `33` hits, `0` bailouts, `0/33` diffs |
| `build/xf --daemon -O2` (33 seq clients) | `7.480 s` warm | — | — | — | Cold `9.831 s` -> warm **`7.480 s`** (`-24%`, `-10%` vs `-j1`), `0` bailouts, `0/33` diffs |
| Self-hosted `stage2/xf -j0 -O2` | `4.156 s` | `34.99 s` (`34.12 / 0.87`) | `1,914` | `1,905 MB` | `stage2 == stage3` byte-identical (`7,873,072 B`, `0/33` `.o` diffs) |

#### Generated-Code Kernels (`-O2`, ms, best of 3; bit-for-bit match vs `xf --backend=llvm -O2` & `clang++ -O2 -ffp-contract=off`)

| Kernel | `xf --backend=native -O2` | `xf --backend=llvm -O2` | `clang++ -O2` | Ratio vs Clang | Delta vs `653d038` |
|---|---:|---:|---:|---:|---|
| `fib(38)` | **`112.38`** | `94.11` | `93.83` | **`1.20x`** | **`-48%`** (`216.6 -> 112.4 ms`, tail-rec-to-loop) |
| `sieve(2M)` | `8.71` | `1.91` | `2.12` | `4.11x` | `vector<u8>` inner-loop bounds/LICM follow-up |
| `matmul(256)` | `13.34` | `6.71` | `2.34` | `5.70x` | Scalar vs NEON auto-vectorized |
| `qsort(200k)` | **`11.39`** | `9.13` | `9.22` | **`1.24x`** | **`-16%`** (`13.5 -> 11.4 ms`) |
| `nbody(400k)` | **`19.16`** | `17.20` | `16.85` | **`1.14x`** | Bit-for-bit vs `-ffp-contract=off` |
| `switch(20M)` | **`40.76`** | `30.04` | `29.36` | **`1.39x`** | **`-13%`** (`46.9 -> 40.8 ms`) |

### 4.4 Remaining Follow-Up Headroom

1. **Cross-TU Sema template sharing & `.xfi` disk-persisted Sema**: in-memory frozen CoW `sema_snapshot_t` eliminates bailouts (`0` across 33 TUs) and saves `-8.4%` at `-j1 -O0` and `-22%` to `-24%` in warm `--daemon` mode, while cold single-TU invocations and cross-header template instantiations (`std::vector`, `std::unordered_map`, `std::string`) remain per-TU.
2. **Backend/loop codegen gap on `stage2/xf` and `sieve(2M)`**: `fib(38)` (`1.20x`), `qsort(200k)` (`1.24x`), `nbody(400k)` (`1.14x`), and `switch(20M)` (`1.39x`) are now close to `clang++ -O2`; remaining `stage2/xf` CPU gap (`34.1 s` vs `11.8 s` `build/xf` user) and `sieve(2M)` (`8.71` vs `2.12 ms`) point to loop-invariant load hoisting / alias-aware LICM, loop-strength reduction (induction-variable GEP folding), and register allocator live-range splitting around calls.

---

## 5. Phase 8 Bearings Baseline (`3c21055`, AArch64 12-core, vs. Clang 23.1.7 & GCC 16.2.1)

Controlled apples-to-apples measurements on `3c21055` (`sheaf` built with GCC
16.2.1 `debugoptimized`; `xf` and `clang++` both use `-stdlib=libc++`; `g++`
uses `libstdc++`; `libcxx_v4.xfi` = `112.74 MiB`, `750 ms` one-time build).

### 5.1 Full 33-TU `sheaf` Self-Build (`67,014` LOC, 12 cores)

| Mode (12 cores) | `xf -j0 (.xfi)` | `clang++ -j12` | `g++ -j12` | `xf` vs `clang++` (wall / CPU) | `xf` vs `g++` (wall / CPU) |
|---|---:|---:|---:|---:|---:|
| `-fsyntax-only` (Frontend) | `1.416 s` / `7.70 s` CPU | `4.801 s` / `33.67 s` | `4.466 s` / `32.20 s` | `3.4x` / `4.4x` | `3.2x` / `4.2x` |
| Backend `-O0` (`-O0` − `-fsyntax` CPU) | `2.60 s` CPU | `10.03 s` CPU | `25.11 s` CPU | — / `3.9x` | — / `9.7x` |
| Backend `-O2` (`-O2` − `-fsyntax` CPU) | `4.69 s` CPU | `45.43 s` CPU | `114.21 s` CPU | — / `9.7x` | — / `24.4x` |
| End-to-end `-c -O0` | `1.781 s` / `10.30 s` (`60.1 MB` `.o`) | `6.085 s` / `43.70 s` (`34.6 MB`) | `7.794 s` / `57.31 s` (`25.6 MB`) | `3.4x` / `4.2x` | `4.4x` / `5.6x` |
| End-to-end `-c -O2` | `1.958 s` / `12.39 s` (`21.7 MB` `.o`) | `9.851 s` / `79.10 s` (`4.6 MB`) | `16.215 s` / `146.41 s` (`4.5 MB`) | `5.0x` / `6.4x` | `8.3x` / `11.8x` |

Uncontended `xf -j1 -O2 --time-phases` across all 33 TUs (`8.417 s` wall,
`11.19 s` CPU = `10.09 s` user + `1.10 s` sys): `lex+pp` `0.79 s` (`0.70 s`
user, `7.1%`), `parse+sema` `5.31 s` (`5.11 s` user, `51.8%`), `ir_lower`
`0.66 s` (`6.6%`), `ir_verify` `0.11 s` (`1.1%`), `backend` `1.15 s` (`3.28 s`
user, `33.3%`).

### 5.2 Single-TU & Header-Free Isolation (Best of 3)

- **Header-free C++23 (`10,016` LOC)**:
  - `-E`: `xf` `7.8 ms` (`6.9` CPU) vs `clang++` `29.8 ms` (`3.8x`) vs `g++` `21.9 ms` (`2.8x`).
  - `parse+sema` (`-fsyntax` − `-E`): `xf` `10.2 ms` (`9.5` CPU) vs `clang++` `59.5 ms` (`5.8x`) vs `g++` `86.7 ms` (`8.5x`).
  - `-c -O2`: `xf` `40.3 ms` (`128.8` CPU, `32 MB`) vs `clang++` `955.6 ms` (`23.7x` wall / `7.4x` CPU) vs `g++` `3,107.9 ms` (`77.1x` wall / `23.8x` CPU).
- **Single real TU (`src/driver/main.cc`, `1,850` LOC + host stdlib)**:
  - `xf` cold (no `.xfi`): `-fsyntax` `700.0 ms`, `-c -O2` `801.4 ms` (`923.5 ms` CPU, `222 MB` RSS).
  - `xf` (`--image libcxx_v4.xfi`): `-fsyntax` `721.1 ms`, `-c -O2` `846.8 ms` (`951.4 ms` CPU, `364 MB` RSS) — `+45 ms` / `+142 MB` regression vs cold single-TU.
  - `clang++ -stdlib=libc++`: `-fsyntax` `2,340.2 ms`, `-c -O2` `3,825.9 ms` (`3,575.0 ms` CPU, `384 MB` RSS).
  - `g++` (`libstdc++`): `-fsyntax` `1,897.9 ms`, `-c -O2` `4,437.6 ms` (`4,364.3 ms` CPU, `516 MB` RSS).
- **Native `-O2` kernels (volatile-sunk, bit-for-bit identical checksums vs `xf-llvm`, `clang++ -O2 -ffp-contract=off`, `g++ -O2 -ffp-contract=off`)**:
  - `fib(38)` `128.1 ms` (`1.20x` Clang), `sieve(2M)` `6.72 ms` (`3.84x` Clang), `qsort(200k)` `13.39 ms` (`1.23x` Clang), `nbody(400k)` `22.35 ms` (`1.13x` Clang), `switch(20M)` `44.82 ms` (`1.37x` Clang).

### 5.3 Phase 8 Ordered Execution Plan

1. **Header-free & per-TU `parse+sema` (why `5.8x`, not `10x+`)**: profile `pure10k` and `main.cc` `parse+sema`, cut parser/lookup/template hot spots, and reclaim single-TU frontend overhead.
2. **Cross-TU template instantiation sharing & persisted Sema**: share instantiated class/function/variable template Sema across TUs beyond the frozen stdlib prefix (`XF_VERIFY_MEMO`-guarded) and evaluate disk-persisted Sema to break the `7.70 s` 33-TU frontend floor.
3. **Multi-TU parallel scaling (`-j0` `6.3x` vs `8.0x`/`9.0x` on 12 cores)**: lightweight investigation of straggler TU ordering and batch snapshot/ODR lock contention.
4. **Cold single-TU `.xfi` v4 regression**: eliminate the `+45 ms` / `+142 MB` RSS penalty of `--image libcxx_v4.xfi` on single-TU invocations via demand-paged / lean image loading.
5. **Object bloat (`21.7 MB` vs `4.5 MB` at `-O2`; `60.1 MB` at `-O0`)**: inspect ELF sections, COMDAT/weak emission duplication, relocations, `.eh_frame`/DWARF, and code density.
6. **Native `-O2` runtime parity (`sieve(2M)` / `stage2/xf` loops)**: lowest priority; alias-aware LICM, loop-strength reduction, and linear-scan call-splitting after compile-speed goals are met.

### 5.4 Phase 8 Progress Results (Items 1, 3, 4, 5 Completed)

Verified under GCC 16.2.1 (`debugoptimized`, 24/24 tests, 0 warnings), Clang
23.1.7 (`address,undefined` + `XF_VERIFY_MEMO=1` + `mprotect(PROT_READ)` +
`-Dwerror=true`, 24/24 tests, 0 warnings), 33-TU `-O2` determinism (`0/33` `.o`
diffs across `-j0 == -j1 == --no-odr-cache == --no-sema-snapshot`), cross-target
x86-64 `-O2` (`33/33` TUs clean in `857.8 ms` wall / `9.03 s` CPU), and full
3-stage AArch64 `-O2` self-hosting (`stage2 == stage3`, `0/33` `.o` diffs and
byte-identical `5.57 MB` linked binary).

#### Implemented in Phase 8 (Items 1, 3, 4, 5)
- **IR SSA optimizer & inliner (`src/ir/opt.cc`, `include/xf/ir/opt.hh`, `src/backend/native.cc`)**:
  - Fixed quadratic $O(K \cdot P^2)$ `fn.add_phi_in` in `run_mem2reg` via exact per-block pre-allocated `fn.phi_pool` slices, hoisted `pushed` stack, and deduplicated DF pushes.
  - Replaced full-function `std::vector<std::vector<u32>> users(ni)` in `run_sroa` with a candidate-alloca + direct-GEP pre-scan and sparse `small_vec_t` use lists; gated `run_empty_loop_elim` on `run_licm` back-edge detection; added lazy `rep` allocation in `run_const_and_copy_prop` (skips `apply_replacements` on in-place-only folds); coalesced `compact_func` calls in `run_simplify_cfg` and `run_targeted_inline`.
  - Avoided deep-copying pure leaf callees in `run_targeted_inline` (`callee_view` points directly into `mod.funcs[fid]` when the callee calls no other eligible callee), replaced per-caller `std::unordered_map` `round_rep` with flat `small_vec_t`, restricted `caller_fids` to callers with eligible calls, propagated `pre_cleaned` / `caller_modified` into `optimize_func`, and widened `tiny_free` (`<= 16/20` insts) + single-caller discardable (`<= 32` insts) inlining to eliminate redundant `linkonce_odr` wrappers.
  - Replaced `std::unordered_map` remaps in `native.cc:build_compiled_entry` with stack `small_vec_t`.
- **Frontend parser, Sema, templates, and preprocessor (`include/xf/front/*`, `src/front/*`, `src/lex/pp.cc`)**:
  - Eliminated `bind_reopened_ns_members` in `parse_namespace_def` via `m_ns_scope_depth` tracking and `lookup_tag_in_namespace`; added `skip_ns` to namespace lookups so `std` skips re-searching inline `std::__1`; merged `lookup_type`'s duplicate namespace walk.
  - Added per-template open-addressed `inst_hash_slots` (`XF_VERIFY_MEMO`-checked), cached function-template deduction parameter bounds (`deduce_lp_off`/`deduce_rp_off`/`deduce_min_args`/`deduce_max_args`), `std::span` + `small_vec_t` deduction/matching buffers, `decl_flag_has_requires`, wired `member_bloom` + `method_hash` in `lookup_in_record`, raw `m_tok_ptr`/`m_tok_len` cursor in `parser_t`, `kw_flags` fast bypass in `parse_decl_specs`, single-probe insert in `type_system_t::func_of`, cached ODR token-spelling digests (`odr_hash.hh`), inline single-symbol PP hide sets, flat stack macro-argument slices, and direct non-macro scan in `pp.cc:expand_stream`.
  - Fixed two compiler defects uncovered during `XF_VERIFY_MEMO` and 3-stage self-hosting verification: froze CTAD deduction guides (`t->guides`), `t->alias_target`, and `r->friend_classes` in `sema_snapshot.cc`, and implemented forward/reverse element loops for array-typed non-trivial record data members in `lower_cxx.cc` + `finalize_lazy_special_members` (`template.cc`).
- **Parallel scaling, memory, ODR cache, and ELF size (`src/support/arena.cc`, `include/xf/support/pod_vec.hh`, `src/ir/odr_cache.cc`, `src/backend/elf_emit.cc`, `src/driver/main.cc`)**:
  - Added lock-free `thread_local` arena chunk stash (`g_tls_chunk_max = 4`), `1 GiB` global pool, Linux `mremap` growth in `pod_vec_t`, and coalesced parallel `MADV_DONTNEED` teardown reusing already-live batch workers before `_Exit` (cutting `exit_group` teardown `162 -> 41 ms`).
  - Sharded `odr_cache_t` across 64 cache-line-aligned shards with zero-allocation flat open-addressed `entry_shard_t` and `sym_shard_t` tables; disabled one-shot parallel batch `sema_snapshot` (retained for `-j1` and `--daemon`) and skipped serial `scan_leading`; replaced 33 `std::ifstream` opens in LPT ranking with `stat` + 2 KiB head reads; deduplicated `".group"` and tail-shared `".rela"` section names in `.shstrtab`.

#### Controlled 33-TU `sheaf` Self-Build Comparison (`67k` LOC, AArch64 12-core, LPT 12-worker pool for Clang/GCC)

| Mode (12 cores) | `3c21055` Baseline | Current `xf` | `clang++ 23.1.7` (LPT) | `g++ 16.2.1` (LPT) | `xf` vs `clang++` | `xf` vs `g++` |
|---|---:|---:|---:|---:|---:|---:|
| `-fsyntax-only` (`-j0 .xfi`) | `1.416 s` / `7.70 s` CPU | **`597.8 ms`** / `5.90 s` CPU | — | — | — | — |
| `-c -O0` (`-j0 .xfi`) | `1.781 s` / `10.30 s` (`60.1 MB`) | **`821.9 ms`** / `8.18 s` (`46.62 MB`) | — | — | — | — |
| `-c -O2` (`-j0 .xfi`, cool / warm) | `1.958 s` / `12.39 s` (`21.7 MB`) | **`864.8–907.9 ms`** / **`9.09–9.87 s`** (`10.65 MB`) | `8.183 s` / `80.31 s` (`4.78 MB`) | `15.357 s` / `155.55 s` (`4.70 MB`) | **`9.0x–9.5x` wall** / **`8.1x–8.8x` CPU** | **`16.9x–17.8x` wall** / **`15.8x–17.1x` CPU** |
| `-c -O2` (`-j1 .xfi`) | `8.417 s` / `11.19 s` CPU | **`5.981 s`** / **`7.10 s`** CPU (`321 MB` RSS) | `80.31 s` CPU | `155.55 s` CPU | **`11.31x` CPU** | **`21.90x` CPU** |
| Self-hosted `stage2/xf -j0 -O2` | `4.156 s` / `34.99 s` CPU (`7.87 MB` bin) | **`2.193 s`** / **`23.84 s`** CPU (`5.57 MB` bin) | `8.183 s` / `80.31 s` | `15.357 s` / `155.55 s` | **`3.73x` wall** / `3.37x` CPU | **`7.00x` wall** / `6.52x` CPU |

#### Controlled Single-TU `src/driver/main.cc` (Best of 3)

| Compiler / Mode | Wall | CPU (`user / sys`) | Peak RSS | Ratio vs Clang / GCC |
|---|---:|---:|---:|---|
| `xf` cold `-fsyntax-only` | `582.2 ms` | `0.55 s` (`0.44 / 0.11`) | `189.2 MB` | — |
| `xf` `--image libcxx_v4.xfi` `-fsyntax-only` | **`517.3 ms`** | **`0.50 s`** (`0.43 / 0.07`) | **`184.6 MB`** | Beats cold on wall, CPU, and RSS |
| `xf` cold `-c -O2` | `682.1 ms` | `0.82 s` (`0.71 / 0.11`) | `215.1 MB` | — |
| `xf` `--image libcxx_v4.xfi` `-c -O2` | **`606.8 ms`** | **`0.75 s`** (`0.62 / 0.14`) | **`212.7 MB`** | **`9.97x` wall vs Clang, `12.04x` vs GCC; `2.0x–2.4x` lower RSS** |
| `clang++ 23.1.7` `-c -O2` | `6,050.4 ms` | `5.68 s` (`5.31 / 0.37`) | `426.2 MB` | `1.0x` |
| `g++ 16.2.1` `-c -O2` | `7,303.8 ms` | `7.13 s` (`6.77 / 0.37`) | `518.2 MB` | `1.0x` |

#### Remaining Phase 8 Items
- **Item 6 (Native `-O2` runtime parity)**: alias-aware LICM, loop-strength reduction, and linear-scan call-splitting to further close the `stage2/xf` (`1.815 s`) and `sieve(2M)` loop codegen gap.

### 5.5 Phase 8 Item 2 Results (Cross-TU Template Sema Sharing & Persisted Sema)

Verified under GCC 16.2.1 (`debugoptimized`, 24/24 tests, 0 warnings), Clang
23.1.7 (`address,undefined` + `XF_VERIFY_MEMO=1` + `mprotect(PROT_READ)` +
`-Dwerror=true`, 24/24 tests + full 33-TU `sheaf` `-fsyntax-only` and `-c -O2`
clean with 0 assertions and 0 sanitizer errors), 5-way 33-TU `-O2` determinism
(`0/33` `.o` diffs across `-j1 --no-odr-cache --no-sema-snapshot == -j0 == -j1`
snapshot `== --odr-cache-dir` cold/warm `== --daemon`), cross-target
`--target=x86_64 -O2` (`33/33` TUs in `738.7 ms` wall / `7.68 s` CPU), and full
3-stage AArch64 `-O2` self-hosting (`stage2 == stage3`, `0/33` `.o` diffs and
byte-identical linked `xf` binary).

#### Implemented Changes
- **Demand-driven class template instantiation (`src/front/parser.cc`, `src/front/cxx_parser.cc`, `src/front/template.cc`)**:
  - Applied ISO C++ `[temp.inst]/2` deferral in `parse_decl_specs` and `try_parse_qualified_type` whenever a class template-id is not immediately followed by `::` (and not across a split `>>`), moving `if (defer_body)` before partial-specialization matching and constraint evaluation and caching deferred incomplete specializations in `InstCache`/`RawInstCache`.
  - Added missing `ensure_record_complete()` sites (`parse_offsetof_expr`, non-deferred function-definition non-ref record return/parameter types, `try_parse_qualified_scope`), fixed alias-template cache hits returning incomplete deferred records without duplicating `template_inst_entry_t`, and isolated shallow-cloned `template_decl_t` hash tables (`inst_hash_slots = nullptr`, `alias_target` forwarding).
  - Pruned uninstantiated `extern template` declarations (`cls_has_complete` + per-template token-slice cache via `find_tmpl_inst`) and empty records in `finalize_lazy_special_members()`.
- **Cross-TU Sema sharing & zero-pointer disk persistence (`include/xf/front/sema_snapshot.hh`, `src/front/sema_snapshot.cc`, `include/xf/front/sema.hh`, `src/front/cxx_sema.cc`, `src/front/sema.cc`, `src/front/template.cc`, `src/driver/main.cc`)**:
  - Added 64-shard cache-line-aligned `shared_tmpl_eval_cache_t` keyed by 128-bit TU-independent canonical structural hashes (`namespace std`, complete non-anonymous/non-local types) sharing concept evaluations, variable-template constant results, and `-fsyntax-only` verified ODR function bodies across TUs (`XF_VERIFY_MEMO`-checked; non-recursive verification guard in `evaluate_concept` eliminates $O(2^d)$ blowup on deep C++20 iterator/range concept hierarchies).
  - Added zero-pointer binary persistence (`sema_<cli>_<dialect>.bin`, `342 KiB` for all 33 `sheaf` TUs) loaded/saved alongside `--odr-cache-dir` `odr_*.bin` (`27.3 MiB`). Empirical evaluation of full exact-prefix Sema snapshots on parallel `-j0` builds showed only 6 shared prefixes `>= 180k` tokens across 2–4 TUs each, costing `+48 ms` wall / `+0.34 s` CPU / `+102 MB` RSS vs direct parsing; exact-prefix snapshots remain enabled for `-j1` (gated at `>= 180k` tokens) and `--daemon`, while zero-pointer `sema_*.bin` + `odr_*.bin` provides ASLR/ASan-safe cross-process reuse across arbitrary header orders.
  - Registered and `XF_VERIFY_MEMO`-verified fast-paths for `libc++` internal traits (`_BoolConstant`, `_IsSame`, `_IsNotSame`, `_And`, `_Or`, `__all`, `_Not`, `negation`, `conjunction_v`, `disjunction_v`, `negation_v`).
- **Remaining cold-build bottleneck cuts (`src/front/template.cc`, `src/front/mangle.cc`, `src/front/type.cc`, `src/front/cxx_sema.cc`, `src/lex/pp.cc`, `src/ir/opt.cc`, `src/ir/odr_cache.cc`, `src/ir/lower.cc`, `src/backend/native.cc`, `src/driver/main.cc`)**:
  - Fast-pathed simple type template arguments (`T`, `const T`, `T*`, `T&`, `T&&`, `const T*`, `const T&`, `const T&&`) in `parse_template_arg_list` and made `normalize_constraint` lazy in `resolve_func_template_call` (computed only on ambiguous ties).
  - Replaced quadratic temporary-mangler `type_sub_key` in `mangle.cc` with direct structural `type_t*` entries in `m_subs` + reserved buffers + zero-allocation base-36 encoding.
  - Added 4096-slot direct-mapped PP hide-set union cache (`XF_VERIFY_MEMO`-checked), bulk `memcpy` non-macro token runs, stack `small_vec_t` macro substitution buffers, and single-digit `parse_int_literal` fast path in `pp.cc`.
  - Indexed `member_templates` into `record_decl_t::member_bloom` (`XF_VERIFY_MEMO`-checked in `lookup_template_in_record`), replaced `std::vector<std::vector<u32>> preds` in `compact_func` with `small_vec_t<u32, 4>`, replaced `std::unordered_set<u32> eligible` in `odr_cache.cc:publish_from_module` with flat arrays, split Step 4 into `m_sym_shards`-first then `m_entry_shards` (fixing a concurrent transitive-callee lookup race), and skipped dead end-of-batch ODR IR/codegen publishing when no peer reader TU remains.

#### Final Controlled 33-TU `sheaf` Self-Build Comparison (`67k` LOC, AArch64 12-core, Median of 3)

| Mode (12 cores) | `3c21055` Baseline | Pre-Item-2 (`6a9d582`) | Post-Item-2 (`xf`) | `clang++ 23.1.7` (LPT) | `g++ 16.2.1` (LPT) | `xf` vs `clang++` | `xf` vs `g++` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `-fsyntax-only` (`-j0 .xfi`) | `1.416 s` / `7.70 s` | `597.8 ms` / `5.90 s` | **`362.5 ms`** / **`3.54 s`** (`812 MB`) | — | — | `-40%` CPU vs `6a9d582` | — |
| `-fsyntax-only` (`-j1` snap) | — | — | **`2.628 s`** / **`2.56 s`** (`203 MB`) | — | — | — | — |
| `-c -O0` (`-j0 .xfi`) | `1.781 s` / `10.30 s` | `821.9 ms` / `8.18 s` | **`665.6 ms`** / **`6.31 s`** | — | — | `-23%` CPU vs `6a9d582` | — |
| `-c -O2` (`-j0 .xfi`, cold) | `1.958 s` / `12.39 s` | `864.8–907.9 ms` / `9.09–9.87 s` | **`755.8 ms`** (`749.2` min) / **`7.98 s`** (`1,134 MB`) | `8.183 s` / `80.31 s` | `15.357 s` / `155.55 s` | **`10.83x` wall / `10.06x` CPU** | **`20.32x` wall / `19.49x` CPU** |
| `-c -O2` (`-j0` warm `--odr-cache-dir`) | — | — | **`783.1 ms`** / **`7.57 s`** (`1,086 MB`) | `8.183 s` / `80.31 s` | `15.357 s` / `155.55 s` | **`10.45x` wall / `10.61x` CPU** | **`19.61x` wall / `20.55x` CPU** |
| `-c -O2` (`-j1 .xfi`, snap) | `8.417 s` / `11.19 s` | `5.981 s` / `7.10 s` | **`4.854 s`** / **`6.98 s`** (`311 MB`) | `80.31 s` CPU | `155.55 s` CPU | **`11.51x` CPU** | **`22.29x` CPU** |
| Self-hosted `stage2/xf -j0 -O2` | `4.156 s` / `34.99 s` | `2.193 s` / `23.84 s` | **`1.815 s`** / **`20.30 s`** (`0/33` diffs) | `8.183 s` / `80.31 s` | `15.357 s` / `155.55 s` | **`4.51x` wall / `3.96x` CPU** | **`8.46x` wall / `7.66x` CPU** |
| 1-TU `main.cc -c -O2` (`.xfi`) | `846.8 ms` / `0.95 s` | `606.8 ms` / `0.75 s` | **`535.0 ms`** (`498.8` min) / **`0.67 s`** (`203 MB`) | `6,050 ms` / `5.68 s` | `7,304 ms` / `7.13 s` | **`11.31x` wall / `8.48x` CPU** | **`13.65x` wall / `10.64x` CPU** |

### 5.6 Phase 8 Item 6 Results (Native `-O2` Loop Codegen Parity)

Verified under GCC 16.2.1 (`debugoptimized`, 24/24 tests, 0 warnings), Clang
23.1.7 (`address,undefined` + `XF_VERIFY_MEMO=1` + `mprotect(PROT_READ)` +
`-Dwerror=true`, 24/24 tests + full 33-TU `sheaf` `-fsyntax-only` and `-c -O2`
clean), 5-way 33-TU `-O2` determinism (`0/33` `.o` diffs across `-j1
--no-odr-cache --no-sema-snapshot == -j0 == -j1` snapshot `== --odr-cache-dir`
cold/warm `== --daemon`), cross-target `--target=x86_64 -O2` (`33/33` `.o` in
`824.4 ms` wall / `8.64 s` CPU), and full 3-stage AArch64 `-O2` self-hosting
(`0/33` `.o` diffs and byte-identical `5.18 MB` linked `xf` binary).

#### Implemented Changes
- **SSA Loop & Boolean Passes (`src/ir/opt.cc`)**:
  - Added alias-aware load hoisting to `run_licm` (`trace_ptr_origin`, `compute_alloca_escaped`, `ptrs_may_alias` handling read-only loops, disjoint constant offsets, distinct allocas/globals, and non-escaping allocas, with speculative fault-safety guards).
  - Added `run_lsr` (pointer induction-variable strength reduction for non-foldable struct strides `mul(iv, C)` with `C not in {1,2,4,8}` and `shl(iv, 4..12)`, capped at 3 per call-free loop with `< 8` header phis).
  - Added `run_loop_rotate` (bottom-tested loop rotation cutting top-tested loops from 2 branches/iter to 1 branch/iter, with SSA dominance-preserving handling for early-exit uses dominated by `body` vs normal-exit merge phis).
  - Added `run_sink_addr_ops` (sinks single-use `zext`/`sext(i32->i64)` + `shl(1..3)` + `gep_bytes` immediately before their sole `load`/`store` in the same block) and `xor(icmp, 1)` / `icmp_eq(zext(i1), 0)` inversion in `run_const_and_copy_prop`.
- **Linear-Scan Liveness & AArch64 Codegen (`src/backend/regalloc.cc`, `src/backend/a64_codegen.cc`)**:
  - Replaced coarse RPO interval-overlap `crosses_call` with exact per-call backward liveness inside blocks containing calls, eliminating false callee-save pressure from cold calls in disjoint branches; visited `bb_false` before `bb_true` in RPO DFS so hot loop bodies fall through after headers.
  - Added AArch64 zero-register stores (`strb/strh/str wzr/xzr`), 32-bit `uxtw`/`sxtw` indexed addressing fusion (3-inst and 4-inst chains), redundant `zext` elision after zero-extending `load`/`icmp`/`fcmp`, sub-word `cbz`/immediate `cmp` for both fused and unfused `icmp`, and empty critical-edge trampoline bypass (`build_empty_trampolines`) so coalesced rotated loop latches branch back with a single conditional `b.cc`.

#### Controlled Native `-O2` Kernel & Self-Build Comparison (AArch64, Bit-for-Bit Checksums)

| Kernel / Workload | Pre-Item-6 (`3c21055`) | Post-Item-6 (`xf-native -O2`) | `xf-llvm -O2` | `clang++ -O2` | Ratio vs Clang |
|---|---:|---:|---:|---:|---|
| `fib(38)` | `128.1 ms` (`1.20x`) | **`129.31 ms`** | `106.48 ms` | `106.63 ms` | **`1.21x`** |
| `sieve(2M)` (`std::vector<uint8_t>`) | `6.72 ms` (`3.84x`) | **`2.96 ms`** | `1.74 ms` | `1.69 ms` | **`1.75x`** (`-56%` vs `3c21055`) |
| `qsort(200k)` | `13.39 ms` (`1.23x`) | **`12.44 ms`** | `10.39 ms` | `10.69 ms` | **`1.16x`** |
| `nbody(400k)` (`-ffp-contract=off -fno-math-errno`) | `22.35 ms` (`1.13x`) | **`22.46 ms`** | `19.50 ms` | `19.11 ms` | **`1.18x`** |
| `switch(20M)` | `44.82 ms` (`1.37x`) | **`41.08 ms`** | `33.36 ms` | `33.36 ms` | **`1.23x`** |
| `build/xf -j0 -O2` (33 TUs, cold med/min) | `1,958 ms` / `12.39 s` | **`763.7 ms`** (`760.1` min) / **`8.06 s`** (`10.33 MB` `.o`) | — | `8,183 ms` / `80.31 s` | **`10.71x` wall / `9.96x` CPU** (`10.72x` warm CPU) |
| `stage2/xf -j0 -O2` (33 TUs, self-hosted) | `4,156 ms` / `34.99 s` (`7.87 MB`) | **`1,800 ms`** (`1,701` min) / **`19.61 s`** (**`5.18 MB`** bin) | — | `8,183 ms` / `80.31 s` | **`4.55x` wall / `4.10x` CPU** (`-11.3%` bin vs pre-Item-6) |
