# sheaf Compiler Architecture

## 0. tl;dr

`sheaf` is a clean-room ISO C++23 compiler designed to achieve an
order-of-magnitude compile-time speedup over Clang/GCC while preserving full
ISO C++23 conformance, standard Linux ELF objects (`.o`/`.a`/`.so`), Itanium
C++ ABI compatibility, host `libc++`/`libstdc++`/C library interoperability,
and external linking through `mold` or `lld`.

The architecture rests on four coordinated pillars:

1. **Five-layer flat-arena frontend**: `2 MiB` hugepage bump arenas, zero-copy
   `u32` symbol interning, `<= 24 B` bracket-linked tokens, `<= 64 B` flat
   AST nodes in a bulk-releasable arena, and a demand-driven token-replay
   template engine backed by RAII `UndoLog` rollback (no `setjmp`/`longjmp`).
2. **Pre-tokenized stdlib and cross-TU ODR sharing**: compiler-owned binary
   token images for host C++23 standard headers (falling back to text parsing
   whenever macros perturb state), ABI-faithful trait/container fast-paths, and
   per-TU isolated preprocessing paired with a content-addressed ODR
   instantiation cache.
3. **Itanium-native SSA IR (`xf::ir`)**: a flat value-typed SSA IR with
   real function addresses, indirect calls, `Invoke`/`LandingPad`/`Resume`
   exception handling, explicit ELF linkage/COMDAT metadata, target psABI call
   signatures, real variadics, and first-class C++11 atomics.
4. **Oracle-guided dual backend**: Stage 1 pipes `xf::ir` into a thin LLVM
   IR emitter for early ELF/DWARF/LSDA bring-up, peak release optimization, and
   differential verification; Stage 2 implements a parallel per-function SSA
   optimizer, linear-scan register allocator, and direct ELF emitter behind the
   same IR under the Stage 1 oracle.

---

## 1. Charter, Targets, and Non-Goals

### 1.1 Targets and ABI contract

- **Languages accepted**: ISO C11/C23 and ISO C++20/C++23 (with GNU/Clang
  compiler builtins required to consume unmodified host system headers).
- **Implementation language**: ISO C++23, built with Meson and Ninja. Root
  C++ namespace is `xf` (reads as *sheaf*; avoids collision with `<elf.h>`
  `SHF_*` section flags), with `XF_` macro prefix.
- **Target platforms**: Linux LP64 ELF on AArch64 (AAPCS64) and x86-64
  (System V AMD64).
- **ABI and ecosystem contract**:
  - Full Itanium C++ ABI (`_Z` mangling, vtables `_ZTV`, construction vtables
    `_ZTT`, 16-byte member-function pointers, RTTI `_ZTI`/`_ZTS` and
    `__dynamic_cast`, `__cxa_guard_*`, `__cxa_atexit` / `.init_array`, and
    DWARF `.eh_frame`/LSDA zero-cost exceptions via `__gxx_personality_v0`).
  - Bidirectional `.o`/`.a`/`.so` link compatibility with Clang and GCC.
  - Unmodified host `libc`, `libc++`, and `libstdc++` interoperability.

### 1.2 Explicit non-goals

- **No custom linker**: `mold` links tens of megabytes of C++ objects in tens
  of milliseconds; `sheaf` emits standard relocatable ELF `.o` files and
  delegates linking to `mold`, `lld`, or `ld`.
- **No IDE/LSP AST retention**: `sheaf` does not maintain lossless source-level
  rewriting provenance (`TypeSourceInfo`, full macro-expansion AST histories,
  or unreferenced AST nodes after IR lowering). Diagnostics track precise
  file/line/column spans via compact byte offsets in `SourceMap`.
- **No closed-world ABI shortcuts**: integer function-pointer IDs, flag-based
  exception transport, non-standard `va_list` layouts, or non-Itanium object
  layouts are forbidden.

---

## 2. Compiler Pipeline Overview

```mermaid
flowchart LR
    Src["C/C++23 Source"] --> LexPP["Fast Lexer + Preprocessor"]
    Img["xf-img Pre-tokenized Headers"] --> LexPP
    LexPP --> ParseSema["Flat-Arena Parser + Demand Sema / Templates"]
    Cache["Cross-TU ODR Cache"] <--> ParseSema
    ParseSema --> Lower["AST -> xf::ir Lowering + Release AstArena"]
    Lower --> Verify["IR::verify()"]
    Verify --> S1["Stage 1: Thin LLVM IR Emitter (Oracle / Release)"]
    Verify --> S2["Stage 2: Parallel SSA Opt + Linear-Scan Native ELF"]
    S1 --> Obj["Standard ELF .o (Itanium ABI + DWARF)"]
    S2 --> Obj
    Obj --> Link["mold / lld + Host libc/libc++/libstdc++"]
```

---

## 3. Frontend Performance Invariants

Traditional C++ frontends spend an order of magnitude more CPU and memory than
necessary on pointer-chasing polymorphic AST hierarchies, per-node heap
allocations, eager parsing of unreferenced bodies, and repeated string/scope
lookups. `sheaf` treats the following five layers as load-bearing invariants
from Phase 0.

### 3.1 Memory allocation and symbol interning

- **Hugepage bump `Arena`**: allocates `2 MiB` aligned chunks (`MADV_HUGEPAGE`),
  serving bump-allocated nodes with guaranteed pointer stability for raw-pointer
  memo keys (`Type*`, `ClassDecl*`, `TemplateDecl*`). Separate arenas separate
  long-lived semantic metadata (`SemaArena`) from transient syntax trees
  (`AstArena`), allowing `AstArena` chunks to be unmapped immediately after IR
  lowering.
- **Thread-local small-object allocator**: size-classed slab allocator for
  small transient containers (`<= 1 KiB`) to eliminate global malloc lock
  contention during parallel compilation.
- **Two-layer zero-copy `Interner`**:
  - Maps identifier bytes to dense `u32` symbol IDs with reserved compile-time
    ranges for keywords and well-known identifiers (`name_class(u32)` is a
    single table load).
  - Open-addressing hash table (`<= 0.5` load factor) packs a 32-bit hash tag
    into each 64-bit slot so negative probes reject without touching string
    memory.
  - Supports a read-only `base` overlay mapped straight from `xf-img` (`.xfi`) binary
    header images with zero copying and zero re-interning.

### 3.2 Compact tokens, raw lexer, and preprocessor

- **`Token` (`<= 24 B`, enforced by `static_assert`)**: trivially copyable
  record storing token kind, source offset/flags, and payload (`u32 sym` or
  `i64 ival`).
- **Pre-linked bracket distances**: matching `()`, `{}`, and `[]` record signed
  relative token distances in `ival`, enabling O(1) skipping of class bodies,
  function bodies, default arguments, and template argument lists.
- **`LazyBody` spans**: function and method bodies that are not immediately
  needed are brace-skipped as raw source byte spans during initial lexing and
  materialized only on ODR-use.
- **Raw lexer fast paths**: direct-mapped identifier lookup cache ahead of
  `Interner`, parallel chunk lexing on large source buffers, and a zero-copy
  preprocessor bypass for files containing no `#` directives or active macros.
- **Preprocessor fast paths**: dense `maybe_macro` byte bitmap indexed by `u32`
  symbol ID so non-macro identifier runs bulk-copy without hash probes;
  include-guard caching; context-keyed shared header replay across TUs.

### 3.3 Flat discriminated-union AST and canonical types

- **Cache-line-packed `Expr` (`<= 64 B`) and `Stmt` (`<= 56 B`)**: plain
  trivially copyable discriminated unions with no vtables and no inline owning
  vectors (`static_assert` enforced). Variable-length child lists are allocated
  out-of-line in `AstArena` only for nodes that carry them.
- **Intrusive type canonicalization**: pointer, reference, and cv-qualified
  type variants link intrusively off their base `Type` node rather than probing
  a global hash map on every type query.
- **Fast scope and member lookup**:
  - Global symbol bitvectors (`nested_type_names`, `nested_template_names`,
    `member_names`) short-circuit base-class walks for unqualified names that
    never appear as members or nested types anywhere in the TU.
  - Per-class 64-bit base bloom filters reject unrelated base hierarchies in a
    single bitwise AND.
  - Hybrid `MethodIndex` and `FieldIndex` tables stay linear for small classes
    and promote lazily to open-addressing tables above threshold.

### 3.4 Demand-driven Sema, RAII rollback, and token-replay templates

- **Structured RAII `UndoLog` rollback (no `setjmp`/`longjmp`)**:
  - Tentative parsing, SFINAE substitution, and CTAD need O(mutations) rollback
    without deep-copying parser or scope state.
  - Rather than `setjmp`/`longjmp` (which risks UB with non-trivial locals and
    leaks untracked state), every speculative scope opens a `Transaction` guard
    on an append-only `UndoLog` of 24-byte `{void* addr, uint64_t old_val}`
    entries (or typed scoped overrides) and rolls back deterministically on
    failure via normal C++ return paths.
- **Token-replay template instantiation**:
  - Templates are stored as compact token ranges (with pre-parsed expression/
    type trees for simple alias and trait templates).
  - Monotonic declaration sequence numbers (`decl_seq`) timestamp declarations
    and overload chains so Phase-1 (definition-point) vs. Phase-2 (ADL) name
    lookup remains ISO-conformant during delayed token replay.
- **Direct-mapped memos with differential self-checks**:
  - Small fixed-size pointer-hashed direct-mapped caches (`InstCache`,
    `ConceptCache`, `OverloadCache`) sit in front of full canonical tables.
  - Building with `-Dverify_memo=true` (`XF_VERIFY_MEMO`) asserts that
    every cache hit matches a fresh uncached evaluation, making memo invalidation
    bugs immediately detectable during development.

---

## 4. Pre-Tokenized Stdlib and Cross-TU Sharing Strategy

Benchmarking real C++23 builds demonstrates that raw `libstdc++` and `libc++`
header parsing plus concept/trait instantiation accounts for ~2.5x–3x of
frontend CPU even on a single unity file. `sheaf` addresses this without
forking the standard library ABI:

1. **Compiler-owned pre-tokenized header image (`xf-img`, `.xfi`)**:
   - Pre-tokenizes host `libc++` / `libstdc++` headers into a columnar binary
     image keyed by `(stdlib_path, dialect, target_triple, abi_flags)`.
   - On `#include <...>`, if preprocessor state is clean (no conflicting user
     macros), `sheaf` overlays the pre-tokenized stream and `Interner` base
     directly via `mmap`; otherwise it falls back transparently to normal text
     preprocessing.
2. **ABI-faithful semantic fast-paths (Phase 7)**:
   - Recognizes standard type traits (`<type_traits>`) and hot containers
     (`std::vector`, `std::string`, `std::span`) only when their declarations
     originate from the verified host stdlib image, evaluating trait predicates
     and common member signatures directly while preserving 100% identical
     host object layout, mangling, and member ABI.
3. **Per-TU isolation + cross-TU ODR instantiation cache (Phase 7)**:
   - Phases 1–4 (preprocessing) and TU-local declarations (`static`, anonymous
     namespaces) remain strictly isolated per translation unit.
   - In multi-TU batch or daemon mode, external-linkage ODR instantiations share
     a content-addressed cache keyed by:
     `(template_def_hash, canonical_arg_types, visible_lookup_digest, dialect_flags)`.
   - Semantic validation of TU-local lookup and access rules stays separate from
     code reuse so no conforming error or TU-local identity can be masked.

---

## 5. Target-Neutral SSA IR (`xf::ir`) and Itanium/psABI Contract

`xf::ir` is designed from Phase 3 for standard ELF and Itanium C++ ABI
interoperability so no closed-world representation ever has to be ripped out
later.

### 5.1 Core IR representation

- **Value types**: `Void`, `I1`, `I8`, `I16`, `I32`, `I64`, `Ptr`, `F32`,
  `F64`, plus explicit fixed-width vector types (`V128`, `V256`).
- **Flat arena instructions**: compact `Inst` and `Block` records in SSA form
  with explicit `Phi` nodes and entry-block `Alloca` slots for mutable locals.
- **Mandatory verifier (`IR::verify()`)**: validates CFG structure, terminator
  placement, SSA dominance, operand types, ABI signatures, and relocation
  integrity after lowering and after every optimization pass.
- **Textual round-trip format**: human-readable `.xir` printer and parser so
  backend passes, ABI lowering, and codegen bugs can be tested and reduced
  independently of the C++ frontend.

### 5.2 ABI and ELF primitives baked in from day one

1. **Real function addresses and indirect calls**: `FuncAddr`, indirect `Call`
   carrying an `AbiSig`, and function symbol relocations inside global data
   initializers (vtables, function-pointer tables, `.init_array`).
2. **Zero-cost Itanium EH**: `Invoke` (normal + unwind edges), `LandingPad`
   (cleanup + catch typeinfo clauses), `Resume`, and per-function personality
   symbol (`__gxx_personality_v0`). Frontend lifetime tracking (`LiveObj`
   stacks for locals, partial subobjects, arrays, and `operator new` guards)
   lowers directly to cleanup landing pads and `__cxa_*` runtime calls.
3. **ELF linkage, visibility, and COMDAT**: every `Function` and `Global`
   carries explicit `Linkage` (`External`, `Internal`, `LinkOnceOdr`,
   `WeakOdr`, `WeakAny`, `Common`, `AvailableExternally`, `ExternalWeak`),
   `Visibility` (`Default`, `Hidden`, `Protected`), `comdat_group`, `section`,
   `is_declaration`, and `tls_model`.
4. **Target psABI signatures (`AbiSig`)**: explicit per-parameter and return
   ABI classes computed for AAPCS64 and System V AMD64 (`Direct` with
   `ZeroExt`/`SignExt`, `Coerce` for eightbyte/GPR/HFA register packing,
   `ByVal`, `Indirect`, `SRet` mapping to `x8` on AArch64 and `rax`/`rdi` on
   x86-64), plus real variadics (`is_variadic`, `fixed_arg_count`, `VAStart`,
   `VACopy`, `VAEnd`).
5. **First-class memory and concurrency ops**: explicit `AtomicLoad`,
   `AtomicStore`, `AtomicRmw`, `AtomicCas` (with C++11 memory ordering),
   `Fence`, `Trap`, and `volatile` flags — never multiplexed onto syscall or
   target-specific assembly opcodes.

---

## 6. Tiered Backend and Oracle Strategy

### 6.1 Stage 1: Thin LLVM IR Emitter (`--backend=llvm`)

Stage 1 translates verified `xf::ir` directly to LLVM IR (`.ll` / bitcode /
LLVM C-API) and invokes LLVM's optimization and object-emission pipeline.

- **Role during bring-up**: eliminates ELF, DWARF, `.eh_frame`/LSDA, and
  machine-codegen risk while building and validating Phases 3–5 (C core,
  Itanium C++ ABI, exceptions, templates, C++23, and host `libc++`).
- **Permanent role**: remains available as the peak-optimization release tier
  (`-O3`) and as the **bit-for-bit behavioral oracle** for Stage 2. Because
  Stage 1 and Stage 2 consume the exact same verified `xf::ir`, any
  behavioral mismatch between `--backend=llvm` and `--backend=native` isolates
  a backend defect immediately.

### 6.2 Stage 2: Native Parallel SSA + Linear-Scan Backend (`--backend=native`)

Once `xf::ir` passes full C++23 and `slang` under Stage 1, Stage 2 replaces
LLVM on the critical compile-time path:

- **Per-function parallel SSA pipeline**: `mem2reg`/SROA, CFG simplification,
  LVN/GVN, constant/copy propagation, DCE/DSE, LICM, and budgeted inlining
  executed across worker threads with zero cross-function lock contention.
- **Fast native codegen (AArch64 and x86-64)**: direct instruction selection,
  liveness analysis, linear-scan register allocation with live-range splitting
  and copy coalescing, psABI prologue/epilogue emission, and direct ELF `.o`
  output (including COMDAT groups, `.eh_frame`/LSDA, and DWARF line/debug
  sections).

---

## 7. Verification and Benchmarking Ladder

Every phase is gated by automated differential verification before moving on:

1. **Internal self-checks**: `static_assert` size/layout budgets, `IR::verify()`
   on every IR output, `XF_VERIFY_MEMO` cache-consistency checks, and
   ASan/UBSan test builds.
2. **Differential ABI and language probes**: randomized and targeted C/C++23
   programs compiled with both `sheaf` and Clang/GCC (and cross-linked
   bidirectionally across `.o` files), comparing return values, memory layouts,
   `sizeof`/`alignof`, vtable dispatch, RTTI, and cross-boundary exception
   unwinding.
3. **Real-world corpus progression**:
   - **C core (Phase 3)**: real C89/C11 libraries (`libccittfax`, `libfaxtiff`)
     verified against reference output hashes.
   - **Modern C++20/23 (Phase 5)**: `taks` CLI + unit tests, then
     `MikePopoloski/slang` (140 C++23 TUs linked against pre-built `libfmt.a`
     and `libCatch2.a`, passing all 33,583 assertions).
   - **Stage 2 oracle gate (Phase 6)**: every differential probe and corpus
     binary must behave identically under `--backend=native` and
     `--backend=llvm`.
   - **Self-hosting fixed point (Phase 7)**: 3-stage bootstrap
     (`stage0 -> stage1 -> stage2`) with byte-for-byte `stage1 == stage2` on
     both AArch64 and x86-64.
4. **Throughput and RSS gates**: pin single-thread lex throughput, AST bytes
   per source byte, frontend CPU vs. Clang's deduplicated floor, peak RSS, and
   clean `-O2` LOC/CPU-s as regression checks in CI/tests.
