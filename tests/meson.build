test_arena_slab = executable(
    'test_arena_slab',
    files('test_arena_slab.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_support_dep],
)
test('arena_and_slab', test_arena_slab)

test_interner = executable(
    'test_interner',
    files('test_interner.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_support_dep],
)
test('interner', test_interner)

test_containers_undo = executable(
    'test_containers_undo',
    files('test_containers_undo.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_support_dep],
)
test('containers_and_undo_log', test_containers_undo)

test_diag = executable(
    'test_diag',
    files('test_diag.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_support_dep],
)
test('source_map_and_diag', test_diag)

test_lexer = executable(
    'test_lexer',
    files('test_lexer.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_lex_dep],
)
test('lexer', test_lexer)

test_pp = executable(
    'test_pp',
    files('test_pp.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_lex_dep],
)
test('preprocessor_and_xfi', test_pp)

test_sema = executable(
    'test_sema',
    files('test_sema.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_front_dep],
)
test('parser_and_c_sema', test_sema)

test_ir = executable(
    'test_ir',
    files('test_ir.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_backend_dep],
)
test('ir_verify_text_and_abi', test_ir)

test_opt = executable(
    'test_opt',
    files('test_opt.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_ir_dep],
)
test('ir_ssa_opt_pipeline', test_opt)

test_native_backend = executable(
    'test_native_backend',
    files('test_native_backend.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_backend_dep],
)
test('native_backend_and_elf', test_native_backend)

test_cxx = executable(
    'test_cxx',
    files('test_cxx.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_backend_dep],
)
test('cxx_core_sema_and_mangle', test_cxx)

test_templates = executable(
    'test_templates',
    files('test_templates.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_backend_dep],
)
test('templates_concepts_cxx23', test_templates)

bench_support = executable(
    'bench_support',
    files('bench_support.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_support_dep],
)
test('bench_support_smoke', bench_support, args: ['--smoke'])

bench_lex = executable(
    'bench_lex',
    files('bench_lex.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_lex_dep],
)
test('bench_lex_smoke', bench_lex, args: ['--smoke'])

python3 = find_program('python3')
test(
    'diff_harness_self_test',
    python3,
    args: [files('test_diff_harness.py'), '--xf', xf_exe.full_path()],
    depends: [xf_exe],
)

test(
    'pp_diff_vs_clang',
    python3,
    args: [files('test_pp_diff.py'), '--xf', xf_exe.full_path(), '--xf-img', xf_img_exe.full_path()],
    depends: [xf_exe, xf_img_exe],
)

test(
    'c_corpus_and_sys_headers',
    python3,
    args: [files('test_c_corpus.py'), '--xf', xf_exe.full_path()],
    depends: [xf_exe],
)

test(
    'abi_and_codegen_diff',
    python3,
    args: [files('test_abi_diff.py'), '--xf', xf_exe.full_path()],
    depends: [xf_exe],
)

test(
    'cxx_abi_and_eh_diff',
    python3,
    args: [files('test_cxx_abi_diff.py'), '--xf', xf_exe.full_path()],
    depends: [xf_exe],
)

test(
    'templates_and_cxx23_diff',
    python3,
    args: [files('test_templates_diff.py'), '--xf', xf_exe.full_path()],
    depends: [xf_exe],
)

test(
    'cxx23_conformance_and_abi_diff',
    python3,
    args: [files('test_cxx23_conformance_diff.py'), '--xf', xf_exe.full_path()],
    depends: [xf_exe],
)

test(
    'host_stdlib_and_xfi_overlay',
    python3,
    args: [files('test_stdlib_and_xfi.py'), '--xf', xf_exe.full_path(), '--xf-img', xf_img_exe.full_path()],
    depends: [xf_exe, xf_img_exe],
)

test(
    'native_backend_vs_llvm_oracle',
    python3,
    args: [files('test_native_diff.py'), '--xf', xf_exe.full_path()],
    depends: [xf_exe],
)

test(
    'phase7_sharing_and_selfhost',
    python3,
    args: [
        files('test_phase7_sharing_and_selfhost.py'),
        '--xf', xf_exe.full_path(),
        '--xf-img', xf_img_exe.full_path(),
        '--src-root', meson.project_source_root(),
    ],
    depends: [xf_exe, xf_img_exe],
)
