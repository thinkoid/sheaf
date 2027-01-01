project(
    'sheaf',
    'cpp',
    version: '0.0.1',
    default_options: [
        'cpp_std=c++23',
        'warning_level=3',
        'werror=false',
        'buildtype=debugoptimized',
    ],
)

cpp = meson.get_compiler('cpp')
threads_dep = dependency('threads')

xf_cpp_args = [
    '-Wno-unused-parameter',
]

if get_option('verify_memo')
    xf_cpp_args += ['-DXF_VERIFY_MEMO=1']
endif

xf_inc = include_directories('include')

xf_support_sources = files(
    'src/support/arena.cc',
    'src/support/slab.cc',
    'src/support/interner.cc',
    'src/support/source_map.cc',
    'src/support/diag.cc',
)

libxf_support = static_library(
    'xf_support',
    xf_support_sources,
    include_directories: xf_inc,
    cpp_args: xf_cpp_args,
    dependencies: [threads_dep],
)

xf_support_dep = declare_dependency(
    link_with: libxf_support,
    include_directories: xf_inc,
    dependencies: [threads_dep],
)

xf_lex_sources = files(
    'src/lex/token.cc',
    'src/lex/lexer.cc',
    'src/lex/token_image.cc',
    'src/lex/pp.cc',
)

libxf_lex = static_library(
    'xf_lex',
    xf_lex_sources,
    include_directories: xf_inc,
    cpp_args: xf_cpp_args,
    dependencies: [xf_support_dep],
)

xf_lex_dep = declare_dependency(
    link_with: libxf_lex,
    include_directories: xf_inc,
    dependencies: [xf_support_dep],
)

xf_front_sources = files(
    'src/front/type.cc',
    'src/front/builtins.cc',
    'src/front/mangle.cc',
    'src/front/constexpr.cc',
    'src/front/sema.cc',
    'src/front/cxx_sema.cc',
    'src/front/parser.cc',
    'src/front/cxx_parser.cc',
    'src/front/template.cc',
    'src/front/sema_snapshot.cc',
)

libxf_front = static_library(
    'xf_front',
    xf_front_sources,
    include_directories: xf_inc,
    cpp_args: xf_cpp_args,
    dependencies: [xf_lex_dep],
)

xf_front_dep = declare_dependency(
    link_with: libxf_front,
    include_directories: xf_inc,
    dependencies: [xf_lex_dep],
)

xf_ir_sources = files(
    'src/ir/abi.cc',
    'src/ir/verify.cc',
    'src/ir/text.cc',
    'src/ir/opt.cc',
    'src/ir/odr_cache.cc',
    'src/ir/lower.cc',
    'src/ir/lower_cxx.cc',
)

libxf_ir = static_library(
    'xf_ir',
    xf_ir_sources,
    include_directories: xf_inc,
    cpp_args: xf_cpp_args,
    dependencies: [xf_front_dep],
)

xf_ir_dep = declare_dependency(
    link_with: libxf_ir,
    include_directories: xf_inc,
    dependencies: [xf_front_dep],
)

xf_backend_sources = files(
    'src/backend/llvm_emit.cc',
    'src/backend/regalloc.cc',
    'src/backend/a64_codegen.cc',
    'src/backend/x64_codegen.cc',
    'src/backend/elf_emit.cc',
    'src/backend/native.cc',
)

libxf_backend = static_library(
    'xf_backend',
    xf_backend_sources,
    include_directories: xf_inc,
    cpp_args: xf_cpp_args,
    dependencies: [xf_ir_dep],
)

xf_backend_dep = declare_dependency(
    link_with: libxf_backend,
    include_directories: xf_inc,
    dependencies: [xf_ir_dep],
)

xf_exe = executable(
    'xf',
    files('src/driver/main.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_backend_dep],
)

xf_img_exe = executable(
    'xf-img',
    files('src/tools/xf_img.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_lex_dep],
)

subdir('tests')
