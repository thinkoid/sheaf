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

xf_exe = executable(
    'xf',
    files('src/driver/main.cc'),
    cpp_args: xf_cpp_args,
    dependencies: [xf_support_dep],
)

subdir('tests')
