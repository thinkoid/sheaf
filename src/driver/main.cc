#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

#include "xf/backend/llvm_emit.hh"
#include "xf/backend/native.hh"
#include "xf/front/parser.hh"
#include "xf/front/sema.hh"
#include "xf/ir/ir.hh"
#include "xf/ir/lower.hh"
#include "xf/ir/odr_cache.hh"
#include "xf/lex/pp.hh"
#include "xf/lex/token_image.hh"
#include "xf/support/diag.hh"
#include "xf/support/hash.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"
#include "xf/support/undo_log.hh"

namespace {

namespace fs = std::filesystem;

enum class driver_mode_t {
    link,
    compile_obj,
    compile_asm,
    emit_llvm,
    emit_xir,
    syntax_only,
    preprocess,
};

void print_usage(std::ostream& out) {
    out << "usage: xf [options] <inputs...>\n"
        << "  -E                    preprocess only\n"
        << "  -P                    omit line markers in -E output\n"
        << "  -fsyntax-only         parse and type-check without codegen\n"
        << "  --emit-xir            emit textual xf::ir (.xir)\n"
        << "  --emit-llvm           emit LLVM IR (.ll)\n"
        << "  -S                    emit target assembly (.s)\n"
        << "  -c                    compile to relocatable object (.o)\n"
        << "  -O0|-O1|-O2|-O3|-Os   optimization level (default -O0)\n"
        << "  --backend=<name>      backend: native (default -O0..-O2) or llvm (-O3/oracle)\n"
        << "  --target=<arch>       target architecture (aarch64, x86_64)\n"
        << "  --ast-stats           print AST/Sema arena memory stats\n"
        << "  --pp-stats            print preprocessor / .xfi image stats\n"
        << "  --odr-stats           print cross-TU ODR cache stats\n"
        << "  --no-odr-cache        disable cross-TU ODR instantiation cache\n"
        << "  --time-phases         print per-phase wall and user CPU timings\n"
        << "  -j <N>                worker threads for multi-TU batch mode (0=auto)\n"
        << "  --out-dir <dir>       output directory for multi-TU non-link mode\n"
        << "  -stdlib=<lib>         select C++ stdlib (libc++, libstdc++)\n"
        << "  -I<dir>               add include search directory\n"
        << "  -isystem <dir>        add system include search directory\n"
        << "  -D<name>[=val]        define object-like macro\n"
        << "  -U<name>              undefine macro\n"
        << "  -std=<std>            select C or C++ language mode\n"
        << "  -fsigned-char         treat plain char as signed\n"
        << "  -funsigned-char       treat plain char as unsigned\n"
        << "  -nostdinc             do not add default system include search paths\n"
        << "  --image <file.xfi>    attach pre-tokenized header overlay image\n"
        << "  -L<dir> / -l<lib>     linker search path / library\n"
        << "  -Wl,<arg>             pass option to linker\n"
        << "  -fuse-ld=<linker>     select linker (default mold, fallback lld)\n"
        << "  -o <file>             write output to file\n"
        << "  --version             print compiler version\n"
        << "  --help                print this help message\n";
}

bool is_object_or_archive(std::string_view path) {
    return path.ends_with(".o") || path.ends_with(".obj") || path.ends_with(".a")
        || path.ends_with(".so") || path.find(".so.") != std::string_view::npos;
}

bool is_cpp_source_ext(std::string_view path) {
    return path.ends_with(".cc") || path.ends_with(".cpp") || path.ends_with(".cxx")
        || path.ends_with(".C") || path.ends_with(".hh") || path.ends_with(".hpp")
        || path.ends_with(".hxx");
}

bool find_executable_in_path(std::string_view name) {
    const char* path_env = std::getenv("PATH");
    if (path_env == nullptr)
        return false;

    std::string_view p(path_env);
    while (!p.empty()) {
        std::size_t      colon = p.find(':');
        std::string_view dir   = colon == std::string_view::npos ? p : p.substr(0u, colon);
        if (!dir.empty()) {
            fs::path cand = fs::path(dir) / name;
            if (::access(cand.c_str(), X_OK) == 0)
                return true;
        }
        if (colon == std::string_view::npos)
            break;
        p.remove_prefix(colon + 1u);
    }

    return false;
}

std::string find_clang_resource_include() {
    std::error_code ec;
    const char*     roots[] = {"/usr/lib/clang", "/usr/lib64/clang", "/usr/local/lib/clang"};
    std::string     best;

    for (const char* root : roots) {
        if (!fs::is_directory(root, ec))
            continue;
        for (const auto& entry : fs::directory_iterator(root, ec)) {
            if (!entry.is_directory(ec))
                continue;
            fs::path inc = entry.path() / "include";
            if (fs::is_regular_file(inc / "stddef.h", ec)) {
                std::string s = inc.string();
                if (s > best)
                    best = std::move(s);
            }
        }
    }

    return best;
}

int run_subprocess(const std::vector<std::string>& argv) {
    if (argv.empty())
        return 1;

    std::vector<char*> c_argv;
    c_argv.reserve(argv.size() + 1u);
    for (const std::string& s : argv)
        c_argv.push_back(const_cast<char*>(s.c_str()));
    c_argv.push_back(nullptr);

    pid_t pid = ::fork();
    if (pid < 0)
        return 1;

    if (pid == 0) {
        ::execvp(c_argv[0], c_argv.data());
        ::_exit(127);
    }

    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR)
            return 1;
    }

    if (WIFEXITED(status))
        return WEXITSTATUS(status);

    return 1;
}

bool write_text_file(const std::string& path, std::string_view text, xf::diag_engine_t& diag) {
    if (path.empty() || path == "-") {
        std::cout.write(text.data(), static_cast<std::streamsize>(text.size()));
        return static_cast<bool>(std::cout);
    }

    std::ofstream out(path, std::ios::out | std::ios::binary | std::ios::trunc);
    if (!out) {
        diag.error(xf::span_t{}, "cannot open output file '" + path + "'");
        return false;
    }
    out.write(text.data(), static_cast<std::streamsize>(text.size()));
    if (!out) {
        diag.error(xf::span_t{}, "failed writing '" + path + "'");
        return false;
    }

    return true;
}

bool write_binary_file(const std::string& path, const std::vector<xf::u8>& bytes, xf::diag_engine_t& diag) {
    std::ofstream out(path, std::ios::out | std::ios::binary | std::ios::trunc);
    if (!out) {
        diag.error(xf::span_t{}, "cannot open output file '" + path + "'");
        return false;
    }
    if (!bytes.empty()) {
        out.write(reinterpret_cast<const char*>(bytes.data()), static_cast<std::streamsize>(bytes.size()));
        if (!out) {
            diag.error(xf::span_t{}, "failed writing '" + path + "'");
            return false;
        }
    }

    return true;
}

struct temp_dir_t {
    fs::path path;

    temp_dir_t() = default;
    ~temp_dir_t() {
        if (!path.empty()) {
            std::error_code ec;
            fs::remove_all(path, ec);
        }
    }

    temp_dir_t(const temp_dir_t&)            = delete;
    temp_dir_t& operator=(const temp_dir_t&) = delete;

    bool create(xf::diag_engine_t& diag) {
        const char* base = std::getenv("TMPDIR");
        std::string tmpl = std::string(base != nullptr && *base != '\0' ? base : "/tmp") + "/xf-XXXXXX";
        std::vector<char> buf(tmpl.begin(), tmpl.end());
        buf.push_back('\0');
        char* res = ::mkdtemp(buf.data());
        if (res == nullptr) {
            diag.error(xf::span_t{}, "failed to create temporary directory");
            return false;
        }
        path = res;

        return true;
    }
};

std::optional<xf::ir::target_spec_t> parse_target_spec(std::string_view spec) {
    if (spec == "aarch64" || spec.starts_with("aarch64-") || spec.starts_with("arm64"))
        return xf::ir::target_spec_t{xf::ir::arch_t::aarch64};
    if (spec == "x86_64" || spec == "amd64" || spec.starts_with("x86_64-"))
        return xf::ir::target_spec_t{xf::ir::arch_t::x86_64};

    return std::nullopt;
}

xf::u64 rusage_user_ns(int who) noexcept {
    struct rusage ru {};
    if (::getrusage(who, &ru) != 0)
        return 0u;

    return static_cast<xf::u64>(ru.ru_utime.tv_sec) * 1'000'000'000ull
         + static_cast<xf::u64>(ru.ru_utime.tv_usec) * 1'000ull;
}

struct phase_timer_t {
    using clock_t = std::chrono::steady_clock;

    bool                enabled = false;
    clock_t::time_point wall_t0 {};
    xf::u64             user_t0 = 0u;

    void start(int who = RUSAGE_SELF) noexcept {
        if (!enabled)
            return;
        wall_t0 = clock_t::now();
        user_t0 = rusage_user_ns(who);
    }

    void stop(xf::u64& wall_ns, xf::u64& user_ns, int who = RUSAGE_SELF) noexcept {
        if (!enabled)
            return;
        auto    t1 = clock_t::now();
        xf::u64 u1 = rusage_user_ns(who);
        wall_ns    = static_cast<xf::u64>(
            std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - wall_t0).count());
        user_ns    = u1 >= user_t0 ? (u1 - user_t0) : 0u;
    }
};

void print_phase_line(std::ostream& out, const char* name, xf::u64 wall_ns, xf::u64 user_ns) {
    char buf[128];
    int  n = std::snprintf(buf, sizeof(buf), "  %-10s: %8.2f ms wall %8.2f ms user\n",
                           name,
                           static_cast<double>(wall_ns) / 1e6,
                           static_cast<double>(user_ns) / 1e6);
    if (n > 0)
        out.write(buf, n);
}

std::string default_output_in(std::string_view input, std::string_view ext, const std::string& out_dir) {
    fs::path p(input);
    p.replace_extension(ext);
    if (!out_dir.empty())
        return (fs::path(out_dir) / p.filename()).string();

    return p.filename().string();
}

bool odr_probe_contains(void* ctx, xf::u64 def_hash, std::string_view canonical_sym,
                        xf::u64 lookup_digest, xf::u64 dialect_flags) {
    return static_cast<xf::ir::odr_cache_t*>(ctx)->contains(def_hash, canonical_sym, lookup_digest, dialect_flags);
}

void odr_probe_on_skip(void* ctx) {
    static_cast<xf::ir::odr_cache_t*>(ctx)->record_sema_skip();
}

} // namespace

int main(int argc, char** argv) {
    xf::source_map_t  sm;
    xf::diag_engine_t diag(sm, &std::cerr);

    driver_mode_t            mode             = driver_mode_t::link;
    bool                     print_ast_stats  = false;
    bool                     print_pp_stats   = false;
    bool                     print_odr_stats  = false;
    bool                     no_odr_cache     = false;
    bool                     time_phases      = false;
    bool                     no_stdinc        = false;
    bool                     std_explicit     = false;
    bool                     explicit_cpp     = false;
    xf::u32                  cpp_std_ver      = 202302u;
    xf::u32                  jobs             = 0u;
    std::string              stdlib_choice    = "libc++";
    bool                     char_explicit    = false;
    bool                     char_is_signed   = false;
    bool                     opt_pic          = false;
    bool                     emit_debug_info  = false;
    std::string              opt_level        = "-O0";
    std::string              backend_choice;
    std::string              linker_choice;
    xf::ir::target_spec_t    target;
    std::string              output_path;
    std::string              out_dir;
    std::string              image_path;
    std::vector<std::string> raw_defines;
    std::vector<std::string> inputs;
    std::vector<std::string> link_args;
    xf::pp_config_t          base_pp_cfg;

    for (int i = 1; i < argc; ++i) {
        std::string_view arg(argv[i]);

        if (arg == "--version") {
            std::cout << "xf (sheaf) 0.0.1\n";
            return 0;
        }
        if (arg == "--help" || arg == "-h") {
            print_usage(std::cout);
            return 0;
        }
        if (arg == "-E") {
            mode = driver_mode_t::preprocess;
            continue;
        }
        if (arg == "-fsyntax-only") {
            mode = driver_mode_t::syntax_only;
            continue;
        }
        if (arg == "--emit-xir") {
            mode = driver_mode_t::emit_xir;
            continue;
        }
        if (arg == "--emit-llvm") {
            mode = driver_mode_t::emit_llvm;
            continue;
        }
        if (arg == "-S") {
            mode = driver_mode_t::compile_asm;
            continue;
        }
        if (arg == "-c") {
            mode = driver_mode_t::compile_obj;
            continue;
        }
        if (arg == "--ast-stats") {
            print_ast_stats = true;
            continue;
        }
        if (arg == "--pp-stats") {
            print_pp_stats = true;
            continue;
        }
        if (arg == "--odr-stats") {
            print_odr_stats = true;
            continue;
        }
        if (arg == "--no-odr-cache") {
            no_odr_cache = true;
            continue;
        }
        if (arg == "--time-phases") {
            time_phases = true;
            continue;
        }
        if (arg == "-j" && i + 1 < argc) {
            jobs = static_cast<xf::u32>(std::strtoul(argv[++i], nullptr, 10));
            continue;
        }
        if (arg.starts_with("-j") && arg.size() > 2u) {
            jobs = static_cast<xf::u32>(std::strtoul(std::string(arg.substr(2u)).c_str(), nullptr, 10));
            continue;
        }
        if (arg == "--out-dir" && i + 1 < argc) {
            out_dir = argv[++i];
            continue;
        }
        if (arg.starts_with("--out-dir=")) {
            out_dir = std::string(arg.substr(10u));
            continue;
        }
        if (arg.starts_with("-stdlib=")) {
            stdlib_choice = std::string(arg.substr(8u));
            continue;
        }
        if (arg == "-P" || arg == "-pipe" || arg == "-w" || arg == "-pedantic"
            || arg == "-MD" || arg == "-MMD" || arg == "-MP") {
            continue;
        }
        if (arg == "-MT" || arg == "-MF") {
            if (i + 1 < argc)
                ++i;
            continue;
        }
        if (arg == "-g" || arg.starts_with("-g")) {
            emit_debug_info = true;
            continue;
        }
        if (arg.starts_with("--backend=")) {
            backend_choice = std::string(arg.substr(10u));
            if (backend_choice != "native" && backend_choice != "llvm") {
                diag.error(xf::span_t{}, "unsupported backend: " + backend_choice);
                return 1;
            }
            continue;
        }
        if (arg == "--backend" && i + 1 < argc) {
            backend_choice = argv[++i];
            if (backend_choice != "native" && backend_choice != "llvm") {
                diag.error(xf::span_t{}, "unsupported backend: " + backend_choice);
                return 1;
            }
            continue;
        }
        if (arg == "-fPIC" || arg == "-fpic") {
            opt_pic = true;
            continue;
        }
        if (arg == "-O0" || arg == "-O1" || arg == "-O2" || arg == "-O3"
            || arg == "-Os" || arg == "-Oz" || arg == "-Og") {
            opt_level = std::string(arg);
            continue;
        }
        if (arg == "-O") {
            opt_level = "-O2";
            continue;
        }
        if (arg == "-fsigned-char") {
            char_explicit  = true;
            char_is_signed = true;
            continue;
        }
        if (arg == "-funsigned-char") {
            char_explicit  = true;
            char_is_signed = false;
            continue;
        }
        if (arg == "-nostdinc") {
            no_stdinc = true;
            continue;
        }
        if (arg.starts_with("--target=")) {
            auto parsed = parse_target_spec(arg.substr(9u));
            if (!parsed) {
                diag.error(xf::span_t{}, "unsupported target: " + std::string(arg.substr(9u)));
                return 1;
            }
            target = *parsed;
            continue;
        }
        if ((arg == "-target" || arg == "--target") && i + 1 < argc) {
            std::string_view spec(argv[++i]);
            auto             parsed = parse_target_spec(spec);
            if (!parsed) {
                diag.error(xf::span_t{}, "unsupported target: " + std::string(spec));
                return 1;
            }
            target = *parsed;
            continue;
        }
        if (arg == "-I" && i + 1 < argc) {
            base_pp_cfg.include_dirs.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-I") && arg.size() > 2u) {
            base_pp_cfg.include_dirs.emplace_back(arg.substr(2u));
            continue;
        }
        if (arg == "-isystem" && i + 1 < argc) {
            base_pp_cfg.system_dirs.emplace_back(argv[++i]);
            continue;
        }
        if (arg == "-D" && i + 1 < argc) {
            raw_defines.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-D") && arg.size() > 2u) {
            raw_defines.emplace_back(arg.substr(2u));
            continue;
        }
        if (arg == "-U" && i + 1 < argc) {
            base_pp_cfg.undefs.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-U") && arg.size() > 2u) {
            base_pp_cfg.undefs.emplace_back(arg.substr(2u));
            continue;
        }
        if (arg.starts_with("-std=")) {
            std::string_view s = arg.substr(5u);
            std_explicit       = true;
            explicit_cpp       = s.find("++") != std::string_view::npos;
            if (s.find("17") != std::string_view::npos)
                cpp_std_ver = 201703u;
            else if (s.find("20") != std::string_view::npos)
                cpp_std_ver = 202002u;
            else
                cpp_std_ver = 202302u;
            continue;
        }
        if (arg == "--image" && i + 1 < argc) {
            image_path = argv[++i];
            continue;
        }
        if (arg == "-o" && i + 1 < argc) {
            output_path = argv[++i];
            continue;
        }
        if (arg == "-L" && i + 1 < argc) {
            link_args.emplace_back("-L");
            link_args.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-L") && arg.size() > 2u) {
            link_args.emplace_back(arg);
            continue;
        }
        if (arg == "-l" && i + 1 < argc) {
            link_args.emplace_back("-l");
            link_args.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-l") && arg.size() > 2u) {
            link_args.emplace_back(arg);
            continue;
        }
        if (arg.starts_with("-Wl,") || arg == "-pthread" || arg == "-shared"
            || arg == "-static" || arg == "-rdynamic" || arg == "-s") {
            link_args.emplace_back(arg);
            continue;
        }
        if (arg.starts_with("-fuse-ld=")) {
            linker_choice = std::string(arg.substr(9u));
            continue;
        }
        if (arg.starts_with("-W") || arg.starts_with("-f") || arg.starts_with("-m")) {
            // Accept common warning/codegen flags cleanly for build-system compatibility.
            continue;
        }
        if (!arg.empty() && arg[0] != '-') {
            inputs.emplace_back(arg);
            continue;
        }

        diag.error(xf::span_t{}, "unknown option: " + std::string(arg));
        return 1;
    }

    if (inputs.empty()) {
        print_usage(std::cout);
        return 0;
    }

    if (!char_explicit)
        char_is_signed = (target.arch != xf::ir::arch_t::aarch64);

    if (!no_stdinc) {
        std::string clang_inc = find_clang_resource_include();
        if (!clang_inc.empty())
            base_pp_cfg.system_dirs.push_back(std::move(clang_inc));
        base_pp_cfg.system_dirs.emplace_back("/usr/local/include");
        base_pp_cfg.system_dirs.emplace_back("/usr/include");
    }

    xf::token_image_file_t img_file;
    bool                   has_image = false;
    if (!image_path.empty()) {
        auto opened = xf::token_image_file_t::open(image_path);
        if (!opened.has_value()) {
            diag.error(xf::span_t{}, opened.error());
            return 1;
        }
        img_file  = std::move(*opened);
        has_image = true;
    }

    if (mode != driver_mode_t::link && !output_path.empty() && inputs.size() > 1u) {
        diag.error(xf::span_t{}, "cannot specify -o with multiple input files in non-link mode");
        return 1;
    }

    if (!out_dir.empty()) {
        std::error_code ec;
        fs::create_directories(out_dir, ec);
    }

    struct src_job_t {
        std::size_t input_idx = 0u;
        std::size_t obj_idx   = 0u;
        std::string path;
    };

    std::vector<src_job_t>   src_jobs;
    std::vector<std::string> link_objects(inputs.size());
    bool                     any_cpp = (std_explicit && explicit_cpp);

    for (std::size_t idx = 0u; idx < inputs.size(); ++idx) {
        if (is_object_or_archive(inputs[idx])) {
            if (mode == driver_mode_t::link)
                link_objects[idx] = inputs[idx];
            continue;
        }
        if (std_explicit ? explicit_cpp : is_cpp_source_ext(inputs[idx]))
            any_cpp = true;
        src_jobs.push_back(src_job_t{idx, src_jobs.size(), inputs[idx]});
    }

    const bool use_native_backend =
        backend_choice.empty()
            ? (opt_level == "-O0" || opt_level == "-O1" || opt_level == "-O2" || opt_level == "-Og")
            : (backend_choice == "native");
    const xf::u32 opt_num =
        (opt_level == "-O0") ? 0u : ((opt_level == "-O1" || opt_level == "-Og") ? 1u : 2u);

    temp_dir_t tmp;
    bool       need_tmp = (mode == driver_mode_t::link
                           || (!use_native_backend
                               && (mode == driver_mode_t::compile_asm || mode == driver_mode_t::compile_obj)));
    if (need_tmp && !src_jobs.empty() && !tmp.create(diag))
        return 1;

    // Precompute batch-wide dialect & CLI preprocessor digest for content-addressed ODR sharing.
    xf::u64 base_dialect_flags = xf::hash_u64(
        static_cast<xf::u64>(target.arch)
        ^ (static_cast<xf::u64>(char_is_signed ? 1u : 0u) << 8)
        ^ (static_cast<xf::u64>(cpp_std_ver) << 16)
        ^ xf::hash_str(stdlib_choice));
    xf::u64 base_cli_digest = xf::hash_u64(has_image ? img_file.stdlib_hash() : 0x243f6a8885a308d3ULL);
    for (const std::string& d : raw_defines)
        base_cli_digest = xf::hash_u64(base_cli_digest ^ xf::hash_str(d));
    for (const std::string& u : base_pp_cfg.undefs)
        base_cli_digest = xf::hash_u64(base_cli_digest ^ xf::hash_str(u) ^ 0x101u);
    for (const std::string& id : base_pp_cfg.include_dirs)
        base_cli_digest = xf::hash_u64(base_cli_digest ^ xf::hash_str(id) ^ 0x202u);

    xf::ir::odr_cache_t shared_odr_cache;
    bool                use_odr_cache = (!no_odr_cache && src_jobs.size() > 1u
                                         && mode != driver_mode_t::preprocess);

    xf::u32 effective_jobs = 1u;
    if (src_jobs.size() > 1u && mode != driver_mode_t::preprocess) {
        if (jobs == 0u) {
            unsigned hc    = std::thread::hardware_concurrency();
            effective_jobs = std::min<xf::u32>(static_cast<xf::u32>(src_jobs.size()), hc > 0u ? hc : 1u);
        } else {
            effective_jobs = std::min<xf::u32>(static_cast<xf::u32>(src_jobs.size()), std::max<xf::u32>(1u, jobs));
        }
    }

    struct tu_outcome_t {
        int         rc = 0;
        std::string stdout_text;
        std::string stderr_text;
        std::string link_obj;
        xf::u64     lex_wall_ns    = 0u;
        xf::u64     lex_user_ns    = 0u;
        xf::u64     parse_wall_ns  = 0u;
        xf::u64     parse_user_ns  = 0u;
        xf::u64     lower_wall_ns  = 0u;
        xf::u64     lower_user_ns  = 0u;
        xf::u64     verify_wall_ns = 0u;
        xf::u64     verify_user_ns = 0u;
        xf::u64     emit_wall_ns   = 0u;
        xf::u64     emit_user_ns   = 0u;
        xf::u64     back_wall_ns   = 0u;
        xf::u64     back_user_ns   = 0u;
        std::size_t ir_funcs       = 0u;
        std::size_t ir_func_defs   = 0u;
        std::size_t ir_globals     = 0u;
        std::size_t ir_global_defs = 0u;
        std::size_t ll_bytes       = 0u;
    };

    std::vector<tu_outcome_t> outcomes(src_jobs.size());
    const int                 self_rusage_who = (effective_jobs > 1u) ? RUSAGE_THREAD : RUSAGE_SELF;

    auto batch_t0      = std::chrono::steady_clock::now();
    xf::u64 batch_u0   = rusage_user_ns(RUSAGE_SELF);
    xf::u64 batch_cu0  = rusage_user_ns(RUSAGE_CHILDREN);

    auto compile_one = [&](std::size_t job_i) {
        const src_job_t&   job        = src_jobs[job_i];
        const std::string& input_path = job.path;
        tu_outcome_t&      out_res    = outcomes[job_i];

        std::ostringstream out_buf;
        std::ostringstream err_buf;
        std::ostream*      diag_stream = (effective_jobs > 1u) ? static_cast<std::ostream*>(&err_buf)
                                                               : static_cast<std::ostream*>(&std::cerr);
        std::ostream*      stat_stream = (effective_jobs > 1u) ? static_cast<std::ostream*>(&out_buf)
                                                               : static_cast<std::ostream*>(&std::cout);

        phase_timer_t          pt{time_phases};
        xf::u64                lex_wall_ns    = 0u;
        xf::u64                lex_user_ns    = 0u;
        xf::u64                parse_wall_ns  = 0u;
        xf::u64                parse_user_ns  = 0u;
        xf::u64                emit_wall_ns   = 0u;
        xf::u64                emit_user_ns   = 0u;
        xf::u64                back_wall_ns   = 0u;
        xf::u64                back_user_ns   = 0u;
        xf::ir::lower_timing_t lower_timing {};
        std::size_t            ir_funcs       = 0u;
        std::size_t            ir_func_defs   = 0u;
        std::size_t            ir_globals     = 0u;
        std::size_t            ir_global_defs = 0u;
        std::size_t            ll_bytes       = 0u;
        bool                   ran_parse      = false;
        bool                   ran_lower      = false;
        bool                   ran_emit       = false;
        bool                   ran_backend    = false;

        auto dump_phases = [&]() {
            out_res.lex_wall_ns    = lex_wall_ns;
            out_res.lex_user_ns    = lex_user_ns;
            out_res.parse_wall_ns  = parse_wall_ns;
            out_res.parse_user_ns  = parse_user_ns;
            out_res.lower_wall_ns  = lower_timing.lower_wall_ns;
            out_res.lower_user_ns  = lower_timing.lower_user_ns;
            out_res.verify_wall_ns = lower_timing.verify_wall_ns;
            out_res.verify_user_ns = lower_timing.verify_user_ns;
            out_res.emit_wall_ns   = emit_wall_ns;
            out_res.emit_user_ns   = emit_user_ns;
            out_res.back_wall_ns   = back_wall_ns;
            out_res.back_user_ns   = back_user_ns;
            out_res.ir_funcs       = ir_funcs;
            out_res.ir_func_defs   = ir_func_defs;
            out_res.ir_globals     = ir_globals;
            out_res.ir_global_defs = ir_global_defs;
            out_res.ll_bytes       = ll_bytes;

            if (!time_phases)
                return;
            xf::u64 tot_wall = lex_wall_ns + parse_wall_ns + lower_timing.lower_wall_ns
                             + lower_timing.verify_wall_ns + emit_wall_ns + back_wall_ns;
            xf::u64 tot_user = lex_user_ns + parse_user_ns + lower_timing.lower_user_ns
                             + lower_timing.verify_user_ns + emit_user_ns + back_user_ns;
            (*diag_stream) << "[time-phases] " << input_path << '\n';
            print_phase_line(*diag_stream, "lex+pp", lex_wall_ns, lex_user_ns);
            if (ran_parse)
                print_phase_line(*diag_stream, "parse+sema", parse_wall_ns, parse_user_ns);
            if (ran_lower) {
                print_phase_line(*diag_stream, "ir_lower", lower_timing.lower_wall_ns, lower_timing.lower_user_ns);
                print_phase_line(*diag_stream, "ir_verify", lower_timing.verify_wall_ns, lower_timing.verify_user_ns);
            }
            if (ran_emit)
                print_phase_line(*diag_stream, "ir_emit", emit_wall_ns, emit_user_ns);
            if (ran_backend)
                print_phase_line(*diag_stream, "backend", back_wall_ns, back_user_ns);
            print_phase_line(*diag_stream, "total", tot_wall, tot_user);
            if (ran_lower) {
                char buf[160];
                int  n = std::snprintf(buf, sizeof(buf),
                                       "  ir_stats  : funcs=%zu (defs=%zu) globals=%zu (defs=%zu) ll_bytes=%zu\n",
                                       ir_funcs, ir_func_defs, ir_globals, ir_global_defs, ll_bytes);
                if (n > 0)
                    diag_stream->write(buf, n);
            }
        };

        auto finish = [&](int rc) {
            out_res.rc          = rc;
            out_res.stdout_text = out_buf.str();
            out_res.stderr_text = err_buf.str();
        };

        xf::source_map_t  tu_sm;
        xf::diag_engine_t tu_diag(tu_sm, diag_stream);
        xf::interner_t    interner;
        xf::pp_config_t   pp_cfg = base_pp_cfg;

        pp_cfg.cpp_mode    = std_explicit ? explicit_cpp : is_cpp_source_ext(input_path);
        pp_cfg.cpp_std_ver = cpp_std_ver;
        if (pp_cfg.cpp_mode) {
            if (!no_stdinc) {
                std::error_code          ec;
                std::vector<std::string> cxx_sys;
                if (stdlib_choice == "libc++" && fs::is_directory("/usr/include/c++/v1", ec)) {
                    cxx_sys.emplace_back("/usr/include/c++/v1");
                } else if (fs::is_directory("/usr/include/c++", ec)) {
                    std::string best_ver;
                    for (const auto& entry : fs::directory_iterator("/usr/include/c++", ec)) {
                        if (!entry.is_directory(ec))
                            continue;
                        std::string fn = entry.path().filename().string();
                        if (!fn.empty() && fn[0] >= '0' && fn[0] <= '9' && fn > best_ver)
                            best_ver = fn;
                    }
                    if (!best_ver.empty()) {
                        std::string base = "/usr/include/c++/" + best_ver;
                        cxx_sys.push_back(base);
                        for (const auto& sub : fs::directory_iterator(base, ec)) {
                            std::error_code sub_ec;
                            if (sub.is_directory(sub_ec)
                                && fs::is_regular_file(sub.path() / "bits" / "c++config.h", sub_ec)) {
                                cxx_sys.push_back(sub.path().string());
                                break;
                            }
                        }
                        cxx_sys.push_back(base + "/backward");
                    }
                }
                if (!cxx_sys.empty()) {
                    cxx_sys.insert(cxx_sys.end(), pp_cfg.system_dirs.begin(), pp_cfg.system_dirs.end());
                    pp_cfg.system_dirs = std::move(cxx_sys);
                }
            }
        }
        if (has_image) {
            bool img_is_cpp = (img_file.dialect_flags() & xf::xfi_df_cpp) != 0u;
            if (img_is_cpp == pp_cfg.cpp_mode) {
                interner.attach_base(img_file.interner_base());
                pp_cfg.header_image = &img_file;
                if (pp_cfg.cpp_mode)
                    pp_cfg.expected_image_flags = xf::xfi_df_cpp;
            }
        }

        pt.start(self_rusage_who);
        auto loaded = tu_sm.load_file(input_path);
        if (!loaded.has_value()) {
            tu_diag.error(xf::span_t{}, loaded.error());
            finish(1);
            return;
        }

        bool               tu_is_cpp = pp_cfg.cpp_mode;
        xf::preprocessor_t pp(tu_sm, interner, tu_diag, std::move(pp_cfg));
        for (const std::string& spec : raw_defines)
            pp.define_from_cli(spec);

        std::vector<xf::token_t> toks = pp.preprocess_file(*loaded);
        pt.stop(lex_wall_ns, lex_user_ns, self_rusage_who);
        if (print_pp_stats) {
            (*stat_stream) << "image_hits=" << pp.image_overlay_hits()
                           << " image_fallbacks=" << pp.image_fallback_count()
                           << " guard_skips=" << pp.include_guard_skips()
                           << " state_clean=" << (pp.stdlib_state_clean() ? 1 : 0) << '\n';
        }
        if (tu_diag.has_errors()) {
            finish(1);
            return;
        }

        if (mode == driver_mode_t::preprocess) {
            std::string text = xf::format_preprocessed(toks, interner);
            if (!write_text_file(output_path, text, tu_diag)) {
                finish(1);
                return;
            }
            dump_phases();
            finish(0);
            return;
        }

        bool    tu_odr_ok       = use_odr_cache && tu_is_cpp && pp.stdlib_state_clean();
        xf::u64 tu_lookup_digest = xf::hash_u64(base_cli_digest ^ (pp.stdlib_state_clean() ? 0x111u : 0x222u));

        ran_parse = true;
        pt.start(self_rusage_who);
        xf::tu_t       tu(char_is_signed, tu_is_cpp);
        xf::undo_log_t undo;
        xf::sema_t     sema(tu, interner, tu_diag, undo);
        if (tu_odr_ok) {
            sema.set_odr_probe(xf::odr_probe_t{
                &shared_odr_cache,
                &odr_probe_contains,
                &odr_probe_on_skip,
                tu_lookup_digest,
                base_dialect_flags,
            });
        }
        xf::parser_t parser(toks, sema);

        parser.parse_translation_unit();
        pt.stop(parse_wall_ns, parse_user_ns, self_rusage_who);
        if (tu_diag.has_errors()) {
            finish(1);
            return;
        }

        if (print_ast_stats) {
            std::size_t src_bytes = 0u;
            for (xf::file_id_t fid = 1u; fid <= tu_sm.file_count(); ++fid)
                src_bytes += tu_sm.content(fid).size();

            (*stat_stream) << "ast_bytes=" << tu.ast_bytes()
                           << " sema_bytes=" << tu.sema_bytes()
                           << " src_bytes=" << src_bytes
                           << " decls=" << tu.decls.size()
                           << " tokens=" << toks.size() << '\n';
        }

        if (mode == driver_mode_t::syntax_only) {
            dump_phases();
            finish(0);
            return;
        }

        ran_lower = true;
        xf::ir::lower_options_t lopts;
        lopts.target            = target;
        lopts.release_ast_after = true;
        if (time_phases)
            lopts.timing = &lower_timing;
        if (tu_odr_ok) {
            lopts.odr_cache         = &shared_odr_cache;
            lopts.odr_lookup_digest = tu_lookup_digest;
            lopts.odr_dialect_flags = base_dialect_flags;
        }
        xf::ir::module_t mod = xf::ir::lower_tu(tu, interner, tu_diag, lopts);
        if (tu_diag.has_errors()) {
            finish(1);
            return;
        }

        if (time_phases) {
            ir_funcs   = mod.funcs.size();
            ir_globals = mod.globals.size();
            for (const xf::ir::func_t& f : mod.funcs) {
                if (!f.is_declaration)
                    ++ir_func_defs;
            }
            for (const xf::ir::global_t& g : mod.globals) {
                if (!g.is_declaration)
                    ++ir_global_defs;
            }
        }

        if (mode == driver_mode_t::emit_xir) {
            ran_emit = true;
            pt.start(self_rusage_who);
            std::string xir = xf::ir::print_module(mod);
            pt.stop(emit_wall_ns, emit_user_ns, self_rusage_who);
            ll_bytes = xir.size();
            std::string out_file = output_path.empty() ? default_output_in(input_path, ".xir", out_dir) : output_path;
            if (!write_text_file(out_file, xir, tu_diag)) {
                finish(1);
                return;
            }
            dump_phases();
            finish(0);
            return;
        }

        if (mode == driver_mode_t::emit_llvm || !use_native_backend) {
            ran_emit = true;
            pt.start(self_rusage_who);
            std::string llvm_ir = xf::backend::emit_llvm_ir(mod);
            pt.stop(emit_wall_ns, emit_user_ns, self_rusage_who);
            ll_bytes = llvm_ir.size();

            if (mode == driver_mode_t::emit_llvm) {
                std::string out_file = output_path.empty() ? default_output_in(input_path, ".ll", out_dir) : output_path;
                if (!write_text_file(out_file, llvm_ir, tu_diag)) {
                    finish(1);
                    return;
                }
                dump_phases();
                finish(0);
                return;
            }

            ran_backend = true;
            pt.start(RUSAGE_CHILDREN);
            std::string ll_path = (tmp.path / ("tu_" + std::to_string(job.obj_idx) + ".ll")).string();
            if (!write_text_file(ll_path, llvm_ir, tu_diag)) {
                finish(1);
                return;
            }

            std::string out_file;
            if (mode == driver_mode_t::compile_asm) {
                out_file = output_path.empty() ? default_output_in(input_path, ".s", out_dir) : output_path;
            } else if (mode == driver_mode_t::compile_obj) {
                out_file = output_path.empty() ? default_output_in(input_path, ".o", out_dir) : output_path;
            } else {
                out_file         = (tmp.path / ("tu_" + std::to_string(job.obj_idx) + ".o")).string();
                out_res.link_obj = out_file;
            }

            std::vector<std::string> cmd = {
                "clang",
                "-x",
                "ir",
                opt_level,
                "-target",
                std::string(target.triple()),
                "-Wno-override-module",
            };
            if (opt_pic)
                cmd.emplace_back("-fPIC");
            cmd.emplace_back(mode == driver_mode_t::compile_asm ? "-S" : "-c");
            cmd.push_back(ll_path);
            cmd.emplace_back("-o");
            cmd.push_back(out_file);

            int rc = run_subprocess(cmd);
            pt.stop(back_wall_ns, back_user_ns, RUSAGE_CHILDREN);
            if (rc != 0) {
                tu_diag.error(xf::span_t{}, "Stage 1 LLVM backend invocation failed with exit code "
                                                + std::to_string(rc));
                finish(rc);
                return;
            }
            dump_phases();
            finish(0);
            return;
        }

        // Stage 2 native parallel SSA + linear-scan + direct ELF backend.
        ran_backend = true;
        pt.start(self_rusage_who);
        xf::backend::native_options_t nopts;
        nopts.opt_level  = opt_num;
        nopts.pic        = opt_pic;
        nopts.debug_info = emit_debug_info;
        nopts.threads    = (effective_jobs > 1u) ? 1u : 0u;
        nopts.emit_asm   = (mode == driver_mode_t::compile_asm);

        xf::backend::native_result_t nres = xf::backend::compile_native(mod, nopts);
        pt.stop(back_wall_ns, back_user_ns, self_rusage_who);
        if (!nres.ok) {
            tu_diag.error(xf::span_t{}, "Stage 2 native backend failed: " + nres.error);
            finish(1);
            return;
        }

        std::string out_file;
        if (mode == driver_mode_t::compile_asm) {
            out_file = output_path.empty() ? default_output_in(input_path, ".s", out_dir) : output_path;
            ll_bytes = nres.asm_text.size();
            if (!write_text_file(out_file, nres.asm_text, tu_diag)) {
                finish(1);
                return;
            }
        } else {
            if (mode == driver_mode_t::compile_obj) {
                out_file = output_path.empty() ? default_output_in(input_path, ".o", out_dir) : output_path;
            } else {
                out_file         = (tmp.path / ("tu_" + std::to_string(job.obj_idx) + ".o")).string();
                out_res.link_obj = out_file;
            }
            ll_bytes = nres.elf_bytes.size();
            if (!write_binary_file(out_file, nres.elf_bytes, tu_diag)) {
                finish(1);
                return;
            }
        }
        dump_phases();
        finish(0);
    };

    if (effective_jobs <= 1u) {
        for (std::size_t i = 0u; i < src_jobs.size(); ++i) {
            compile_one(i);
            if (outcomes[i].rc != 0)
                return outcomes[i].rc;
        }
    } else {
        std::atomic<std::size_t> next_job{0u};
        std::vector<std::thread> workers;
        workers.reserve(effective_jobs);
        for (xf::u32 w = 0u; w < effective_jobs; ++w) {
            workers.emplace_back([&]() {
                for (;;) {
                    std::size_t ji = next_job.fetch_add(1u, std::memory_order_relaxed);
                    if (ji >= src_jobs.size())
                        break;
                    compile_one(ji);
                }
            });
        }
        for (std::thread& th : workers)
            th.join();

        int first_err = 0;
        for (std::size_t i = 0u; i < src_jobs.size(); ++i) {
            if (!outcomes[i].stdout_text.empty())
                std::cout << outcomes[i].stdout_text;
            if (!outcomes[i].stderr_text.empty())
                std::cerr << outcomes[i].stderr_text;
            if (outcomes[i].rc != 0 && first_err == 0)
                first_err = outcomes[i].rc;
        }
        if (first_err != 0)
            return first_err;
    }

    for (std::size_t i = 0u; i < src_jobs.size(); ++i) {
        if (!outcomes[i].link_obj.empty())
            link_objects[src_jobs[i].input_idx] = outcomes[i].link_obj;
    }

    if (time_phases && src_jobs.size() > 1u) {
        auto    batch_t1  = std::chrono::steady_clock::now();
        xf::u64 batch_w   = static_cast<xf::u64>(
            std::chrono::duration_cast<std::chrono::nanoseconds>(batch_t1 - batch_t0).count());
        xf::u64 batch_u   = rusage_user_ns(RUSAGE_SELF) - batch_u0;
        xf::u64 batch_cu  = rusage_user_ns(RUSAGE_CHILDREN) - batch_cu0;
        std::fprintf(stderr,
                     "[batch-summary] tus=%zu jobs=%u wall=%.2f ms self_user=%.2f ms child_user=%.2f ms\n",
                     src_jobs.size(), effective_jobs,
                     static_cast<double>(batch_w) / 1e6,
                     static_cast<double>(batch_u) / 1e6,
                     static_cast<double>(batch_cu) / 1e6);
    }

    if (print_odr_stats) {
        xf::ir::odr_stats_t ost = shared_odr_cache.stats();
        std::cout << "odr_entries=" << ost.entries
                  << " odr_sema_skips=" << ost.sema_skips
                  << " odr_ir_hits=" << ost.ir_hits
                  << " odr_ir_misses=" << ost.ir_misses
                  << " odr_published=" << ost.published << '\n';
    }

    if (mode != driver_mode_t::link)
        return 0;

    std::vector<std::string> final_link_objects;
    final_link_objects.reserve(link_objects.size());
    for (const std::string& obj : link_objects) {
        if (!obj.empty())
            final_link_objects.push_back(obj);
    }
    link_objects = std::move(final_link_objects);

    std::string final_out = output_path.empty() ? "a.out" : output_path;
    std::string chosen_ld = linker_choice;
    if (chosen_ld.empty()) {
        if (find_executable_in_path("mold"))
            chosen_ld = "mold";
        else if (find_executable_in_path("ld.lld"))
            chosen_ld = "lld";
    }

    std::vector<std::string> link_cmd = {any_cpp ? "clang++" : "clang"};
    if (any_cpp && stdlib_choice == "libc++")
        link_cmd.emplace_back("-stdlib=libc++");
    if (!chosen_ld.empty())
        link_cmd.push_back("-fuse-ld=" + chosen_ld);
    link_cmd.emplace_back("-o");
    link_cmd.push_back(final_out);
    for (const std::string& obj : link_objects)
        link_cmd.push_back(obj);
    for (const std::string& la : link_args)
        link_cmd.push_back(la);

    int rc = run_subprocess(link_cmd);
    if (rc != 0) {
        diag.error(xf::span_t{}, "linker invocation failed with exit code " + std::to_string(rc));
        return rc;
    }

    return 0;
}
