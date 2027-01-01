#include <fcntl.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#if defined(__GLIBC__)
#include <malloc.h>
#endif

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <condition_variable>
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <mutex>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/backend/llvm_emit.hh"
#include "xf/backend/native.hh"
#include "xf/front/parser.hh"
#include "xf/front/sema.hh"
#include "xf/front/sema_snapshot.hh"
#include "xf/ir/ir.hh"
#include "xf/ir/lower.hh"
#include "xf/ir/odr_cache.hh"
#include "xf/lex/pp.hh"
#include "xf/lex/token_image.hh"
#include "xf/support/diag.hh"
#include "xf/support/hash.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"
#include "xf/support/thread_pool.hh"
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
        << "  --odr-cache-dir <dir> persist/share ODR cache shards across invocations\n"
        << "  --daemon <sock>       run resident Unix-socket compile daemon\n"
        << "  --use-daemon <sock>   compile via resident daemon (or XF_DAEMON env)\n"
        << "  --daemon-stop <sock>  cleanly stop a running compile daemon\n"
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

bool write_text_file(const std::string& path, std::string_view text, xf::diag_engine_t& diag,
                     std::ostream& stdout_s = std::cout) {
    if (path.empty() || path == "-") {
        stdout_s.write(text.data(), static_cast<std::streamsize>(text.size()));
        return static_cast<bool>(stdout_s);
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
        cleanup();
    }

    void cleanup() {
        if (!path.empty()) {
            std::error_code ec;
            fs::remove_all(path, ec);
            path.clear();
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

bool odr_probe_is_empty(void* ctx) {
    return static_cast<xf::ir::odr_cache_t*>(ctx)->empty();
}

bool odr_probe_contains(void* ctx, xf::u64 def_hash, std::string_view canonical_sym,
                        xf::u64 lookup_digest, xf::u64 dialect_flags) {
    return static_cast<xf::ir::odr_cache_t*>(ctx)->contains(def_hash, canonical_sym, lookup_digest, dialect_flags);
}

void odr_probe_on_skip(void* ctx) {
    static_cast<xf::ir::odr_cache_t*>(ctx)->record_sema_skip();
}

struct shared_sema_cache_t {
    std::mutex                                                              mu;
    std::condition_variable                                                 cv;
    std::unordered_map<xf::u64, std::shared_ptr<const xf::sema_snapshot_t>> snaps;
    std::unordered_set<xf::u64>                                             in_flight;
    std::atomic<xf::u64>                                                    hits{0u};
    std::atomic<xf::u64>                                                    misses{0u};
    std::atomic<xf::u64>                                                    bailouts{0u};
    static constexpr std::size_t                                            max_snaps = 64u;
};

struct daemon_state_t {
    xf::ir::odr_cache_t                                                      odr_cache;
    xf::shared_pp_cache_t                                                    pp_cache;
    shared_sema_cache_t                                                      sema_cache;
    xf::shared_tmpl_eval_cache_t                                             eval_cache;
    std::mutex                                                               img_mu;
    std::unordered_map<std::string, std::shared_ptr<xf::token_image_file_t>> images;
};

std::string resolve_rel_path(const std::string& p, const std::string& base_cwd) {
    if (p.empty() || p == "-" || base_cwd.empty())
        return p;
    fs::path fp(p);
    if (fp.is_absolute())
        return p;
    std::error_code ec;
    if (fs::current_path(ec).string() == base_cwd)
        return p;
    return (fs::path(base_cwd) / fp).lexically_normal().string();
}

std::string hex_u64(xf::u64 v) {
    char buf[17];
    std::snprintf(buf, sizeof(buf), "%016llx", static_cast<unsigned long long>(v));
    return std::string(buf);
}

bool read_exact(int fd, void* dst, std::size_t n) {
    auto* p = static_cast<char*>(dst);
    while (n > 0u) {
        ssize_t r = ::read(fd, p, n);
        if (r < 0) {
            if (errno == EINTR)
                continue;
            return false;
        }
        if (r == 0)
            return false;
        p += r;
        n -= static_cast<std::size_t>(r);
    }
    return true;
}

bool write_exact(int fd, const void* src, std::size_t n) {
    const auto* p = static_cast<const char*>(src);
    while (n > 0u) {
        ssize_t w = ::write(fd, p, n);
        if (w < 0) {
            if (errno == EINTR)
                continue;
            return false;
        }
        p += w;
        n -= static_cast<std::size_t>(w);
    }
    return true;
}

bool write_frame_str(int fd, const std::string& s) {
    xf::u32 len = static_cast<xf::u32>(s.size());
    return write_exact(fd, &len, 4u) && (len == 0u || write_exact(fd, s.data(), len));
}

bool read_frame_str(int fd, std::string& out, std::size_t max_len = 64u * 1024u * 1024u) {
    xf::u32 len = 0u;
    if (!read_exact(fd, &len, 4u) || len > max_len)
        return false;
    out.resize(len);
    return len == 0u || read_exact(fd, out.data(), len);
}

int connect_unix_sock(const std::string& sock_path) {
    if (sock_path.empty() || sock_path.size() >= sizeof(sockaddr_un{}.sun_path))
        return -1;
    int fd = ::socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0)
        return -1;
    sockaddr_un addr{};
    addr.sun_family = AF_UNIX;
    std::memcpy(addr.sun_path, sock_path.data(), sock_path.size() + 1u);
    if (::connect(fd, reinterpret_cast<const sockaddr*>(&addr), sizeof(addr)) != 0) {
        ::close(fd);
        return -1;
    }
    return fd;
}

int run_compile(const std::vector<std::string>& args,
                const std::string&              base_cwd,
                std::ostream&                   out_s,
                std::ostream&                   err_s,
                daemon_state_t*                 daemon_ctx,
                bool                            fast_exit = false) {
    xf::source_map_t  sm;
    xf::diag_engine_t diag(sm, &err_s);

    driver_mode_t            mode             = driver_mode_t::link;
    bool                     print_ast_stats  = false;
    bool                     print_pp_stats   = false;
    bool                     print_odr_stats  = false;
    bool                     no_odr_cache     = false;
    bool                     no_sema_snapshot = false;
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
    std::string              odr_cache_dir;
    std::vector<std::string> raw_defines;
    std::vector<std::string> inputs;
    std::vector<std::string> link_args;
    xf::pp_config_t          base_pp_cfg;

    if (const char* env_cd = std::getenv("XF_ODR_CACHE_DIR"); env_cd != nullptr && env_cd[0] != '\0')
        odr_cache_dir = env_cd;

    for (std::size_t i = 0u; i < args.size(); ++i) {
        std::string_view arg(args[i]);

        if (arg == "--version") {
            out_s << "xf (sheaf) 0.0.1\n";
            return 0;
        }
        if (arg == "--help" || arg == "-h") {
            print_usage(out_s);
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
        if (arg == "--no-sema-snapshot") {
            no_sema_snapshot = true;
            continue;
        }
        if (arg == "--odr-cache-dir" && i + 1u < args.size()) {
            odr_cache_dir = args[++i];
            continue;
        }
        if (arg.starts_with("--odr-cache-dir=")) {
            odr_cache_dir = std::string(arg.substr(16u));
            continue;
        }
        if (arg == "--time-phases") {
            time_phases = true;
            continue;
        }
        if (arg == "-j" && i + 1u < args.size()) {
            jobs = static_cast<xf::u32>(std::strtoul(args[++i].c_str(), nullptr, 10));
            continue;
        }
        if (arg.starts_with("-j") && arg.size() > 2u) {
            jobs = static_cast<xf::u32>(std::strtoul(std::string(arg.substr(2u)).c_str(), nullptr, 10));
            continue;
        }
        if (arg == "--out-dir" && i + 1u < args.size()) {
            out_dir = args[++i];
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
            if (i + 1u < args.size())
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
        if (arg == "--backend" && i + 1u < args.size()) {
            backend_choice = args[++i];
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
        if ((arg == "-target" || arg == "--target") && i + 1u < args.size()) {
            std::string_view spec(args[++i]);
            auto             parsed = parse_target_spec(spec);
            if (!parsed) {
                diag.error(xf::span_t{}, "unsupported target: " + std::string(spec));
                return 1;
            }
            target = *parsed;
            continue;
        }
        if (arg == "-I" && i + 1u < args.size()) {
            base_pp_cfg.include_dirs.emplace_back(resolve_rel_path(args[++i], base_cwd));
            continue;
        }
        if (arg.starts_with("-I") && arg.size() > 2u) {
            base_pp_cfg.include_dirs.emplace_back(resolve_rel_path(std::string(arg.substr(2u)), base_cwd));
            continue;
        }
        if (arg == "-isystem" && i + 1u < args.size()) {
            base_pp_cfg.system_dirs.emplace_back(resolve_rel_path(args[++i], base_cwd));
            continue;
        }
        if (arg == "-D" && i + 1u < args.size()) {
            raw_defines.emplace_back(args[++i]);
            continue;
        }
        if (arg.starts_with("-D") && arg.size() > 2u) {
            raw_defines.emplace_back(arg.substr(2u));
            continue;
        }
        if (arg == "-U" && i + 1u < args.size()) {
            base_pp_cfg.undefs.emplace_back(args[++i]);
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
        if (arg == "--image" && i + 1u < args.size()) {
            image_path = args[++i];
            continue;
        }
        if (arg == "-o" && i + 1u < args.size()) {
            output_path = args[++i];
            continue;
        }
        if (arg == "-L" && i + 1u < args.size()) {
            link_args.emplace_back("-L");
            link_args.emplace_back(resolve_rel_path(args[++i], base_cwd));
            continue;
        }
        if (arg.starts_with("-L") && arg.size() > 2u) {
            link_args.emplace_back("-L" + resolve_rel_path(std::string(arg.substr(2u)), base_cwd));
            continue;
        }
        if (arg == "-l" && i + 1u < args.size()) {
            link_args.emplace_back("-l");
            link_args.emplace_back(args[++i]);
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
            inputs.emplace_back(resolve_rel_path(std::string(arg), base_cwd));
            continue;
        }

        diag.error(xf::span_t{}, "unknown option: " + std::string(arg));
        return 1;
    }

    if (inputs.empty()) {
        print_usage(out_s);
        return 0;
    }

    if (!output_path.empty() && output_path != "-")
        output_path = resolve_rel_path(output_path, base_cwd);
    if (!out_dir.empty())
        out_dir = resolve_rel_path(out_dir, base_cwd);
    if (!image_path.empty())
        image_path = resolve_rel_path(image_path, base_cwd);
    if (!odr_cache_dir.empty())
        odr_cache_dir = resolve_rel_path(odr_cache_dir, base_cwd);

    if (!char_explicit)
        char_is_signed = (target.arch != xf::ir::arch_t::aarch64);

    if (!no_stdinc) {
        std::string clang_inc = find_clang_resource_include();
        if (!clang_inc.empty())
            base_pp_cfg.system_dirs.push_back(std::move(clang_inc));
        base_pp_cfg.system_dirs.emplace_back("/usr/local/include");
        base_pp_cfg.system_dirs.emplace_back("/usr/include");
    }

    std::shared_ptr<xf::token_image_file_t> img_holder;
    const xf::token_image_file_t*           img_ptr = nullptr;
    if (!image_path.empty()) {
        if (daemon_ctx != nullptr) {
            std::lock_guard<std::mutex> lk(daemon_ctx->img_mu);
            auto                        it = daemon_ctx->images.find(image_path);
            if (it != daemon_ctx->images.end()) {
                img_holder = it->second;
            } else {
                auto opened = xf::token_image_file_t::open(image_path);
                if (!opened.has_value()) {
                    diag.error(xf::span_t{}, opened.error());
                    return 1;
                }
                img_holder                     = std::make_shared<xf::token_image_file_t>(std::move(*opened));
                daemon_ctx->images[image_path] = img_holder;
            }
            img_ptr = img_holder.get();
        } else {
            auto opened = xf::token_image_file_t::open(image_path);
            if (!opened.has_value()) {
                diag.error(xf::span_t{}, opened.error());
                return 1;
            }
            img_holder = std::make_shared<xf::token_image_file_t>(std::move(*opened));
            img_ptr    = img_holder.get();
        }
    }
    bool has_image = (img_ptr != nullptr);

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
    xf::u64 base_cli_digest = xf::hash_u64(has_image ? img_ptr->stdlib_hash() : 0x243f6a8885a308d3ULL);
    for (const std::string& d : raw_defines)
        base_cli_digest = xf::hash_u64(base_cli_digest ^ xf::hash_str(d));
    for (const std::string& u : base_pp_cfg.undefs)
        base_cli_digest = xf::hash_u64(base_cli_digest ^ xf::hash_str(u) ^ 0x101u);
    for (const std::string& id : base_pp_cfg.include_dirs)
        base_cli_digest = xf::hash_u64(base_cli_digest ^ xf::hash_str(id) ^ 0x202u);

    xf::ir::odr_cache_t           local_odr_cache;
    xf::ir::odr_cache_t&          shared_odr_cache = (daemon_ctx != nullptr) ? daemon_ctx->odr_cache : local_odr_cache;
    xf::shared_tmpl_eval_cache_t  local_eval_cache;
    xf::shared_tmpl_eval_cache_t& shared_eval_cache = (daemon_ctx != nullptr) ? daemon_ctx->eval_cache : local_eval_cache;
    xf::shared_pp_cache_t         local_pp_cache;
    local_pp_cache.enable_disk_cache       = (src_jobs.size() > 1u);
    const bool has_precompiled_replays     = (has_image && img_ptr->replay_count() > 0u
                                              && raw_defines.empty() && base_pp_cfg.undefs.empty()
                                              && !no_stdinc && cpp_std_ver == 202302u);
    xf::shared_pp_cache_t* shared_pp_cache = (daemon_ctx != nullptr)
                                                 ? &daemon_ctx->pp_cache
                                                 : ((src_jobs.size() > 1u || has_precompiled_replays)
                                                        ? &local_pp_cache
                                                        : nullptr);
    shared_sema_cache_t    local_sema_cache;
    // In parallel one-shot batch mode, demand-driven instantiation + cross-TU eval sharing beat
    // one-shot prefix snapshot build/remap overhead on wall, CPU, and RSS; keep heavy-prefix
    // snapshots active in warm daemon mode and serial (-j1) batch mode.
    const bool             want_sema_snap = (!no_sema_snapshot && mode != driver_mode_t::preprocess
                                             && has_image
                                             && (daemon_ctx != nullptr || (src_jobs.size() > 1u && jobs == 1u)));
    local_pp_cache.enable_xfi_record       = want_sema_snap;
    local_pp_cache.restrict_to_shared      = (src_jobs.size() > 1u);
    shared_sema_cache_t*   shared_sema_cache = want_sema_snap
                                                   ? (daemon_ctx != nullptr ? &daemon_ctx->sema_cache
                                                                            : &local_sema_cache)
                                                   : nullptr;
    if (shared_pp_cache != nullptr && has_precompiled_replays) {
        xf::u64 seed = xf::hash_u64(base_cli_digest ^ base_dialect_flags ^ img_ptr->stdlib_hash());
        xf::hydrate_pp_replays(img_ptr->replay_blob(), seed, *shared_pp_cache);
    }
    bool                 use_odr_cache    = (!no_odr_cache && mode != driver_mode_t::preprocess
                                             && (src_jobs.size() > 1u || daemon_ctx != nullptr
                                                 || !odr_cache_dir.empty()));

    std::string odr_shard_path;
    std::string eval_shard_path;
    xf::u64     odr_pub_before   = shared_odr_cache.stats().published;
    xf::u64     eval_pub_before  = shared_eval_cache.concept_stores.load(std::memory_order_relaxed)
                                 + shared_eval_cache.var_stores.load(std::memory_order_relaxed);
    if (use_odr_cache && daemon_ctx == nullptr && !odr_cache_dir.empty()) {
        std::error_code ec;
        fs::create_directories(odr_cache_dir, ec);
        odr_shard_path = (fs::path(odr_cache_dir)
                          / ("odr_" + hex_u64(base_cli_digest) + "_" + hex_u64(base_dialect_flags) + ".bin"))
                             .string();
        eval_shard_path = (fs::path(odr_cache_dir)
                           / ("sema_" + hex_u64(base_cli_digest) + "_" + hex_u64(base_dialect_flags) + ".bin"))
                              .string();
        shared_odr_cache.load_file(odr_shard_path);
        shared_eval_cache.load_file(eval_shard_path);
    }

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

    // Resolve C++ stdlib system include dirs once for the whole batch instead of per TU.
    std::vector<std::string> cxx_sys_dirs;
    if (!no_stdinc && any_cpp) {
        std::error_code ec;
        if (stdlib_choice == "libc++" && fs::is_directory("/usr/include/c++/v1", ec)) {
            cxx_sys_dirs.emplace_back("/usr/include/c++/v1");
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
                cxx_sys_dirs.push_back(base);
                for (const auto& sub : fs::directory_iterator(base, ec)) {
                    std::error_code sub_ec;
                    if (sub.is_directory(sub_ec)
                        && fs::is_regular_file(sub.path() / "bits" / "c++config.h", sub_ec)) {
                        cxx_sys_dirs.push_back(sub.path().string());
                        break;
                    }
                }
                cxx_sys_dirs.push_back(base + "/backward");
            }
        }
    }

    // In one-shot batch mode, recursively pre-scan each TU's leading `#include` chain (before
    // the first real token) so we build frozen Sema snapshots and PP replays only for prefixes
    // shared by >= 2 TUs (e.g. `ir.hh`, `type.hh`, `native_common.hh`, `<string>`, `<vector>`).
    std::unordered_map<xf::u64, std::size_t> shared_chain_counts;
    std::vector<std::vector<xf::u64>>        job_chains;
    if (daemon_ctx == nullptr && src_jobs.size() > 1u && shared_sema_cache != nullptr) {
        const xf::u64 base_chain_seed = has_image
                                            ? xf::hash_u64(base_cli_digest ^ base_dialect_flags ^ img_ptr->stdlib_hash())
                                            : 0u;
        shared_chain_counts.reserve(src_jobs.size() * 16u);
        job_chains.resize(src_jobs.size());
        std::unordered_map<std::string, std::size_t> top_disk_counts;
        std::unordered_map<std::string, std::string> resolve_hdr_cache;
        auto resolve_local_hdr = [&](const fs::path& cur_dir, const std::string& inc_name) -> std::string {
            std::string rkey = cur_dir.string() + '\0' + inc_name;
            if (auto rit = resolve_hdr_cache.find(rkey); rit != resolve_hdr_cache.end())
                return rit->second;
            std::error_code ec;
            fs::path        cand = cur_dir / inc_name;
            if (fs::is_regular_file(cand, ec)) {
                fs::path    can = fs::weakly_canonical(cand, ec);
                std::string res = ec ? cand.string() : can.string();
                resolve_hdr_cache.emplace(std::move(rkey), res);
                return res;
            }
            for (const std::string& d : base_pp_cfg.include_dirs) {
                cand = fs::path(d) / inc_name;
                if (fs::is_regular_file(cand, ec)) {
                    fs::path    can = fs::weakly_canonical(cand, ec);
                    std::string res = ec ? cand.string() : can.string();
                    resolve_hdr_cache.emplace(std::move(rkey), res);
                    return res;
                }
            }
            resolve_hdr_cache.emplace(std::move(rkey), std::string{});
            return {};
        };
        auto scan_leading = [&](auto&& self, const fs::path& fpath, int depth,
                                std::unordered_set<std::string>& seen, xf::u64& chain_h,
                                std::unordered_set<xf::u64>& tu_chains,
                                std::unordered_set<std::string>& tu_top_disk) -> void {
            if (depth > 8)
                return;
            std::ifstream ifs(fpath);
            if (!ifs)
                return;
            fs::path    cur_dir = fpath.parent_path();
            std::string line;
            bool        in_block_comment = false;
            while (std::getline(ifs, line)) {
                std::size_t pos = line.find_first_not_of(" \t\r");
                if (pos == std::string::npos)
                    continue;
                if (in_block_comment) {
                    if (line.find("*/", pos) != std::string::npos)
                        in_block_comment = false;
                    continue;
                }
                if (line.compare(pos, 2u, "//") == 0)
                    continue;
                if (line.compare(pos, 2u, "/*") == 0) {
                    if (line.find("*/", pos + 2u) == std::string::npos)
                        in_block_comment = true;
                    continue;
                }
                if (line[pos] != '#')
                    break;
                std::size_t p2 = line.find_first_not_of(" \t", pos + 1u);
                if (p2 == std::string::npos)
                    continue;
                if (line.compare(p2, 6u, "pragma") == 0)
                    continue;
                if (line.compare(p2, 7u, "include") != 0)
                    break;
                std::size_t q0 = line.find_first_of("<\"", p2 + 7u);
                if (q0 == std::string::npos)
                    break;
                char        open_ch  = line[q0];
                char        close_ch = (open_ch == '<') ? '>' : '"';
                std::size_t q1       = line.find(close_ch, q0 + 1u);
                if (q1 == std::string::npos)
                    break;
                std::string name = line.substr(q0 + 1u, q1 - q0 - 1u);
                if (open_ch == '<') {
                    std::string tag = "<" + name + ">";
                    if (!seen.insert(tag).second)
                        continue;
                    chain_h = xf::hash_u64(chain_h ^ (xf::hash_str(name) ^ 0x517cc1b727220a95ULL));
                    tu_chains.insert(chain_h);
                } else {
                    std::string canon = resolve_local_hdr(cur_dir, name);
                    if (canon.empty())
                        break;
                    if (!seen.insert(canon).second)
                        continue;
                    if (depth == 0)
                        tu_top_disk.insert(canon);
                    self(self, fs::path(canon), depth + 1, seen, chain_h, tu_chains, tu_top_disk);
                    chain_h = xf::hash_u64(chain_h ^ (xf::hash_str(canon) ^ 0xbb67ae8584caa73bULL));
                    tu_chains.insert(chain_h);
                }
            }
        };
        for (std::size_t ji = 0u; ji < src_jobs.size(); ++ji) {
            std::unordered_set<std::string> seen;
            std::unordered_set<xf::u64>     tu_chains;
            std::unordered_set<std::string> tu_top_disk;
            xf::u64                         ch = base_chain_seed;
            scan_leading(scan_leading, fs::path(src_jobs[ji].path), 0, seen, ch, tu_chains, tu_top_disk);
            for (xf::u64 h : tu_chains)
                ++shared_chain_counts[h];
            job_chains[ji].assign(tu_chains.begin(), tu_chains.end());
            for (const std::string& p : tu_top_disk)
                ++top_disk_counts[p];
        }
        for (const auto& [h, cnt] : shared_chain_counts) {
            if (cnt >= 2u)
                local_pp_cache.shared_chains.insert(h);
        }
        for (const auto& [p, cnt] : top_disk_counts) {
            if (cnt >= 2u)
                local_pp_cache.shared_top_disk_headers.insert(p);
        }
    }

    std::unordered_map<xf::u64, std::size_t>              remaining_chain_uses = shared_chain_counts;
    std::unordered_map<xf::u64, std::vector<xf::u64>>     chain_to_snap_keys;

    struct tok_buf_pool_t {
        std::mutex                            mu;
        std::vector<std::vector<xf::token_t>> pool;
        std::size_t                           max_keep = 0u;

        std::vector<xf::token_t> acquire() {
            std::lock_guard<std::mutex> lk(mu);
            if (!pool.empty()) {
                auto v = std::move(pool.back());
                pool.pop_back();
                v.clear();
                return v;
            }
            return {};
        }

        void release(std::vector<xf::token_t>&& v) {
            if (v.capacity() == 0u)
                return;
            v.clear();
            if (max_keep > 0u) {
                std::lock_guard<std::mutex> lk(mu);
                if (pool.size() < max_keep) {
                    pool.push_back(std::move(v));
                    return;
                }
            }
            std::vector<xf::token_t>().swap(v);
        }
    } slow_tok_pool;
    slow_tok_pool.max_keep = (effective_jobs > 1u)
                                 ? std::max<std::size_t>(4u, (effective_jobs * 3u) / 4u)
                                 : 1u;

    auto batch_t0      = std::chrono::steady_clock::now();
    xf::u64 batch_u0   = rusage_user_ns(RUSAGE_SELF);
    xf::u64 batch_cu0  = rusage_user_ns(RUSAGE_CHILDREN);

    std::atomic<std::size_t> next_job{0u};
    std::atomic<xf::u32>     active_workers{effective_jobs};
    const bool               allow_tail_odr_skip = (daemon_ctx == nullptr && odr_shard_path.empty()
                                                    && src_jobs.size() > 1u);
    std::atomic<std::size_t> remaining_lower_tus{src_jobs.size()};
    std::atomic<std::size_t> remaining_cg_tus{src_jobs.size()};

    auto compile_one = [&](std::size_t job_i) {
        const src_job_t&   job        = src_jobs[job_i];
        const std::string& input_path = job.path;
        tu_outcome_t&      out_res    = outcomes[job_i];

        std::ostringstream out_buf;
        std::ostringstream err_buf;
        std::ostream*      diag_stream = (effective_jobs > 1u || daemon_ctx != nullptr)
                                             ? static_cast<std::ostream*>(&err_buf)
                                             : &err_s;
        std::ostream*      stat_stream = (effective_jobs > 1u || daemon_ctx != nullptr)
                                             ? static_cast<std::ostream*>(&out_buf)
                                             : &out_s;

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
        xf::ir::module_t  mod;
        bool              tu_odr_ok = false;

        // Scope frontend state (pp, token buffers, interners, AST/Sema arenas, source_map texts)
        // strictly to phases 1-3 so all frontend memory is released BEFORE backend codegen runs.
        {
            xf::interner_t    interner;
            xf::pp_config_t   pp_cfg = base_pp_cfg;

            pp_cfg.cpp_mode    = std_explicit ? explicit_cpp : is_cpp_source_ext(input_path);
            pp_cfg.cpp_std_ver = cpp_std_ver;
            if (pp_cfg.cpp_mode && !cxx_sys_dirs.empty()) {
                std::vector<std::string> cxx_sys = cxx_sys_dirs;
                cxx_sys.insert(cxx_sys.end(), pp_cfg.system_dirs.begin(), pp_cfg.system_dirs.end());
                pp_cfg.system_dirs = std::move(cxx_sys);
            }
            if (has_image) {
                bool img_is_cpp = (img_ptr->dialect_flags() & xf::xfi_df_cpp) != 0u;
                if (img_is_cpp == pp_cfg.cpp_mode) {
                    interner.attach_base(img_ptr->interner_base());
                    pp_cfg.header_image = img_ptr;
                    if (pp_cfg.cpp_mode)
                        pp_cfg.expected_image_flags = xf::xfi_df_cpp;
                }
            }
            if (shared_pp_cache != nullptr && mode != driver_mode_t::preprocess) {
                pp_cfg.shared_cache = shared_pp_cache;
                if (has_image) {
                    pp_cfg.shared_state_seed = xf::hash_u64(
                        base_cli_digest ^ base_dialect_flags ^ img_ptr->stdlib_hash());
                }
            }

            pt.start(self_rusage_who);
            auto loaded = tu_sm.load_file(input_path);
            if (!loaded.has_value()) {
                tu_diag.error(xf::span_t{}, loaded.error());
                finish(1);
                return;
            }

            bool                                          tu_is_cpp = pp_cfg.cpp_mode;
            xf::pod_vec_t<xf::token_t>                    fast_toks;
            struct tok_buf_guard_t {
                tok_buf_pool_t&          pool;
                std::vector<xf::token_t> buf;
                explicit tok_buf_guard_t(tok_buf_pool_t& p) : pool(p), buf(p.acquire()) {}
                ~tok_buf_guard_t() { release(); }
                void release() {
                    if (buf.capacity() > 0u)
                        pool.release(std::move(buf));
                }
            } slow_tok_guard(slow_tok_pool);
            std::vector<xf::token_t>&                     slow_toks = slow_tok_guard.buf;
            xf::pod_vec_t<xf::token_t>                    suff_toks;
            std::span<const xf::token_t>                  toks;
            bool                                          pp_state_clean   = false;
            std::size_t                                   pp_all_inc_end   = 0u;
            xf::u64                                       pp_all_inc_hash  = 0u;
            std::size_t                                   pp_first_inc_end = 0u;
            xf::u64                                       pp_first_inc_h   = 0u;
            std::size_t                                   pp_stdlib_end    = 0u;
            xf::u64                                       pp_stdlib_hash   = 0u;
            std::vector<xf::shared_pp_cache_t::prefix_cand_t> pp_prefix_cands;

            // Destroy preprocessor_t (m_file_cache, m_macro_pool, m_macro_table) before parse+sema!
            {
                xf::preprocessor_t pp(tu_sm, interner, tu_diag, std::move(pp_cfg));
                for (const std::string& spec : raw_defines)
                    pp.define_from_cli(spec);

                toks = pp.preprocess_file_view(*loaded, fast_toks, slow_toks);
                pt.stop(lex_wall_ns, lex_user_ns, self_rusage_who);
                if (print_pp_stats) {
                    (*stat_stream) << "image_hits=" << pp.image_overlay_hits()
                                   << " image_fallbacks=" << pp.image_fallback_count()
                                   << " guard_skips=" << pp.include_guard_skips()
                                   << " state_clean=" << (pp.stdlib_state_clean() ? 1 : 0);
                    if (shared_pp_cache != nullptr) {
                        (*stat_stream) << " xfi_replay_hits=" << shared_pp_cache->xfi_replay_hits.load()
                                       << " xfi_replay_misses=" << shared_pp_cache->xfi_replay_misses.load()
                                       << " disk_replay_hits=" << shared_pp_cache->disk_replay_hits.load()
                                       << " disk_replay_misses=" << shared_pp_cache->disk_replay_misses.load();
                    }
                    if (shared_sema_cache != nullptr) {
                        (*stat_stream) << " sema_snap_hits=" << shared_sema_cache->hits.load()
                                       << " sema_snap_misses=" << shared_sema_cache->misses.load()
                                       << " sema_snap_bailouts=" << shared_sema_cache->bailouts.load();
                    }
                    (*stat_stream) << '\n';
                }
                pp_state_clean   = pp.stdlib_state_clean();
                pp_all_inc_end   = pp.all_includes_end_tok();
                pp_all_inc_hash  = pp.all_includes_hash();
                pp_first_inc_end = pp.first_include_end_tok();
                pp_first_inc_h   = pp.first_include_hash();
                pp_stdlib_end    = pp.stdlib_prefix_end_tok();
                pp_stdlib_hash   = pp.stdlib_prefix_hash();
                auto pc          = pp.prefix_candidates();
                pp_prefix_cands.assign(pc.begin(), pc.end());
            }

            if (tu_diag.has_errors()) {
                finish(1);
                return;
            }

            if (mode == driver_mode_t::preprocess) {
                std::string text = xf::format_preprocessed(toks, interner);
                if (!write_text_file(output_path, text, tu_diag, *stat_stream)) {
                    finish(1);
                    return;
                }
                dump_phases();
                finish(0);
                return;
            }

            tu_odr_ok                    = use_odr_cache && tu_is_cpp && pp_state_clean;
            xf::u64     tu_lookup_digest = xf::hash_u64(base_cli_digest ^ (pp_state_clean ? 0x111u : 0x222u));
            std::size_t tok_count        = toks.size();

            ran_parse = true;
            pt.start(self_rusage_who);
            std::unique_ptr<xf::tu_t>                  tu_ptr;
            std::optional<xf::interner_t>              post_interner;
            xf::interner_t*                            active_interner = &interner;
            std::shared_ptr<const xf::sema_snapshot_t> mounted_snap;
            bool                                       parsed_via_snap = false;

            // Evict one-shot batch snapshots as soon as their last consumer TU finishes parse+sema.
            struct snap_use_guard_t {
                shared_sema_cache_t*                               cache = nullptr;
                const std::vector<xf::u64>*                        chains = nullptr;
                std::unordered_map<xf::u64, std::size_t>*          rem    = nullptr;
                std::unordered_map<xf::u64, std::vector<xf::u64>>* kmap   = nullptr;
                bool                                               done   = false;
                void release() {
                    if (done || cache == nullptr || chains == nullptr || chains->empty())
                        return;
                    done = true;
                    std::vector<std::shared_ptr<const xf::sema_snapshot_t>> evicted;
                    {
                        std::lock_guard<std::mutex> lk(cache->mu);
                        for (xf::u64 ch : *chains) {
                            auto rit = rem->find(ch);
                            if (rit != rem->end() && rit->second > 0u && --rit->second == 0u) {
                                auto kit = kmap->find(ch);
                                if (kit != kmap->end()) {
                                    for (xf::u64 sk : kit->second) {
                                        auto sit = cache->snaps.find(sk);
                                        if (sit != cache->snaps.end()) {
                                            evicted.push_back(std::move(sit->second));
                                            cache->snaps.erase(sit);
                                        }
                                    }
                                    kmap->erase(kit);
                                }
                            }
                        }
                    }
                }
                ~snap_use_guard_t() { release(); }
            } snap_guard{
                (daemon_ctx == nullptr && shared_sema_cache != nullptr && job_i < job_chains.size())
                    ? shared_sema_cache
                    : nullptr,
                (job_i < job_chains.size()) ? &job_chains[job_i] : nullptr,
                &remaining_chain_uses,
                &chain_to_snap_keys,
                false,
            };

            if (shared_sema_cache != nullptr && tu_is_cpp && pp_state_clean && toks.size() > 1u) {
                struct snap_cand_t {
                    std::size_t end_tok    = 0u;
                    xf::u64     key        = 0u;
                    xf::u64     chain_hash = 0u;
                    bool        shared     = false;
                };
                std::vector<snap_cand_t> cands;
                cands.reserve(20u);
                // In one-shot batch mode, only snapshot genuinely heavy shared prefixes (>= 180k tokens,
                // e.g. `sema.hh`, `parser.hh`, `lower_impl.hh`, `ir.hh`, `native_common.hh`, `type.hh`)
                // so tiny stdlib-only prefixes never waste snapshot build + remap work.
                const std::size_t min_snap_toks = (daemon_ctx != nullptr) ? 20000u : 180000u;
                auto add_cand = [&](std::size_t end_tok, xf::u64 h, xf::u64 tag, xf::u64 chain_h, bool is_shared) {
                    if (end_tok < min_snap_toks || end_tok >= toks.size() || h == 0u)
                        return;
                    for (const auto& c : cands) {
                        if (c.end_tok == end_tok)
                            return;
                    }
                    cands.push_back(snap_cand_t{
                        end_tok,
                        xf::hash_u64(base_dialect_flags ^ h ^ tag ^ (static_cast<xf::u64>(end_tok) * 0x9e3779b97f4a7c15ULL)),
                        chain_h,
                        is_shared,
                    });
                };
                if (daemon_ctx != nullptr)
                    add_cand(pp_all_inc_end, pp_all_inc_hash, 0xA11u, 0u, true);
                // Add nested leading `#include` boundaries deepest-first so we always mount the longest shared prefix.
                const std::size_t snap_min_cnt = 2u;
                for (std::size_t ri = pp_prefix_cands.size(); ri > 0u; --ri) {
                    const auto& pc = pp_prefix_cands[ri - 1u];
                    bool        sh = (daemon_ctx != nullptr);
                    if (!sh) {
                        auto cit = shared_chain_counts.find(pc.chain_hash);
                        sh       = (cit != shared_chain_counts.end() && cit->second >= snap_min_cnt);
                    }
                    add_cand(pc.end_tok, pc.key_hash, 0xC4Au, pc.chain_hash, sh);
                }
                add_cand(pp_first_inc_end, pp_first_inc_h, 0xF15u, 0u, daemon_ctx != nullptr);
                add_cand(pp_stdlib_end, pp_stdlib_hash, 0x57Du, 0u, daemon_ctx != nullptr);

                // Probe cache (or wait if a peer thread is already building a matching prefix snapshot).
                bool        do_build  = false;
                std::size_t build_idx = 0u;
                {
                    std::unique_lock<std::mutex> lk(shared_sema_cache->mu);
                    auto find_ready = [&]() -> bool {
                        for (std::size_t ci = 0u; ci < cands.size(); ++ci) {
                            auto sit = shared_sema_cache->snaps.find(cands[ci].key);
                            if (sit != shared_sema_cache->snaps.end() && sit->second != nullptr
                                && sit->second->valid && sit->second->prefix_tok_count == cands[ci].end_tok
                                && sit->second->char_is_signed == char_is_signed && sit->second->cpp_mode == tu_is_cpp) {
                                mounted_snap = sit->second;
                                return true;
                            }
                        }
                        return false;
                    };
                    if (!find_ready() && !cands.empty()) {
                        xf::u64 wait_key = 0u;
                        for (std::size_t ci = 0u; ci < cands.size(); ++ci) {
                            if (shared_sema_cache->in_flight.contains(cands[ci].key)) {
                                wait_key = cands[ci].key;
                                break;
                            }
                        }
                        if (wait_key != 0u) {
                            shared_sema_cache->cv.wait(lk, [&]() {
                                return !shared_sema_cache->in_flight.contains(wait_key);
                            });
                            find_ready();
                        }
                    }
                    if (mounted_snap != nullptr) {
                        shared_sema_cache->hits.fetch_add(1u, std::memory_order_relaxed);
                    } else if (!cands.empty()
                               && (shared_sema_cache->snaps.size() + shared_sema_cache->in_flight.size())
                                      < shared_sema_cache_t::max_snaps) {
                        // Build the deepest prefix candidate that still has enough remaining TUs (or deepest in daemon mode).
                        for (std::size_t ci = 0u; ci < cands.size(); ++ci) {
                            if (!cands[ci].shared)
                                continue;
                            if (daemon_ctx == nullptr) {
                                auto rit = remaining_chain_uses.find(cands[ci].chain_hash);
                                if (rit == remaining_chain_uses.end() || rit->second < snap_min_cnt)
                                    continue;
                            }
                            build_idx = ci;
                            shared_sema_cache->in_flight.insert(cands[ci].key);
                            do_build = true;
                            break;
                        }
                    }
                }
                if (do_build) {
                    shared_sema_cache->misses.fetch_add(1u, std::memory_order_relaxed);
                    const snap_cand_t&       bc     = cands[build_idx];
                    xf::interner_base_view_t xfi_bv = has_image ? img_ptr->interner_base() : xf::interner_base_view_t{};
                    auto                     built  = xf::build_sema_snapshot(
                        bc.key,
                        std::span<const xf::token_t>(toks.data(), bc.end_tok),
                        interner,
                        has_image ? &xfi_bv : nullptr,
                        char_is_signed,
                        tu_is_cpp);
                    {
                        std::lock_guard<std::mutex> lk(shared_sema_cache->mu);
                        shared_sema_cache->in_flight.erase(bc.key);
                        if (built != nullptr && built->valid) {
                            auto [it, ins] = shared_sema_cache->snaps.emplace(bc.key, built);
                            mounted_snap   = it->second;
                            if (ins && daemon_ctx == nullptr && bc.chain_hash != 0u)
                                chain_to_snap_keys[bc.chain_hash].push_back(bc.key);
                        }
                    }
                    shared_sema_cache->cv.notify_all();
                }

                if (mounted_snap != nullptr && mounted_snap->valid && mounted_snap->prefix_tok_count < toks.size()) {
                    post_interner.emplace();
                    post_interner->attach_base(mounted_snap->interner_img.view());
#ifdef XF_VERIFY_MEMO
                    assert(mounted_snap->prefix_toks.size() == mounted_snap->prefix_tok_count + 1u
                           && "XF_VERIFY_MEMO: snapshot prefix_toks size mismatch");
                    for (std::size_t pi = 0u; pi < mounted_snap->prefix_tok_count; ++pi) {
                        const xf::token_t& a = toks[pi];
                        const xf::token_t& b = mounted_snap->prefix_toks[pi];
                        assert(a.kind == b.kind && a.flags == b.flags && a.len == b.len
                               && "XF_VERIFY_MEMO: snapshot prefix token mismatch");
                        if (a.sym != xf::sym_invalid || b.sym != xf::sym_invalid) {
                            assert(a.sym != xf::sym_invalid && b.sym != xf::sym_invalid
                                   && interner.view(a.sym) == post_interner->view(b.sym)
                                   && "XF_VERIFY_MEMO: snapshot prefix symbol mismatch");
                        }
                    }
#endif
                    std::vector<xf::sym_id_t> sym_remap(interner.size() + 1u, xf::sym_invalid);
                    xf::u32                   base_lim = interner.base_size();
                    std::size_t               suff_len = toks.size() - mounted_snap->prefix_tok_count;
                    suff_toks.resize_uninit(suff_len);
                    for (std::size_t k = 0u; k < suff_len; ++k) {
                        xf::token_t t = toks[mounted_snap->prefix_tok_count + k];
                        t.aux         = 0u;
                        if (t.sym != xf::sym_invalid && t.sym > base_lim) {
                            xf::sym_id_t m = sym_remap[t.sym];
                            if (m == xf::sym_invalid) {
                                m                = post_interner->intern(interner.view(t.sym));
                                sym_remap[t.sym] = m;
                            }
                            t.sym = m;
                        }
                        suff_toks[k] = t;
                    }
                    sym_remap.clear();
                    sym_remap.shrink_to_fit();

                    std::ostringstream snap_err;
                    xf::diag_engine_t  snap_diag(tu_sm, &snap_err);
                    tu_ptr = std::make_unique<xf::tu_t>(char_is_signed, tu_is_cpp);
                    xf::undo_log_t undo;
                    xf::sema_t     sema(*tu_ptr, *post_interner, snap_diag, undo);
                    sema.mount_snapshot(*mounted_snap);
                    if (tu_odr_ok) {
                        sema.set_odr_probe(xf::odr_probe_t{
                            &shared_odr_cache,
                            &odr_probe_is_empty,
                            &odr_probe_contains,
                            &odr_probe_on_skip,
                            tu_lookup_digest,
                            base_dialect_flags,
                        });
                        sema.set_shared_eval_cache(&shared_eval_cache, tu_lookup_digest, base_dialect_flags,
                                                   mode == driver_mode_t::syntax_only);
                    }
                    xf::parser_t parser(suff_toks, sema);
                    parser.parse_translation_unit(true);
                    if (sema.snapshot_bailout()) {
                        shared_sema_cache->bailouts.fetch_add(1u, std::memory_order_relaxed);
                        tu_ptr.reset();
                        mounted_snap.reset();
                        post_interner.reset();
                        suff_toks.release();
                    } else {
                        if (snap_diag.has_errors()) {
                            std::string err_s_txt = snap_err.str();
                            (*diag_stream) << err_s_txt;
                            pt.stop(parse_wall_ns, parse_user_ns, self_rusage_who);
                            finish(1);
                            return;
                        }
                        active_interner = &(*post_interner);
                        parsed_via_snap = true;
                        // Snapshot succeeded; return raw full-TU token buffer to the pool immediately.
                        toks = {};
                        fast_toks.release();
                        slow_tok_guard.release();
                    }
                }
            }

            if (!parsed_via_snap) {
                tu_ptr = std::make_unique<xf::tu_t>(char_is_signed, tu_is_cpp);
                xf::undo_log_t undo;
                xf::sema_t     sema(*tu_ptr, interner, tu_diag, undo);
                if (tu_odr_ok) {
                    sema.set_odr_probe(xf::odr_probe_t{
                        &shared_odr_cache,
                        &odr_probe_is_empty,
                        &odr_probe_contains,
                        &odr_probe_on_skip,
                        tu_lookup_digest,
                        base_dialect_flags,
                    });
                    sema.set_shared_eval_cache(&shared_eval_cache, tu_lookup_digest, base_dialect_flags,
                                               mode == driver_mode_t::syntax_only);
                }
                xf::parser_t parser(toks, sema);
                parser.parse_translation_unit(true);
            }

            snap_guard.release();
            xf::tu_t& tu = *tu_ptr;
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
                               << " tokens=" << tok_count << '\n';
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
                if (allow_tail_odr_skip)
                    lopts.odr_readers_remaining = &remaining_lower_tus;
            }
            mod = xf::ir::lower_tu(tu, *active_interner, tu_diag, lopts);
            if (tu_diag.has_errors()) {
                finish(1);
                return;
            }
        }
        // Release source file texts before backend runs (`tu_ptr`, `interner`, `post_interner`,
        // and `mounted_snap` are already destroyed above).
        tu_sm.clear();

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
            if (!write_text_file(out_file, xir, tu_diag, *stat_stream)) {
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
                if (!write_text_file(out_file, llvm_ir, tu_diag, *stat_stream)) {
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
        nopts.threads    = (daemon_ctx != nullptr && effective_jobs > 1u) ? 1u : 0u;
        nopts.emit_asm   = (mode == driver_mode_t::compile_asm);
        if (tu_odr_ok) {
            nopts.odr_cache = &shared_odr_cache;
            if (allow_tail_odr_skip)
                nopts.odr_readers_remaining = &remaining_cg_tus;
        }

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
            if (!write_text_file(out_file, nres.asm_text, tu_diag, *stat_stream)) {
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
            if (daemon_ctx != nullptr) {
                if (!outcomes[i].stdout_text.empty())
                    out_s << outcomes[i].stdout_text;
                if (!outcomes[i].stderr_text.empty())
                    err_s << outcomes[i].stderr_text;
            }
            if (outcomes[i].rc != 0)
                return outcomes[i].rc;
        }
    } else {
        // Longest-Processing-Time-First (LPT) dispatch by source size + direct #include count
        // using single-syscall stat + 2 KiB head read (avoids 33 std::ifstream opens before wave 0).
        std::vector<std::pair<std::uintmax_t, std::size_t>> ranked;
        ranked.reserve(src_jobs.size());
        char hdr_buf[2048];
        for (std::size_t i = 0u; i < src_jobs.size(); ++i) {
            struct stat    st {};
            std::uintmax_t sz   = (::stat(src_jobs[i].path.c_str(), &st) == 0)
                                      ? static_cast<std::uintmax_t>(st.st_size)
                                      : 0u;
            std::uintmax_t incs = 0u;
            int            fd   = ::open(src_jobs[i].path.c_str(), O_RDONLY);
            if (fd >= 0) {
                ssize_t n = ::read(fd, hdr_buf, sizeof(hdr_buf));
                ::close(fd);
                if (n > 0) {
                    std::string_view sv(hdr_buf, static_cast<std::size_t>(n));
                    std::size_t      pos = 0u;
                    while ((pos = sv.find("#include", pos)) != std::string_view::npos) {
                        ++incs;
                        pos += 8u;
                    }
                }
            }
            ranked.emplace_back(sz + incs * 4096u, i);
        }
        std::stable_sort(ranked.begin(), ranked.end(),
                         [](const auto& a, const auto& b) { return a.first > b.first; });
        // Memory-balanced LPT wave dispatch: launch the top critical-path stragglers in wave 0
        // paired with medium TUs (instead of piling all `effective_jobs` heaviest TUs into
        // parse+sema simultaneously), then dispatch remaining heavy TUs descending and tiny TUs last.
        if (ranked.size() > effective_jobs && effective_jobs >= 6u) {
            const std::size_t top_k = std::min<std::size_t>(
                ranked.size(), std::max<std::size_t>(4u, effective_jobs / 3u));
            const std::size_t rest_n     = ranked.size() - top_k;
            const std::size_t mid        = top_k + rest_n / 2u;
            const std::size_t wave0_fill = std::min<std::size_t>(effective_jobs - top_k, ranked.size() - mid);

            std::vector<std::pair<std::uintmax_t, std::size_t>> ordered;
            ordered.reserve(ranked.size());
            for (std::size_t i = 0u; i < top_k; ++i)
                ordered.push_back(ranked[i]);
            for (std::size_t i = 0u; i < wave0_fill; ++i)
                ordered.push_back(ranked[mid + i]);
            for (std::size_t i = top_k; i < mid; ++i)
                ordered.push_back(ranked[i]);
            for (std::size_t i = mid + wave0_fill; i < ranked.size(); ++i)
                ordered.push_back(ranked[i]);
            ranked.swap(ordered);
        }

        struct batch_help_guard_t {
            bool active = false;
            explicit batch_help_guard_t(bool enable) noexcept : active(enable) {
                if (active)
                    xf::thread_pool_t::global().begin_batch_helping();
            }
            ~batch_help_guard_t() noexcept {
                if (active)
                    xf::thread_pool_t::global().end_batch_helping();
            }
        } help_guard(daemon_ctx == nullptr);

        const bool want_parallel_madvise =
#if !defined(__SANITIZE_ADDRESS__) && !(defined(__has_feature) && __has_feature(address_sanitizer)) \
    && !defined(__SANITIZE_THREAD__) && !(defined(__has_feature) && __has_feature(thread_sanitizer))
            (fast_exit && daemon_ctx == nullptr && std::getenv("XF_NO_FAST_EXIT") == nullptr);
#else
            false;
#endif

        std::vector<std::thread> workers;
        workers.reserve(effective_jobs);
        for (xf::u32 w = 0u; w < effective_jobs; ++w) {
            workers.emplace_back([&]() {
                for (;;) {
                    std::size_t slot = next_job.fetch_add(1u, std::memory_order_relaxed);
                    if (slot >= ranked.size())
                        break;
                    compile_one(ranked[slot].second);
                }
                if (daemon_ctx == nullptr) {
                    if (want_parallel_madvise)
                        xf::flush_thread_arena_stash();
                    if (active_workers.fetch_sub(1u, std::memory_order_acq_rel) == 1u) {
                        if (want_parallel_madvise) {
                            std::vector<xf::madvise_span_t> extra_spans;
                            {
                                std::lock_guard<std::mutex> lk(slow_tok_pool.mu);
                                extra_spans.reserve(slow_tok_pool.pool.size());
                                for (const auto& v : slow_tok_pool.pool) {
                                    if (v.capacity() >= 16384u) {
                                        std::uintptr_t p0 = reinterpret_cast<std::uintptr_t>(v.data());
                                        std::uintptr_t p1 = p0 + v.capacity() * sizeof(xf::token_t);
                                        std::uintptr_t a0 = (p0 + 4095u) & ~std::uintptr_t{4095};
                                        std::uintptr_t a1 = p1 & ~std::uintptr_t{4095};
                                        if (a1 > a0)
                                            extra_spans.push_back(xf::madvise_span_t{reinterpret_cast<void*>(a0), a1 - a0});
                                    }
                                }
                            }
                            xf::release_arena_pool_parallel(effective_jobs, extra_spans.data(), extra_spans.size());
                        }
                        xf::thread_pool_t::global().finish_batch_helping();
                    } else {
                        xf::thread_pool_t::global().help_batch_until_done();
                    }
                } else {
                    active_workers.fetch_sub(1u, std::memory_order_relaxed);
                }
            });
        }
        for (std::thread& th : workers)
            th.join();

        int first_err = 0;
        for (std::size_t i = 0u; i < src_jobs.size(); ++i) {
            if (!outcomes[i].stdout_text.empty())
                out_s << outcomes[i].stdout_text;
            if (!outcomes[i].stderr_text.empty())
                err_s << outcomes[i].stderr_text;
            if (outcomes[i].rc != 0 && first_err == 0)
                first_err = outcomes[i].rc;
        }
        if (first_err != 0)
            return first_err;
    }

    if (!odr_shard_path.empty() && shared_odr_cache.stats().published > odr_pub_before)
        shared_odr_cache.save_file(odr_shard_path);
    if (!eval_shard_path.empty()
        && (shared_eval_cache.concept_stores.load(std::memory_order_relaxed)
            + shared_eval_cache.var_stores.load(std::memory_order_relaxed)) > eval_pub_before) {
        shared_eval_cache.save_file(eval_shard_path);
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
        char    sbuf[192];
        int     sn = std::snprintf(sbuf, sizeof(sbuf),
                                   "[batch-summary] tus=%zu jobs=%u wall=%.2f ms self_user=%.2f ms child_user=%.2f ms\n",
                                   src_jobs.size(), effective_jobs,
                                   static_cast<double>(batch_w) / 1e6,
                                   static_cast<double>(batch_u) / 1e6,
                                   static_cast<double>(batch_cu) / 1e6);
        if (sn > 0)
            err_s.write(sbuf, sn);
    }

    if (print_odr_stats) {
        xf::ir::odr_stats_t ost = shared_odr_cache.stats();
        out_s << "odr_entries=" << ost.entries
              << " odr_sema_skips=" << ost.sema_skips
              << " odr_ir_hits=" << ost.ir_hits
              << " odr_ir_misses=" << ost.ir_misses
              << " odr_published=" << ost.published
              << " odr_cg_entries=" << ost.cg_entries
              << " odr_cg_hits=" << ost.cg_hits
              << " odr_cg_misses=" << ost.cg_misses
              << " sema_concept_hits=" << shared_eval_cache.concept_hits.load(std::memory_order_relaxed)
              << " sema_var_hits=" << shared_eval_cache.var_hits.load(std::memory_order_relaxed)
              << " sema_odr_hits=" << shared_eval_cache.sema_odr_hits.load(std::memory_order_relaxed) << '\n';
    }

    auto maybe_fast_exit = [&](int rc) -> int {
#if !defined(__SANITIZE_ADDRESS__) && !(defined(__has_feature) && __has_feature(address_sanitizer)) \
    && !defined(__SANITIZE_THREAD__) && !(defined(__has_feature) && __has_feature(thread_sanitizer))
        if (fast_exit && daemon_ctx == nullptr && std::getenv("XF_NO_FAST_EXIT") == nullptr) {
            tmp.cleanup();
            out_s.flush();
            err_s.flush();
            std::fflush(nullptr);
            std::_Exit(rc);
        }
#else
        (void)fast_exit;
#endif
        return rc;
    };

    if (mode != driver_mode_t::link)
        return maybe_fast_exit(0);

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
        return maybe_fast_exit(rc);
    }

    return maybe_fast_exit(0);
}

int run_daemon_server(const std::string& sock_path) {
    if (sock_path.empty() || sock_path.size() >= sizeof(sockaddr_un{}.sun_path)) {
        std::cerr << "xf: invalid daemon socket path: " << sock_path << '\n';
        return 1;
    }

    std::signal(SIGPIPE, SIG_IGN);
    ::unlink(sock_path.c_str());

    int sfd = ::socket(AF_UNIX, SOCK_STREAM, 0);
    if (sfd < 0) {
        std::cerr << "xf: socket() failed\n";
        return 1;
    }

    sockaddr_un addr{};
    addr.sun_family = AF_UNIX;
    std::memcpy(addr.sun_path, sock_path.data(), sock_path.size() + 1u);
    if (::bind(sfd, reinterpret_cast<const sockaddr*>(&addr), sizeof(addr)) != 0) {
        std::cerr << "xf: bind(" << sock_path << ") failed\n";
        ::close(sfd);
        return 1;
    }
    ::chmod(sock_path.c_str(), 0600);
    if (::listen(sfd, 128) != 0) {
        std::cerr << "xf: listen() failed\n";
        ::close(sfd);
        ::unlink(sock_path.c_str());
        return 1;
    }

    daemon_state_t          state;
    unsigned                hc          = std::thread::hardware_concurrency();
    xf::u32                 max_workers = hc > 0u ? hc : 4u;
    std::mutex              w_mu;
    std::condition_variable w_cv;
    xf::u32                 active_workers = 0u;

    for (;;) {
        int cfd = ::accept(sfd, nullptr, nullptr);
        if (cfd < 0) {
            if (errno == EINTR)
                continue;
            break;
        }

        xf::u8 cmd = 0u;
        if (!read_exact(cfd, &cmd, 1u)) {
            ::close(cfd);
            continue;
        }

        if (cmd == 'S') {
            xf::i32 rc = 0;
            write_exact(cfd, &rc, 4u);
            ::close(cfd);
            break;
        }

        if (cmd != 'R') {
            ::close(cfd);
            continue;
        }

        std::string              req_cwd;
        xf::u32                  req_argc = 0u;
        std::vector<std::string> req_args;
        bool                     ok = read_frame_str(cfd, req_cwd) && read_exact(cfd, &req_argc, 4u)
                                   && req_argc <= 65536u;
        if (ok) {
            req_args.reserve(req_argc);
            for (xf::u32 ai = 0u; ai < req_argc && ok; ++ai) {
                std::string a;
                ok = read_frame_str(cfd, a);
                if (ok)
                    req_args.push_back(std::move(a));
            }
        }
        if (!ok) {
            ::close(cfd);
            continue;
        }

        {
            std::unique_lock<std::mutex> lk(w_mu);
            w_cv.wait(lk, [&]() { return active_workers < max_workers; });
            ++active_workers;
        }

        std::thread([cfd,
                     req_cwd  = std::move(req_cwd),
                     req_args = std::move(req_args),
                     &state,
                     &w_mu,
                     &w_cv,
                     &active_workers]() {
            std::ostringstream out_ss;
            std::ostringstream err_ss;
            xf::i32            rc = static_cast<xf::i32>(run_compile(req_args, req_cwd, out_ss, err_ss, &state));
            std::string        os = out_ss.str();
            std::string        es = err_ss.str();
            write_exact(cfd, &rc, 4u);
            write_frame_str(cfd, os);
            write_frame_str(cfd, es);
            ::close(cfd);

            {
                std::lock_guard<std::mutex> lk(w_mu);
                --active_workers;
            }
            w_cv.notify_all();
        }).detach();
    }

    {
        std::unique_lock<std::mutex> lk(w_mu);
        w_cv.wait(lk, [&]() { return active_workers == 0u; });
    }
    ::close(sfd);
    ::unlink(sock_path.c_str());
    return 0;
}

int run_daemon_stop(const std::string& sock_path) {
    int fd = connect_unix_sock(sock_path);
    if (fd < 0) {
        std::cerr << "xf: failed to connect to daemon socket '" << sock_path << "'\n";
        return 1;
    }
    xf::u8  cmd = 'S';
    xf::i32 rc  = 1;
    bool    ok  = write_exact(fd, &cmd, 1u) && read_exact(fd, &rc, 4u);
    ::close(fd);
    return ok ? static_cast<int>(rc) : 1;
}

int run_daemon_client(const std::string& sock_path, const std::vector<std::string>& args) {
    int fd = connect_unix_sock(sock_path);
    if (fd < 0)
        return -1;

    std::error_code ec;
    std::string     cwd = fs::current_path(ec).string();
    xf::u8          cmd = 'R';
    xf::u32         ac  = static_cast<xf::u32>(args.size());
    bool            ok  = write_exact(fd, &cmd, 1u) && write_frame_str(fd, cwd) && write_exact(fd, &ac, 4u);
    for (const std::string& a : args) {
        if (!ok)
            break;
        ok = write_frame_str(fd, a);
    }

    xf::i32     rc = 1;
    std::string out_s;
    std::string err_s;
    if (ok)
        ok = read_exact(fd, &rc, 4u) && read_frame_str(fd, out_s) && read_frame_str(fd, err_s);
    ::close(fd);

    if (!ok)
        return -1;
    if (!out_s.empty())
        std::cout.write(out_s.data(), static_cast<std::streamsize>(out_s.size()));
    if (!err_s.empty())
        std::cerr.write(err_s.data(), static_cast<std::streamsize>(err_s.size()));
    return static_cast<int>(rc);
}

} // namespace

int main(int argc, char** argv) {
#if defined(__GLIBC__)
    // Keep medium per-TU vectors (< 8 MiB) in glibc heap arenas across batch/daemon TUs
    // while letting multi-megabyte overflow token/IR buffers return to the OS on release.
    ::mallopt(M_MMAP_THRESHOLD, 8 * 1024 * 1024);
    ::mallopt(M_TRIM_THRESHOLD, -1);
#endif
    std::string              daemon_listen;
    std::string              daemon_stop;
    std::string              daemon_use;
    bool                     daemon_use_explicit = false;
    std::vector<std::string> fwd_args;
    fwd_args.reserve(static_cast<std::size_t>(argc));

    for (int i = 1; i < argc; ++i) {
        std::string_view arg(argv[i]);
        if (arg == "--daemon" && i + 1 < argc) {
            daemon_listen = argv[++i];
            continue;
        }
        if (arg.starts_with("--daemon=")) {
            daemon_listen = std::string(arg.substr(9u));
            continue;
        }
        if (arg == "--daemon-stop" && i + 1 < argc) {
            daemon_stop = argv[++i];
            continue;
        }
        if (arg.starts_with("--daemon-stop=")) {
            daemon_stop = std::string(arg.substr(14u));
            continue;
        }
        if (arg == "--use-daemon" && i + 1 < argc) {
            daemon_use          = argv[++i];
            daemon_use_explicit = true;
            continue;
        }
        if (arg.starts_with("--use-daemon=")) {
            daemon_use          = std::string(arg.substr(13u));
            daemon_use_explicit = true;
            continue;
        }
        fwd_args.emplace_back(arg);
    }

    if (!daemon_listen.empty())
        return run_daemon_server(daemon_listen);
    if (!daemon_stop.empty())
        return run_daemon_stop(daemon_stop);

    if (daemon_use.empty()) {
        if (const char* env_d = std::getenv("XF_DAEMON"); env_d != nullptr && env_d[0] != '\0')
            daemon_use = env_d;
    }
    if (!daemon_use.empty()) {
        int rc = run_daemon_client(daemon_use, fwd_args);
        if (rc >= 0)
            return rc;
        if (daemon_use_explicit) {
            std::cerr << "xf: failed to communicate with daemon '" << daemon_use << "'\n";
            return 1;
        }
    }

    return run_compile(fwd_args, {}, std::cout, std::cerr, nullptr, true);
}
