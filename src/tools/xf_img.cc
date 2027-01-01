#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "xf/lex/pp.hh"
#include "xf/lex/token_image.hh"

namespace {

std::string find_clang_resource_inc() {
    namespace fs = std::filesystem;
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

void print_usage(std::ostream& out) {
    out << "usage: xf-img -o <out.xfi> [options] [<logical_name=path> ...]\n"
        << "  --stdlib-dir <dir>    recursively pre-tokenize host stdlib header directory\n"
        << "  --precompile          embed pre-expanded clean C++23 stdlib replays (.xfi v4)\n"
        << "  --std=<std>           dialect tag (c++23, c++20, c++17, c23)\n"
        << "  --target=<arch>       target arch tag (aarch64, x86_64)\n"
        << "  --c                   C mode\n"
        << "  --stats               print generated image counts\n";
}

} // namespace

int main(int argc, char** argv) {
    std::string                                      out_path;
    bool                                             cpp_mode   = true;
    bool                                             precompile = false;
    bool                                             show_stats = false;
    xf::u32                                          dflags     = xf::xfi_df_cpp | xf::xfi_df_cxx23;
    std::vector<std::string>                         stdlib_dirs;
    std::vector<std::pair<std::string, std::string>> entries;

    for (int i = 1; i < argc; ++i) {
        std::string_view arg(argv[i]);
        if (arg == "-o" && i + 1 < argc) {
            out_path = argv[++i];
        } else if (arg == "--c") {
            cpp_mode = false;
            dflags   = 0u;
        } else if (arg == "--stats") {
            show_stats = true;
        } else if (arg == "--precompile") {
            precompile = true;
        } else if (arg == "--stdlib-dir" && i + 1 < argc) {
            stdlib_dirs.emplace_back(argv[++i]);
        } else if (arg.starts_with("--stdlib-dir=")) {
            stdlib_dirs.emplace_back(arg.substr(13u));
        } else if (arg.starts_with("--std=")) {
            std::string_view s = arg.substr(6u);
            if (s == "c++23" || s == "gnu++23") {
                cpp_mode = true;
                dflags   = (dflags & ~(xf::xfi_df_cxx17 | xf::xfi_df_cxx20)) | xf::xfi_df_cpp | xf::xfi_df_cxx23;
            } else if (s == "c++20" || s == "gnu++20") {
                cpp_mode = true;
                dflags   = (dflags & ~(xf::xfi_df_cxx17 | xf::xfi_df_cxx23)) | xf::xfi_df_cpp | xf::xfi_df_cxx20;
            } else if (s == "c++17" || s == "gnu++17") {
                cpp_mode = true;
                dflags   = (dflags & ~(xf::xfi_df_cxx20 | xf::xfi_df_cxx23)) | xf::xfi_df_cpp | xf::xfi_df_cxx17;
            } else {
                cpp_mode = false;
                dflags  &= ~xf::xfi_df_cpp;
            }
        } else if (arg.starts_with("--target=")) {
            std::string_view t = arg.substr(9u);
            if (t.starts_with("x86_64") || t == "amd64")
                dflags = (dflags & ~xf::xfi_df_aarch64) | xf::xfi_df_x86_64;
            else
                dflags = (dflags & ~xf::xfi_df_x86_64) | xf::xfi_df_aarch64;
        } else if (arg == "--help" || arg == "-h") {
            print_usage(std::cout);
            return 0;
        } else {
            std::size_t eq = arg.find('=');
            if (eq == std::string_view::npos)
                entries.emplace_back(std::string(arg), std::string(arg));
            else
                entries.emplace_back(std::string(arg.substr(0, eq)), std::string(arg.substr(eq + 1u)));
        }
    }

    if (out_path.empty() || (entries.empty() && stdlib_dirs.empty())) {
        print_usage(std::cerr);
        return 1;
    }

    xf::token_image_builder_t builder(cpp_mode);
    builder.set_dialect_flags(dflags);

    for (const std::string& dir : stdlib_dirs) {
        if (dir.find("/v1") != std::string::npos)
            dflags |= xf::xfi_df_libcxx;
        else
            dflags |= xf::xfi_df_libstd;
        builder.set_dialect_flags(dflags);

        auto added = builder.add_stdlib_dir(dir);
        if (!added.has_value()) {
            std::cerr << "xf-img: error: " << added.error() << '\n';
            return 1;
        }
    }

    for (const auto& [name, path] : entries) {
        std::ifstream in(path, std::ios::in | std::ios::binary);
        if (!in) {
            std::cerr << "xf-img: error: cannot open '" << path << "'\n";
            return 1;
        }
        std::ostringstream buf;
        buf << in.rdbuf();
        builder.add_header(name, buf.str());
    }

    auto res = builder.write_file(out_path);
    if (!res.has_value()) {
        std::cerr << "xf-img: error: " << res.error() << '\n';
        return 1;
    }

    xf::u32 replay_cnt = 0u;
    if (precompile && cpp_mode && !stdlib_dirs.empty()) {
        auto opened = xf::token_image_file_t::open(out_path);
        if (opened.has_value()) {
            xf::shared_pp_cache_t pcache;
            pcache.enable_disk_cache = true;
            std::vector<std::string> sys_dirs = stdlib_dirs;
            if (std::string cinc = find_clang_resource_inc(); !cinc.empty())
                sys_dirs.push_back(std::move(cinc));
            sys_dirs.emplace_back("/usr/local/include");
            sys_dirs.emplace_back("/usr/include");

            static constexpr std::string_view k_hot_headers[] = {
                "algorithm", "array", "atomic", "bit", "cassert", "cstddef", "cstdint",
                "cstring", "deque", "expected", "fstream", "iostream", "limits", "map",
                "memory", "mutex", "optional", "set", "span", "sstream", "string",
                "string_view", "type_traits", "unordered_map", "unordered_set", "utility",
                "variant", "vector",
            };
            for (std::string_view h : k_hot_headers) {
                xf::source_map_t  sm;
                xf::diag_engine_t diag(sm);
                xf::interner_t    in;
                in.attach_base(opened->interner_base());
                xf::pp_config_t cfg;
                cfg.cpp_mode             = true;
                cfg.cpp_std_ver          = 202302u;
                cfg.system_dirs          = sys_dirs;
                cfg.header_image         = &(*opened);
                cfg.expected_image_flags = xf::xfi_df_cpp;
                cfg.shared_cache         = &pcache;
                cfg.shared_state_seed    = 0x5846493450524543ULL;
                std::string src          = "#include <" + std::string(h) + ">\n";
                xf::file_id_t fid        = sm.add_buffer("<precompile>", src);
                xf::preprocessor_t pp(sm, in, diag, std::move(cfg));
                std::vector<xf::token_t> toks;
                pp.preprocess_file_into(fid, toks);
            }
            std::vector<xf::u8> rblob = xf::serialize_pp_replays(pcache, replay_cnt);
            opened->close();
            if (replay_cnt > 0u) {
                builder.set_replay_blob(std::move(rblob), replay_cnt);
                auto res2 = builder.write_file(out_path);
                if (!res2.has_value()) {
                    std::cerr << "xf-img: error: " << res2.error() << '\n';
                    return 1;
                }
            }
        }
    }

    if (show_stats) {
        std::cout << "headers=" << builder.header_count()
                  << " symbols=" << builder.symbol_count()
                  << " tokens=" << builder.token_count()
                  << " replays=" << replay_cnt << '\n';
    }

    return 0;
}
