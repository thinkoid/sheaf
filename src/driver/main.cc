#include <fstream>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

#include "xf/front/parser.hh"
#include "xf/front/sema.hh"
#include "xf/lex/pp.hh"
#include "xf/lex/token_image.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/source_map.hh"
#include "xf/support/undo_log.hh"

namespace {

void print_usage(std::ostream& out) {
    out << "usage: xf [options] <input>\n"
        << "  -E                 preprocess only\n"
        << "  -P                 omit line markers in -E output\n"
        << "  -fsyntax-only      parse and type-check without codegen\n"
        << "  --ast-stats        print AST/Sema arena memory stats\n"
        << "  -I<dir>            add include search directory\n"
        << "  -isystem <dir>     add system include search directory\n"
        << "  -D<name>[=val]     define object-like macro\n"
        << "  -U<name>           undefine macro\n"
        << "  -std=<std>         select C or C++ mode (default c++23)\n"
        << "  -fsigned-char      treat plain char as signed\n"
        << "  -funsigned-char    treat plain char as unsigned\n"
        << "  -nostdinc          do not add default /usr/include search path\n"
        << "  --image <file.xfi> attach pre-tokenized header overlay image\n"
        << "  -o <file>          write output to file\n"
        << "  --version          print compiler version\n"
        << "  --help             print this help message\n";
}

} // namespace

int main(int argc, char** argv) {
    xf::source_map_t  sm;
    xf::diag_engine_t diag(sm, &std::cerr);

    bool                     mode_preprocess  = false;
    bool                     mode_syntax_only = false;
    bool                     print_ast_stats  = false;
    bool                     no_stdinc        = false;
#if defined(__aarch64__)
    bool                     char_is_signed   = false;
#else
    bool                     char_is_signed   = true;
#endif
    std::string              input_path;
    std::string              output_path;
    std::string              image_path;
    std::vector<std::string> raw_defines;
    xf::pp_config_t          pp_cfg;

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
            mode_preprocess = true;
            continue;
        }
        if (arg == "-fsyntax-only") {
            mode_syntax_only = true;
            continue;
        }
        if (arg == "--ast-stats") {
            print_ast_stats = true;
            continue;
        }
        if (arg == "-P") {
            continue;
        }
        if (arg == "-fsigned-char") {
            char_is_signed = true;
            continue;
        }
        if (arg == "-funsigned-char") {
            char_is_signed = false;
            continue;
        }
        if (arg == "-nostdinc") {
            no_stdinc = true;
            continue;
        }
        if (arg == "-I" && i + 1 < argc) {
            pp_cfg.include_dirs.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-I") && arg.size() > 2u) {
            pp_cfg.include_dirs.emplace_back(arg.substr(2u));
            continue;
        }
        if (arg == "-isystem" && i + 1 < argc) {
            pp_cfg.system_dirs.emplace_back(argv[++i]);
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
            pp_cfg.undefs.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-U") && arg.size() > 2u) {
            pp_cfg.undefs.emplace_back(arg.substr(2u));
            continue;
        }
        if (arg.starts_with("-std=")) {
            std::string_view s = arg.substr(5u);
            pp_cfg.cpp_mode    = s.find("++") != std::string_view::npos;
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
        if (!arg.empty() && arg[0] != '-') {
            input_path = std::string(arg);
            continue;
        }

        diag.error(xf::span_t{}, "unknown option: " + std::string(arg));
        return 1;
    }

    if (input_path.empty()) {
        print_usage(std::cout);
        return 0;
    }

    if (!mode_preprocess && !mode_syntax_only) {
        diag.error(xf::span_t{}, "only -E and -fsyntax-only modes are implemented in Phase 2");
        return 1;
    }

    if (!no_stdinc)
        pp_cfg.system_dirs.emplace_back("/usr/include");

    xf::interner_t         interner;
    xf::token_image_file_t img_file;

    if (!image_path.empty()) {
        auto opened = xf::token_image_file_t::open(image_path);
        if (!opened.has_value()) {
            diag.error(xf::span_t{}, opened.error());
            return 1;
        }
        img_file = std::move(*opened);
        interner.attach_base(img_file.interner_base());
        pp_cfg.header_image = &img_file;
    }

    auto loaded = sm.load_file(input_path);
    if (!loaded.has_value()) {
        diag.error(xf::span_t{}, loaded.error());
        return 1;
    }

    xf::preprocessor_t pp(sm, interner, diag, std::move(pp_cfg));
    for (const std::string& spec : raw_defines)
        pp.define_from_cli(spec);

    std::vector<xf::token_t> toks = pp.preprocess_file(*loaded);
    if (diag.has_errors())
        return 1;

    if (mode_preprocess) {
        std::string text = xf::format_preprocessed(toks, interner);

        if (!output_path.empty() && output_path != "-") {
            std::ofstream out(output_path, std::ios::out | std::ios::binary | std::ios::trunc);
            if (!out) {
                diag.error(xf::span_t{}, "cannot open output file '" + output_path + "'");
                return 1;
            }
            out.write(text.data(), static_cast<std::streamsize>(text.size()));
            if (!out) {
                diag.error(xf::span_t{}, "failed writing '" + output_path + "'");
                return 1;
            }
        } else {
            std::cout << text;
        }

        return 0;
    }

    xf::tu_t       tu(char_is_signed);
    xf::undo_log_t undo;
    xf::sema_t     sema(tu, interner, diag, undo);
    xf::parser_t   parser(toks, sema);

    parser.parse_translation_unit();
    if (diag.has_errors())
        return 1;

    if (print_ast_stats) {
        std::size_t src_bytes = 0u;
        for (xf::file_id_t fid = 1u; fid <= sm.file_count(); ++fid)
            src_bytes += sm.content(fid).size();

        std::cout << "ast_bytes=" << tu.ast_bytes()
                  << " sema_bytes=" << tu.sema_bytes()
                  << " src_bytes=" << src_bytes
                  << " decls=" << tu.decls.size()
                  << " tokens=" << toks.size() << '\n';
    }

    return 0;
}
