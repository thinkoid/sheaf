#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "xf/lex/token_image.hh"

namespace {

void print_usage(std::ostream& out) {
    out << "usage: xf-img -o <out.xfi> [--c] <logical_name=path> ...\n";
}

} // namespace

int main(int argc, char** argv) {
    std::string                                    out_path;
    bool                                           cpp_mode = true;
    std::vector<std::pair<std::string, std::string>> entries;

    for (int i = 1; i < argc; ++i) {
        std::string_view arg(argv[i]);
        if (arg == "-o" && i + 1 < argc) {
            out_path = argv[++i];
        } else if (arg == "--c") {
            cpp_mode = false;
        } else if (arg == "--help" || arg == "-h") {
            print_usage(std::cout);
            return 0;
        } else {
            std::size_t eq = arg.find('=');
            if (eq == std::string_view::npos) {
                entries.emplace_back(std::string(arg), std::string(arg));
            } else {
                entries.emplace_back(std::string(arg.substr(0, eq)), std::string(arg.substr(eq + 1u)));
            }
        }
    }

    if (out_path.empty() || entries.empty()) {
        print_usage(std::cerr);
        return 1;
    }

    xf::token_image_builder_t builder(cpp_mode);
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

    return 0;
}
