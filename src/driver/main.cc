#include <iostream>
#include <string_view>

#include "xf/support/diag.hh"
#include "xf/support/source_map.hh"

namespace {

void print_usage(std::ostream& out) {
    out << "usage: xf [options]\n"
        << "  --version    print compiler version\n"
        << "  --help       print this help message\n";
}

} // namespace

int main(int argc, char** argv) {
    xf::source_map_t  sm;
    xf::diag_engine_t diag(sm, &std::cerr);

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

        diag.error(xf::span_t{}, "unknown option: " + std::string(arg));
        return 1;
    }

    print_usage(std::cout);

    return 0;
}
