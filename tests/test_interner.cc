#include <cassert>
#include <string>
#include <vector>

#include "xf/support/interner.hh"

namespace {

void test_interner_basic_and_growth() {
    xf::interner_t in(32u);
    assert(in.size() == 0);
    assert(in.find("alpha") == xf::sym_invalid);

    xf::sym_id_t empty_id = in.intern("");
    assert(empty_id != xf::sym_invalid);
    assert(in.view(empty_id).empty());
    assert(in.c_str(empty_id)[0] == '\0');
    assert(in.intern("") == empty_id);

    xf::sym_id_t     a_id   = in.intern("alpha");
    std::string_view a_view = in.view(a_id);
    assert(a_view == "alpha");
    assert(in.find("alpha") == a_id);
    assert(in.intern("alpha") == a_id);

    // Force multiple rehashes and verify pointer stability of earlier views.
    std::vector<xf::sym_id_t> ids;
    ids.reserve(2000);
    for (int i = 0; i < 2000; ++i) {
        std::string  s  = "sym_" + std::to_string(i) + "_payload";
        xf::sym_id_t id = in.intern(s);
        assert(id != xf::sym_invalid);
        assert(in.view(id) == s);
        assert(in.c_str(id)[s.size()] == '\0');
        ids.push_back(id);
    }

    assert(a_view == "alpha");
    assert(a_view.data() == in.view(a_id).data());

    for (int i = 0; i < 2000; ++i) {
        std::string s = "sym_" + std::to_string(i) + "_payload";
        assert(in.find(s) == ids[static_cast<std::size_t>(i)]);
        assert(in.intern(s) == ids[static_cast<std::size_t>(i)]);
    }

    assert(in.find("sym_nonexistent") == xf::sym_invalid);
}

void test_interner_zero_copy_overlay() {
    xf::interner_t base_builder(64u);
    xf::sym_id_t   kw_int   = base_builder.intern("int");
    xf::sym_id_t   kw_class = base_builder.intern("class");
    xf::sym_id_t   kw_std   = base_builder.intern("std");

    for (int i = 0; i < 300; ++i)
        base_builder.intern("base_sym_" + std::to_string(i));

    xf::interner_image_t img = base_builder.export_image();
    assert(img.count == base_builder.size());

    // Attach read-only base view into a fresh interner.
    xf::interner_t tu(64u);
    tu.attach_base(img.view());
    assert(tu.base_size() == img.count);
    assert(tu.overlay_size() == 0);
    assert(tu.size() == img.count);

    // Base hits must return exact base IDs without allocating overlay symbols.
    assert(tu.find("int") == kw_int);
    assert(tu.intern("int") == kw_int);
    assert(tu.intern("class") == kw_class);
    assert(tu.intern("std") == kw_std);
    assert(tu.overlay_size() == 0);
    assert(tu.view(kw_class) == "class");
    assert(tu.c_str(kw_std)[3] == '\0');

    // New symbols land in overlay with IDs strictly above base_size().
    xf::sym_id_t local_foo = tu.intern("tu_local_foo");
    xf::sym_id_t local_bar = tu.intern("tu_local_bar");
    assert(local_foo == tu.base_size() + 1u);
    assert(local_bar == tu.base_size() + 2u);
    assert(tu.overlay_size() == 2u);
    assert(tu.find("tu_local_foo") == local_foo);
    assert(tu.intern("tu_local_foo") == local_foo);
    assert(tu.view(local_bar) == "tu_local_bar");

    // Chained image export flattens base + overlay cleanly.
    xf::interner_image_t merged = tu.export_image();
    assert(merged.count == tu.size());

    xf::interner_t tu2;
    tu2.attach_base(merged.view());
    assert(tu2.find("int") == kw_int);
    assert(tu2.find("tu_local_foo") == local_foo);
    assert(tu2.find("tu_local_bar") == local_bar);
    assert(tu2.overlay_size() == 0);
}

} // namespace

int main() {
    test_interner_basic_and_growth();
    test_interner_zero_copy_overlay();

    return 0;
}
