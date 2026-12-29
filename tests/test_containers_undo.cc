#include <cassert>
#include <string>
#include <vector>

#include "xf/support/marks.hh"
#include "xf/support/small_vec.hh"
#include "xf/support/string_map.hh"
#include "xf/support/undo_log.hh"

namespace {

void test_small_vec() {
    xf::small_vec_t<int, 4> v;
    assert(v.empty());
    assert(v.is_inline());

    for (int i = 0; i < 4; ++i)
        v.push_back(i * 10);
    assert(v.size() == 4);
    assert(v.is_inline());
    assert(v.front() == 0 && v.back() == 30);

    // Spill to slab storage.
    for (int i = 4; i < 32; ++i)
        v.push_back(i * 10);
    assert(!v.is_inline());
    assert(v.size() == 32);
    for (int i = 0; i < 32; ++i)
        assert(v[static_cast<std::size_t>(i)] == i * 10);

    // Copy and move.
    xf::small_vec_t<int, 4> copy(v);
    assert(copy.size() == 32 && copy[31] == 310);

    xf::small_vec_t<int, 4> moved(std::move(copy));
    assert(moved.size() == 32 && moved[15] == 150);
    assert(copy.empty() && copy.is_inline());

    moved.resize(10);
    assert(moved.size() == 10 && moved.back() == 90);
    moved.pop_back();
    assert(moved.size() == 9 && moved.back() == 80);
    moved.clear();
    assert(moved.empty());
}

void test_string_map() {
    xf::arena_t          shared_arena;
    xf::string_map_t<int> m(16u, &shared_arena);

    assert(m.empty());
    assert(m.find("missing") == nullptr);

    auto [p1, ins1] = m.insert("alpha", 10);
    assert(ins1 && *p1 == 10);
    auto [p2, ins2] = m.insert("alpha", 20);
    assert(!ins2 && *p2 == 10);

    for (int i = 0; i < 1000; ++i) {
        std::string key = "k_" + std::to_string(i);
        auto [vp, ok]   = m.emplace(key, i * 3);
        assert(ok && *vp == i * 3);
    }

    assert(m.size() == 1001);
    for (int i = 0; i < 1000; ++i) {
        std::string key = "k_" + std::to_string(i);
        int*        vp  = m.find(key);
        assert(vp != nullptr && *vp == i * 3);
    }

    m.clear();
    assert(m.empty());
    assert(m.find("alpha") == nullptr);
}

void test_marks() {
    xf::marks_t<> m(16u);
    assert(!m.is_marked(5));
    assert(m.mark(5));
    assert(!m.mark(5));
    assert(m.is_marked(5));

    m.unmark(5);
    assert(!m.is_marked(5));
    assert(m.mark(100));
    assert(m.is_marked(100));

    xf::u32 g0 = m.generation();
    m.clear();
    assert(m.generation() == g0 + 1u);
    assert(!m.is_marked(100));
    assert(m.mark(100));
}

void test_undo_log_rollback_and_nesting() {
    xf::undo_log_t   log;
    int              x     = 1;
    xf::u8           flag  = 0;
    const char*      ptr   = "init";
    std::vector<int> items = {10, 20};

    // Outside a transaction, save/set record nothing.
    log.set(x, 2);
    assert(x == 2);
    assert(log.pending_entries() == 0);

    // Simple RAII rollback on scope exit.
    {
        auto tx = log.begin();
        assert(log.depth() == 1);
        log.set(x, 100);
        log.set(x, 200);
        log.set(flag, xf::u8{7});
        log.set(ptr, "mutated");
        log.save_size(items);
        items.push_back(30);
        items.push_back(40);
        assert(x == 200 && flag == 7 && items.size() == 4);
    }
    assert(log.depth() == 0);
    assert(log.pending_entries() == 0);
    assert(x == 2);
    assert(flag == 0);
    assert(std::string_view(ptr) == "init");
    assert(items.size() == 2 && items[0] == 10 && items[1] == 20);

    // Nested transactions: inner commits, outer rolls back -> BOTH rolled back!
    {
        auto outer = log.begin();
        log.set(x, 50);
        {
            auto inner = log.begin();
            log.set(x, 60);
            log.set(flag, xf::u8{9});
            inner.commit();
        }
        assert(x == 60 && flag == 9);
        assert(log.depth() == 1);
        assert(log.pending_entries() > 0);
        // outer rolls back on exit
    }
    assert(log.depth() == 0);
    assert(log.pending_entries() == 0);
    assert(x == 2 && flag == 0);

    // Nested transactions: inner rolls back, outer commits -> outer kept, inner undone!
    {
        auto outer = log.begin();
        log.set(x, 77);
        {
            auto inner = log.begin();
            log.set(x, 88);
            log.set(flag, xf::u8{3});
            inner.rollback();
        }
        assert(x == 77 && flag == 0);
        outer.commit();
    }
    assert(log.depth() == 0);
    assert(log.pending_entries() == 0);
    assert(x == 77 && flag == 0);
}

} // namespace

int main() {
    test_small_vec();
    test_string_map();
    test_marks();
    test_undo_log_rollback_and_nesting();

    return 0;
}
