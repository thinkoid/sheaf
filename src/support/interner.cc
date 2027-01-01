#include "xf/support/interner.hh"

#include <cassert>
#include <cstring>

#include "xf/support/hash.hh"

namespace xf {

namespace {

std::size_t next_pow2(std::size_t n) noexcept {
    std::size_t p = 16u;
    while (p < n)
        p <<= 1u;

    return p;
}

bool bytes_equal(const char* a, const char* b, std::size_t len) noexcept {
    if (len == 0)
        return true;

    return std::memcmp(a, b, len) == 0;
}

} // namespace

interner_t::interner_t(std::size_t initial_slots) {
    std::size_t cap = next_pow2(initial_slots);
    m_slots.assign(cap, 0u);
    m_slot_mask = static_cast<u32>(cap - 1u);
}

void interner_t::attach_base(interner_base_view_t base) {
    assert(m_entries.empty() && "base image must be attached before interning overlay symbols");
    if (base.count > 0) {
        assert(base.blob != nullptr && base.offsets != nullptr && base.slots != nullptr);
        assert(((base.slot_mask + 1u) & base.slot_mask) == 0);
    }

    m_base = base;
}

std::string_view interner_t::view_in_base(sym_id_t id) const noexcept {
    u32 start = m_base.offsets[id - 1u];
    u32 end   = m_base.offsets[id];
    u32 len   = end - start - 1u; // excludes trailing NUL

    return std::string_view(m_base.blob + start, len);
}

sym_id_t interner_t::find_in_base(std::string_view sv, u64 h, u32 tag) const noexcept {
    if (m_base.count == 0)
        return sym_invalid;

    u32 mask = m_base.slot_mask;
    u32 idx  = static_cast<u32>(h) & mask;

    for (;;) {
        u64 slot = m_base.slots[idx];
        if (slot == 0)
            return sym_invalid;

        if (static_cast<u32>(slot >> 32) == tag) {
            sym_id_t         id = static_cast<sym_id_t>(slot);
            std::string_view s  = view_in_base(id);
            if (s.size() == sv.size() && bytes_equal(s.data(), sv.data(), sv.size()))
                return id;
        }

        idx = (idx + 1u) & mask;
    }
}

sym_id_t interner_t::find_in_overlay(std::string_view sv, u64 h, u32 tag) const noexcept {
    u32 mask = m_slot_mask;
    u32 idx  = static_cast<u32>(h) & mask;

    for (;;) {
        u64 slot = m_slots[idx];
        if (slot == 0)
            return sym_invalid;

        if (static_cast<u32>(slot >> 32) == tag) {
            sym_id_t       id = static_cast<sym_id_t>(slot);
            const entry_t& e  = m_entries[id - m_base.count - 1u];
            if (e.len == sv.size() && bytes_equal(e.ptr, sv.data(), sv.size()))
                return id;
        }

        idx = (idx + 1u) & mask;
    }
}

void interner_t::grow_overlay() {
    std::size_t      new_cap  = m_slots.size() * 2u;
    u32              new_mask = static_cast<u32>(new_cap - 1u);
    std::vector<u64> new_slots(new_cap, 0u);

    for (std::size_t i = 0; i < m_entries.size(); ++i) {
        const entry_t& e   = m_entries[i];
        u64            h   = hash_bytes(e.ptr, e.len);
        sym_id_t       id  = m_base.count + static_cast<u32>(i) + 1u;
        u64            val = (static_cast<u64>(e.tag) << 32) | id;
        u32            idx = static_cast<u32>(h) & new_mask;

        while (new_slots[idx] != 0)
            idx = (idx + 1u) & new_mask;
        new_slots[idx] = val;
    }

    m_slots     = std::move(new_slots);
    m_slot_mask = new_mask;
}

sym_id_t interner_t::find(std::string_view sv) const noexcept {
    u64      h   = hash_str(sv);
    u32      tag = hash_tag32(h);
    sym_id_t id  = find_in_base(sv, h, tag);
    if (id != sym_invalid)
        return id;

    id = find_in_overlay(sv, h, tag);

#ifdef XF_VERIFY_MEMO
    sym_id_t linear = sym_invalid;
    for (u32 i = 1; i <= size(); ++i) {
        if (view(i) == sv) {
            linear = i;
            break;
        }
    }
    assert(id == linear && "XF_VERIFY_MEMO: interner find mismatch");
#endif

    return id;
}

sym_id_t interner_t::intern(std::string_view sv) {
    u64      h   = hash_str(sv);
    u32      tag = hash_tag32(h);
    sym_id_t id  = find_in_base(sv, h, tag);
    if (id != sym_invalid)
        return id;

    if ((m_entries.size() + 1u) * 2u > m_slots.size())
        grow_overlay();

    u32 mask = m_slot_mask;
    u32 idx  = static_cast<u32>(h) & mask;

    for (;;) {
        u64 slot = m_slots[idx];
        if (slot == 0)
            break;

        if (static_cast<u32>(slot >> 32) == tag) {
            sym_id_t       existing = static_cast<sym_id_t>(slot);
            const entry_t& e        = m_entries[existing - m_base.count - 1u];
            if (e.len == sv.size() && bytes_equal(e.ptr, sv.data(), sv.size()))
                return existing;
        }

        idx = (idx + 1u) & mask;
    }

    std::string_view copied = m_strings.copy_string(sv);
    m_entries.push_back(entry_t{copied.data(), static_cast<u32>(copied.size()), tag});

    sym_id_t new_id = m_base.count + static_cast<u32>(m_entries.size());
    m_slots[idx]    = (static_cast<u64>(tag) << 32) | new_id;

#ifdef XF_VERIFY_MEMO
    assert(view(new_id) == sv && "XF_VERIFY_MEMO: interned string view mismatch");
    assert(find(sv) == new_id && "XF_VERIFY_MEMO: interned lookup mismatch");
#endif

    return new_id;
}

std::string_view interner_t::view(sym_id_t id) const noexcept {
    assert(id != sym_invalid && id <= size());
    if (id <= m_base.count)
        return view_in_base(id);

    const entry_t& e = m_entries[id - m_base.count - 1u];

    return std::string_view(e.ptr, e.len);
}

const char* interner_t::c_str(sym_id_t id) const noexcept {
    assert(id != sym_invalid && id <= size());
    if (id <= m_base.count)
        return m_base.blob + m_base.offsets[id - 1u];

    return m_entries[id - m_base.count - 1u].ptr;
}

interner_image_t interner_t::export_image() const {
    interner_image_t img;
    u32              total = size();
    if (total == 0)
        return img;

    img.count = total;
    img.offsets.reserve(total + 1u);

    std::size_t blob_bytes = m_base.blob_size;
    for (const entry_t& e : m_entries)
        blob_bytes += static_cast<std::size_t>(e.len) + 1u;
    img.blob.reserve(blob_bytes);

    if (m_base.count > 0) {
        img.blob.insert(img.blob.end(), m_base.blob, m_base.blob + m_base.blob_size);
        img.offsets.insert(img.offsets.end(), m_base.offsets, m_base.offsets + m_base.count);
    }

    for (const entry_t& e : m_entries) {
        img.offsets.push_back(static_cast<u32>(img.blob.size()));
        img.blob.insert(img.blob.end(), e.ptr, e.ptr + e.len);
        img.blob.push_back('\0');
    }
    img.offsets.push_back(static_cast<u32>(img.blob.size()));

    std::size_t slot_cap  = next_pow2(static_cast<std::size_t>(total) * 2u);
    u32         slot_mask = static_cast<u32>(slot_cap - 1u);
    u32         rehash_from = 1u;
    if (m_base.count > 0u && m_base.slots != nullptr
        && slot_cap == static_cast<std::size_t>(m_base.slot_mask) + 1u) {
        img.slots.assign(m_base.slots, m_base.slots + slot_cap);
        rehash_from = m_base.count + 1u;
    } else {
        img.slots.assign(slot_cap, 0u);
    }

    for (u32 id = rehash_from; id <= total; ++id) {
        u32 start = img.offsets[id - 1u];
        u32 len   = img.offsets[id] - start - 1u;
        u64 h     = hash_bytes(img.blob.data() + start, len);
        u32 tag   = hash_tag32(h);
        u32 idx   = static_cast<u32>(h) & slot_mask;

        while (img.slots[idx] != 0)
            idx = (idx + 1u) & slot_mask;
        img.slots[idx] = (static_cast<u64>(tag) << 32) | id;
    }

    return img;
}

} // namespace xf
