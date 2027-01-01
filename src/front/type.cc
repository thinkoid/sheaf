#include "xf/front/type.hh"

#include <algorithm>
#include <cassert>
#include <cstring>
#include <unordered_map>
#include <unordered_set>

#include "xf/front/ast.hh"
#include "xf/support/hash.hh"

namespace xf {

namespace {

u64 align_up(u64 v, u64 align) noexcept {
    if (align <= 1u)
        return v;

    return (v + align - 1u) & ~(align - 1u);
}

u32 next_pow2_u32(u32 n) noexcept {
    u32 p = 16u;
    while (p < n)
        p <<= 1u;

    return p;
}

u64 bloom_bit_ptr(const void* p) noexcept {
    u64 h = hash_u64(reinterpret_cast<u64>(p));
    return (u64{1} << (h & 63u)) | (u64{1} << ((h >> 6) & 63u));
}

u64 bloom_bit_sym(sym_id_t s) noexcept {
    u64 h = hash_u64(static_cast<u64>(s));
    return (u64{1} << (h & 63u)) | (u64{1} << ((h >> 6) & 63u));
}

bool is_nearly_empty(const record_decl_t* rec) noexcept {
    if (rec == nullptr || !rec->is_polymorphic || rec->has_virtual_bases)
        return false;

    return rec->nvsize == 8u && rec->field_count == 0u;
}

void collect_vbases_dfs(const record_decl_t*                 rec,
                        std::vector<const record_decl_t*>&   out,
                        std::unordered_set<const record_decl_t*>& seen) {
    if (rec == nullptr)
        return;

    for (u32 i = 0; i < rec->base_count; ++i) {
        const base_spec_t& bs = rec->bases[i];
        if (bs.base == nullptr)
            continue;
        if (bs.is_virtual) {
            collect_vbases_dfs(bs.base, out, seen);
            if (seen.insert(bs.base).second)
                out.push_back(bs.base);
        } else {
            collect_vbases_dfs(bs.base, out, seen);
        }
    }
}

bool same_override_sig(const type_system_t& ts, const decl_t* a, const decl_t* b) noexcept {
    if (a == nullptr || b == nullptr)
        return false;

    if (a->is_dtor() && b->is_dtor())
        return true;

    if (a->name != b->name || a->is_dtor() != b->is_dtor())
        return false;

    if (a->type == nullptr || b->type == nullptr || !a->type->is_func() || !b->type->is_func())
        return false;

    const type_t* fa = a->type;
    const type_t* fb = b->type;

    u16 qmask = static_cast<u16>(tyf_const_method | tyf_volatile_method | tyf_lref_method | tyf_rref_method);
    if ((fa->flags & qmask) != (fb->flags & qmask))
        return false;

    if ((fa->flags & tyf_variadic) != (fb->flags & tyf_variadic))
        return false;

    if (fa->fn.param_count != fb->fn.param_count)
        return false;

    for (u32 i = 0; i < fa->fn.param_count; ++i) {
        if (!ts.same_type(fa->fn.params[i], fb->fn.params[i], true))
            return false;
    }

    return true;
}

bool has_empty_at_offset(const std::vector<std::pair<const record_decl_t*, u64>>& placed,
                         const record_decl_t*                                     cls,
                         u64                                                      off) noexcept {
    for (const auto& [c, o] : placed) {
        if (c == cls && o == off)
            return true;
    }

    return false;
}

void record_empty_subobjects(const record_decl_t*                              cls,
                             u64                                               base_off,
                             std::vector<std::pair<const record_decl_t*, u64>>& placed);

void record_empty_subobjects_ty(const type_t*                                     ty,
                                u64                                               base_off,
                                std::vector<std::pair<const record_decl_t*, u64>>& placed) {
    if (ty == nullptr)
        return;
    if (ty->is_record() && ty->record != nullptr) {
        record_empty_subobjects(ty->record, base_off, placed);
    } else if (ty->is_array() && ty->arr.elem != nullptr && ty->arr.count > 0u) {
        // Check/record element subobjects (cap huge arrays if elem has no empty subobjects).
        u64 elem_sz = std::max<u64>(1u, ty->arr.elem->size);
        std::size_t before = placed.size();
        record_empty_subobjects_ty(ty->arr.elem, base_off, placed);
        if (placed.size() > before) {
            for (u64 i = 1u; i < ty->arr.count && i < 64u; ++i)
                record_empty_subobjects_ty(ty->arr.elem, base_off + i * elem_sz, placed);
        }
    }
}

void record_empty_subobjects(const record_decl_t*                              cls,
                             u64                                               base_off,
                             std::vector<std::pair<const record_decl_t*, u64>>& placed) {
    if (cls == nullptr)
        return;

    if (cls->is_empty)
        placed.emplace_back(cls, base_off);

    for (u32 i = 0; i < cls->base_count; ++i) {
        if (!cls->bases[i].is_virtual && cls->bases[i].base != nullptr)
            record_empty_subobjects(cls->bases[i].base, base_off + cls->bases[i].offset, placed);
    }
    for (u32 i = 0; i < cls->field_count; ++i) {
        const field_t& f = cls->fields[i];
        if (f.type != nullptr)
            record_empty_subobjects_ty(f.type, base_off + f.byte_offset, placed);
    }
}

bool has_empty_conflict(const std::vector<std::pair<const record_decl_t*, u64>>& placed,
                        const record_decl_t*                                     cls,
                        u64                                                      base_off) noexcept;

bool has_empty_conflict_ty(const std::vector<std::pair<const record_decl_t*, u64>>& placed,
                           const type_t*                                            ty,
                           u64                                                      base_off) noexcept {
    if (placed.empty() || ty == nullptr)
        return false;
    if (ty->is_record() && ty->record != nullptr)
        return has_empty_conflict(placed, ty->record, base_off);
    if (ty->is_array() && ty->arr.elem != nullptr && ty->arr.count > 0u) {
        u64 elem_sz = std::max<u64>(1u, ty->arr.elem->size);
        for (u64 i = 0u; i < ty->arr.count && i < 64u; ++i) {
            if (has_empty_conflict_ty(placed, ty->arr.elem, base_off + i * elem_sz))
                return true;
        }
    }
    return false;
}

bool has_empty_conflict(const std::vector<std::pair<const record_decl_t*, u64>>& placed,
                        const record_decl_t*                                     cls,
                        u64                                                      base_off) noexcept {
    if (placed.empty() || cls == nullptr)
        return false;
    if (cls->is_empty && has_empty_at_offset(placed, cls, base_off))
        return true;
    for (u32 i = 0; i < cls->base_count; ++i) {
        if (!cls->bases[i].is_virtual && cls->bases[i].base != nullptr
            && has_empty_conflict(placed, cls->bases[i].base, base_off + cls->bases[i].offset)) {
            return true;
        }
    }
    for (u32 i = 0; i < cls->field_count; ++i) {
        const field_t& f = cls->fields[i];
        if (f.type != nullptr && has_empty_conflict_ty(placed, f.type, base_off + f.byte_offset))
            return true;
    }
    return false;
}

void collect_all_bases_for_vmi(const record_decl_t*                     rec,
                               std::unordered_map<const record_decl_t*, u32>& non_virt_counts,
                               std::unordered_map<const record_decl_t*, u32>& virt_counts) {
    if (rec == nullptr)
        return;

    for (u32 i = 0; i < rec->base_count; ++i) {
        const base_spec_t& bs = rec->bases[i];
        if (bs.base == nullptr)
            continue;
        if (bs.is_virtual) {
            if (++virt_counts[bs.base] == 1u)
                collect_all_bases_for_vmi(bs.base, non_virt_counts, virt_counts);
        } else {
            ++non_virt_counts[bs.base];
            collect_all_bases_for_vmi(bs.base, non_virt_counts, virt_counts);
        }
    }
}

} // namespace

bool type_t::is_integer() const noexcept {
    switch (kind) {
    case type_kind_t::bool_ty:
    case type_kind_t::char_ty:
    case type_kind_t::schar_ty:
    case type_kind_t::uchar_ty:
    case type_kind_t::wchar_ty:
    case type_kind_t::char8_ty:
    case type_kind_t::char16_ty:
    case type_kind_t::char32_ty:
    case type_kind_t::short_ty:
    case type_kind_t::ushort_ty:
    case type_kind_t::int_ty:
    case type_kind_t::uint_ty:
    case type_kind_t::long_ty:
    case type_kind_t::ulong_ty:
    case type_kind_t::llong_ty:
    case type_kind_t::ullong_ty:
    case type_kind_t::int128_ty:
    case type_kind_t::uint128_ty:
    case type_kind_t::enum_ty:
        return true;
    default:
        return false;
    }
}

bool type_t::is_signed() const noexcept {
    switch (kind) {
    case type_kind_t::schar_ty:
    case type_kind_t::short_ty:
    case type_kind_t::int_ty:
    case type_kind_t::long_ty:
    case type_kind_t::llong_ty:
    case type_kind_t::int128_ty:
        return true;
    case type_kind_t::enum_ty:
        if (enm != nullptr && enm->underlying != nullptr)
            return enm->underlying->is_signed();
        return true;
    default:
        return false;
    }
}

bool type_t::is_floating() const noexcept {
    return kind == type_kind_t::float_ty
        || kind == type_kind_t::double_ty
        || kind == type_kind_t::ldouble_ty
        || kind == type_kind_t::float128_ty;
}

bool type_t::is_arithmetic() const noexcept {
    return (is_integer() && !is_scoped_enum()) || is_floating();
}

bool type_t::is_scalar() const noexcept {
    return is_arithmetic() || is_pointer() || is_nullptr() || is_member_ptr() || is_enum();
}

bool type_t::is_void_ptr() const noexcept {
    return is_pointer() && pointee != nullptr && pointee->is_void();
}

bool type_t::is_func_ptr() const noexcept {
    return is_pointer() && pointee != nullptr && pointee->is_func();
}

int type_t::integer_rank() const noexcept {
    switch (kind) {
    case type_kind_t::bool_ty:
        return 1;
    case type_kind_t::char_ty:
    case type_kind_t::schar_ty:
    case type_kind_t::uchar_ty:
    case type_kind_t::char8_ty:
        return 2;
    case type_kind_t::short_ty:
    case type_kind_t::ushort_ty:
    case type_kind_t::char16_ty:
        return 3;
    case type_kind_t::int_ty:
    case type_kind_t::uint_ty:
    case type_kind_t::wchar_ty:
    case type_kind_t::char32_ty:
    case type_kind_t::enum_ty:
        return 4;
    case type_kind_t::long_ty:
    case type_kind_t::ulong_ty:
        return 5;
    case type_kind_t::llong_ty:
    case type_kind_t::ullong_ty:
        return 6;
    case type_kind_t::int128_ty:
    case type_kind_t::uint128_ty:
        return 7;
    default:
        return 0;
    }
}

type_t* type_system_t::make_builtin(type_kind_t k, u64 size, u32 align) {
    auto* t       = m_arena.make<type_t>();
    t->kind       = k;
    t->quals      = qual_none;
    t->flags      = (k == type_kind_t::void_ty || k == type_kind_t::auto_ty) ? tyf_none : tyf_complete;
    t->size       = size;
    t->align      = align;
    t->unq        = t;
    t->quals_next = nullptr;
    t->ptr_cache  = nullptr;
    t->lref_cache = nullptr;
    t->rref_cache = nullptr;

    return t;
}

type_system_t::type_system_t(arena_t& sema_arena, bool char_is_signed)
    : m_arena(sema_arena),
      m_char_signed(char_is_signed) {
    m_error    = make_builtin(type_kind_t::error_ty, 0u, 1u);
    m_void     = make_builtin(type_kind_t::void_ty, 0u, 1u);
    m_bool     = make_builtin(type_kind_t::bool_ty, 1u, 1u);
    m_char     = make_builtin(type_kind_t::char_ty, 1u, 1u);
    m_schar    = make_builtin(type_kind_t::schar_ty, 1u, 1u);
    m_uchar    = make_builtin(type_kind_t::uchar_ty, 1u, 1u);
    m_wchar    = make_builtin(type_kind_t::wchar_ty, 4u, 4u);
    m_char8    = make_builtin(type_kind_t::char8_ty, 1u, 1u);
    m_char16   = make_builtin(type_kind_t::char16_ty, 2u, 2u);
    m_char32   = make_builtin(type_kind_t::char32_ty, 4u, 4u);
    m_short    = make_builtin(type_kind_t::short_ty, 2u, 2u);
    m_ushort   = make_builtin(type_kind_t::ushort_ty, 2u, 2u);
    m_int      = make_builtin(type_kind_t::int_ty, 4u, 4u);
    m_uint     = make_builtin(type_kind_t::uint_ty, 4u, 4u);
    m_long     = make_builtin(type_kind_t::long_ty, 8u, 8u);
    m_ulong    = make_builtin(type_kind_t::ulong_ty, 8u, 8u);
    m_llong    = make_builtin(type_kind_t::llong_ty, 8u, 8u);
    m_ullong   = make_builtin(type_kind_t::ullong_ty, 8u, 8u);
    m_int128   = make_builtin(type_kind_t::int128_ty, 16u, 16u);
    m_uint128  = make_builtin(type_kind_t::uint128_ty, 16u, 16u);
    m_float    = make_builtin(type_kind_t::float_ty, 4u, 4u);
    m_double   = make_builtin(type_kind_t::double_ty, 8u, 8u);
    m_ldouble  = make_builtin(type_kind_t::ldouble_ty, 16u, 16u);
    m_float128 = make_builtin(type_kind_t::float128_ty, 16u, 16u);
    m_nullptr  = make_builtin(type_kind_t::nullptr_ty, 8u, 8u);
    m_auto                  = make_builtin(type_kind_t::auto_ty, 0u, 1u);
    m_decltype_auto         = make_builtin(type_kind_t::auto_ty, 0u, 1u);
    m_decltype_auto->flags |= tyf_decltype_auto;

#if defined(__aarch64__)
    m_va_list = make_builtin(type_kind_t::va_list_ty, 32u, 8u);
#else
    m_va_list = make_builtin(type_kind_t::va_list_ty, 24u, 8u);
#endif
}

type_t* type_system_t::qual_of(type_t* base, u8 add_quals) {
    if (base == nullptr)
        return m_error;

    // References cannot themselves be top-level cv-qualified.
    if (base->is_reference())
        return base;

    base = resolve_type(base);

    u8 want = static_cast<u8>(base->quals | add_quals);
    if (want == base->quals)
        return base;

    type_t* u = base->unq;
    if (want == qual_none)
        return u;

    for (type_t* q = u->quals_next; q != nullptr; q = q->quals_next) {
        if (q->quals == want)
            return q;
    }

    if ((u->flags & tyf_frozen) != 0) {
        type_t*& head = m_frozen_qual_overlay[u];
        for (type_t* q = head; q != nullptr; q = q->quals_next) {
            if (q->quals == want)
                return q;
        }
        auto* q       = m_arena.make<type_t>(*u);
        q->flags     &= static_cast<u16>(~tyf_frozen);
        q->quals      = want;
        q->unq        = u;
        q->ptr_cache  = nullptr;
        q->lref_cache = nullptr;
        q->rref_cache = nullptr;
        q->quals_next = head;
        head          = q;
        ++m_persist_epoch;
        return q;
    }

    auto* q       = m_arena.make<type_t>(*u);
    q->quals      = want;
    q->unq        = u;
    q->ptr_cache  = nullptr;
    q->lref_cache = nullptr;
    q->rref_cache = nullptr;
    q->quals_next = u->quals_next;
    u->quals_next = q;
    ++m_persist_epoch;

    return q;
}

type_t* type_system_t::ptr_of(type_t* pointee) {
    if (pointee == nullptr)
        pointee = m_void;

    if (pointee->is_reference())
        pointee = pointee->pointee;

    pointee = resolve_type(pointee);

    if (pointee->ptr_cache != nullptr)
        return pointee->ptr_cache;

    if ((pointee->flags & tyf_frozen) != 0) {
        auto it = m_frozen_ptr_overlay.find(pointee);
        if (it != m_frozen_ptr_overlay.end())
            return it->second;
    }

    auto* p       = m_arena.make<type_t>();
    p->kind       = type_kind_t::pointer_ty;
    p->quals      = qual_none;
    p->flags      = tyf_complete;
    p->size       = 8u;
    p->align      = 8u;
    p->unq        = p;
    p->quals_next = nullptr;
    p->ptr_cache  = nullptr;
    p->lref_cache = nullptr;
    p->rref_cache = nullptr;
    p->pointee    = pointee;

    if ((pointee->flags & tyf_frozen) != 0)
        m_frozen_ptr_overlay.emplace(pointee, p);
    else
        pointee->ptr_cache = p;
    ++m_persist_epoch;

    return p;
}

type_t* type_system_t::lref_of(type_t* referent) {
    if (referent == nullptr)
        return m_error;

    // Reference collapsing: (T&) & -> T&, (T&&) & -> T&.
    if (referent->is_lvalue_ref())
        return referent;
    if (referent->is_rvalue_ref())
        return lref_of(referent->pointee);

    referent = resolve_type(referent);

    if (referent->lref_cache != nullptr)
        return referent->lref_cache;

    if ((referent->flags & tyf_frozen) != 0) {
        auto it = m_frozen_lref_overlay.find(referent);
        if (it != m_frozen_lref_overlay.end())
            return it->second;
    }

    auto* r       = m_arena.make<type_t>();
    r->kind       = type_kind_t::lvalue_ref_ty;
    r->quals      = qual_none;
    r->flags      = tyf_complete;
    r->size       = 8u;
    r->align      = 8u;
    r->unq        = r;
    r->quals_next = nullptr;
    r->ptr_cache  = nullptr;
    r->lref_cache = nullptr;
    r->rref_cache = nullptr;
    r->pointee    = referent;

    if ((referent->flags & tyf_frozen) != 0)
        m_frozen_lref_overlay.emplace(referent, r);
    else
        referent->lref_cache = r;
    ++m_persist_epoch;

    return r;
}

type_t* type_system_t::rref_of(type_t* referent) {
    if (referent == nullptr)
        return m_error;

    // Reference collapsing: (T&) && -> T&, (T&&) && -> T&&.
    if (referent->is_lvalue_ref())
        return referent;
    if (referent->is_rvalue_ref())
        return referent;

    referent = resolve_type(referent);

    if (referent->rref_cache != nullptr)
        return referent->rref_cache;

    if ((referent->flags & tyf_frozen) != 0) {
        auto it = m_frozen_rref_overlay.find(referent);
        if (it != m_frozen_rref_overlay.end())
            return it->second;
    }

    auto* r       = m_arena.make<type_t>();
    r->kind       = type_kind_t::rvalue_ref_ty;
    r->quals      = qual_none;
    r->flags      = tyf_complete;
    r->size       = 8u;
    r->align      = 8u;
    r->unq        = r;
    r->quals_next = nullptr;
    r->ptr_cache  = nullptr;
    r->lref_cache = nullptr;
    r->rref_cache = nullptr;
    r->pointee    = referent;

    if ((referent->flags & tyf_frozen) != 0)
        m_frozen_rref_overlay.emplace(referent, r);
    else
        referent->rref_cache = r;
    ++m_persist_epoch;

    return r;
}

type_t* type_system_t::member_ptr_of(record_decl_t* cls, type_t* member_ty) {
    if (cls == nullptr || member_ty == nullptr)
        return m_error;

    cls       = resolve_record(cls);
    member_ty = resolve_type(member_ty);

    auto* m       = m_arena.make<type_t>();
    m->kind       = type_kind_t::member_ptr_ty;
    m->quals      = qual_none;
    m->flags      = tyf_complete;
    m->size       = member_ty->is_func() ? 16u : 8u;
    m->align      = 8u;
    m->unq        = m;
    m->quals_next = nullptr;
    m->ptr_cache  = nullptr;
    m->lref_cache = nullptr;
    m->rref_cache = nullptr;
    m->mptr.cls    = cls;
    m->mptr.member = member_ty;

    return m;
}

type_t* type_system_t::array_of(type_t* elem, u64 count, bool has_size, bool is_vla) {
    if (elem == nullptr)
        elem = m_error;
    else
        elem = resolve_type(elem);

    if (!is_vla) {
        u64 key_cnt = has_size ? count : ~u64{0};
        u64 h       = hash_u64(reinterpret_cast<u64>(elem)) ^ hash_u64(key_cnt ^ (has_size ? 0x9e3779b97f4a7c15ull : 0x517cc1b727220a95ull));
        if (!m_array_table.empty()) {
            std::size_t mask = m_array_table.size() - 1u;
            std::size_t idx  = static_cast<std::size_t>(h) & mask;
            for (;;) {
                type_t* cand = m_array_table[idx];
                if (cand == nullptr)
                    break;
                bool cand_has_size = (cand->flags & tyf_incomplete_array) == 0;
                if (cand->arr.elem == elem && cand_has_size == has_size && (!has_size || cand->arr.count == count)) {
                    if (has_size && elem->is_complete() && !cand->is_complete()) {
                        if ((cand->flags & tyf_frozen) != 0)
                            break;
                        cand->align = elem->align;
                        cand->size  = elem->size * count;
                        cand->flags = tyf_complete;
                    }
                    return cand;
                }
                idx = (idx + 1u) & mask;
            }
        }
    }

    auto* a       = m_arena.make<type_t>();
    a->kind       = type_kind_t::array_ty;
    a->quals      = qual_none;
    a->unq        = a;
    a->quals_next = nullptr;
    a->ptr_cache  = nullptr;
    a->lref_cache = nullptr;
    a->rref_cache = nullptr;
    a->arr.elem   = elem;
    a->arr.count  = count;
    a->align      = elem->align;

    if (is_vla) {
        a->flags = static_cast<u16>(tyf_complete | tyf_vla);
        a->size  = 0u;
    } else if (has_size) {
        a->flags = elem->is_complete() ? tyf_complete : tyf_none;
        a->size  = elem->size * count;
    } else {
        a->flags = tyf_incomplete_array;
        a->size  = 0u;
    }

    if (!is_vla) {
        if (m_array_table.empty() || (m_array_count + 1u) * 2u > m_array_table.size()) {
            std::size_t          ncap = m_array_table.empty() ? 128u : m_array_table.size() * 2u;
            std::vector<type_t*> ntab(ncap, nullptr);
            std::size_t          nmask = ncap - 1u;
            for (type_t* old : m_array_table) {
                if (old == nullptr)
                    continue;
                bool oh  = (old->flags & tyf_incomplete_array) == 0;
                u64  okc = oh ? old->arr.count : ~u64{0};
                u64  kh  = hash_u64(reinterpret_cast<u64>(old->arr.elem)) ^ hash_u64(okc ^ (oh ? 0x9e3779b97f4a7c15ull : 0x517cc1b727220a95ull));
                std::size_t ni = static_cast<std::size_t>(kh) & nmask;
                while (ntab[ni] != nullptr)
                    ni = (ni + 1u) & nmask;
                ntab[ni] = old;
            }
            m_array_table = std::move(ntab);
        }
        u64         key_cnt = has_size ? count : ~u64{0};
        u64         h       = hash_u64(reinterpret_cast<u64>(elem)) ^ hash_u64(key_cnt ^ (has_size ? 0x9e3779b97f4a7c15ull : 0x517cc1b727220a95ull));
        std::size_t mask    = m_array_table.size() - 1u;
        std::size_t idx     = static_cast<std::size_t>(h) & mask;
        while (m_array_table[idx] != nullptr)
            idx = (idx + 1u) & mask;
        m_array_table[idx] = a;
        ++m_array_count;
        ++m_persist_epoch;
    }

    return a;
}

type_t* type_system_t::func_of(type_t*                  ret,
                               std::span<type_t* const> params,
                               bool                     is_variadic,
                               bool                     is_knr,
                               u16                      extra_flags) {
    if (ret == nullptr)
        ret = m_int;

    u16 flags = static_cast<u16>((is_variadic ? static_cast<u16>(tyf_variadic) : u16{0})
                                 | (is_knr ? static_cast<u16>(tyf_knr_func) : u16{0})
                                 | extra_flags);

    u64 h = hash_u64(reinterpret_cast<u64>(ret))
          ^ hash_u64((static_cast<u64>(flags) << 32) | static_cast<u64>(params.size()));
    for (type_t* pt : params)
        h = hash_u64(h ^ reinterpret_cast<u64>(pt));

    if (!m_func_table.empty()) {
        std::size_t mask = m_func_table.size() - 1u;
        std::size_t idx  = static_cast<std::size_t>(h) & mask;
        for (;;) {
            type_t* cand = m_func_table[idx];
            if (cand == nullptr)
                break;
            if (cand->fn.ret == ret && cand->flags == flags && cand->fn.param_count == params.size()) {
                bool eq = true;
                for (u32 i = 0u; i < cand->fn.param_count; ++i) {
                    if (cand->fn.params[i] != params[i]) {
                        eq = false;
                        break;
                    }
                }
                if (eq)
                    return cand;
            }
            idx = (idx + 1u) & mask;
        }
    }

    auto* f           = m_arena.make<type_t>();
    f->kind           = type_kind_t::func_ty;
    f->quals          = qual_none;
    f->flags          = flags;
    f->size           = 0u;
    f->align          = 1u;
    f->unq            = f;
    f->quals_next     = nullptr;
    f->ptr_cache      = nullptr;
    f->lref_cache     = nullptr;
    f->rref_cache     = nullptr;
    f->fn.ret         = ret;
    f->fn.param_count = static_cast<u32>(params.size());

    if (!params.empty()) {
        f->fn.params = m_arena.alloc_array<type_t*>(params.size());
        std::memcpy(f->fn.params, params.data(), params.size() * sizeof(type_t*));
    } else {
        f->fn.params = nullptr;
    }

    if (m_func_table.empty() || (m_func_count + 1u) * 2u > m_func_table.size()) {
        std::size_t          ncap = m_func_table.empty() ? 256u : m_func_table.size() * 2u;
        std::vector<type_t*> ntab(ncap, nullptr);
        std::size_t          nmask = ncap - 1u;
        for (type_t* old : m_func_table) {
            if (old == nullptr)
                continue;
            u64 oh = hash_u64(reinterpret_cast<u64>(old->fn.ret))
                   ^ hash_u64((static_cast<u64>(old->flags) << 32) | static_cast<u64>(old->fn.param_count));
            for (u32 i = 0u; i < old->fn.param_count; ++i)
                oh = hash_u64(oh ^ reinterpret_cast<u64>(old->fn.params[i]));
            std::size_t oi = static_cast<std::size_t>(oh) & nmask;
            while (ntab[oi] != nullptr)
                oi = (oi + 1u) & nmask;
            ntab[oi] = old;
        }
        m_func_table = std::move(ntab);
    }

    std::size_t mask = m_func_table.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h) & mask;
    while (m_func_table[idx] != nullptr)
        idx = (idx + 1u) & mask;
    m_func_table[idx] = f;
    ++m_func_count;
    ++m_persist_epoch;

    return f;
}

record_decl_t* type_system_t::make_record(sym_id_t name, bool is_union, span_t span, bool is_class) {
    auto* rec        = m_arena.make<record_decl_t>();
    rec->name        = name;
    rec->span        = span;
    rec->is_union    = is_union;
    rec->is_class    = is_class;
    rec->is_complete = false;
    rec->align       = 1u;
    rec->nvalign     = 1u;
    rec->size        = 0u;
    if (name == sym_invalid)
        rec->anon_id = m_next_anon_id++;

    auto* ty       = m_arena.make<type_t>();
    ty->kind       = type_kind_t::record_ty;
    ty->quals      = qual_none;
    ty->flags      = tyf_none;
    ty->size       = 0u;
    ty->align      = 1u;
    ty->unq        = ty;
    ty->quals_next = nullptr;
    ty->ptr_cache  = nullptr;
    ty->lref_cache = nullptr;
    ty->rref_cache = nullptr;
    ty->record     = rec;

    rec->self_type = ty;

    return rec;
}

enum_decl_t* type_system_t::make_enum(sym_id_t name, span_t span, bool is_scoped, type_t* underlying) {
    type_t* under = underlying != nullptr ? underlying->unq : m_int;

    auto* e                 = m_arena.make<enum_decl_t>();
    e->name                 = name;
    e->span                 = span;
    e->is_complete          = false;
    e->is_scoped            = is_scoped;
    e->has_fixed_underlying = underlying != nullptr;
    e->underlying           = under;

    auto* ty       = m_arena.make<type_t>();
    ty->kind       = type_kind_t::enum_ty;
    ty->quals      = qual_none;
    ty->flags      = static_cast<u16>(tyf_complete | (is_scoped ? tyf_scoped_enum : tyf_none));
    ty->size       = under->size;
    ty->align      = under->align;
    ty->unq        = ty;
    ty->quals_next = nullptr;
    ty->ptr_cache  = nullptr;
    ty->lref_cache = nullptr;
    ty->rref_cache = nullptr;
    ty->enm        = e;

    e->self_type = ty;

    return e;
}

void type_system_t::sync_record_quals(record_decl_t* rec) noexcept {
    type_t* u = rec->self_type;
    u->size   = rec->size;
    u->align  = rec->align;
    if (rec->is_complete)
        u->flags |= tyf_complete;

    for (type_t* q = u->quals_next; q != nullptr; q = q->quals_next) {
        q->size  = u->size;
        q->align = u->align;
        q->flags = u->flags;
    }
}

void type_system_t::layout_record(record_decl_t*           rec,
                                  std::span<const field_t> fields,
                                  u32                      min_align) {
    rec->field_count = static_cast<u32>(fields.size());
    if (!fields.empty()) {
        rec->fields = m_arena.alloc_array<field_t>(fields.size());
        std::memcpy(rec->fields, fields.data(), fields.size() * sizeof(field_t));
        for (u32 i = 0; i < rec->field_count; ++i)
            rec->fields[i].type = resolve_type(rec->fields[i].type);
    } else {
        rec->fields = nullptr;
    }

    u32 rec_align = std::max<u32>(1u, min_align);
    u64 offset    = 0u;

    auto eff_align = [&](u32 raw_aln) noexcept -> u32 {
        if (rec->is_packed)
            return 1u;
        u32 a = std::max<u32>(1u, raw_aln);
        if (rec->pack_align > 0u)
            a = std::min<u32>(a, rec->pack_align);
        return a;
    };

    if (rec->is_union) {
        u64 max_size = 0u;

        for (u32 i = 0; i < rec->field_count; ++i) {
            field_t& f     = rec->fields[i];
            u32      f_aln = eff_align(f.type->align);
            u64      f_sz  = f.is_bitfield ? ((static_cast<u64>(f.bit_width) + 7u) / 8u) : f.type->size;

            f.byte_offset = 0u;
            f.bit_offset  = 0u;

            if (!f.is_bitfield || f.name != sym_invalid)
                rec_align = std::max(rec_align, f_aln);
            max_size = std::max(max_size, f_sz);
        }

        rec->align       = rec_align;
        rec->nvalign     = rec_align;
        rec->dsize       = max_size;
        rec->nvsize      = align_up(max_size, rec_align);
        rec->size        = rec->nvsize;
        rec->is_complete = true;
        sync_record_quals(rec);
        return;
    }

    // LP64 struct layout (SysV AMD64 / AAPCS64 bitfield packing).
    u64 bit_cursor = 0u;

    for (u32 i = 0; i < rec->field_count; ++i) {
        field_t& f     = rec->fields[i];
        u32      f_aln = eff_align(f.type->align);

        if (f.is_bitfield) {
            u64 unit_bytes = std::max<u64>(1u, f.type->size);
            u64 unit_bits  = unit_bytes * 8u;
            u64 unit_aln_b = static_cast<u64>(f_aln) * 8u;

            if (f.bit_width == 0u) {
                bit_cursor    = align_up(bit_cursor, unit_aln_b);
                f.byte_offset = bit_cursor / 8u;
                f.bit_offset  = 0u;
                continue;
            }

            if (f.name != sym_invalid)
                rec_align = std::max(rec_align, f_aln);

            if (!rec->is_packed) {
                u64 rem_in_unit = unit_bits - (bit_cursor % unit_bits);
                if (f.bit_width > rem_in_unit)
                    bit_cursor = align_up(bit_cursor, unit_bits);
            }

            u64 storage_byte = (bit_cursor / unit_bits) * unit_bytes;
            if (rec->is_packed)
                storage_byte = bit_cursor / 8u;

            f.byte_offset = storage_byte;
            f.bit_offset  = static_cast<u16>(bit_cursor - storage_byte * 8u);
            bit_cursor   += f.bit_width;
        } else {
            offset        = align_up((bit_cursor + 7u) / 8u, f_aln);
            f.byte_offset = offset;
            f.bit_offset  = 0u;

            rec_align = std::max(rec_align, f_aln);
            offset   += f.type->size;
            bit_cursor = offset * 8u;
        }
    }

    u64 final_bytes  = (bit_cursor + 7u) / 8u;
    rec->align       = rec_align;
    rec->nvalign     = rec_align;
    rec->dsize       = final_bytes;
    rec->nvsize      = align_up(final_bytes, rec_align);
    rec->size        = rec->nvsize;
    rec->is_complete = true;
    sync_record_quals(rec);
}

void type_system_t::layout_cxx_class(record_decl_t*               rec,
                                     std::span<const base_spec_t> bases,
                                     std::span<const field_t>     fields,
                                     u32                          min_align) {
    rec->base_count = static_cast<u32>(bases.size());
    if (!bases.empty()) {
        rec->bases = m_arena.alloc_array<base_spec_t>(bases.size());
        std::memcpy(rec->bases, bases.data(), bases.size() * sizeof(base_spec_t));
        for (u32 i = 0; i < rec->base_count; ++i)
            rec->bases[i].base = resolve_record(rec->bases[i].base);
    } else {
        rec->bases = nullptr;
    }

    rec->field_count = static_cast<u32>(fields.size());
    if (!fields.empty()) {
        rec->fields = m_arena.alloc_array<field_t>(fields.size());
        std::memcpy(rec->fields, fields.data(), fields.size() * sizeof(field_t));
        for (u32 i = 0; i < rec->field_count; ++i)
            rec->fields[i].type = resolve_type(rec->fields[i].type);
    } else {
        rec->fields = nullptr;
    }

    // 1. Determine polymorphism, virtual bases, and triviality/standard-layout/aggregate traits.
    // ISO C++ [class.prop]/1 & Itanium C++ ABI §3.1.1: `= default` special members are trivial
    // (provided bases/fields are trivial), while user-provided ones are non-trivial.
    auto is_nontrivial_special = [](const decl_t* m) noexcept -> bool {
        return m != nullptr && !m->is_defaulted() && !m->is_deleted();
    };
    bool has_eligible_copy_or_move =
        (rec->copy_ctor != nullptr && !rec->copy_ctor->is_deleted())
        || (rec->move_ctor != nullptr && !rec->move_ctor->is_deleted())
        || (rec->copy_assign != nullptr && !rec->copy_assign->is_deleted())
        || (rec->move_assign != nullptr && !rec->move_assign->is_deleted())
        || (!rec->has_user_copy_ctor && !rec->has_user_move_ctor
            && !rec->has_user_copy_assign && !rec->has_user_move_assign);

    bool has_eligible_copy_or_move_ctor =
        (rec->copy_ctor != nullptr && !rec->copy_ctor->is_deleted())
        || (rec->move_ctor != nullptr && !rec->move_ctor->is_deleted())
        || (!rec->has_user_copy_ctor && !rec->has_user_move_ctor);

    bool poly       = rec->is_polymorphic;
    bool has_vbases = false;
    bool triv_copy  = has_eligible_copy_or_move
                   && !is_nontrivial_special(rec->copy_ctor)
                   && !is_nontrivial_special(rec->move_ctor)
                   && !is_nontrivial_special(rec->copy_assign)
                   && !is_nontrivial_special(rec->move_assign)
                   && !is_nontrivial_special(rec->dtor);
    bool triv_dtor  = !is_nontrivial_special(rec->dtor)
                   && (rec->dtor == nullptr || !rec->dtor->is_deleted());
    bool triv_abi   = has_eligible_copy_or_move_ctor
                   && !is_nontrivial_special(rec->copy_ctor)
                   && !is_nontrivial_special(rec->move_ctor)
                   && triv_dtor;
    bool is_triv    = triv_copy && !rec->has_user_ctor;
    bool is_std_lay = true;
    bool is_agg     = !rec->has_user_ctor;
    // Itanium C++ ABI §1.1: POD for the purpose of layout (C++03 POD).
    bool pod_lay    = !poly && !has_vbases && rec->base_count == 0u
                   && !rec->has_user_ctor && !rec->has_user_dtor
                   && !rec->has_user_copy_ctor && !rec->has_user_move_ctor
                   && !rec->has_user_copy_assign && !rec->has_user_move_assign;

    for (u32 i = 0; i < rec->method_count; ++i) {
        if (rec->methods[i]->is_virtual())
            poly = true;
        if (rec->methods[i]->is_ctor() && (rec->methods[i]->cxx_flags & df_implicit) == 0) {
            is_agg = false;
            if (!rec->methods[i]->is_defaulted()) {
                is_triv = false;
                pod_lay = false;
            }
        }
        if (rec->methods[i]->is_dtor() && (rec->methods[i]->cxx_flags & df_implicit) == 0
            && !rec->methods[i]->is_defaulted()) {
            pod_lay = false;
        }
    }

    u32 non_empty_base_count = 0u;
    for (u32 i = 0; i < rec->base_count; ++i) {
        record_decl_t* b = rec->bases[i].base;
        if (b == nullptr)
            continue;
        if (b->is_polymorphic)
            poly = true;
        if (rec->bases[i].is_virtual || b->has_virtual_bases)
            has_vbases = true;
        if (rec->bases[i].access != access_t::pub || rec->bases[i].is_virtual)
            is_agg = false;
        if (!b->is_trivially_copyable)
            triv_copy = false;
        if (!b->is_trivially_destructible)
            triv_dtor = false;
        if (!b->is_trivial_for_calls())
            triv_abi = false;
        if (!b->is_trivial)
            is_triv = false;
        if (!b->is_standard_layout)
            is_std_lay = false;
        if (!b->is_empty)
            ++non_empty_base_count;
    }

    if (poly || has_vbases) {
        triv_copy  = false;
        triv_abi   = false;
        is_triv    = false;
        is_std_lay = false;
        is_agg     = false;
        pod_lay    = false;
    }
    if (non_empty_base_count > 1u || (non_empty_base_count > 0u && rec->field_count > 0u))
        is_std_lay = false;

    access_t first_field_acc = access_t::pub;
    bool     has_field_acc   = false;
    for (u32 i = 0; i < rec->field_count; ++i) {
        if (rec->fields[i].access != access_t::pub) {
            is_agg  = false;
            pod_lay = false;
        }
        if (!has_field_acc) {
            first_field_acc = rec->fields[i].access;
            has_field_acc   = true;
        } else if (rec->fields[i].access != first_field_acc) {
            is_std_lay = false;
        }
        if (rec->fields[i].has_default_init || rec->fields[i].default_init != nullptr) {
            is_triv = false;
            pod_lay = false;
        }
        type_t* ft = rec->fields[i].type;
        if (ft != nullptr && ft->is_reference()) {
            is_std_lay = false;
            pod_lay    = false;
        }
        while (ft != nullptr && ft->is_array())
            ft = ft->arr.elem;
        if (ft != nullptr && ft->is_record() && ft->record != nullptr) {
            if (!ft->record->is_trivially_copyable)
                triv_copy = false;
            if (!ft->record->is_trivially_destructible)
                triv_dtor = false;
            if (!ft->record->is_trivial_for_calls())
                triv_abi = false;
            if (!ft->record->is_trivial)
                is_triv = false;
            if (!ft->record->is_standard_layout)
                is_std_lay = false;
            if (!ft->record->is_pod_for_layout)
                pod_lay = false;
        }
    }

    rec->is_polymorphic            = poly;
    rec->has_virtual_bases         = has_vbases;
    rec->is_trivially_copyable     = triv_copy;
    rec->is_trivially_destructible = triv_dtor;
    rec->is_trivial_abi            = triv_abi;
    rec->is_trivial                = is_triv;
    rec->is_standard_layout        = is_std_lay;
    rec->is_aggregate              = is_agg;
    rec->is_pod_for_layout         = pod_lay;

    // Collect all unique virtual bases in DFS left-to-right order (only when virtual bases exist).
    std::vector<const record_decl_t*> vbase_list;
    if (has_vbases) {
        std::unordered_set<const record_decl_t*> vbase_seen;
        collect_vbases_dfs(rec, vbase_list, vbase_seen);
    }

    // Compute VMI RTTI diamond / repeat flags (skip hash-map allocations when no multi-base graph exists).
    if (has_vbases || rec->base_count > 1u
        || (rec->base_count == 1u && rec->bases[0].base != nullptr && rec->bases[0].base->base_count > 0u)) {
        std::unordered_map<const record_decl_t*, u32> nv_cnt;
        std::unordered_map<const record_decl_t*, u32> v_cnt;
        collect_all_bases_for_vmi(rec, nv_cnt, v_cnt);
        for (const auto& [b, c] : nv_cnt) {
            if (c > 1u)
                rec->vmi_non_diamond_repeat = true;
        }
        for (const auto& [b, c] : v_cnt) {
            if (c > 1u)
                rec->vmi_diamond_shaped = true;
            if (nv_cnt.contains(b))
                rec->vmi_non_diamond_repeat = true;
        }
    }

    // Unions have no bases; compute dsize respecting [[no_unique_address]] tail padding (Itanium ABI §2.4).
    if (rec->is_union) {
        layout_record(rec, fields, min_align);
        rec->is_empty = (rec->field_count == 0u);
        if (rec->size == 0u) {
            rec->size   = 1u;
            rec->nvsize = 1u;
        }
        if (pod_lay) {
            rec->dsize = rec->size;
        } else {
            u64 max_dsize = 0u;
            for (u32 i = 0; i < rec->field_count; ++i) {
                const field_t& f    = rec->fields[i];
                u64            f_sz = f.is_bitfield ? ((static_cast<u64>(f.bit_width) + 7u) / 8u) : f.type->size;
                u64            f_ds = (f.is_no_unique_address && f.type != nullptr && f.type->is_record()
                                       && f.type->record != nullptr)
                                          ? f.type->record->dsize
                                          : f_sz;
                max_dsize           = std::max(max_dsize, f_ds);
            }
            rec->dsize = max_dsize;
        }
        sync_record_quals(rec);
        rebuild_bloom_filters(rec);
        return;
    }

    // 2. Select primary base (Itanium C++ ABI §2.4.I).
    record_decl_t* primary     = nullptr;
    bool           prim_is_vb  = false;
    u32            prim_bi     = ~u32{0};

    for (u32 i = 0; i < rec->base_count; ++i) {
        if (!rec->bases[i].is_virtual && rec->bases[i].base != nullptr && rec->bases[i].base->is_polymorphic) {
            primary               = rec->bases[i].base;
            rec->bases[i].is_primary = true;
            prim_bi               = i;
            break;
        }
    }

    if (primary == nullptr) {
        for (const record_decl_t* vb : vbase_list) {
            if (is_nearly_empty(vb)) {
                primary    = const_cast<record_decl_t*>(vb);
                prim_is_vb = true;
                break;
            }
        }
    }

    rec->primary_base = primary;

    // 3. Lay out primary base / vptr, non-virtual bases, and fields (Itanium ABI §2.4.II).
    u32                                               rec_align = std::max<u32>(1u, min_align);
    u64                                               dsize     = 0u;
    std::vector<std::pair<const record_decl_t*, u64>> empty_placed;

    auto eff_align = [&](u32 raw_aln) noexcept -> u32 {
        if (rec->is_packed)
            return 1u;
        u32 a = std::max<u32>(1u, raw_aln);
        if (rec->pack_align > 0u)
            a = std::min<u32>(a, rec->pack_align);
        return a;
    };

    if (primary != nullptr) {
        if (!prim_is_vb) {
            rec->bases[prim_bi].offset = 0u;
            rec_align                  = std::max(rec_align, eff_align(primary->nvalign));
            dsize                      = primary->dsize;
            record_empty_subobjects(primary, 0u, empty_placed);
        } else {
            rec_align = std::max<u32>(rec_align, eff_align(8u));
            dsize     = 8u;
        }
    } else if (poly) {
        // Own vptr at offset 0.
        rec_align = std::max<u32>(rec_align, eff_align(8u));
        dsize     = 8u;
    }

    // Non-virtual, non-primary direct bases.
    u64 max_empty_end = 0u;
    for (u32 i = 0; i < rec->base_count; ++i) {
        base_spec_t& bs = rec->bases[i];
        if (bs.is_virtual || bs.is_primary || bs.base == nullptr)
            continue;

        record_decl_t* b     = bs.base;
        u32            b_aln = eff_align(b->nvalign);
        rec_align            = std::max(rec_align, b_aln);

        if (b->is_empty) {
            u64 off = 0u;
            if (has_empty_conflict(empty_placed, b, 0u)) {
                off = align_up(dsize, b_aln);
                while (has_empty_conflict(empty_placed, b, off))
                    off = align_up(off + 1u, b_aln);
                max_empty_end = std::max(max_empty_end, off + std::max<u64>(1u, b->nvsize));
            }
            bs.offset = off;
            record_empty_subobjects(b, off, empty_placed);
            if (off >= dsize && dsize == 0u && off > 0u)
                dsize = off + 1u;
        } else {
            u64 off = align_up(dsize, b_aln);
            while (has_empty_conflict(empty_placed, b, off))
                off += b_aln;
            bs.offset = off;
            record_empty_subobjects(b, off, empty_placed);
            dsize     = off + b->dsize;
        }
    }

    // Non-static data members (packed starting at dsize, allowing tail-padding reuse!).
    u64  bit_cursor          = dsize * 8u;
    bool has_non_empty_field = false;

    for (u32 i = 0; i < rec->field_count; ++i) {
        field_t& f     = rec->fields[i];
        u32      f_aln = eff_align(f.type->align);

        if (f.is_bitfield) {
            u64 unit_bytes = std::max<u64>(1u, f.type->size);
            u64 unit_bits  = unit_bytes * 8u;
            u64 unit_aln_b = static_cast<u64>(f_aln) * 8u;

            if (f.bit_width == 0u) {
                bit_cursor    = align_up(bit_cursor, unit_aln_b);
                f.byte_offset = bit_cursor / 8u;
                f.bit_offset  = 0u;
                continue;
            }

            has_non_empty_field = true;
            if (f.name != sym_invalid)
                rec_align = std::max(rec_align, f_aln);

            if (!rec->is_packed) {
                u64 rem_in_unit = unit_bits - (bit_cursor % unit_bits);
                if (f.bit_width > rem_in_unit)
                    bit_cursor = align_up(bit_cursor, unit_bits);
            }

            u64 storage_byte = rec->is_packed ? (bit_cursor / 8u) : ((bit_cursor / unit_bits) * unit_bytes);
            f.byte_offset    = storage_byte;
            f.bit_offset     = static_cast<u16>(bit_cursor - storage_byte * 8u);
            bit_cursor      += f.bit_width;
        } else if (f.is_no_unique_address && f.type != nullptr && f.type->is_record()
                   && f.type->record != nullptr && f.type->record->is_empty) {
            // Itanium C++ ABI §2.4.II: empty [[no_unique_address]] data members attempt
            // offset 0 first; on same-type empty-subobject collision, try from dsize upward.
            record_decl_t* fr  = f.type->record;
            u64            off = 0u;
            if (has_empty_conflict(empty_placed, fr, 0u)) {
                off = align_up((bit_cursor + 7u) / 8u, f_aln);
                while (has_empty_conflict(empty_placed, fr, off))
                    off = align_up(off + 1u, f_aln);
                max_empty_end = std::max(max_empty_end, off + std::max<u64>(1u, fr->size));
            }
            f.byte_offset = off;
            f.bit_offset  = 0u;
            rec_align     = std::max(rec_align, f_aln);
            record_empty_subobjects(fr, off, empty_placed);
        } else {
            has_non_empty_field = true;
            u64 off             = align_up((bit_cursor + 7u) / 8u, f_aln);
            if (!empty_placed.empty() && f.type != nullptr) {
                while (has_empty_conflict_ty(empty_placed, f.type, off))
                    off += f_aln;
            }
            f.byte_offset       = off;
            f.bit_offset        = 0u;
            rec_align           = std::max(rec_align, f_aln);
            record_empty_subobjects_ty(f.type, off, empty_placed);
            u64 end_size        = off + f.type->size;
            max_empty_end       = std::max(max_empty_end, end_size);
            u64 end_dsize       = (f.is_no_unique_address && f.type != nullptr && f.type->is_record()
                                   && f.type->record != nullptr)
                                      ? (off + f.type->record->dsize)
                                      : end_size;
            bit_cursor          = end_dsize * 8u;
        }
    }

    dsize = (bit_cursor + 7u) / 8u;

    // Record non-virtual subobject size & alignment before laying out virtual bases.
    rec->nvalign = rec_align;
    rec->dsize   = dsize;
    rec->nvsize  = std::max(dsize, max_empty_end);

    // Check emptiness: no non-static data members (except zero-width bitfields), not polymorphic,
    // no virtual bases, and all non-virtual bases are empty.
    bool empty = !poly && !has_vbases && !has_non_empty_field;
    if (empty) {
        for (u32 i = 0; i < rec->base_count; ++i) {
            if (rec->bases[i].base != nullptr && !rec->bases[i].base->is_empty) {
                empty = false;
                break;
            }
        }
    }
    rec->is_empty = empty;

    // 4. Lay out virtual bases in DFS order (Itanium ABI §2.4.III).
    rec->vbase_count = static_cast<u32>(vbase_list.size());
    if (!vbase_list.empty()) {
        rec->vbases = m_arena.alloc_array<vbase_entry_t>(vbase_list.size());
        for (u32 vi = 0; vi < vbase_list.size(); ++vi) {
            record_decl_t* vb    = const_cast<record_decl_t*>(vbase_list[vi]);
            bool           is_pr = (prim_is_vb && vb == primary);
            u32            b_aln = eff_align(vb->nvalign);
            rec_align            = std::max(rec_align, b_aln);

            u64 off = 0u;
            if (is_pr) {
                off = 0u;
            } else if (vb->is_empty) {
                while (has_empty_at_offset(empty_placed, vb, off))
                    off = align_up(off + 1u, b_aln);
                record_empty_subobjects(vb, off, empty_placed);
            } else {
                off   = align_up(dsize, b_aln);
                dsize = off + vb->dsize;
                record_empty_subobjects(vb, off, empty_placed);
            }

            // Vbase offset slot in primary vtable: -24, -32, -40, ... (before offset-to-top and RTTI).
            i64 vbase_slot = -static_cast<i64>(24u + vi * 8u);

            rec->vbases[vi] = vbase_entry_t{
                vb,
                off,
                vbase_slot,
                is_pr,
                true,
            };
        }

        // Propagate complete-object offsets & vbase slots back onto direct virtual base_spec_t entries.
        for (u32 i = 0; i < rec->base_count; ++i) {
            if (!rec->bases[i].is_virtual)
                continue;
            for (u32 vi = 0; vi < rec->vbase_count; ++vi) {
                if (rec->vbases[vi].base == rec->bases[i].base) {
                    rec->bases[i].offset       = rec->vbases[vi].complete_offset;
                    rec->bases[i].vbase_offset = rec->vbases[vi].vbase_vtable_off;
                    rec->bases[i].is_primary   = rec->vbases[vi].is_primary;
                    break;
                }
            }
        }
    } else {
        rec->vbases = nullptr;
    }

    rec->align       = rec_align;
    u64 tot_end      = std::max(dsize, max_empty_end);
    rec->size        = tot_end == 0u ? std::max<u64>(1u, rec_align) : align_up(tot_end, rec_align);
    if (pod_lay) {
        rec->dsize  = rec->size;
        rec->nvsize = rec->size;
    }
    rec->is_complete = true;
    sync_record_quals(rec);

    // 5. Build vtable layout if polymorphic, plus bloom filters and MethodIndex.
    if (rec->is_polymorphic)
        build_vtable_layout(rec);

    rebuild_bloom_filters(rec);
}

void type_system_t::build_vtable_layout(record_decl_t* rec) {
    if (rec == nullptr || !rec->is_polymorphic)
        return;

    auto* vt = m_arena.make<vtable_layout_t>();

    // Helper: find final overrider of `orig` in `cls` (searching cls, then non-virtual bases, then virtual bases).
    auto find_overrider = [&](auto&& self, record_decl_t* cls, const decl_t* orig) -> decl_t* {
        if (cls == nullptr || orig == nullptr)
            return nullptr;
        for (u32 i = 0; i < cls->method_count; ++i) {
            decl_t* m = cls->methods[i];
            if (same_override_sig(*this, m, orig)) {
                if ((m->flags & decl_flag_frozen) == 0)
                    m->cxx_flags |= df_virtual;
                return m;
            }
        }
        for (u32 i = 0; i < cls->base_count; ++i) {
            if (decl_t* found = self(self, cls->bases[i].base, orig))
                return found;
        }
        return nullptr;
    };

    // Helper: compute covariant return pointer adjustment if overrider returns derived ptr/ref.
    auto compute_covariant_adj = [&](const decl_t* final_fn, const decl_t* orig_fn) -> i64 {
        if (final_fn == nullptr || orig_fn == nullptr || final_fn->is_dtor() || orig_fn->is_dtor())
            return 0;
        type_t* fr = final_fn->type->fn.ret;
        type_t* or_ = orig_fn->type->fn.ret;
        if (fr == nullptr || or_ == nullptr)
            return 0;
        if ((fr->is_pointer() && or_->is_pointer()) || (fr->is_reference() && or_->is_reference())) {
            type_t* fp = fr->pointee->unq;
            type_t* op = or_->pointee->unq;
            if (fp->is_record() && op->is_record() && fp->record != op->record) {
                base_path_t bp = find_base_path(fp->record, op->record);
                if (bp.found && !bp.is_virtual)
                    return static_cast<i64>(bp.offset);
            }
        }
        return 0;
    };

    // Build primary section slots (inheriting primary_base's primary slots, then adding new virtuals in rec).
    std::vector<vslot_t> primary_slots;
    if (rec->primary_base != nullptr && rec->primary_base->vtable != nullptr
        && rec->primary_base->vtable->section_count > 0u) {
        const vtable_section_t& psec = rec->primary_base->vtable->sections[0];
        primary_slots.reserve(psec.slot_count + rec->method_count);
        for (u32 i = 0; i < psec.slot_count; ++i) {
            vslot_t s = psec.slots[i];
            if (decl_t* ov = find_overrider(find_overrider, rec, s.orig_fn)) {
                s.fn                = ov;
                s.is_pure           = ov->is_pure();
                s.this_adj          = 0;
                s.needs_vcall_thunk = false;
                s.ret_adj           = compute_covariant_adj(ov, s.orig_fn);
                if (!s.is_dtor_d0 && (ov->flags & decl_flag_frozen) == 0)
                    ov->vslot_index = s.slot_index;
            }
            primary_slots.push_back(s);
        }
    }

    // Mark methods in rec that override any base virtual function (even in secondary/virtual bases),
    // and append newly introduced or virtual-base-overriding methods to primary_slots!
    for (u32 i = 0; i < rec->method_count; ++i) {
        decl_t* m = rec->methods[i];

        // Check if m overrides any virtual function in any base (making m implicitly virtual!).
        bool overrides_any = false;
        auto check_base_virt = [&](auto&& self, record_decl_t* cls) -> void {
            if (cls == nullptr)
                return;
            for (u32 bi = 0; bi < cls->base_count; ++bi) {
                record_decl_t* b = cls->bases[bi].base;
                if (b == nullptr)
                    continue;
                for (u32 mi = 0; mi < b->method_count; ++mi) {
                    if (b->methods[mi]->is_virtual() && same_override_sig(*this, m, b->methods[mi])) {
                        overrides_any = true;
                        m->cxx_flags |= df_virtual;
                        return;
                    }
                }
                self(self, b);
                if (overrides_any)
                    return;
            }
        };
        check_base_virt(check_base_virt, rec);

        if (!m->is_virtual())
            continue;

        // Already present in primary_slots (inherited from primary base)?
        bool in_primary = false;
        for (const vslot_t& s : primary_slots) {
            if (same_override_sig(*this, s.orig_fn, m)) {
                in_primary = true;
                break;
            }
        }

        if (in_primary)
            continue;

        if (m->is_dtor()) {
            u32 idx        = static_cast<u32>(primary_slots.size());
            m->vslot_index = idx;

            vslot_t d1;
            d1.fn         = m;
            d1.orig_fn    = m;
            d1.orig_cls   = rec;
            d1.slot_index = idx;
            d1.is_dtor_d1 = true;
            d1.is_pure    = m->is_pure();
            primary_slots.push_back(d1);

            vslot_t d0;
            d0.fn         = m;
            d0.orig_fn    = m;
            d0.orig_cls   = rec;
            d0.slot_index = idx + 1u;
            d0.is_dtor_d0 = true;
            d0.is_pure    = m->is_pure();
            primary_slots.push_back(d0);
        } else {
            u32 idx        = static_cast<u32>(primary_slots.size());
            m->vslot_index = idx;

            vslot_t vs;
            vs.fn         = m;
            vs.orig_fn    = m;
            vs.orig_cls   = rec;
            vs.slot_index = idx;
            vs.is_pure    = m->is_pure();
            primary_slots.push_back(vs);
        }
    }

    // Determine key function (Itanium ABI §5.2.3): first non-pure, non-inline virtual function declared in rec
    // (evaluated AFTER `find_overrider` / `check_base_virt` propagate `df_virtual` to `override` methods!).
    for (u32 i = 0; i < rec->method_count; ++i) {
        decl_t* m = rec->methods[i];
        if (m->is_virtual() && !m->is_pure()
            && (m->storage & sc_inline) == 0
            && (m->cxx_flags & df_in_class_defined) == 0
            && !m->is_defaulted() && !m->is_deleted()) {
            vt->key_func = m;
            break;
        }
    }

    // Check abstractness (any pure virtual slot remaining).
    bool is_abs = false;
    for (const vslot_t& s : primary_slots) {
        if (s.is_pure)
            is_abs = true;
    }

    // Assemble all vtable sections:
    //   Section 0: primary vtable for rec (offset 0)
    //   Sections 1..K: non-primary non-virtual polymorphic bases (recursively)
    //   Sections K+1..M: non-primary virtual polymorphic bases
    std::vector<vtable_section_t> sections;

    auto make_section_arrays = [&](vtable_section_t&           sec,
                                   const std::vector<i64>&     vcalls,
                                   const std::vector<i64>&     vbases_offs,
                                   const std::vector<vslot_t>& slots) {
        sec.vcall_count = static_cast<u32>(vcalls.size());
        if (!vcalls.empty()) {
            sec.vcall_offsets = m_arena.alloc_array<i64>(vcalls.size());
            std::memcpy(sec.vcall_offsets, vcalls.data(), vcalls.size() * sizeof(i64));
        }
        sec.vbase_count = static_cast<u32>(vbases_offs.size());
        if (!vbases_offs.empty()) {
            sec.vbase_offsets = m_arena.alloc_array<i64>(vbases_offs.size());
            std::memcpy(sec.vbase_offsets, vbases_offs.data(), vbases_offs.size() * sizeof(i64));
        }
        sec.slot_count = static_cast<u32>(slots.size());
        if (!slots.empty()) {
            sec.slots = m_arena.alloc_array<vslot_t>(slots.size());
            std::memcpy(sec.slots, slots.data(), slots.size() * sizeof(vslot_t));
        }
    };

    // Section 0: Primary section.
    {
        vtable_section_t sec;
        sec.subobj_cls    = rec;
        sec.subobj_offset = 0u;
        sec.offset_to_top = 0;

        // Vbase offsets emitted top-down (reverse of DFS order so vbases[0] is closest to offset_to_top at -24).
        std::vector<i64> vb_offs;
        for (u32 vi = rec->vbase_count; vi > 0u; --vi)
            vb_offs.push_back(static_cast<i64>(rec->vbases[vi - 1u].complete_offset));

        make_section_arrays(sec, {}, vb_offs, primary_slots);
        sections.push_back(sec);
    }

    // Helper: emit secondary non-virtual polymorphic subobject vtable sections recursively.
    auto add_non_virtual_secondaries = [&](auto&& self, record_decl_t* cur, u64 cur_off) -> void {
        for (u32 i = 0; i < cur->base_count; ++i) {
            const base_spec_t& bs = cur->bases[i];
            if (bs.is_virtual || bs.base == nullptr)
                continue;
            record_decl_t* b     = bs.base;
            u64            b_off = cur_off + bs.offset;

            if (!bs.is_primary && b->is_polymorphic && b->vtable != nullptr && b->vtable->section_count > 0u) {
                const vtable_section_t& bsec = b->vtable->sections[0];
                vtable_section_t        sec;
                sec.subobj_cls    = b;
                sec.subobj_offset = b_off;
                sec.offset_to_top = -static_cast<i64>(b_off);

                // Vbase offsets for this secondary base relative to b_off.
                std::vector<i64> vb_offs;
                for (u32 vi = b->vbase_count; vi > 0u; --vi) {
                    record_decl_t* target_vb = b->vbases[vi - 1u].base;
                    u64            vb_off    = 0u;
                    for (u32 rvi = 0; rvi < rec->vbase_count; ++rvi) {
                        if (rec->vbases[rvi].base == target_vb) {
                            vb_off = rec->vbases[rvi].complete_offset;
                            break;
                        }
                    }
                    vb_offs.push_back(static_cast<i64>(vb_off) - static_cast<i64>(b_off));
                }

                std::vector<vslot_t> sec_slots;
                sec_slots.reserve(bsec.slot_count);
                for (u32 si = 0; si < bsec.slot_count; ++si) {
                    vslot_t s = bsec.slots[si];
                    if (decl_t* ov = find_overrider(find_overrider, rec, s.orig_fn)) {
                        s.fn        = ov;
                        s.is_pure   = ov->is_pure();
                        s.ret_adj   = compute_covariant_adj(ov, s.orig_fn);
                        // Compute this adjustment from b_off to ov->parent_rec's offset in rec.
                        u64 ov_off = 0u;
                        if (ov->parent_rec != rec && ov->parent_rec != nullptr) {
                            base_path_t bp = find_base_path(rec, ov->parent_rec);
                            if (bp.found)
                                ov_off = bp.offset;
                        }
                        s.this_adj = static_cast<i64>(ov_off) - static_cast<i64>(b_off);
                        if (s.is_pure)
                            is_abs = true;
                    }
                    sec_slots.push_back(s);
                }

                make_section_arrays(sec, {}, vb_offs, sec_slots);
                sections.push_back(sec);
            }

            self(self, b, b_off);
        }
    };

    add_non_virtual_secondaries(add_non_virtual_secondaries, rec, 0u);

    // Virtual base vtable sections (for each non-primary polymorphic virtual base).
    for (u32 vi = 0; vi < rec->vbase_count; ++vi) {
        const vbase_entry_t& vbe = rec->vbases[vi];
        if (vbe.is_primary || vbe.base == nullptr || !vbe.base->is_polymorphic
            || vbe.base->vtable == nullptr || vbe.base->vtable->section_count == 0u) {
            continue;
        }

        record_decl_t*          vb    = vbe.base;
        const vtable_section_t& vbsec = vb->vtable->sections[0];
        vtable_section_t        sec;
        sec.subobj_cls      = vb;
        sec.subobj_offset   = vbe.complete_offset;
        sec.is_virtual_base = true;
        sec.offset_to_top   = -static_cast<i64>(vbe.complete_offset);

        // Compute vcall offsets (one per virtual function; D1+D0 share one vcall offset)
        // in reverse order so slot 0 gets -24, next gets -32, etc.
        std::vector<i64>     vcalls_rev; // index 0 = closest to offset_to_top (-24)
        std::vector<vslot_t> sec_slots;
        sec_slots.reserve(vbsec.slot_count);

        i64 dtor_vcall_off = 0;

        for (u32 si = 0; si < vbsec.slot_count; ++si) {
            vslot_t s  = vbsec.slots[si];
            decl_t* ov = find_overrider(find_overrider, rec, s.orig_fn);
            if (ov == nullptr)
                ov = s.fn;

            u64 ov_off = 0u;
            if (ov != nullptr && ov->parent_rec != rec && ov->parent_rec != nullptr) {
                base_path_t bp = find_base_path(rec, ov->parent_rec);
                if (bp.found)
                    ov_off = bp.offset;
            }
            i64 adj = static_cast<i64>(ov_off) - static_cast<i64>(vbe.complete_offset);

            s.fn      = ov;
            s.is_pure = ov != nullptr && ov->is_pure();
            s.ret_adj = compute_covariant_adj(ov, s.orig_fn);
            if (s.is_pure)
                is_abs = true;

            if (s.is_dtor_d0) {
                s.vcall_offset      = dtor_vcall_off;
                s.this_adj          = adj;
                s.needs_vcall_thunk = (adj != 0);
            } else {
                i64 vcall_slot_off = -static_cast<i64>(24u + vcalls_rev.size() * 8u);
                vcalls_rev.push_back(adj);
                s.vcall_offset      = vcall_slot_off;
                s.this_adj          = adj;
                s.needs_vcall_thunk = (adj != 0);
                if (s.is_dtor_d1)
                    dtor_vcall_off = vcall_slot_off;
            }

            sec_slots.push_back(s);
        }

        // Reverse vcalls_rev so most negative is emitted first (top of vtable section).
        std::vector<i64> vcalls(vcalls_rev.rbegin(), vcalls_rev.rend());
        make_section_arrays(sec, vcalls, {}, sec_slots);
        sections.push_back(sec);
    }

    // Flatten word counts and address-point indices.
    u32 word_cursor = 0u;
    for (vtable_section_t& sec : sections) {
        word_cursor += sec.vcall_count + sec.vbase_count + 2u; // +2 for offset_to_top & RTTI
        sec.address_point_word = word_cursor;
        word_cursor += sec.slot_count;
    }

    vt->section_count = static_cast<u32>(sections.size());
    vt->sections      = m_arena.alloc_array<vtable_section_t>(sections.size());
    std::memcpy(vt->sections, sections.data(), sections.size() * sizeof(vtable_section_t));
    vt->total_words   = word_cursor;

    rec->is_abstract = is_abs;
    rec->vtable      = vt;
}

void type_system_t::rebuild_bloom_filters(record_decl_t* rec) noexcept {
    if (rec == nullptr)
        return;

    u64 bbloom = 0u;
    u64 mbloom = 0u;

    for (u32 i = 0; i < rec->field_count; ++i) {
        if (rec->fields[i].name != sym_invalid)
            mbloom |= bloom_bit_sym(rec->fields[i].name);
        if (rec->fields[i].is_anon_record && rec->fields[i].type != nullptr && rec->fields[i].type->is_record())
            mbloom |= rec->fields[i].type->record->member_bloom;
    }

    for (u32 i = 0; i < rec->method_count; ++i) {
        if (rec->methods[i]->name != sym_invalid)
            mbloom |= bloom_bit_sym(rec->methods[i]->name);
    }

    for (u32 i = 0; i < rec->static_member_count; ++i) {
        if (rec->static_members[i]->name != sym_invalid)
            mbloom |= bloom_bit_sym(rec->static_members[i]->name);
    }

    for (u32 i = 0; i < rec->nested_decl_count; ++i) {
        if (rec->nested_decls[i]->name != sym_invalid)
            mbloom |= bloom_bit_sym(rec->nested_decls[i]->name);
    }

    for (u32 i = 0; i < rec->base_count; ++i) {
        record_decl_t* b = rec->bases[i].base;
        if (b == nullptr)
            continue;
        bbloom |= bloom_bit_ptr(b) | b->base_bloom;
        mbloom |= b->member_bloom;
    }

    rec->base_bloom   = bbloom;
    rec->member_bloom = mbloom;
}

void type_system_t::build_field_hash(record_decl_t* rec) {
    u32  cap   = next_pow2_u32(rec->field_count * 2u);
    u32  mask  = cap - 1u;
    u32* table = m_arena.alloc_zeroed_array<u32>(cap);

    for (u32 i = 0; i < rec->field_count; ++i) {
        sym_id_t name = rec->fields[i].name;
        if (name == sym_invalid)
            continue;

        u32 pos = static_cast<u32>(hash_u64(name)) & mask;
        while (table[pos] != 0u)
            pos = (pos + 1u) & mask;
        table[pos] = i + 1u;
    }

    rec->field_hash      = table;
    rec->field_hash_mask = mask;
    ++m_persist_epoch;
}

void type_system_t::build_method_index(record_decl_t* rec) {
    if (rec == nullptr || rec->method_count < 8u)
        return;

    u32  cap   = next_pow2_u32(rec->method_count * 2u);
    u32  mask  = cap - 1u;
    u32* table = m_arena.alloc_zeroed_array<u32>(cap);

    for (u32 i = 0; i < rec->method_count; ++i) {
        sym_id_t name = rec->methods[i]->name;
        if (name == sym_invalid)
            continue;

        u32 pos = static_cast<u32>(hash_u64(name)) & mask;
        while (table[pos] != 0u)
            pos = (pos + 1u) & mask;
        table[pos] = i + 1u;
    }

    rec->method_hash      = table;
    rec->method_hash_mask = mask;
    ++m_persist_epoch;
}

void type_system_t::lookup_methods(record_decl_t* rec, sym_id_t name, std::vector<decl_t*>& out) {
    rec = resolve_record(rec);
    if (rec == nullptr || name == sym_invalid)
        return;

    // Fast bloom filter rejection when bloom filter is populated.
    if (rec->member_bloom != 0u && (rec->member_bloom & bloom_bit_sym(name)) != bloom_bit_sym(name)) {
#ifdef XF_VERIFY_MEMO
        for (u32 i = 0; i < rec->method_count; ++i)
            assert(rec->methods[i]->name != name && "XF_VERIFY_MEMO: member_bloom false negative on method");
#endif
        return;
    }

    std::size_t before = out.size();

    if (rec->method_count >= 8u) {
        if (rec->method_hash == nullptr)
            build_method_index(rec);

        u32 mask = rec->method_hash_mask;
        u32 pos  = static_cast<u32>(hash_u64(name)) & mask;
        for (;;) {
            u32 slot = rec->method_hash[pos];
            if (slot == 0u)
                break;
            decl_t* m = rec->methods[slot - 1u];
            if (m->name == name)
                out.push_back(m);
            pos = (pos + 1u) & mask;
        }

#ifdef XF_VERIFY_MEMO
        std::size_t slow_cnt = 0u;
        for (u32 i = 0; i < rec->method_count; ++i) {
            if (rec->methods[i]->name == name)
                ++slow_cnt;
        }
        assert(out.size() - before == slow_cnt && "XF_VERIFY_MEMO: MethodIndex mismatch");
#endif
    } else {
        for (u32 i = 0; i < rec->method_count; ++i) {
            if (rec->methods[i]->name == name)
                out.push_back(rec->methods[i]);
        }
    }

    // C++ name hiding: if this class declares any method with `name`, stop walking bases.
    if (out.size() > before)
        return;

    // Otherwise search direct bases.
    for (u32 i = 0; i < rec->base_count; ++i) {
        if (rec->bases[i].base != nullptr)
            lookup_methods(rec->bases[i].base, name, out);
    }
}

field_lookup_t type_system_t::lookup_field(record_decl_t* rec, sym_id_t name) {
    rec = resolve_record(rec);
    if (rec == nullptr || name == sym_invalid)
        return {};

    if (rec->member_bloom != 0u && (rec->member_bloom & bloom_bit_sym(name)) != bloom_bit_sym(name)) {
#ifdef XF_VERIFY_MEMO
        for (u32 i = 0; i < rec->field_count; ++i)
            assert(rec->fields[i].name != name && "XF_VERIFY_MEMO: member_bloom false negative on field");
#endif
        return {};
    }

    if (rec->field_count >= 8u) {
        if (rec->field_hash == nullptr)
            build_field_hash(rec);

        u32 mask = rec->field_hash_mask;
        u32 pos  = static_cast<u32>(hash_u64(name)) & mask;

        for (;;) {
            u32 slot = rec->field_hash[pos];
            if (slot == 0u)
                break;

            field_t& f = rec->fields[slot - 1u];
            if (f.name == name)
                return field_lookup_t{&f, rec, f.byte_offset, 0, nullptr, f.access, false};

            pos = (pos + 1u) & mask;
        }
    } else {
        for (u32 i = 0; i < rec->field_count; ++i) {
            if (rec->fields[i].name == name)
                return field_lookup_t{&rec->fields[i], rec, rec->fields[i].byte_offset, 0, nullptr, rec->fields[i].access, false};
        }
    }

    // Search anonymous nested structs/unions.
    for (u32 i = 0; i < rec->field_count; ++i) {
        field_t& f = rec->fields[i];
        if (f.is_anon_record && f.type != nullptr && f.type->is_record()) {
            field_lookup_t sub = lookup_field(f.type->record, name);
            if (sub.found())
                return field_lookup_t{sub.field, rec, f.byte_offset + sub.byte_offset, 0, nullptr, f.access, false};
        }
    }

    // Search base classes.
    field_lookup_t best;
    for (u32 i = 0; i < rec->base_count; ++i) {
        base_spec_t& bs = rec->bases[i];
        if (bs.base == nullptr)
            continue;

        field_lookup_t sub = lookup_field(bs.base, name);
        if (!sub.found())
            continue;

        field_lookup_t cand = sub;
        if (bs.is_virtual) {
            if (cand.vbase_cls == nullptr) {
                cand.vbase_cls   = bs.base;
                cand.vbase_slot  = bs.vbase_offset;
                // byte_offset remains offset inside virtual base!
            } else {
                // Subobject itself was in a nested virtual base: remap vbase_slot to rec's vtable.
                for (u32 vi = 0; vi < rec->vbase_count; ++vi) {
                    if (rec->vbases[vi].base == cand.vbase_cls) {
                        cand.vbase_slot = rec->vbases[vi].vbase_vtable_off;
                        break;
                    }
                }
            }
        } else {
            if (cand.vbase_cls == nullptr) {
                cand.byte_offset += bs.offset;
            } else {
                for (u32 vi = 0; vi < rec->vbase_count; ++vi) {
                    if (rec->vbases[vi].base == cand.vbase_cls) {
                        cand.vbase_slot = rec->vbases[vi].vbase_vtable_off;
                        break;
                    }
                }
            }
        }

        if (bs.access == access_t::priv) {
            if (cand.access != access_t::priv)
                cand.owner = rec; // private inheritance restricts access from outside `rec`, not inside `rec`
            cand.access = access_t::priv;
        } else if (bs.access == access_t::prot && cand.access == access_t::pub) {
            cand.owner  = rec;
            cand.access = access_t::prot;
        }

        if (!best.found()) {
            best = cand;
        } else {
            // Same field in the same virtual base is NOT ambiguous (diamond inheritance)!
            bool same_vbase = (best.vbase_cls != nullptr && best.vbase_cls == cand.vbase_cls
                               && best.field == cand.field);
            if (!same_vbase) {
                best.ambiguous = true;
                return best;
            }
            if (cand.access < best.access)
                best.access = cand.access;
        }
    }

    return best;
}

base_path_t type_system_t::find_base_path(const record_decl_t* derived,
                                          const record_decl_t* base) const noexcept {
    base_path_t res;
    if (derived == nullptr || base == nullptr)
        return res;

    derived = resolve_record(derived);
    base    = resolve_record(base);

    if (derived == base) {
        res.found      = true;
        res.accessible = true;
        return res;
    }

    // Bloom filter fast-reject!
    u64 bit = bloom_bit_ptr(base);
    if (derived->base_bloom != 0u && (derived->base_bloom & bit) != bit) {
#ifdef XF_VERIFY_MEMO
        for (u32 i = 0; i < derived->base_count; ++i)
            assert(derived->bases[i].base != base && "XF_VERIFY_MEMO: base_bloom false negative");
#endif
        return res;
    }

    auto search = [&](auto&& self, const record_decl_t* cur, u64 static_off, bool acc,
                      const record_decl_t* via_vb, u64 after_vb, u32 dep) -> void {
        for (u32 i = 0; i < cur->base_count; ++i) {
            const base_spec_t& bs = cur->bases[i];
            if (bs.base == nullptr)
                continue;

            bool step_acc = acc && (bs.access == access_t::pub);

            const record_decl_t* next_vb    = via_vb;
            u64                  next_after = after_vb;
            u64                  next_off   = static_off;

            if (bs.is_virtual) {
                next_vb    = bs.base;
                next_after = 0u;
                // Find complete offset of bs.base in `derived`.
                next_off = bs.offset;
                for (u32 vi = 0; vi < derived->vbase_count; ++vi) {
                    if (derived->vbases[vi].base == bs.base) {
                        next_off = derived->vbases[vi].complete_offset;
                        break;
                    }
                }
            } else {
                next_off += bs.offset;
                if (via_vb != nullptr)
                    next_after += bs.offset;
            }

            if (bs.base == base) {
                i64 vslot = 0;
                if (next_vb != nullptr) {
                    for (u32 vi = 0; vi < derived->vbase_count; ++vi) {
                        if (derived->vbases[vi].base == next_vb) {
                            vslot = derived->vbases[vi].vbase_vtable_off;
                            break;
                        }
                    }
                }

                if (!res.found) {
                    res.found           = true;
                    res.is_virtual      = (next_vb != nullptr);
                    res.accessible      = step_acc;
                    res.depth           = dep;
                    res.offset          = next_off;
                    res.vbase_slot      = vslot;
                    res.vbase_cls       = const_cast<record_decl_t*>(next_vb);
                    res.after_vbase_off = next_after;
                } else {
                    bool same_subobj = (res.is_virtual && next_vb != nullptr && res.vbase_cls == next_vb
                                        && res.after_vbase_off == next_after);
                    if (!same_subobj)
                        res.ambiguous = true;
                    else {
                        if (step_acc)
                            res.accessible = true;
                        if (dep < res.depth)
                            res.depth = dep;
                    }
                }
            } else {
                self(self, bs.base, next_off, step_acc, next_vb, next_after, dep + 1u);
            }
        }
    };

    search(search, derived, 0u, true, nullptr, 0u, 1u);

    return res;
}

bool type_system_t::is_derived_from(const record_decl_t* derived,
                                    const record_decl_t* base) const noexcept {
    if (derived == nullptr || base == nullptr || derived == base)
        return false;

    return find_base_path(derived, base).found;
}

type_t* type_system_t::decay(type_t* ty) {
    if (ty == nullptr)
        return m_error;

    if (ty->is_reference())
        ty = ty->pointee;

    if (ty->is_array())
        return ptr_of(ty->arr.elem);

    if (ty->is_func())
        return ptr_of(ty);

    return ty->unq;
}

type_t* type_system_t::integer_promote(type_t* ty) {
    if (ty == nullptr)
        return m_error;

    type_t* u = ty->non_ref()->unq;
    if (!u->is_integer())
        return u;

    if (u->kind == type_kind_t::enum_ty && u->enm != nullptr && u->enm->underlying != nullptr)
        u = u->enm->underlying;

    if (u->integer_rank() < m_int->integer_rank())
        return m_int;

    return u;
}

type_t* type_system_t::usual_arithmetic(type_t* a, type_t* b) {
    if (a == nullptr || b == nullptr)
        return m_error;

    a = a->non_ref()->unq;
    b = b->non_ref()->unq;

    if (a->is_error() || b->is_error())
        return m_error;

    if (a->kind == type_kind_t::float128_ty || b->kind == type_kind_t::float128_ty)
        return m_float128;
    if (a->kind == type_kind_t::ldouble_ty || b->kind == type_kind_t::ldouble_ty)
        return m_ldouble;
    if (a->kind == type_kind_t::double_ty || b->kind == type_kind_t::double_ty)
        return m_double;
    if (a->kind == type_kind_t::float_ty || b->kind == type_kind_t::float_ty)
        return m_float;

    a = integer_promote(a);
    b = integer_promote(b);

    if (a == b)
        return a;

    bool a_sig = a->is_signed();
    bool b_sig = b->is_signed();

    if (a_sig == b_sig)
        return a->integer_rank() >= b->integer_rank() ? a : b;

    type_t* u_ty = a_sig ? b : a;
    type_t* s_ty = a_sig ? a : b;

    if (u_ty->integer_rank() >= s_ty->integer_rank())
        return u_ty;

    if (s_ty->size > u_ty->size)
        return s_ty;

    if (s_ty == m_long)
        return m_ulong;
    if (s_ty == m_llong)
        return m_ullong;
    if (s_ty == m_int128)
        return m_uint128;

    return m_uint;
}

bool type_system_t::same_type(const type_t* a,
                              const type_t* b,
                              bool          ignore_top_quals) const noexcept {
    if (a == b)
        return true;
    if (a == nullptr || b == nullptr)
        return false;

    if (ignore_top_quals) {
        a = a->unq;
        b = b->unq;
        if (a == b)
            return true;
    } else if (a->quals != b->quals) {
        return false;
    }

    if (a->kind != b->kind)
        return false;

    switch (a->kind) {
    case type_kind_t::pointer_ty:
    case type_kind_t::lvalue_ref_ty:
    case type_kind_t::rvalue_ref_ty:
        return same_type(a->pointee, b->pointee, false);

    case type_kind_t::member_ptr_ty:
        return (a->mptr.cls == b->mptr.cls || resolve_record(a->mptr.cls) == resolve_record(b->mptr.cls))
            && same_type(a->mptr.member, b->mptr.member, false);

    case type_kind_t::array_ty:
        if (!same_type(a->arr.elem, b->arr.elem, false))
            return false;
        if ((a->flags & tyf_incomplete_array) != 0 || (b->flags & tyf_incomplete_array) != 0)
            return true;
        return a->arr.count == b->arr.count;

    case type_kind_t::func_ty: {
        if (!same_type(a->fn.ret, b->fn.ret, true))
            return false;
        if ((a->flags & tyf_knr_func) != 0 || (b->flags & tyf_knr_func) != 0)
            return true;
        u16 fmask = static_cast<u16>(tyf_variadic | tyf_const_method | tyf_volatile_method
                                     | tyf_lref_method | tyf_rref_method);
        if ((a->flags & fmask) != (b->flags & fmask))
            return false;
        if (a->fn.param_count != b->fn.param_count)
            return false;
        for (u32 i = 0; i < a->fn.param_count; ++i) {
            if (!same_type(a->fn.params[i], b->fn.params[i], true))
                return false;
        }
        return true;
    }

    case type_kind_t::record_ty:
        return a->record == b->record
            || resolve_record(a->record) == resolve_record(b->record);

    case type_kind_t::enum_ty:
        return a->enm == b->enm
            || resolve_enum(a->enm) == resolve_enum(b->enm);

    default:
        return true;
    }
}

bool type_system_t::is_compatible_ptr(const type_t* dst, const type_t* src) const noexcept {
    if (!dst->is_pointer() || !src->is_pointer())
        return false;

    if (dst->is_void_ptr() || src->is_void_ptr())
        return true;

    if (same_type(dst->pointee, src->pointee, true))
        return true;

    // Derived* -> Base* implicit conversion!
    if (dst->pointee->is_record() && src->pointee->is_record()) {
        base_path_t bp = find_base_path(src->pointee->record, dst->pointee->record);
        if (bp.found && !bp.ambiguous)
            return true;
    }

    return false;
}

void type_system_t::mount_frozen_types(const type_system_t& snap_ts) {
    m_char_signed   = snap_ts.m_char_signed;
    m_next_anon_id  = snap_ts.m_next_anon_id;
    m_func_table    = snap_ts.m_func_table;
    m_func_count    = snap_ts.m_func_count;
    m_array_table   = snap_ts.m_array_table;
    m_array_count   = snap_ts.m_array_count;
    m_error         = snap_ts.m_error;
    m_void          = snap_ts.m_void;
    m_bool          = snap_ts.m_bool;
    m_char          = snap_ts.m_char;
    m_schar         = snap_ts.m_schar;
    m_uchar         = snap_ts.m_uchar;
    m_wchar         = snap_ts.m_wchar;
    m_char8         = snap_ts.m_char8;
    m_char16        = snap_ts.m_char16;
    m_char32        = snap_ts.m_char32;
    m_short         = snap_ts.m_short;
    m_ushort        = snap_ts.m_ushort;
    m_int           = snap_ts.m_int;
    m_uint          = snap_ts.m_uint;
    m_long          = snap_ts.m_long;
    m_ulong         = snap_ts.m_ulong;
    m_llong         = snap_ts.m_llong;
    m_ullong        = snap_ts.m_ullong;
    m_int128        = snap_ts.m_int128;
    m_uint128       = snap_ts.m_uint128;
    m_float         = snap_ts.m_float;
    m_double        = snap_ts.m_double;
    m_ldouble       = snap_ts.m_ldouble;
    m_float128      = snap_ts.m_float128;
    m_nullptr       = snap_ts.m_nullptr;
    m_auto          = snap_ts.m_auto;
    m_decltype_auto = snap_ts.m_decltype_auto;
    m_va_list       = snap_ts.m_va_list;
    ++m_persist_epoch;
}

void type_system_t::mark_frozen_type(type_t* t) noexcept {
    auto mark = [](auto&& self, type_t* cur) noexcept -> void {
        if (cur == nullptr || (cur->flags & tyf_frozen) != 0)
            return;
        cur->flags |= tyf_frozen;
        self(self, cur->unq);
        self(self, cur->quals_next);
        self(self, cur->ptr_cache);
        self(self, cur->lref_cache);
        self(self, cur->rref_cache);
        if (cur->is_pointer() || cur->is_reference()) {
            self(self, cur->pointee);
        } else if (cur->is_array()) {
            self(self, cur->arr.elem);
        } else if (cur->is_func()) {
            self(self, cur->fn.ret);
            for (u32 i = 0u; i < cur->fn.param_count; ++i)
                self(self, cur->fn.params[i]);
        } else if (cur->is_member_ptr()) {
            self(self, cur->mptr.member);
        }
    };
    mark(mark, t);
}

void type_system_t::prebuild_record_indices(record_decl_t* rec) {
    if (rec == nullptr || !rec->is_complete)
        return;
    if (rec->field_count >= 8u && rec->field_hash == nullptr)
        build_field_hash(rec);
    if (rec->method_count >= 8u && rec->method_hash == nullptr)
        build_method_index(rec);
}

void type_system_t::mark_all_frozen_types() noexcept {
    type_t* builtins[] = {
        m_error, m_void, m_bool, m_char, m_schar, m_uchar, m_wchar, m_char8, m_char16, m_char32,
        m_short, m_ushort, m_int, m_uint, m_long, m_ulong, m_llong, m_ullong, m_int128, m_uint128,
        m_float, m_double, m_ldouble, m_float128, m_nullptr, m_auto, m_decltype_auto, m_va_list,
    };
    for (type_t* b : builtins)
        mark_frozen_type(b);
    for (type_t* f : m_func_table)
        mark_frozen_type(f);
    for (type_t* a : m_array_table)
        mark_frozen_type(a);
}

} // namespace xf
