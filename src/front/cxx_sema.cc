#include "xf/front/sema.hh"

#include <algorithm>
#include <cassert>
#include <cstring>
#include <string>
#include <unordered_set>

#include "xf/front/mangle.hh"
#include "xf/front/odr_hash.hh"
#include "xf/front/parser.hh"
#include "xf/support/hash.hh"
#include "xf/support/small_vec.hh"

namespace xf {

namespace {

enum class conv_rank_t : u8 {
    exact = 0,
    qual,
    promo,
    std_conv,
    user_conv,
    ellipsis,
    none,
};

struct conv_seq_t {
    conv_rank_t rank          = conv_rank_t::none;
    u32         base_dist     = 0u;    // shorter inheritance distance wins
    u8          qual_diff     = 0u;    // fewer added cv-qualifiers wins (const vs const volatile)
    bool        non_const_ref = false;
    bool        rref_bind     = false;

    bool viable() const noexcept { return rank != conv_rank_t::none; }
};

inline u8 added_qual_count(u8 dst_q, u8 src_q) noexcept {
    u8 added = static_cast<u8>((dst_q & ~src_q) & (qual_const | qual_volatile));
    return static_cast<u8>(((added & qual_const) != 0u ? 1u : 0u)
                           + ((added & qual_volatile) != 0u ? 1u : 0u));
}

type_t* initializer_list_elem(const record_decl_t* rec, sema_t* sema) noexcept {
    if (rec == nullptr || sema == nullptr || rec->name == sym_invalid
        || rec->tmpl_info == nullptr || rec->tmpl_info->arg_count != 1u) {
        return nullptr;
    }
    if (sema->interner().view(rec->name) != "initializer_list")
        return nullptr;
    const template_arg_t& a0 = rec->tmpl_info->args[0];
    return a0.kind == tmpl_arg_kind_t::type_arg ? a0.type : nullptr;
}

conv_seq_t rank_conversion(const type_system_t& ts, type_t* param_ty, const expr_t* arg,
                           bool allow_user_conv = true, sema_t* sema = nullptr) {
    conv_seq_t res;
    if (param_ty == nullptr || arg == nullptr || arg->type == nullptr)
        return res;
    if (param_ty->is_error() || arg->type->is_error()) {
        res.rank = conv_rank_t::exact;
        return res;
    }

    type_t* at = arg->type;

    // Reference binding rules.
    if (param_ty->is_reference()) {
        type_t* ref_t  = param_ty->pointee;
        type_t* src_t  = at->non_ref();
        bool    is_lval = arg->is_lvalue();

        if (param_ty->is_lvalue_ref()) {
            if (!ref_t->is_const() && !is_lval)
                return res; // non-const lvalue ref cannot bind rvalue
            if (!ref_t->is_const() && src_t->is_const())
                return res; // cannot drop const
            if (ts.same_type(ref_t, src_t, true)) {
                res.rank          = (ref_t->quals == src_t->quals) ? conv_rank_t::exact : conv_rank_t::qual;
                res.qual_diff     = added_qual_count(ref_t->quals, src_t->quals);
                res.non_const_ref = !ref_t->is_const();
                return res;
            }
            // Array-element cv qualification conversion: `T (&)[N]` -> `const T (&)[N]` (e.g. `std::span<T* const>`).
            if (ref_t->is_array() && src_t->is_array()
                && ((ref_t->flags & tyf_incomplete_array) != 0 || ref_t->arr.count == src_t->arr.count)
                && (src_t->arr.elem->quals & ~ref_t->arr.elem->quals) == 0u
                && ts.same_type(ref_t->arr.elem, src_t->arr.elem, true)) {
                res.rank          = (ref_t->arr.elem->quals == src_t->arr.elem->quals) ? conv_rank_t::exact : conv_rank_t::qual;
                res.non_const_ref = !ref_t->arr.elem->is_const();
                return res;
            }
            if (ref_t->is_record() && src_t->is_record()) {
                base_path_t bp = ts.find_base_path(src_t->record, ref_t->record);
                bool can_access = bp.accessible
                               || (sema != nullptr && sema->current_class() != nullptr
                                   && (sema->current_class() == src_t->record
                                       || ts.is_derived_from(sema->current_class(), src_t->record)));
                if (bp.found && !bp.ambiguous && can_access) {
                    res.rank          = conv_rank_t::std_conv;
                    res.base_dist     = static_cast<u16>(std::min<u32>(bp.depth, 199u));
                    res.qual_diff     = added_qual_count(ref_t->quals, src_t->quals);
                    res.non_const_ref = !ref_t->is_const();
                    return res;
                }
            }
            if (ref_t->is_const()) {
                // const T& can bind to temporary converted from arg.
                conv_seq_t sub = rank_conversion(ts, ref_t->unq, arg, allow_user_conv, sema);
                if (sub.viable()) {
                    res = sub;
                    if (res.rank == conv_rank_t::exact)
                        res.rank = conv_rank_t::qual;
                    return res;
                }
            }
            return res;
        }

        // Rvalue reference T&&: binds to prvalue / xvalue (never plain lvalue).
        if (is_lval)
            return res;
        if (ref_t->is_array() && arg->kind == expr_kind_t::init_list
            && ((ref_t->flags & tyf_incomplete_array) != 0 || arg->aux <= ref_t->arr.count)) {
            type_t*     elem  = ref_t->arr.elem->unq;
            conv_rank_t worst = conv_rank_t::exact;
            bool        ok    = true;
            for (u32 i = 0; i < arg->aux; ++i) {
                const expr_t* item = arg->init_list.items[i];
                type_t*       it   = item != nullptr && item->type != nullptr ? item->type->non_ref()->unq : nullptr;
                // ISO C++ [dcl.init.list]/7 narrowing check (used by `std::variant::__narrowing_check`).
                if (elem->is_arithmetic() && it != nullptr && it->is_arithmetic()) {
                    if (it->is_floating() && !elem->is_floating()) { ok = false; break; }
                    if (it->is_floating() && elem->is_floating() && it->size > elem->size) { ok = false; break; }
                    if (elem->is_floating() && it->is_integer()) { ok = false; break; }
                    if (elem->is_bool() && !it->is_bool()) { ok = false; break; }
                    if (elem->is_integer() && it->is_integer()) {
                        if (elem->size < it->size) { ok = false; break; }
                        if (elem->size == it->size && elem->is_signed() != it->is_signed()) { ok = false; break; }
                        if (elem->is_signed() && !it->is_signed() && elem->size <= it->size) { ok = false; break; }
                    }
                }
                conv_seq_t sub = rank_conversion(ts, elem, item, allow_user_conv, sema);
                if (!sub.viable()) {
                    ok = false;
                    break;
                }
                if (sub.rank > worst)
                    worst = sub.rank;
            }
            if (ok) {
                res.rank      = worst;
                res.rref_bind = true;
                return res;
            }
            return res;
        }
        if (!ref_t->is_const() && src_t->is_const())
            return res;
        if (ts.same_type(ref_t, src_t, true)) {
            res.rank      = (ref_t->quals == src_t->quals) ? conv_rank_t::exact : conv_rank_t::qual;
            res.qual_diff = added_qual_count(ref_t->quals, src_t->quals);
            res.rref_bind = true;
            return res;
        }
        if (ref_t->is_record() && src_t->is_record()) {
            base_path_t bp = ts.find_base_path(src_t->record, ref_t->record);
            bool can_access = bp.accessible
                           || (sema != nullptr && sema->current_class() != nullptr
                               && (sema->current_class() == src_t->record
                                   || ts.is_derived_from(sema->current_class(), src_t->record)));
            if (bp.found && !bp.ambiguous && can_access) {
                res.rank      = conv_rank_t::std_conv;
                res.base_dist = static_cast<u16>(std::min<u32>(bp.depth, 199u));
                res.qual_diff = added_qual_count(ref_t->quals, src_t->quals);
                res.rref_bind = true;
                return res;
            }
        }
        conv_seq_t sub = rank_conversion(ts, ref_t->unq, arg, allow_user_conv, sema);
        if (sub.viable()) {
            sub.rref_bind = true;
            return sub;
        }
        return res;
    }

    type_t* pt = param_ty->unq;
    type_t* st = at->non_ref()->unq;
    if (st->is_array())
        st = const_cast<type_system_t&>(ts).ptr_of(st->arr.elem);
    else if (st->is_func())
        st = const_cast<type_system_t&>(ts).ptr_of(st);

    if (ts.same_type(pt, st, true)) {
        res.rank = conv_rank_t::exact;
        return res;
    }

    // Braced-init-list `{...}` -> `std::initializer_list<E>` or aggregate/record type `T`!
    if (arg->kind == expr_kind_t::init_list && pt->is_record() && pt->record != nullptr) {
        if (type_t* elem_ty = initializer_list_elem(pt->record, sema)) {
            conv_rank_t worst  = conv_rank_t::exact;
            bool        all_ok = true;
            for (u32 i = 0; i < arg->aux; ++i) {
                conv_seq_t sub = rank_conversion(ts, elem_ty, arg->init_list.items[i], allow_user_conv, sema);
                if (!sub.viable()) {
                    all_ok = false;
                    break;
                }
                if (sub.rank > worst)
                    worst = sub.rank;
            }
            if (all_ok) {
                res.rank = worst;
                return res;
            }
        }
        // Aggregate braced-init-list `{e0, e1, ...}` -> `StructType` (e.g. `vec.push_back({a, b, c})`).
        if (!pt->record->has_user_ctor && arg->aux <= pt->record->field_count) {
            bool all_ok = true;
            for (u32 i = 0; i < arg->aux; ++i) {
                const expr_t* item = arg->init_list.items[i];
                if (item != nullptr && item->kind == expr_kind_t::designated_init)
                    continue;
                conv_seq_t sub = rank_conversion(ts, pt->record->fields[i].type, item, allow_user_conv, sema);
                if (!sub.viable()) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                res.rank = conv_rank_t::user_conv;
                return res;
            }
        }
        // Non-explicit initializer_list or multi-arg constructor `{e0, e1, ...}` -> `ClassType`.
        if (allow_user_conv && pt->record->has_user_ctor && sema != nullptr) {
            std::vector<decl_t*> ctors;
            for (u32 i = 0; i < pt->record->method_count; ++i) {
                decl_t* m = pt->record->methods[i];
                if (m->is_ctor() && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                    ctors.push_back(m);
            }
            if (!ctors.empty()) {
                // ISO C++ [over.match.list]: try initializer_list constructor first with `{...}` as a single arg.
                for (decl_t* m : ctors) {
                    if (m->type == nullptr || !m->type->is_func() || m->type->fn.param_count < 1u
                        || m->type->fn.params[0] == nullptr) {
                        continue;
                    }
                    bool has_defaults = true;
                    for (u32 pi = 1u; pi < m->type->fn.param_count; ++pi) {
                        if (m->fn.default_args == nullptr || m->fn.default_args[pi] == nullptr) {
                            has_defaults = false;
                            break;
                        }
                    }
                    type_t* p0 = m->type->fn.params[0]->non_ref();
                    if (has_defaults && p0->is_record() && p0->record != nullptr
                        && initializer_list_elem(p0->record, sema) != nullptr) {
                        conv_seq_t sub = rank_conversion(ts, p0, arg, false, sema);
                        if (sub.viable()) {
                            res.rank = conv_rank_t::user_conv;
                            return res;
                        }
                    }
                }
            }
            std::span<expr_t* const> items(arg->init_list.items, arg->aux);
            if (sema->active_parser() != nullptr && pt->record->member_template_count > 0u) {
                for (u32 mi = 0; mi < pt->record->member_template_count; ++mi) {
                    template_decl_t* mt = pt->record->member_templates[mi];
                    if (mt == nullptr || !mt->is_ctor)
                        continue;
                    std::vector<decl_t*> insts;
                    sema->active_parser()->resolve_func_template_call(
                        mt, {}, items, pt->record, pt->record->self_type, false, arg->span, &insts);
                    for (decl_t* m : insts) {
                        if (m != nullptr && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                            ctors.push_back(m);
                    }
                }
            }
            if (!ctors.empty()) {
                overload_res_t r = sema->resolve_overload(ctors, items);
                if (r.best != nullptr) {
                    res.rank = conv_rank_t::user_conv;
                    return res;
                }
            }
        }
    }

    // Pointer qualification / derived-to-base / nullptr / void* conversions.
    if (pt->is_pointer()) {
        if (st->is_nullptr()) {
            res.rank = conv_rank_t::std_conv;
            return res;
        }
        if (arg->kind == expr_kind_t::int_lit && arg->uval == 0u) {
            res.rank = conv_rank_t::std_conv;
            return res;
        }
        if (st->is_pointer()) {
            if (ts.same_type(pt->pointee, st->pointee, true)) {
                if ((st->pointee->quals & ~pt->pointee->quals) == 0u) {
                    res.rank      = conv_rank_t::qual;
                    res.qual_diff = added_qual_count(pt->pointee->quals, st->pointee->quals);
                    return res;
                }
                return res;
            }
            if (pt->is_void_ptr() && (st->pointee->quals & ~pt->pointee->quals) == 0u) {
                res.rank      = conv_rank_t::std_conv;
                res.base_dist = 100u;
                res.qual_diff = added_qual_count(pt->pointee->quals, st->pointee->quals);
                return res;
            }
            if (pt->pointee->is_record() && st->pointee->is_record()
                && (st->pointee->quals & ~pt->pointee->quals) == 0u) {
                base_path_t bp = ts.find_base_path(st->pointee->record, pt->pointee->record);
                if (bp.found && !bp.ambiguous && bp.accessible) {
                    res.rank      = conv_rank_t::std_conv;
                    res.base_dist = static_cast<u16>(std::min<u32>(bp.depth, 199u));
                    res.qual_diff = added_qual_count(pt->pointee->quals, st->pointee->quals);
                    return res;
                }
            }
        }
        return res;
    }

    if (pt->is_member_ptr()) {
        if (st->is_nullptr() || (arg->kind == expr_kind_t::int_lit && arg->uval == 0u)) {
            res.rank = conv_rank_t::std_conv;
            return res;
        }
        if (st->is_member_ptr() && ts.same_type(pt->mptr.member, st->mptr.member, true)) {
            if (pt->mptr.cls == st->mptr.cls) {
                res.rank = conv_rank_t::exact;
                return res;
            }
            if (ts.find_base_path(pt->mptr.cls, st->mptr.cls).found) {
                res.rank = conv_rank_t::std_conv;
                return res;
            }
        }
        return res;
    }

    // Integral / floating promotion vs standard arithmetic conversion.
    if (pt->is_arithmetic() && st->is_arithmetic()) {
        if (pt->kind == type_kind_t::int_ty && st->is_integer() && st->integer_rank() < pt->integer_rank()) {
            res.rank = conv_rank_t::promo;
            return res;
        }
        if (pt->kind == type_kind_t::double_ty && st->kind == type_kind_t::float_ty) {
            res.rank = conv_rank_t::promo;
            return res;
        }
        res.rank = conv_rank_t::std_conv;
        return res;
    }

    // Pointer / member-pointer to bool standard conversion.
    if (pt->is_bool() && (st->is_pointer() || st->is_member_ptr() || st->is_nullptr())) {
        res.rank      = conv_rank_t::std_conv;
        res.base_dist = 200u;
        return res;
    }

    // Derived value to Base value (via slicing / copy).
    if (pt->is_record() && st->is_record()) {
        base_path_t bp = ts.find_base_path(st->record, pt->record);
        if (bp.found && !bp.ambiguous && bp.accessible) {
            res.rank      = conv_rank_t::std_conv;
            res.base_dist = static_cast<u16>(std::min<u32>(bp.depth, 199u));
            return res;
        }
    }

    // User-defined converting constructor or conversion operator (at most one per ICS!).
    if (allow_user_conv && pt->is_record() && pt->record != nullptr) {
        if (sema != nullptr)
            sema->ensure_record_complete(pt->record);
        auto ctor_accepts_one_arg = [](const decl_t* m) noexcept -> bool {
            if (m == nullptr || m->type == nullptr || m->type->fn.param_count == 0u)
                return false;
            if (m->type->fn.param_count == 1u)
                return true;
            if (m->fn.default_args == nullptr)
                return false;
            for (u32 pi = 1u; pi < m->type->fn.param_count; ++pi) {
                if (m->fn.default_args[pi] == nullptr)
                    return false;
            }
            return true;
        };
        for (u32 i = 0; i < pt->record->method_count; ++i) {
            decl_t* m = pt->record->methods[i];
            if (!m->is_ctor() || m->is_deleted() || (m->cxx_flags & df_explicit) != 0)
                continue;
            if (ctor_accepts_one_arg(m)) {
                conv_seq_t sub = rank_conversion(ts, m->type->fn.params[0], arg, false, sema);
                if (sub.viable() && sub.rank < conv_rank_t::user_conv) {
                    res.rank = conv_rank_t::user_conv;
                    return res;
                }
            }
        }
        // Check converting constructor templates (`template <class T> Foo(T)` or `basic_string(const char*, Alloc = Alloc())`).
        if (sema != nullptr && sema->active_parser() != nullptr && pt->record->member_template_count > 0u) {
            expr_t* a1[1] = {const_cast<expr_t*>(arg)};
            for (u32 mi = 0; mi < pt->record->member_template_count; ++mi) {
                template_decl_t* mt = pt->record->member_templates[mi];
                if (mt == nullptr || !mt->is_ctor)
                    continue;
                std::vector<decl_t*> insts;
                sema->active_parser()->resolve_func_template_call(mt, {}, a1, pt->record, pt, false, arg->span, &insts);
                for (decl_t* m : insts) {
                    if (m == nullptr || m->is_deleted() || (m->cxx_flags & df_explicit) != 0)
                        continue;
                    if (ctor_accepts_one_arg(m)) {
                        conv_seq_t sub = rank_conversion(ts, m->type->fn.params[0], arg, false, sema);
                        if (sub.viable() && sub.rank < conv_rank_t::user_conv) {
                            res.rank = conv_rank_t::user_conv;
                            return res;
                        }
                    }
                }
            }
        }
    }

    if (allow_user_conv && st->is_record() && st->record != nullptr) {
        if (sema != nullptr)
            sema->ensure_record_complete(st->record);
        for (u32 i = 0; i < st->record->method_count; ++i) {
            decl_t* m = st->record->methods[i];
            if ((m->cxx_flags & df_conv_op) != 0 && !m->is_deleted() && m->type != nullptr) {
                if (ts.same_type(m->type->fn.ret, pt, true)) {
                    res.rank = conv_rank_t::user_conv;
                    return res;
                }
            }
        }
    }

    return res;
}

// Return -1 if a is strictly better than b, +1 if b is strictly better than a, 0 if indistinguishable.
int compare_conv(const conv_seq_t& a, const conv_seq_t& b) noexcept {
    if (a.rank != b.rank)
        return a.rank < b.rank ? -1 : 1;
    if (a.base_dist != b.base_dist)
        return a.base_dist < b.base_dist ? -1 : 1;
    if (a.qual_diff != b.qual_diff)
        return a.qual_diff < b.qual_diff ? -1 : 1;
    if (a.non_const_ref != b.non_const_ref)
        return a.non_const_ref ? -1 : 1;
    if (a.rref_bind != b.rref_bind)
        return a.rref_bind ? -1 : 1;

    return 0;
}

conv_seq_t rank_object_param(const decl_t* m, type_t* obj_ty, bool obj_is_lval) noexcept {
    conv_seq_t res;
    if (obj_ty == nullptr || m == nullptr || m->type == nullptr) {
        res.rank = conv_rank_t::exact;
        return res;
    }
    if ((m->cxx_flags & df_static_member) != 0 || m->has_explicit_obj()) {
        res.rank = conv_rank_t::exact;
        return res;
    }

    type_t* obj        = obj_ty->non_ref();
    bool    m_const    = (m->type->flags & tyf_const_method) != 0;
    bool    m_volatile = (m->type->flags & tyf_volatile_method) != 0;
    bool    m_lref     = (m->type->flags & tyf_lref_method) != 0;
    bool    m_rref     = (m->type->flags & tyf_rref_method) != 0;

    if (obj->is_const() && !m_const)
        return res;
    if (obj->is_volatile() && !m_volatile)
        return res;
    if (m_lref && !obj_is_lval && !m_const)
        return res;
    if (m_rref && obj_is_lval)
        return res;

    bool exact_cv     = (obj->is_const() == m_const) && (obj->is_volatile() == m_volatile);
    res.rank          = exact_cv ? conv_rank_t::exact : conv_rank_t::qual;
    res.qual_diff     = static_cast<u8>((m_const && !obj->is_const() ? 1u : 0u)
                                        + (m_volatile && !obj->is_volatile() ? 1u : 0u));
    res.non_const_ref = !m_const;
    res.rref_bind     = m_rref;

    return res;
}

} // namespace

bool sema_t::same_param_sig(const type_t* a, const type_t* b) const noexcept {
    if (a == nullptr || b == nullptr || !a->is_func() || !b->is_func())
        return false;

    u16 qmask = static_cast<u16>(tyf_variadic | tyf_const_method | tyf_volatile_method
                                 | tyf_lref_method | tyf_rref_method);
    if ((a->flags & qmask) != (b->flags & qmask))
        return false;
    if (a->fn.param_count != b->fn.param_count)
        return false;
    for (u32 i = 0; i < a->fn.param_count; ++i) {
        if (!m_tu.types.same_type(a->fn.params[i], b->fn.params[i], true))
            return false;
    }

    return true;
}

namespace {

ns_hash_slot_t* ns_hash_find(const ns_decl_t* ns, sym_id_t name) noexcept {
    if (ns == nullptr || ns->hash_cap == 0u || name == sym_invalid)
        return nullptr;
    u32 mask = ns->hash_cap - 1u;
    u32 idx  = static_cast<u32>(hash_u64(name)) & mask;
    for (;;) {
        ns_hash_slot_t& s = ns->hash_slots[idx];
        if (s.name == name)
            return &s;
        if (s.name == sym_invalid)
            return nullptr;
        idx = (idx + 1u) & mask;
    }
}

ns_hash_slot_t* ns_hash_get_or_insert(ns_decl_t* ns, sym_id_t name, arena_t& arena) {
    if (ns->hash_cap == 0u || (ns->hash_count + 1u) * 2u > ns->hash_cap) {
        u32             ncap   = ns->hash_cap == 0u ? 16u : ns->hash_cap * 2u;
        ns_hash_slot_t* nslots = arena.alloc_zeroed_array<ns_hash_slot_t>(ncap);
        u32             nmask  = ncap - 1u;
        for (u32 i = 0u; i < ns->hash_cap; ++i) {
            const ns_hash_slot_t& old = ns->hash_slots[i];
            if (old.name == sym_invalid)
                continue;
            u32 idx = static_cast<u32>(hash_u64(old.name)) & nmask;
            while (nslots[idx].name != sym_invalid)
                idx = (idx + 1u) & nmask;
            nslots[idx] = old;
        }
        ns->hash_slots = nslots;
        ns->hash_cap   = ncap;
    }
    u32 mask = ns->hash_cap - 1u;
    u32 idx  = static_cast<u32>(hash_u64(name)) & mask;
    for (;;) {
        ns_hash_slot_t& s = ns->hash_slots[idx];
        if (s.name == name)
            return &s;
        if (s.name == sym_invalid) {
            s.name = name;
            ++ns->hash_count;
            return &s;
        }
        idx = (idx + 1u) & mask;
    }
}

} // namespace

ns_decl_t* sema_t::enter_namespace(sym_id_t name, bool is_inline, bool is_anonymous, span_t sp) {
    ns_decl_t* parent = m_current_ns != nullptr ? m_current_ns : m_tu.global_ns;

    // Reopen existing namespace with same name (or existing anonymous namespace in same parent).
    if (is_anonymous) {
        for (ns_member_t* m = parent->members; m != nullptr; m = m->next) {
            if (m->sub_ns != nullptr && m->sub_ns->is_anonymous) {
                m_current_ns = m->sub_ns;
                return m_current_ns;
            }
        }
    } else if (name != sym_invalid) {
        if (ns_decl_t* existing = lookup_sub_namespace(parent, name)) {
            m_current_ns = existing;
            return existing;
        }
    }

    auto* ns         = m_tu.sema_arena.make<ns_decl_t>();
    bump_persist_epoch();
    ns->name         = name;
    ns->parent       = parent;
    ns->is_inline    = is_inline;
    ns->is_anonymous = is_anonymous;
    ns->span         = sp;

    auto* mem       = m_tu.sema_arena.make<ns_member_t>();
    mem->name       = name;
    mem->sub_ns     = ns;
    mem->next       = parent->members;
    parent->members = mem;
    if (name != sym_invalid) {
        ns_hash_slot_t* sl = ns_hash_get_or_insert(parent, name, m_tu.sema_arena);
        if (sl->sub_ns == nullptr)
            sl->sub_ns = ns;
    }

    // Anonymous and inline namespaces are implicitly visible in their enclosing namespace.
    if (is_anonymous || is_inline) {
        ns_decl_t* saved = m_current_ns;
        m_current_ns     = parent;
        add_using_namespace(ns);
        m_current_ns     = saved;
    }

    m_current_ns = ns;

    return ns;
}

void sema_t::leave_namespace() noexcept {
    if (m_current_ns != nullptr && m_current_ns->parent != nullptr)
        m_current_ns = m_current_ns->parent;
}

void sema_t::add_ns_alias(ns_decl_t* ns, sym_id_t alias, ns_decl_t* target) {
    if (ns == nullptr || alias == sym_invalid || target == nullptr)
        return;

    auto* mem   = m_tu.sema_arena.make<ns_member_t>();
    bump_persist_epoch();
    mem->name   = alias;
    mem->sub_ns = target;
    mem->next   = ns->members;
    ns->members = mem;

    ns_hash_slot_t* sl = ns_hash_get_or_insert(ns, alias, m_tu.sema_arena);
    sl->sub_ns         = target;
}

void sema_t::add_ns_member(ns_decl_t* ns, sym_id_t name, decl_t* d) {
    if (ns == nullptr || name == sym_invalid || d == nullptr)
        return;

    mark_ns_decl_name(name);
    bump_persist_epoch();
    if (d->kind == decl_kind_t::typedef_decl || d->kind == decl_kind_t::record_decl
        || d->kind == decl_kind_t::enum_decl) {
        mark_type_name(name);
    }

    ns_hash_slot_t* sl = ns_hash_get_or_insert(ns, name, m_tu.sema_arena);
    if (sl->decl != nullptr) {
        if (sl->decl == d)
            return;
        if (sl->decl->kind == decl_kind_t::func_decl && d->kind == decl_kind_t::func_decl) {
            // Check both directions to guarantee `next_overload` remains strictly acyclic!
            for (const decl_t* c = sl->decl; c != nullptr; c = c->next_overload) {
                if (c == d)
                    return;
            }
            bool    shares_node = false;
            decl_t* tail        = d;
            for (decl_t* c = d; c != nullptr; c = c->next_overload) {
                for (const decl_t* s = sl->decl; s != nullptr; s = s->next_overload) {
                    if (c == s) {
                        shares_node = true;
                        break;
                    }
                }
                if (shares_node)
                    break;
                tail = c;
            }
            if (!shares_node)
                tail->next_overload = sl->decl;
            sl->decl = d;
            return;
        }
    }
    sl->decl = d;

    auto* mem   = m_tu.sema_arena.make<ns_member_t>();
    mem->name   = name;
    mem->decl   = d;
    mem->next   = ns->members;
    ns->members = mem;
}

void sema_t::add_ns_template(ns_decl_t* ns, sym_id_t name, template_decl_t* t) {
    if (ns == nullptr || name == sym_invalid || t == nullptr)
        return;

    mark_template_name(name);
    bump_persist_epoch();

    ns_hash_slot_t* sl = ns_hash_get_or_insert(ns, name, m_tu.sema_arena);
    if (sl->tmpl != nullptr) {
        if (sl->tmpl->kind == tmpl_kind_t::func_tmpl && t->kind == tmpl_kind_t::func_tmpl) {
            for (const template_decl_t* c = sl->tmpl; c != nullptr; c = c->next_overload) {
                if (c == t)
                    return;
            }
            bool             shares_node = false;
            template_decl_t* tail        = t;
            for (template_decl_t* c = t; c != nullptr; c = c->next_overload) {
                for (const template_decl_t* s = sl->tmpl; s != nullptr; s = s->next_overload) {
                    if (c == s) {
                        shares_node = true;
                        break;
                    }
                }
                if (shares_node)
                    break;
                tail = c;
            }
            if (!shares_node)
                tail->next_overload = sl->tmpl;
            sl->tmpl = t;
            return;
        }
        if (sl->tmpl == t)
            return;
    }
    sl->tmpl = t;

    auto* mem   = m_tu.sema_arena.make<ns_member_t>();
    mem->name   = name;
    mem->tmpl   = t;
    mem->next   = ns->members;
    ns->members = mem;
}

template_decl_t* sema_t::declare_template(template_decl_t* tmpl) {
    if (tmpl == nullptr || tmpl->name == sym_invalid)
        return tmpl;

    mark_template_name(tmpl->name);
    ensure_sym_slot(tmpl->name);

    // Check if an existing template of the same name exists in current scope (for function template overloading!).
    if (decl_t* prev = lookup_ordinary_current(tmpl->name)) {
        for (decl_t* c = prev; c != nullptr; c = c->next_overload) {
            if (c->kind == decl_kind_t::template_decl && c->tmpl != nullptr
                && c->tmpl->kind == tmpl_kind_t::func_tmpl && tmpl->kind == tmpl_kind_t::func_tmpl) {
                bool already_in = false;
                for (const template_decl_t* s = c->tmpl; s != nullptr; s = s->next_overload) {
                    if (s == tmpl) {
                        already_in = true;
                        break;
                    }
                }
                if (!already_in) {
                    bool             shares = false;
                    template_decl_t* tail   = tmpl;
                    for (template_decl_t* t = tmpl; t != nullptr; t = t->next_overload) {
                        for (const template_decl_t* s = c->tmpl; s != nullptr; s = s->next_overload) {
                            if (t == s) {
                                shares = true;
                                break;
                            }
                        }
                        if (shares)
                            break;
                        tail = t;
                    }
                    if (!shares) {
                        m_undo.save(tail->next_overload);
                        tail->next_overload = c->tmpl;
                    }
                    m_undo.save(c->tmpl);
                    c->tmpl = tmpl;
                }
                if (m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr
                    && !m_in_tmpl_bind_scope) {
                    add_ns_template(m_current_ns, tmpl->name, tmpl);
                }
                return tmpl;
            }
        }
    }

    decl_t* prev_ord = lookup_ordinary_current(tmpl->name);
    decl_t* wrapper  = (m_in_tmpl_bind_scope && prev_ord == nullptr)
                           ? make_transient_decl(decl_kind_t::template_decl, tmpl->name, tmpl->span, m_tu.types.void_ty())
                           : make_decl(decl_kind_t::template_decl, tmpl->name, tmpl->span, m_tu.types.void_ty());
    wrapper->tmpl    = tmpl;
    wrapper->parent_ns  = m_current_ns;
    wrapper->parent_rec = current_class();
    if (prev_ord != nullptr && prev_ord->kind == decl_kind_t::func_decl)
        wrapper->next_overload = prev_ord;

    auto* b          = alloc_binding();
    b->sym           = tmpl->name;
    b->depth         = m_depth;
    b->is_tag        = false;
    b->decl          = wrapper;
    b->prev_sym      = m_ord_head[tmpl->name];
    b->prev_in_scope = scope_head(m_depth);

    m_undo.save(m_ord_head[tmpl->name]);
    m_undo.save(scope_head(m_depth));

    m_ord_head[tmpl->name] = b;
    scope_head(m_depth)    = b;

    if (m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr
        && !m_in_tmpl_bind_scope) {
        add_ns_template(m_current_ns, tmpl->name, tmpl);
    }

    return tmpl;
}

template_decl_t* sema_t::lookup_template_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using) const noexcept {
    if (ns == nullptr || name == sym_invalid)
        return nullptr;

    if (!maybe_template_name(name)) {
#ifdef XF_VERIFY_MEMO
        if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr)
            assert(sl->tmpl == nullptr && "XF_VERIFY_MEMO: missed template name in known_tmpl_bits (ns)");
#endif
        return nullptr;
    }

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->tmpl != nullptr)
        return sl->tmpl;

    if (search_using) {
        for (u32 i = 0; i < ns->using_ns_count; ++i) {
            if (template_decl_t* found = lookup_template_in_namespace(ns->using_ns[i], name, true))
                return found;
        }
    }

    return nullptr;
}

void sema_t::collect_templates_in_namespace(ns_decl_t* ns, sym_id_t name,
                                            std::vector<template_decl_t*>& out) const {
    if (ns == nullptr || name == sym_invalid || !maybe_template_name(name))
        return;

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->tmpl != nullptr) {
        if (std::find(out.begin(), out.end(), sl->tmpl) == out.end())
            out.push_back(sl->tmpl);
    }

    for (u32 i = 0; i < ns->using_ns_count; ++i)
        collect_templates_in_namespace(ns->using_ns[i], name, out);
}

template_decl_t* sema_t::lookup_template_in_record(record_decl_t* rec, sym_id_t name) const noexcept {
    if (rec == nullptr || name == sym_invalid)
        return nullptr;

    if (!maybe_template_name(name)) {
#ifdef XF_VERIFY_MEMO
        for (u32 i = 0; i < rec->member_template_count; ++i)
            assert((rec->member_templates[i]->is_ctor || rec->member_templates[i]->name != name)
                   && "XF_VERIFY_MEMO: missed member template in known_tmpl_bits");
#endif
        return nullptr;
    }

    if (!rec->is_complete) {
        if (auto it = m_live_member_tmpls.find(rec); it != m_live_member_tmpls.end()) {
            for (template_decl_t* mt : it->second) {
                if (mt != nullptr && !mt->is_ctor && mt->name == name)
                    return mt;
            }
        }
    }

    for (u32 i = 0; i < rec->member_template_count; ++i) {
        if (!rec->member_templates[i]->is_ctor && rec->member_templates[i]->name == name)
            return rec->member_templates[i];
    }

    for (u32 i = 0; i < rec->base_count; ++i) {
        if (template_decl_t* found = lookup_template_in_record(rec->bases[i].base, name))
            return found;
    }

    return nullptr;
}

template_decl_t* sema_t::lookup_template(sym_id_t name) const noexcept {
    if (!cpp_mode() || name == sym_invalid)
        return nullptr;

    if (!maybe_template_name(name)) {
#ifdef XF_VERIFY_MEMO
        if (name < m_ord_head.size()) {
            for (binding_t* b = m_ord_head[name]; b != nullptr; b = b->prev_sym) {
                for (decl_t* c = b->decl; c != nullptr; c = c->next_overload)
                    assert(!(c->kind == decl_kind_t::template_decl && c->tmpl != nullptr)
                           && "XF_VERIFY_MEMO: missed lexical template in known_tmpl_bits");
            }
        }
#endif
        return nullptr;
    }

    // Walk ordinary binding chain for `name` (handles function + function-template with same name in lexical scope!).
    if (name < m_ord_head.size()) {
        for (binding_t* b = m_ord_head[name]; b != nullptr; b = b->prev_sym) {
            for (decl_t* c = b->decl; c != nullptr; c = c->next_overload) {
                if (c->kind == decl_kind_t::template_decl && c->tmpl != nullptr)
                    return c->tmpl;
            }
        }
    }

    for (auto it = m_class_stack.rbegin(); it != m_class_stack.rend(); ++it) {
        if (template_decl_t* mt = lookup_template_in_record(*it, name))
            return mt;
    }

    for (u32 depth = m_depth + 1u; depth > 0u; --depth) {
        for (ns_decl_t* uns : m_using_ns_scopes[depth - 1u]) {
            if (template_decl_t* t = lookup_template_in_namespace(uns, name, true))
                return t;
        }
    }

    for (ns_decl_t* ns = m_current_ns; ns != nullptr; ns = ns->parent) {
        if (template_decl_t* t = lookup_template_in_namespace(ns, name, true))
            return t;
    }

    return nullptr;
}

bool sema_t::has_local_template(sym_id_t name) const noexcept {
    if (!cpp_mode() || name == sym_invalid || m_current_func == nullptr || !maybe_template_name(name))
        return false;
    if (name < m_ord_head.size()) {
        for (binding_t* b = m_ord_head[name]; b != nullptr; b = b->prev_sym) {
            if (b->depth < m_func_scope_depth)
                break;
            for (decl_t* c = b->decl; c != nullptr; c = c->next_overload) {
                if (c->kind == decl_kind_t::template_decl && c->tmpl != nullptr)
                    return true;
            }
        }
    }
    return false;
}

bool sema_t::is_template_name(sym_id_t name) const noexcept {
    return lookup_template(name) != nullptr;
}

bool sema_t::is_concept_name(sym_id_t name) const noexcept {
    template_decl_t* t = lookup_template(name);
    return t != nullptr && t->kind == tmpl_kind_t::concept_decl;
}

void sema_t::collect_adl_candidates(sym_id_t                       name,
                                    std::span<expr_t* const>       args,
                                    std::vector<decl_t*>&          out_funcs,
                                    std::vector<template_decl_t*>& out_tmpls) const {
    if (!cpp_mode() || name == sym_invalid)
        return;

    small_vec_t<ns_decl_t*, 8>      assoc_ns;
    small_vec_t<record_decl_t*, 16> assoc_cls;

    auto add_ns = [&](ns_decl_t* ns) {
        if (ns == nullptr)
            return;
        for (ns_decl_t* e : assoc_ns) {
            if (e == ns)
                return;
        }
        assoc_ns.push_back(ns);
    };

    auto add_cls = [&](record_decl_t* r) -> bool {
        if (r == nullptr)
            return false;
        for (record_decl_t* e : assoc_cls) {
            if (e == r)
                return false;
        }
        assoc_cls.push_back(r);
        return true;
    };

    auto visit_type = [&](auto&& self, const type_t* ty) -> void {
        if (ty == nullptr)
            return;
        ty = ty->non_ref()->unq;
        if (ty->is_pointer()) {
            self(self, ty->pointee);
            return;
        }
        if (ty->is_array()) {
            self(self, ty->arr.elem);
            return;
        }
        if (ty->is_func()) {
            self(self, ty->fn.ret);
            for (u32 i = 0; i < ty->fn.param_count; ++i)
                self(self, ty->fn.params[i]);
            return;
        }
        if (ty->is_enum() && ty->enm != nullptr) {
            add_ns(ty->enm->parent_ns);
            add_cls(ty->enm->parent_rec);
            return;
        }
        if (ty->is_record() && ty->record != nullptr) {
            record_decl_t* r = ty->record;
            if (!add_cls(r))
                return;
            add_ns(r->parent_ns);
            if (r->parent_rec != nullptr)
                self(self, r->parent_rec->self_type);
            for (u32 i = 0; i < r->base_count; ++i) {
                if (r->bases[i].base != nullptr)
                    self(self, r->bases[i].base->self_type);
            }
            // Template arguments contribute their own associated namespaces/classes (C++ [basic.lookup.argdep])!
            if (r->tmpl_info != nullptr) {
                for (u32 i = 0; i < r->tmpl_info->arg_count; ++i) {
                    const template_arg_t& ta = r->tmpl_info->args[i];
                    if (ta.kind == tmpl_arg_kind_t::type_arg) {
                        self(self, ta.type);
                    } else if (ta.kind == tmpl_arg_kind_t::pack_arg) {
                        for (u32 k = 0; k < ta.pack_count; ++k) {
                            if (ta.pack_items[k].kind == tmpl_arg_kind_t::type_arg)
                                self(self, ta.pack_items[k].type);
                        }
                    }
                }
            }
        }
    };

    for (const expr_t* a : args) {
        if (a != nullptr)
            visit_type(visit_type, a->type);
    }

    auto add_fn_unique = [&](decl_t* fn) {
        if (fn == nullptr || fn->kind != decl_kind_t::func_decl)
            return;
        for (decl_t*& e : out_funcs) {
            if (e == fn)
                return;
            // Deduplicate `friend` declaration vs namespace-scope declaration/definition of the same function!
            if (e->name == fn->name && e->parent_ns == fn->parent_ns && same_param_sig(e->type, fn->type)) {
                if (e->fn.body == nullptr && fn->fn.body != nullptr)
                    e = fn;
                return;
            }
        }
        out_funcs.push_back(fn);
    };

    auto add_tmpl_unique = [&](template_decl_t* t) {
        if (t == nullptr || t->kind != tmpl_kind_t::func_tmpl)
            return;
        for (template_decl_t* e : out_tmpls) {
            if (e == t)
                return;
        }
        out_tmpls.push_back(t);
    };

    // Walk associated namespaces (`lookup_in_namespace(..., true)` already searches inline sub-namespaces
    // via `ns->using_ns`, so no O(N) walk of `ns->members` is needed).
    for (ns_decl_t* ns : assoc_ns) {
        if (decl_t* d = lookup_in_namespace(ns, name, true)) {
            for (decl_t* c = d; c != nullptr; c = c->next_overload)
                add_fn_unique(c);
        }
        if (template_decl_t* t = lookup_template_in_namespace(ns, name, true))
            add_tmpl_unique(t);
    }

    // Hidden friends declared inside associated classes!
    for (record_decl_t* cls : assoc_cls) {
        for (u32 i = 0; i < cls->friend_func_count; ++i) {
            decl_t* ff = cls->friend_funcs[i];
            if (ff != nullptr && ff->name == name)
                add_fn_unique(ff);
        }
    }
}

bool sema_t::lookup_inst_cache(const template_decl_t*          tmpl,
                               std::span<const template_arg_t> args,
                               type_t*&                        out_ty,
                               decl_t*&                        out_decl) const {
    if (tmpl == nullptr || m_inst_cache.empty())
        return false;

    u64                       key   = hash_template_args(tmpl, args);
    std::size_t               slot  = static_cast<std::size_t>(key) & (inst_cache_size - 1u);
    const inst_cache_entry_t& entry = m_inst_cache[slot];
    if (entry.key == key && entry.tmpl == tmpl && entry.inst_ent != nullptr) {
        const template_inst_entry_t* ie = entry.inst_ent;
        if (same_template_args(m_tu.types, std::span<const template_arg_t>(ie->args, ie->arg_count), args)) {
#ifdef XF_VERIFY_MEMO
            bool found_canonical = false;
            for (template_inst_entry_t* e = tmpl->insts; e != nullptr; e = e->next) {
                if (e->key_hash == key
                    && same_template_args(m_tu.types, std::span<const template_arg_t>(e->args, e->arg_count), args)) {
                    assert(e->res_type == entry.res_type && e->res_decl == entry.res_decl
                           && "XF_VERIFY_MEMO: InstCache mismatch against canonical instantiation table");
                    found_canonical = true;
                    break;
                }
            }
            assert(found_canonical && "XF_VERIFY_MEMO: InstCache entry missing from canonical chain");
#endif
            out_ty   = entry.res_type;
            out_decl = entry.res_decl;
            return true;
        }
    }

    return false;
}

void sema_t::store_inst_cache(const template_decl_t*          tmpl,
                              std::span<const template_arg_t> args,
                              type_t*                         res_ty,
                              decl_t*                         res_decl,
                              const template_inst_entry_t*    inst_ent) {
    if (tmpl == nullptr || m_inst_cache.empty() || m_in_std_fast_verify)
        return;

    bump_persist_epoch();

    u64                 key   = hash_template_args(tmpl, args);
    std::size_t         slot  = static_cast<std::size_t>(key) & (inst_cache_size - 1u);
    inst_cache_entry_t& entry = m_inst_cache[slot];
    entry.key                 = key;
    entry.tmpl                = tmpl;
    entry.inst_ent            = inst_ent;
    entry.res_type            = res_ty;
    entry.res_decl            = res_decl;
}

bool sema_t::lookup_concept_cache(const template_decl_t*          concept_d,
                                  std::span<const template_arg_t> args,
                                  bool&                           out_sat) const {
    if (concept_d == nullptr || m_concept_cache.empty())
        return false;

    u64                          key   = hash_template_args(concept_d, args);
    std::size_t                  slot  = static_cast<std::size_t>(key) & (concept_cache_size - 1u);
    const concept_cache_entry_t& entry = m_concept_cache[slot];
    if (entry.key == key && entry.concept_d == concept_d) {
        out_sat = entry.satisfied;
        return true;
    }

    return false;
}

void sema_t::store_concept_cache(const template_decl_t*          concept_d,
                                 std::span<const template_arg_t> args,
                                 bool                            sat) {
    if (concept_d == nullptr || m_concept_cache.empty())
        return;

    u64                    key   = hash_template_args(concept_d, args);
    std::size_t            slot  = static_cast<std::size_t>(key) & (concept_cache_size - 1u);
    concept_cache_entry_t& entry = m_concept_cache[slot];
    entry.key                    = key;
    entry.concept_d              = concept_d;
    entry.satisfied              = sat;
}

void sema_t::invalidate_overload_cache() noexcept {
    for (auto& e : m_overload_cache)
        e.key = 0u;
}

void sema_t::synthesize_defaulted_comparisons(record_decl_t* rec) {
    if (rec == nullptr || !rec->is_complete)
        return;

    for (u32 mi = 0; mi < rec->method_count; ++mi) {
        decl_t* m = rec->methods[mi];
        if (m == nullptr || !m->is_defaulted() || m->fn.body != nullptr)
            continue;
        if (m->op_kind != cxx_op_t::eq && m->op_kind != cxx_op_t::spaceship)
            continue;
        if (m->fn.param_count < 1u || m->fn.params == nullptr || m->fn.params[0] == nullptr)
            continue;

        decl_t* rhs_param = m->fn.params[0];
        span_t  sp        = m->span;

        std::vector<stmt_t*> stmts;
        push_class(rec);
        decl_t* prev_fn       = m_current_func;
        u32     prev_fn_depth = m_func_scope_depth;
        set_current_func(m);

        if (m->op_kind == cxx_op_t::eq) {
            // Memberwise equality: `if (!(this->f == other.f)) return false; ... return true;`
            for (u32 fi = 0; fi < rec->field_count; ++fi) {
                const field_t& f = rec->fields[fi];
                if (f.name == sym_invalid)
                    continue;
                expr_t* lf  = check_member(make_this_expr(sp), f.name, true, sp);
                expr_t* rf  = check_member(make_decl_ref_direct(rhs_param, sp), f.name, false, sp);
                expr_t* eq  = check_binary(binary_op_t::eq, lf, rf, sp);
                expr_t* neq = check_unary(unary_op_t::log_not, eq, sp);

                stmt_t* ret_f = make_stmt(stmt_kind_t::return_st, sp);
                ret_f->expr   = make_bool_lit(false, sp);

                stmt_t* ifs      = make_stmt(stmt_kind_t::if_st, sp);
                ifs->if_s.cond    = neq;
                ifs->if_s.then_st = ret_f;
                stmts.push_back(ifs);
            }
            stmt_t* ret_t = make_stmt(stmt_kind_t::return_st, sp);
            ret_t->expr   = make_bool_lit(true, sp);
            stmts.push_back(ret_t);
        } else {
            // Defaulted `operator<=>`: memberwise lexicographical 3-way compare.
            // Preserve ordering category (`std::strong_ordering`, etc.) when `<compare>` is active!
            type_t* ret_ord_ty = (m->type != nullptr && m->type->is_func() && !m->type->fn.ret->is_auto())
                                     ? m->type->fn.ret
                                     : nullptr;
            for (u32 fi = 0; fi < rec->field_count; ++fi) {
                const field_t& f = rec->fields[fi];
                if (f.name == sym_invalid)
                    continue;
                expr_t* lf  = check_member(make_this_expr(sp), f.name, true, sp);
                expr_t* rf  = check_member(make_decl_ref_direct(rhs_param, sp), f.name, false, sp);
                expr_t* cmp = check_binary(binary_op_t::spaceship, lf, rf, sp);
                type_t* cty = (cmp != nullptr && cmp->type != nullptr && !cmp->type->is_error())
                                  ? cmp->type->non_ref()->unq
                                  : m_tu.types.int_ty();
                if (ret_ord_ty == nullptr)
                    ret_ord_ty = cty;

                decl_t* tmp = make_decl(decl_kind_t::var_decl,
                                        m_interner.intern("__cmp_" + std::to_string(fi)),
                                        sp, cty);
                tmp->init   = cmp;
                stmt_t* ds  = make_stmt(stmt_kind_t::decl_st, sp);
                ds->count   = 1u;
                ds->decls   = m_tu.ast_arena.alloc_array<decl_t*>(1u);
                ds->decls[0] = tmp;
                stmts.push_back(ds);

                expr_t* ne0   = check_binary(binary_op_t::ne,
                                             make_decl_ref_direct(tmp, sp),
                                             make_int_lit(0u, false, sp, m_tu.types.int_ty()),
                                             sp);
                stmt_t* ret_c = make_stmt(stmt_kind_t::return_st, sp);
                ret_c->expr   = implicit_convert(make_decl_ref_direct(tmp, sp), ret_ord_ty, sp);
                stmt_t* ifs   = make_stmt(stmt_kind_t::if_st, sp);
                ifs->if_s.cond    = ne0;
                ifs->if_s.then_st = ret_c;
                stmts.push_back(ifs);
            }
            if (ret_ord_ty == nullptr) {
                expr_t* z0 = check_binary(binary_op_t::spaceship,
                                          make_int_lit(0u, false, sp, m_tu.types.int_ty()),
                                          make_int_lit(0u, false, sp, m_tu.types.int_ty()), sp);
                ret_ord_ty = (z0 != nullptr && z0->type != nullptr && !z0->type->is_error())
                                 ? z0->type->non_ref()->unq
                                 : m_tu.types.int_ty();
            }
            if (m->type != nullptr && m->type->is_func() && m->type->fn.ret->is_auto()) {
                std::vector<type_t*> pts(m->type->fn.params, m->type->fn.params + m->type->fn.param_count);
                m->type = m_tu.types.func_of(ret_ord_ty, pts, false, false, m->type->flags);
            }
            stmt_t* ret_0 = make_stmt(stmt_kind_t::return_st, sp);
            if (ret_ord_ty->is_record()) {
                expr_t* eq_ord = check_binary(binary_op_t::spaceship,
                                              make_int_lit(0u, false, sp, m_tu.types.int_ty()),
                                              make_int_lit(0u, false, sp, m_tu.types.int_ty()), sp);
                ret_0->expr    = implicit_convert(eq_ord, ret_ord_ty, sp);
            } else {
                ret_0->expr = make_int_lit(0u, false, sp, m_tu.types.int_ty());
            }
            stmts.push_back(ret_0);
        }

        restore_current_func(prev_fn, prev_fn_depth);
        pop_class();

        stmt_t* body = make_stmt(stmt_kind_t::compound_st, sp);
        body->count  = static_cast<u32>(stmts.size());
        if (!stmts.empty()) {
            body->items = m_tu.ast_arena.alloc_array<stmt_t*>(stmts.size());
            std::memcpy(body->items, stmts.data(), stmts.size() * sizeof(stmt_t*));
        }
        m->fn.body  = body;
        m->cxx_flags |= df_is_defined;

        // If `operator<=>` is defaulted and no `operator==` is declared, C++20 implicitly synthesizes `operator==` too!
        if (m->op_kind == cxx_op_t::spaceship) {
            sym_id_t eq_sym = m_interner.intern("operator==");
            bool     has_eq = false;
            for (u32 k = 0; k < rec->method_count; ++k) {
                if (rec->methods[k]->op_kind == cxx_op_t::eq) {
                    has_eq = true;
                    break;
                }
            }
            if (!has_eq) {
                type_t*  p0  = m->type->fn.params[0];
                type_t*  fty = m_tu.types.func_of(m_tu.types.bool_ty(), std::span<type_t* const>(&p0, 1u),
                                                  false, false, m->type->flags);
                decl_t*  eqd = make_decl(decl_kind_t::func_decl, eq_sym, sp, fty);
                eqd->parent_rec = rec;
                eqd->parent_ns  = rec->parent_ns;
                eqd->access     = m->access;
                eqd->storage    = sc_inline;
                eqd->op_kind    = cxx_op_t::eq;
                eqd->cxx_flags  = df_is_method | df_operator | df_defaulted | df_in_class_defined
                                | (m->is_constexpr() ? df_constexpr : df_none);
                eqd->fn.params      = m_tu.sema_arena.alloc_array<decl_t*>(1u);
                eqd->fn.param_count = 1u;
                eqd->fn.params[0]   = make_decl(decl_kind_t::param_decl, m_interner.intern("__rhs"), sp, p0);

                // Append to rec->methods and synthesize its body recursively!
                decl_t** nm = m_tu.sema_arena.alloc_array<decl_t*>(rec->method_count + 1u);
                std::memcpy(nm, rec->methods, rec->method_count * sizeof(decl_t*));
                nm[rec->method_count] = eqd;
                rec->methods          = nm;
                rec->method_count    += 1u;
                m_tu.types.build_method_index(rec);
                m_tu.types.rebuild_bloom_filters(rec);
                synthesize_defaulted_comparisons(rec);
                return;
            }
        }
    }
}

void sema_t::add_using_namespace(ns_decl_t* target) {
    if (target == nullptr)
        return;

    if (m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr) {
        for (u32 i = 0; i < m_current_ns->using_ns_count; ++i) {
            if (m_current_ns->using_ns[i] == target)
                return;
        }
        if (m_current_ns->using_ns_count == m_current_ns->using_ns_cap) {
            u32         ncap = m_current_ns->using_ns_cap == 0u ? 4u : m_current_ns->using_ns_cap * 2u;
            ns_decl_t** narr = m_tu.sema_arena.alloc_array<ns_decl_t*>(ncap);
            if (m_current_ns->using_ns_count > 0u)
                std::memcpy(narr, m_current_ns->using_ns, m_current_ns->using_ns_count * sizeof(ns_decl_t*));
            m_current_ns->using_ns     = narr;
            m_current_ns->using_ns_cap = ncap;
        }
        m_current_ns->using_ns[m_current_ns->using_ns_count++] = target;
    } else {
        m_using_ns_scopes[m_depth].push_back(target);
    }
}

void sema_t::add_using_decl(decl_t* target, sym_id_t name) {
    if (target == nullptr || name == sym_invalid)
        return;

    if (target->kind == decl_kind_t::template_decl)
        mark_template_name(name);
    bump_persist_epoch();
    if (target->kind == decl_kind_t::typedef_decl || target->kind == decl_kind_t::record_decl
        || target->kind == decl_kind_t::enum_decl) {
        mark_type_name(name);
    }

    // Bind `name` directly to `target` in current lexical scope & current namespace.
    ensure_sym_slot(name);

    auto* b          = alloc_binding();
    b->sym           = name;
    b->depth         = m_depth;
    b->is_tag        = (target->kind == decl_kind_t::record_decl || target->kind == decl_kind_t::enum_decl);
    b->decl          = target;
    if (b->is_tag) {
        b->prev_sym = m_tag_head[name];
        m_undo.save(m_tag_head[name]);
        m_tag_head[name] = b;
    } else {
        b->prev_sym = m_ord_head[name];
        m_undo.save(m_ord_head[name]);
        m_ord_head[name] = b;
    }
    b->prev_in_scope = scope_head(m_depth);
    m_undo.save(scope_head(m_depth));
    scope_head(m_depth) = b;

    if (m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr)
        add_ns_member(m_current_ns, name, target);
}

ns_decl_t* sema_t::lookup_sub_namespace(ns_decl_t* ns, sym_id_t name) const noexcept {
    if (ns == nullptr || name == sym_invalid)
        return nullptr;

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->sub_ns != nullptr)
        return sl->sub_ns;

    for (u32 i = 0; i < ns->using_ns_count; ++i) {
        if (ns_decl_t* found = lookup_sub_namespace(ns->using_ns[i], name))
            return found;
    }

    return nullptr;
}

decl_t* sema_t::lookup_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using) const noexcept {
    if (ns == nullptr || name == sym_invalid)
        return nullptr;

    if (!maybe_ns_decl_name(name)) {
#ifdef XF_VERIFY_MEMO
        if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr)
            assert(sl->decl == nullptr && "XF_VERIFY_MEMO: missed ns decl in known_ns_decl_bits");
#endif
        return nullptr;
    }

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->decl != nullptr)
        return sl->decl;

    if (search_using) {
        for (u32 i = 0; i < ns->using_ns_count; ++i) {
            if (decl_t* found = lookup_in_namespace(ns->using_ns[i], name, true))
                return found;
        }
    }

    return nullptr;
}

decl_t* sema_t::lookup_in_record(record_decl_t* rec, sym_id_t name) const noexcept {
    if (rec == nullptr || name == sym_invalid)
        return nullptr;

    if (!rec->is_complete) {
        if (auto it = m_live_nested.find(rec); it != m_live_nested.end()) {
            for (decl_t* nd : it->second) {
                if (nd != nullptr && nd->name == name)
                    return nd;
            }
        }
        if (rec->tmpl_info != nullptr)
            ensure_record_complete(rec);
    }

    for (u32 i = 0; i < rec->nested_decl_count; ++i) {
        if (rec->nested_decls[i]->name == name)
            return rec->nested_decls[i];
    }

    for (u32 i = 0; i < rec->static_member_count; ++i) {
        if (rec->static_members[i]->name == name)
            return rec->static_members[i];
    }

    for (u32 i = 0; i < rec->method_count; ++i) {
        if (rec->methods[i]->name == name)
            return rec->methods[i];
    }

    for (u32 i = 0; i < rec->base_count; ++i) {
        if (decl_t* found = lookup_in_record(rec->bases[i].base, name))
            return found;
    }

    return nullptr;
}

decl_t* sema_t::lookup_type(sym_id_t name) const noexcept {
    if (name == sym_invalid)
        return nullptr;

    if (!maybe_type_name(name)) {
#ifdef XF_VERIFY_MEMO
        if (decl_t* td = lookup_ordinary(name); td != nullptr)
            assert(td->kind != decl_kind_t::typedef_decl && "XF_VERIFY_MEMO: missed typedef in known_type_bits");
        if (cpp_mode())
            assert(lookup_tag(name) == nullptr && "XF_VERIFY_MEMO: missed tag in known_type_bits");
#endif
        return nullptr;
    }

    // 1. Typedef declared in the current function scope (shadows class members).
    if (name < m_ord_head.size() && m_ord_head[name] != nullptr
        && m_ord_head[name]->depth >= m_func_scope_depth
        && m_ord_head[name]->decl != nullptr
        && m_ord_head[name]->decl->kind == decl_kind_t::typedef_decl) {
        return m_ord_head[name]->decl;
    }

    if (!cpp_mode()) {
        if (decl_t* td = lookup_ordinary(name); td != nullptr && td->kind == decl_kind_t::typedef_decl)
            return td;
        return nullptr;
    }

    // 2. Class-scope nested types (shadow global/caller-scope typedefs during lazy instantiation).
    for (auto it = m_class_stack.rbegin(); it != m_class_stack.rend(); ++it) {
        if (decl_t* nm = lookup_in_record(*it, name); nm != nullptr
            && (nm->kind == decl_kind_t::typedef_decl
                || nm->kind == decl_kind_t::record_decl
                || nm->kind == decl_kind_t::enum_decl)) {
            return nm;
        }
    }

    if (decl_t* td = lookup_ordinary(name); td != nullptr && td->kind == decl_kind_t::typedef_decl)
        return td;

    if (decl_t* tag = lookup_tag(name))
        return tag;

    for (u32 depth = m_depth + 1u; depth > 0u; --depth) {
        for (ns_decl_t* uns : m_using_ns_scopes[depth - 1u]) {
            if (decl_t* d = lookup_in_namespace(uns, name, true); d != nullptr
                && (d->kind == decl_kind_t::typedef_decl
                    || d->kind == decl_kind_t::record_decl
                    || d->kind == decl_kind_t::enum_decl)) {
                return d;
            }
        }
    }

    for (ns_decl_t* ns = m_current_ns; ns != nullptr; ns = ns->parent) {
        if (decl_t* d = lookup_in_namespace(ns, name, true); d != nullptr
            && (d->kind == decl_kind_t::typedef_decl
                || d->kind == decl_kind_t::record_decl
                || d->kind == decl_kind_t::enum_decl)) {
            return d;
        }
    }

    return nullptr;
}

bool sema_t::is_type_name(sym_id_t name) const noexcept {
    return lookup_type(name) != nullptr;
}

bool sema_t::is_namespace_name(sym_id_t name) const noexcept {
    if (!cpp_mode() || name == sym_invalid)
        return false;

    for (ns_decl_t* ns = m_current_ns; ns != nullptr; ns = ns->parent) {
        if (lookup_sub_namespace(ns, name) != nullptr)
            return true;
    }

    return false;
}

bool sema_t::check_access(record_decl_t* owner, access_t acc, span_t sp, std::string_view what) {
    if (acc == access_t::pub || owner == nullptr)
        return true;

    record_decl_t* cur = current_class();
    for (record_decl_t* p = cur; p != nullptr; p = p->parent_rec) {
        if (p == owner)
            return true;
        for (u32 i = 0; i < owner->friend_class_count; ++i) {
            if (owner->friend_classes[i] == p)
                return true;
        }
        for (u32 i = 0; i < owner->friend_class_tmpl_count; ++i) {
            if (owner->friend_class_tmpls[i] == p->name)
                return true;
        }
    }
    if (owner->name == sym_invalid && cur != nullptr) {
        for (record_decl_t* o = owner->parent_rec; o != nullptr; o = o->parent_rec) {
            if (o == cur)
                return true;
        }
    }
    auto check_fn_friend = [&](const decl_t* fn) -> bool {
        if (fn == nullptr)
            return false;
        for (record_decl_t* p = fn->parent_rec; p != nullptr; p = p->parent_rec) {
            if (p == owner)
                return true;
            for (u32 i = 0; i < owner->friend_class_count; ++i) {
                if (owner->friend_classes[i] == p)
                    return true;
            }
            for (u32 i = 0; i < owner->friend_class_tmpl_count; ++i) {
                if (owner->friend_class_tmpls[i] == p->name)
                    return true;
            }
        }
        for (u32 i = 0; i < owner->friend_func_count; ++i) {
            if (owner->friend_funcs[i] == fn
                || (owner->friend_funcs[i] != nullptr && owner->friend_funcs[i]->name == fn->name
                    && owner->friend_funcs[i]->parent_ns == fn->parent_ns)) {
                return true;
            }
        }
        return false;
    };
    if (check_fn_friend(m_current_func))
        return true;
    for (record_decl_t* p = cur; p != nullptr; p = p->parent_rec) {
        if (p->is_lambda && check_fn_friend(p->parent_func))
            return true;
    }

    if (acc == access_t::prot) {
        record_decl_t* ctx = cur != nullptr ? cur : (m_current_func != nullptr ? m_current_func->parent_rec : nullptr);
        for (record_decl_t* p = ctx; p != nullptr; p = p->parent_rec) {
            if (m_tu.types.is_derived_from(p, owner))
                return true;
        }
    }

    error(sp, std::string("'") + std::string(what) + "' is "
                  + (acc == access_t::priv ? "private" : "protected") + " within this context");

    return false;
}

void sema_t::finalize_class(record_decl_t*               rec,
                            std::span<const base_spec_t> bases,
                            std::span<const field_t>     fields,
                            std::span<decl_t* const>     methods_in,
                            std::span<decl_t* const>     static_members,
                            std::span<decl_t* const>     nested_decls,
                            u32                          min_align) {
    bump_persist_epoch();
    clear_live_nested(rec);
    clear_live_member_tmpls(rec);
    clear_live_ctors(rec);
    for (decl_t* nd : nested_decls) {
        if (nd != nullptr && (nd->kind == decl_kind_t::typedef_decl
                              || nd->kind == decl_kind_t::record_decl
                              || nd->kind == decl_kind_t::enum_decl)) {
            mark_type_name(nd->name);
        }
    }
    std::vector<decl_t*> methods(methods_in.begin(), methods_in.end());

    // Inspect declared special members.
    bool base_has_virt_dtor = false;
    for (const base_spec_t& bs : bases) {
        if (bs.base != nullptr && bs.base->dtor != nullptr && bs.base->dtor->is_virtual())
            base_has_virt_dtor = true;
    }

    auto prefer_special = [](decl_t*& slot, decl_t* cand) {
        if (slot == nullptr) {
            slot = cand;
            return;
        }
        bool slot_c = (slot->cxx_flags & df_constrained) != 0u;
        bool cand_c = (cand->cxx_flags & df_constrained) != 0u;
        if (cand_c || !slot_c)
            slot = cand;
    };

    for (decl_t* m : methods) {
        if (m->is_ctor()) {
            rec->has_user_ctor = true;
            u32 pc             = m->type->fn.param_count;
            if (pc == 0u || (m->fn.default_args != nullptr && m->fn.default_args[0] != nullptr)) {
                if (rec->default_ctor == nullptr || (m->cxx_flags & df_constrained) != 0u)
                    rec->default_ctor = m;
            }
            if (pc == 1u) {
                type_t* p0 = m->type->fn.params[0];
                if (p0->is_lvalue_ref() && p0->pointee->unq == rec->self_type) {
                    rec->has_user_copy_ctor = true;
                    prefer_special(rec->copy_ctor, m);
                } else if (p0->is_rvalue_ref() && p0->pointee->unq == rec->self_type) {
                    rec->has_user_move_ctor = true;
                    prefer_special(rec->move_ctor, m);
                }
            }
        } else if (m->is_dtor()) {
            rec->has_user_dtor = true;
            prefer_special(rec->dtor, m);
            if (base_has_virt_dtor)
                m->cxx_flags |= df_virtual;
        } else if (m->op_kind == cxx_op_t::assign && m->type->fn.param_count == 1u) {
            type_t* p0 = m->type->fn.params[0];
            if (p0->is_lvalue_ref() && p0->pointee->unq == rec->self_type) {
                rec->has_user_copy_assign = true;
                prefer_special(rec->copy_assign, m);
            } else if (p0->is_rvalue_ref() && p0->pointee->unq == rec->self_type) {
                rec->has_user_move_assign = true;
                prefer_special(rec->move_assign, m);
            }
        }
    }

    // C++20 constrained special members shadow unconstrained duplicates with identical signature.
    methods.erase(
        std::remove_if(methods.begin(), methods.end(), [&](decl_t* m) {
            if ((m->cxx_flags & df_constrained) != 0u)
                return false;
            if (m->is_dtor() && rec->dtor != nullptr && rec->dtor != m
                && (rec->dtor->cxx_flags & df_constrained) != 0u) {
                return true;
            }
            if (m->is_ctor() && m->type->fn.param_count == 1u) {
                type_t* p0 = m->type->fn.params[0];
                if (p0->is_lvalue_ref() && p0->pointee->unq == rec->self_type
                    && rec->copy_ctor != nullptr && rec->copy_ctor != m
                    && (rec->copy_ctor->cxx_flags & df_constrained) != 0u) {
                    return true;
                }
                if (p0->is_rvalue_ref() && p0->pointee->unq == rec->self_type
                    && rec->move_ctor != nullptr && rec->move_ctor != m
                    && (rec->move_ctor->cxx_flags & df_constrained) != 0u) {
                    return true;
                }
            }
            if (m->op_kind == cxx_op_t::assign && m->type->fn.param_count == 1u) {
                type_t* p0 = m->type->fn.params[0];
                if (p0->is_lvalue_ref() && p0->pointee->unq == rec->self_type
                    && rec->copy_assign != nullptr && rec->copy_assign != m
                    && (rec->copy_assign->cxx_flags & df_constrained) != 0u) {
                    return true;
                }
                if (p0->is_rvalue_ref() && p0->pointee->unq == rec->self_type
                    && rec->move_assign != nullptr && rec->move_assign != m
                    && (rec->move_assign->cxx_flags & df_constrained) != 0u) {
                    return true;
                }
            }
            return false;
        }),
        methods.end());

    // Synthesize implicit destructor if no user dtor was declared.
    if (rec->dtor == nullptr) {
        bool need_dtor = base_has_virt_dtor;
        for (const base_spec_t& bs : bases) {
            if (bs.base != nullptr && !bs.base->is_trivially_destructible)
                need_dtor = true;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_record() && ft->record != nullptr && !ft->record->is_trivially_destructible)
                need_dtor = true;
        }
        if (need_dtor) {
            type_t*  fty = m_tu.types.func_of(m_tu.types.void_ty(), {}, false, false, tyf_noexcept);
            sym_id_t dnm = m_interner.intern("~" + std::string(rec->name != sym_invalid ? m_interner.view(rec->name) : ""));
            decl_t*  d   = make_decl(decl_kind_t::func_decl, dnm, rec->span, fty);
            d->parent_rec = rec;
            d->access     = access_t::pub;
            d->storage    = sc_inline;
            d->cxx_flags  = static_cast<u32>(df_dtor | df_is_method | df_implicit | df_defaulted | df_in_class_defined
                                             | (base_has_virt_dtor ? df_virtual : df_none));
            rec->dtor     = d;
            methods.push_back(d);
        }
    }

    // Synthesize implicit default constructor if no user ctor was declared.
    if (!rec->has_user_ctor) {
        type_t* fty = m_tu.types.func_of(m_tu.types.void_ty(), {}, false, false);
        decl_t* c   = make_decl(decl_kind_t::func_decl, rec->name, rec->span, fty);
        c->parent_rec = rec;
        c->access     = access_t::pub;
        c->storage    = sc_inline;
        c->cxx_flags  = static_cast<u32>(df_ctor | df_is_method | df_implicit | df_defaulted | df_in_class_defined);
        rec->default_ctor = c;
        methods.push_back(c);
    }

    // Synthesize implicit copy constructor if not user-declared and no user move ctor/assign.
    // ISO C++ [class.copy.ctor]/6-10: mark deleted if any base or non-static field has a deleted/missing copy ctor.
    auto subobj_is_copyable = [](const record_decl_t* sr) noexcept -> bool {
        if (sr == nullptr)
            return true;
        if (sr->copy_ctor != nullptr)
            return !sr->copy_ctor->is_deleted();
        if (sr->has_user_move_ctor || sr->has_user_move_assign)
            return false;
        return true;
    };
    auto subobj_is_movable = [](const record_decl_t* sr) noexcept -> bool {
        if (sr == nullptr)
            return true;
        if (sr->move_ctor != nullptr)
            return !sr->move_ctor->is_deleted();
        if (sr->copy_ctor != nullptr)
            return !sr->copy_ctor->is_deleted();
        return true;
    };

    if (!rec->has_user_copy_ctor && !rec->has_user_move_ctor && !rec->has_user_move_assign) {
        bool copy_deleted = false;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_copyable(bs.base))
                copy_deleted = true;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_rvalue_ref())
                copy_deleted = true;
            else if (ft != nullptr && ft->is_record() && !subobj_is_copyable(ft->record))
                copy_deleted = true;
        }
        type_t* cref = m_tu.types.lref_of(m_tu.types.qual_of(rec->self_type, qual_const));
        type_t* p[1] = {cref};
        type_t* fty  = m_tu.types.func_of(m_tu.types.void_ty(), p, false, false);
        decl_t* c    = make_decl(decl_kind_t::func_decl, rec->name, rec->span, fty);
        c->parent_rec = rec;
        c->access     = access_t::pub;
        c->storage    = sc_inline;
        c->cxx_flags  = static_cast<u32>(df_ctor | df_is_method | df_implicit | df_defaulted | df_in_class_defined
                                         | (copy_deleted ? df_deleted : df_none));
        rec->copy_ctor = c;
        methods.push_back(c);
    }

    // ISO C++ [class.copy.ctor]/9: synthesize implicit move constructor if no user-declared
    // copy ctor, copy assign, move ctor, move assign, or destructor.
    if (!rec->has_user_copy_ctor && !rec->has_user_copy_assign
        && !rec->has_user_move_ctor && !rec->has_user_move_assign && !rec->has_user_dtor) {
        bool move_deleted = false;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_movable(bs.base))
                move_deleted = true;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_record() && !subobj_is_movable(ft->record))
                move_deleted = true;
        }
        if (!move_deleted) {
            type_t* rref = m_tu.types.rref_of(rec->self_type);
            type_t* p[1] = {rref};
            type_t* fty  = m_tu.types.func_of(m_tu.types.void_ty(), p, false, false, tyf_noexcept);
            decl_t* c    = make_decl(decl_kind_t::func_decl, rec->name, rec->span, fty);
            c->parent_rec = rec;
            c->access     = access_t::pub;
            c->storage    = sc_inline;
            c->cxx_flags  = static_cast<u32>(df_ctor | df_is_method | df_implicit | df_defaulted | df_in_class_defined);
            rec->move_ctor = c;
            methods.push_back(c);
        }
    }

    // ISO C++ [class.copy.assign]/2-4: synthesize implicit copy/move assignment operators
    // when not user-declared so non-trivial aggregate structs perform member-wise copy/move assign!
    auto subobj_is_copy_assignable = [](const record_decl_t* sr) noexcept -> bool {
        if (sr == nullptr)
            return true;
        if (sr->copy_assign != nullptr)
            return !sr->copy_assign->is_deleted();
        if (sr->has_user_copy_assign)
            return true;
        for (u32 i = 0; i < sr->method_count; ++i) {
            decl_t* m = sr->methods[i];
            if (m != nullptr && m->op_kind == cxx_op_t::assign && !m->is_deleted()
                && m->type != nullptr && m->type->is_func() && m->type->fn.param_count == 1u
                && !m->type->fn.params[0]->is_rvalue_ref()) {
                return true;
            }
        }
        if (sr->member_template_count > 0u)
            return true;
        if (sr->has_user_move_ctor || sr->has_user_move_assign)
            return false;
        return true;
    };
    auto subobj_is_move_assignable = [](const record_decl_t* sr) noexcept -> bool {
        if (sr == nullptr)
            return true;
        if (sr->move_assign != nullptr)
            return !sr->move_assign->is_deleted();
        if (sr->copy_assign != nullptr)
            return !sr->copy_assign->is_deleted();
        return true;
    };
    sym_id_t op_assign_sym = m_interner.intern("operator=");
    bool     has_any_user_assign = rec->has_user_copy_assign || rec->has_user_move_assign;
    for (decl_t* m : methods) {
        if (m != nullptr && m->op_kind == cxx_op_t::assign) {
            has_any_user_assign = true;
            break;
        }
    }
    if (!has_any_user_assign && !rec->has_user_move_ctor) {
        bool ca_deleted = false;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_copy_assignable(bs.base))
                ca_deleted = true;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            if (ft != nullptr && (ft->is_reference() || ft->is_const())) {
                ca_deleted = true;
                continue;
            }
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_record() && !subobj_is_copy_assignable(ft->record))
                ca_deleted = true;
        }
        type_t* lref = m_tu.types.lref_of(rec->self_type);
        type_t* cref = m_tu.types.lref_of(m_tu.types.qual_of(rec->self_type, qual_const));
        type_t* p[1] = {cref};
        type_t* fty  = m_tu.types.func_of(lref, p, false, false);
        decl_t* m    = make_decl(decl_kind_t::func_decl, op_assign_sym, rec->span, fty);
        m->parent_rec = rec;
        m->access     = access_t::pub;
        m->storage    = sc_inline;
        m->op_kind    = cxx_op_t::assign;
        m->cxx_flags  = static_cast<u32>(df_is_method | df_operator | df_implicit | df_defaulted | df_in_class_defined
                                         | (ca_deleted ? df_deleted : df_none));
        rec->copy_assign = m;
        methods.push_back(m);
    }
    if (!has_any_user_assign && !rec->has_user_copy_ctor
        && !rec->has_user_move_ctor && !rec->has_user_dtor) {
        bool ma_deleted = false;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_move_assignable(bs.base))
                ma_deleted = true;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            if (ft != nullptr && (ft->is_reference() || ft->is_const())) {
                ma_deleted = true;
                continue;
            }
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_record() && !subobj_is_move_assignable(ft->record))
                ma_deleted = true;
        }
        if (!ma_deleted) {
            type_t* lref = m_tu.types.lref_of(rec->self_type);
            type_t* rref = m_tu.types.rref_of(rec->self_type);
            type_t* p[1] = {rref};
            type_t* fty  = m_tu.types.func_of(lref, p, false, false, tyf_noexcept);
            decl_t* m    = make_decl(decl_kind_t::func_decl, op_assign_sym, rec->span, fty);
            m->parent_rec = rec;
            m->access     = access_t::pub;
            m->storage    = sc_inline;
            m->op_kind    = cxx_op_t::assign;
            m->cxx_flags  = static_cast<u32>(df_is_method | df_operator | df_implicit | df_defaulted | df_in_class_defined);
            rec->move_assign = m;
            methods.push_back(m);
        }
    }

    // Store methods, static_members, nested_decls on rec BEFORE layout_cxx_class (so vtable & bloom filters see them!).
    rec->method_count = static_cast<u32>(methods.size());
    if (!methods.empty()) {
        rec->methods = m_tu.sema_arena.alloc_array<decl_t*>(methods.size());
        std::memcpy(rec->methods, methods.data(), methods.size() * sizeof(decl_t*));
    }

    rec->static_member_count = static_cast<u32>(static_members.size());
    if (!static_members.empty()) {
        rec->static_members = m_tu.sema_arena.alloc_array<decl_t*>(static_members.size());
        std::memcpy(rec->static_members, static_members.data(), static_members.size() * sizeof(decl_t*));
    }

    rec->nested_decl_count = static_cast<u32>(nested_decls.size());
    if (!nested_decls.empty()) {
        rec->nested_decls = m_tu.sema_arena.alloc_array<decl_t*>(nested_decls.size());
        std::memcpy(rec->nested_decls, nested_decls.data(), nested_decls.size() * sizeof(decl_t*));
    }

    m_tu.types.layout_cxx_class(rec, bases, fields, min_align);
    synthesize_defaulted_comparisons(rec);
    m_tu.records.push_back(rec);
    invalidate_overload_cache();
}

overload_res_t sema_t::resolve_overload(std::span<decl_t* const> candidates,
                                        std::span<expr_t* const> args,
                                        type_t*                  obj_ty,
                                        bool                     obj_is_lval) const {
    if (candidates.empty())
        return overload_res_t{nullptr, false, true};

    // Build cache key for direct-mapped OverloadCache (must hash ALL candidates, not just candidates[0]!).
    u64 key = hash_u64(candidates.size());
    for (const decl_t* c : candidates)
        key = hash_u64(key ^ hash_u64(reinterpret_cast<u64>(c)));
    key ^= hash_u64(reinterpret_cast<u64>(obj_ty) ^ (obj_is_lval ? 1u : 0u));
    for (const expr_t* a : args) {
        u64 ah = hash_u64(reinterpret_cast<u64>(a != nullptr ? a->type : nullptr))
               ^ (a != nullptr && a->is_lvalue() ? 0x55aa55aau : 0u)
               ^ (a != nullptr && a->is_xvalue() ? 0x33cc33ccu : 0u)
               ^ (a != nullptr && a->kind == expr_kind_t::nullptr_lit ? 0x2468ace0u : 0u)
               ^ (a != nullptr && a->kind == expr_kind_t::int_lit && a->uval == 0u ? 0x13579u : 0u);
        if (a != nullptr && a->kind == expr_kind_t::init_list) {
            ah = hash_u64(ah ^ 0x77771111u ^ hash_u64(a->aux));
            for (u32 ii = 0; ii < a->aux; ++ii) {
                const expr_t* it = a->init_list.items[ii];
                ah               = hash_u64(ah ^ hash_u64(reinterpret_cast<u64>(it != nullptr ? it->type : nullptr)));
            }
        }
        key = hash_u64(key ^ ah);
    }
    if (key == 0u)
        key = 1u;

    auto compute = [&]() -> overload_res_t {
        struct viable_t {
            decl_t*                 fn = nullptr;
            conv_seq_t              obj_conv;
            std::vector<conv_seq_t> arg_convs;
        };

        std::vector<viable_t> viable;
        viable.reserve(candidates.size());

        for (decl_t* fn : candidates) {
            if (fn == nullptr || fn->type == nullptr || !fn->type->is_func())
                continue;

            type_t* fty    = fn->type;
            bool    is_var = (fty->flags & tyf_variadic) != 0;
            u32     nparam = fty->fn.param_count;

            if (args.size() > nparam && !is_var)
                continue;

            if (args.size() < nparam) {
                bool defaults_ok = true;
                for (u32 i = static_cast<u32>(args.size()); i < nparam; ++i) {
                    if (fn->fn.default_args == nullptr || fn->fn.default_args[i] == nullptr) {
                        defaults_ok = false;
                        break;
                    }
                }
                if (!defaults_ok)
                    continue;
            }

            viable_t v;
            v.fn       = fn;
            v.obj_conv = rank_object_param(fn, obj_ty, obj_is_lval);
            if (!v.obj_conv.viable())
                continue;

            bool ok = true;
            v.arg_convs.reserve(args.size());
            for (std::size_t i = 0; i < args.size(); ++i) {
                if (i >= nparam) {
                    v.arg_convs.push_back(conv_seq_t{conv_rank_t::ellipsis, 0u, false, false});
                } else {
                    conv_seq_t cs = rank_conversion(m_tu.types, fty->fn.params[i], args[i], true, const_cast<sema_t*>(this));
                    if (!cs.viable()) {
                        ok = false;
                        break;
                    }
                    v.arg_convs.push_back(cs);
                }
            }

            if (ok)
                viable.push_back(std::move(v));
        }

        if (viable.empty())
            return overload_res_t{nullptr, false, true};
        if (viable.size() == 1u)
            return overload_res_t{viable[0].fn, false, false};

        auto is_better = [](const viable_t& a, const viable_t& b) -> bool {
            bool any_better = false;
            int  oc         = compare_conv(a.obj_conv, b.obj_conv);
            if (oc > 0)
                return false;
            if (oc < 0)
                any_better = true;

            std::size_t n = std::min(a.arg_convs.size(), b.arg_convs.size());
            for (std::size_t i = 0; i < n; ++i) {
                int c = compare_conv(a.arg_convs[i], b.arg_convs[i]);
                if (c > 0)
                    return false;
                if (c < 0)
                    any_better = true;
            }
            if (any_better)
                return true;

            // ISO C++ [over.match.best]/2.4: non-template beats function template specialization.
            bool a_tmpl = (a.fn->cxx_flags & df_is_template_inst) != 0u;
            bool b_tmpl = (b.fn->cxx_flags & df_is_template_inst) != 0u;
            if (!a_tmpl && b_tmpl)
                return true;
            if (a_tmpl && !b_tmpl)
                return false;

            // C++20 [over.match.best]/2.6: constrained beats unconstrained.
            bool a_con = (a.fn->cxx_flags & df_constrained) != 0u;
            bool b_con = (b.fn->cxx_flags & df_constrained) != 0u;
            if (a_con && !b_con)
                return true;

            return false;
        };

        std::size_t best_idx = 0u;
        for (std::size_t i = 1u; i < viable.size(); ++i) {
            if (is_better(viable[i], viable[best_idx]))
                best_idx = i;
        }

        for (std::size_t i = 0u; i < viable.size(); ++i) {
            if (i == best_idx)
                continue;
            if (!is_better(viable[best_idx], viable[i]))
                return overload_res_t{nullptr, true, false};
        }

        return overload_res_t{viable[best_idx].fn, false, false};
    };

    if (m_speculating)
        return compute();
    for (decl_t* c : candidates) {
        if (c != nullptr && (c->cxx_flags & df_transient_tparam) != 0)
            return compute();
    }

    std::size_t             slot  = static_cast<std::size_t>(key) & (overload_cache_size - 1u);
    overload_cache_entry_t& entry = m_overload_cache[slot];
    if (entry.key == key) {
        overload_res_t cached = entry.res;
#ifdef XF_VERIFY_MEMO
        overload_res_t check = compute();
        assert(check.best == cached.best && check.ambiguous == cached.ambiguous
               && "XF_VERIFY_MEMO: OverloadCache mismatch");
#endif
        return cached;
    }

    overload_res_t res = compute();
    m_overload_cache[slot].key = key;
    m_overload_cache[slot].res = res;

    return res;
}

decl_t* sema_t::resolve_constructor(record_decl_t*           rec,
                                    std::span<expr_t* const> args,
                                    span_t                   sp,
                                    bool                     allow_explicit) {
    if (rec == nullptr)
        return nullptr;

    std::vector<decl_t*> nt_cands;
    // When initializing `rec` from a single argument of an unrelated type, do not recurse into
    // `rec`'s own copy/move constructor via `rec`'s converting constructors (prevents infinite recursion!).
    bool skip_self_copy_move = false;
    if (args.size() == 1u && args[0] != nullptr && args[0]->type != nullptr) {
        type_t* a0 = args[0]->type->non_ref();
        bool    same_or_derived = (a0->is_record() && a0->record != nullptr
                                   && (a0->record == rec || m_tu.types.is_derived_from(a0->record, rec)));
        if (!same_or_derived) {
            bool has_conv_op_to_rec = false;
            if (a0->is_record() && a0->record != nullptr) {
                for (u32 mi = 0; mi < a0->record->method_count; ++mi) {
                    decl_t* cm = a0->record->methods[mi];
                    if ((cm->cxx_flags & df_conv_op) != 0
                        && (allow_explicit || (cm->cxx_flags & df_explicit) == 0)
                        && !cm->is_deleted()
                        && cm->type != nullptr && cm->type->is_func() && cm->type->fn.ret != nullptr
                        && cm->type->fn.ret->non_ref()->is_record()
                        && (cm->type->fn.ret->non_ref()->record == rec
                            || m_tu.types.is_derived_from(cm->type->fn.ret->non_ref()->record, rec))) {
                        has_conv_op_to_rec = true;
                        break;
                    }
                }
            }
            if (!has_conv_op_to_rec)
                skip_self_copy_move = true;
        }
    }
    auto is_self_copy_or_move = [&](const decl_t* m) -> bool {
        if (m == nullptr || m->type == nullptr || !m->type->is_func() || m->type->fn.param_count == 0u)
            return false;
        if (m == rec->copy_ctor || m == rec->move_ctor)
            return true;
        if (m->type->fn.param_count > 1u && (m->fn.default_args == nullptr || m->fn.default_args[1] == nullptr))
            return false;
        type_t* p0 = m->type->fn.params[0];
        return p0 != nullptr && p0->non_ref()->is_record() && p0->non_ref()->record == rec;
    };
    for (u32 i = 0; i < rec->method_count; ++i) {
        decl_t* m = rec->methods[i];
        if (!m->is_ctor())
            continue;
        if (!allow_explicit && (m->cxx_flags & df_explicit) != 0)
            continue;
        if (skip_self_copy_move && is_self_copy_or_move(m))
            continue;
        nt_cands.push_back(m);
    }
    if (!rec->is_complete) {
        if (auto it = m_live_ctors.find(rec); it != m_live_ctors.end()) {
            for (decl_t* m : it->second) {
                if (m == nullptr || !m->is_ctor())
                    continue;
                if (!allow_explicit && (m->cxx_flags & df_explicit) != 0)
                    continue;
                nt_cands.push_back(m);
            }
        }
    }
    std::vector<decl_t*> cands = nt_cands;
    if (m_active_parser != nullptr && rec->member_template_count > 0u) {
        for (u32 mi = 0; mi < rec->member_template_count; ++mi) {
            template_decl_t* mt = rec->member_templates[mi];
            if (mt == nullptr || !mt->is_ctor)
                continue;
            std::vector<decl_t*> insts;
            m_active_parser->resolve_func_template_call(mt, {}, args, rec, rec->self_type, false, sp, &insts);
            for (decl_t* m : insts) {
                if (m != nullptr && (allow_explicit || (m->cxx_flags & df_explicit) == 0)
                    && !(skip_self_copy_move && is_self_copy_or_move(m))) {
                    cands.push_back(m);
                }
            }
        }
    }

    std::string rname = rec->name != sym_invalid ? std::string(m_interner.view(rec->name)) : "<anonymous>";
    overload_res_t r = resolve_overload(cands, args);
    if (r.ambiguous && !nt_cands.empty() && nt_cands.size() < cands.size()) {
        // ISO C++ [over.match.best]: prefer non-template constructor over template specialization on tie.
        overload_res_t rnt = resolve_overload(nt_cands, args);
        if (rnt.best != nullptr)
            r = rnt;
    }
    if (r.ambiguous) {
        error(sp, "ambiguous constructor call for '" + rname + "'");
        return nullptr;
    }
    if (r.best == nullptr) {
        error(sp, "no matching constructor for '" + rname + "'");
        return nullptr;
    }
    if (r.best->is_deleted()) {
        error(sp, "call to deleted constructor of '" + rname + "'");
        return nullptr;
    }

    check_access(rec, r.best->access, sp, rname);
    ensure_lazy_defined(r.best);

    return r.best;
}

expr_t* sema_t::resolve_member_call(expr_t*                  base,
                                    sym_id_t                 name,
                                    bool                     is_arrow,
                                    bool                     is_qualified,
                                    record_decl_t*           qual_cls,
                                    std::span<expr_t* const> args,
                                    span_t                   sp) {
    if (base == nullptr || base->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (is_arrow && base->type->non_ref()->is_record()) {
        sym_id_t op_arrow = m_interner.intern("operator->");
        base              = resolve_member_call(base, op_arrow, false, false, nullptr, {}, sp);
        if (base->kind == expr_kind_t::error_ex)
            return base;
    }

    type_t* rec_ty = is_arrow ? m_tu.types.decay(base->type) : base->type->non_ref();
    if (is_arrow) {
        if (!rec_ty->is_pointer()) {
            error(sp, "member function call requires pointer type");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        rec_ty = rec_ty->pointee;
    }

    if (!rec_ty->is_record()) {
        // ISO C++ [expr.prim.id.dtor]: pseudo-destructor call (`p->~T()` where `T` is scalar) is a no-op!
        if (name != sym_invalid && !m_interner.view(name).empty() && m_interner.view(name)[0] == '~')
            return make_expr(expr_kind_t::cast, sp, m_tu.types.void_ty());
        error(sp, "member function call on non-class type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    record_decl_t* lookup_rec = qual_cls != nullptr ? qual_cls : rec_ty->record;
    ensure_record_complete(lookup_rec, sp);

    std::vector<decl_t*> cands;
    m_tu.types.lookup_methods(lookup_rec, name, cands);

    // Check if an unambiguous non-template candidate already matches every parameter exactly
    // (ISO C++ [over.match.best]/2.4: non-template beats any template specialization on equal rank,
    // so we must NOT eagerly instantiate competing member function template bodies!).
    bool skip_member_tmpl = false;
    if (!cands.empty()) {
        bool           obj_lval = is_arrow || base->is_lvalue();
        overload_res_t r_nt     = resolve_overload(cands, args, rec_ty, obj_lval);
        if (r_nt.best != nullptr && r_nt.best->type != nullptr && r_nt.best->type->is_func()
            && args.size() <= r_nt.best->type->fn.param_count) {
            conv_seq_t oc = rank_object_param(r_nt.best, rec_ty, obj_lval);
            bool       all_exact = (oc.rank == conv_rank_t::exact || oc.rank == conv_rank_t::qual);
            for (std::size_t ai = 0u; all_exact && ai < args.size(); ++ai) {
                conv_seq_t cs = rank_conversion(m_tu.types, r_nt.best->type->fn.params[ai], args[ai], true, this);
                if (cs.rank != conv_rank_t::exact && cs.rank != conv_rank_t::qual)
                    all_exact = false;
            }
            if (all_exact)
                skip_member_tmpl = true;
        }
    }

    // Check member function templates (including C++23 deducing-this member templates!).
    if (!skip_member_tmpl && m_active_parser != nullptr) {
        if (template_decl_t* mt = lookup_template_in_record(lookup_rec, name)) {
            bool obj_lval = is_arrow || base->is_lvalue();
            // Prepare argument list: if explicit object parameter (`deducing this`), prepend object!
            std::vector<expr_t*> ext_args;
            ext_args.reserve(args.size() + 1u);
            expr_t* obj_arg = is_arrow ? check_unary(unary_op_t::deref, base, sp) : base;
            ext_args.push_back(obj_arg);
            ext_args.insert(ext_args.end(), args.begin(), args.end());

            // Try normal member template call first, then explicit-object (`deducing this`) call
            // ONLY if an overload in `mt` actually declares a C++23 explicit object parameter (`this ...`)!
            std::vector<decl_t*> insts;
            m_active_parser->resolve_func_template_call(mt, {}, args, lookup_rec, rec_ty, obj_lval, sp, &insts);
            if (insts.empty()) {
                bool any_explicit_this = false;
                for (template_decl_t* cur_mt = mt; cur_mt != nullptr && !any_explicit_this;
                     cur_mt = cur_mt->next_overload) {
                    if (cur_mt->tok_base == nullptr || cur_mt->decl_tok_end <= cur_mt->decl_tok_start)
                        continue;
                    u32 pdep = 0u;
                    for (u32 ti = cur_mt->decl_tok_start; ti < cur_mt->decl_tok_end; ++ti) {
                        tok_kind_t tk = cur_mt->tok_base[ti].kind;
                        if (tk == tok_kind_t::l_brace || tk == tok_kind_t::semi)
                            break;
                        if (tk == tok_kind_t::l_paren && pdep == 0u) {
                            if (ti + 1u < cur_mt->decl_tok_end
                                && cur_mt->tok_base[ti + 1u].kind == tok_kind_t::ident
                                && cur_mt->tok_base[ti + 1u].sym == sym_kw_this) {
                                any_explicit_this = true;
                            }
                            break;
                        }
                        if (tk == tok_kind_t::l_paren || tk == tok_kind_t::l_bracket)
                            ++pdep;
                        else if ((tk == tok_kind_t::r_paren || tk == tok_kind_t::r_bracket) && pdep > 0u)
                            --pdep;
                    }
                }
                if (any_explicit_this)
                    m_active_parser->resolve_func_template_call(mt, {}, ext_args, lookup_rec, rec_ty, obj_lval, sp, &insts);
            }
            for (decl_t* fn : insts)
                cands.push_back(fn);
        }
    }

    if (cands.empty()) {
        // Might be calling a function-pointer or functor field!
        field_lookup_t flk = m_tu.types.lookup_field(lookup_rec, name);
        if (flk.found()) {
            expr_t* mem = check_member(base, name, is_arrow, sp);
            return check_call(mem, args, sp);
        }
        error(sp, "no member function named '" + std::string(m_interner.view(name)) + "'");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    // Check if any candidate uses C++23 explicit object parameter (`this Self&& self`).
    bool has_explicit_obj_cand = false;
    for (decl_t* c : cands) {
        if (c->has_explicit_obj()) {
            has_explicit_obj_cand = true;
            break;
        }
    }

    bool           obj_lval = is_arrow || base->is_lvalue();
    overload_res_t r{};
    if (has_explicit_obj_cand && cands.size() == 1u && cands[0]->has_explicit_obj()) {
        std::vector<expr_t*> ext_args;
        ext_args.reserve(args.size() + 1u);
        ext_args.push_back(is_arrow ? check_unary(unary_op_t::deref, base, sp) : base);
        ext_args.insert(ext_args.end(), args.begin(), args.end());
        r = resolve_overload(cands, ext_args, nullptr, true);
    } else {
        r = resolve_overload(cands, args, rec_ty, obj_lval);
        if (r.best == nullptr && has_explicit_obj_cand) {
            std::vector<expr_t*> ext_args;
            ext_args.reserve(args.size() + 1u);
            ext_args.push_back(is_arrow ? check_unary(unary_op_t::deref, base, sp) : base);
            ext_args.insert(ext_args.end(), args.begin(), args.end());
            r = resolve_overload(cands, ext_args, nullptr, true);
        }
    }
    if (r.ambiguous) {
        error(sp, "call to member '" + std::string(m_interner.view(name)) + "' is ambiguous");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }
    if (r.best == nullptr) {
        error(sp, "no matching member function for call to '" + std::string(m_interner.view(name)) + "'");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }
    if (r.best->is_deleted()) {
        error(sp, "call to deleted member function '" + std::string(m_interner.view(name)) + "'");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    check_access(r.best->parent_rec, r.best->access, sp, m_interner.view(name));
    ensure_lazy_defined(r.best);

    // C++23 explicit object member function (`deducing this`): lower as a direct call passing `obj` as param 0!
    if (r.best->has_explicit_obj()) {
        std::vector<expr_t*> full_args;
        full_args.reserve(args.size() + 1u);
        full_args.push_back(is_arrow ? check_unary(unary_op_t::deref, base, sp) : base);
        full_args.insert(full_args.end(), args.begin(), args.end());
        type_t* fn_ty = r.best->type;
        u32     cn    = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
        for (u32 i = 0; i < cn; ++i)
            full_args[i] = implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);
        type_t* ret_ty = fn_ty->fn.ret;
        expr_t* e      = make_expr(expr_kind_t::call, sp, ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
        if (ret_ty->is_lvalue_ref()) e->flags |= ef_lvalue;
        else if (ret_ty->is_rvalue_ref()) e->flags |= ef_xvalue;
        e->aux         = static_cast<u32>(full_args.size());
        e->call.callee = make_decl_ref_direct(r.best, sp);
        e->call.args   = m_tu.ast_arena.alloc_array<expr_t*>(full_args.size());
        std::memcpy(e->call.args, full_args.data(), full_args.size() * sizeof(expr_t*));
        return make_bind_temp(e);
    }

    // Append default arguments and convert arguments.
    type_t*              fn_ty = r.best->type;
    std::vector<expr_t*> full_args(args.begin(), args.end());
    while (full_args.size() < fn_ty->fn.param_count && r.best->fn.default_args != nullptr) {
        expr_t* def = r.best->fn.default_args[full_args.size()];
        if (def == nullptr)
            break;
        full_args.push_back(def);
    }

    u32 conv_n = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
    for (u32 i = 0; i < conv_n; ++i)
        full_args[i] = implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);

    // Adjust `base` to owner class if calling a method defined on a base class (and non-virtual or qualified).
    record_decl_t* target_cls = r.best->parent_rec;
    if ((r.best->cxx_flags & df_static_member) == 0 && target_cls != nullptr && target_cls != rec_ty->record) {
        // For virtual calls through a base class, adjust base pointer to target_cls so vslot_index matches!
        base = make_derived_to_base(base, rec_ty->record, target_cls, sp);
        if (is_arrow)
            base->type = m_tu.types.ptr_of(m_tu.types.qual_of(target_cls->self_type, rec_ty->quals));
        else
            base->type = m_tu.types.qual_of(target_cls->self_type, rec_ty->quals);
    }

    type_t* ret_ty = fn_ty->fn.ret;
    expr_t* e      = make_expr(expr_kind_t::member_call, sp,
                               ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
    if (ret_ty->is_lvalue_ref())
        e->flags |= ef_lvalue;
    else if (ret_ty->is_rvalue_ref())
        e->flags |= ef_xvalue;
    if (is_arrow)
        e->flags |= ef_arrow;
    if (is_qualified)
        e->flags |= ef_qualified;

    e->mcall.base      = base;
    e->mcall.method    = r.best;
    e->mcall.arg_count = static_cast<u32>(full_args.size());
    if (!full_args.empty()) {
        e->mcall.args = m_tu.ast_arena.alloc_array<expr_t*>(full_args.size());
        std::memcpy(e->mcall.args, full_args.data(), full_args.size() * sizeof(expr_t*));
    }

    return make_bind_temp(e);
}

expr_t* sema_t::make_bool_lit(bool val, span_t sp) {
    expr_t* e = make_expr(expr_kind_t::bool_lit, sp, m_tu.types.bool_ty());
    e->uval   = val ? 1u : 0u;

    return e;
}

expr_t* sema_t::make_nullptr_lit(span_t sp) {
    expr_t* e = make_expr(expr_kind_t::nullptr_lit, sp, m_tu.types.nullptr_ty());
    e->uval   = 0u;

    return e;
}

expr_t* sema_t::make_this_expr(span_t sp) {
    record_decl_t* cls = current_class();
    if (cls == nullptr && m_current_func != nullptr)
        cls = m_current_func->parent_rec;

    if (cls == nullptr) {
        error(sp, "invalid use of 'this' outside of a non-static member function");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    u8 q = qual_none;
    if (m_current_func != nullptr && m_current_func->type != nullptr && m_current_func->type->is_func()) {
        if ((m_current_func->type->flags & tyf_const_method) != 0)
            q |= qual_const;
        if ((m_current_func->type->flags & tyf_volatile_method) != 0)
            q |= qual_volatile;
    }

    type_t* this_ty = m_tu.types.ptr_of(m_tu.types.qual_of(cls->self_type, q));

    return make_expr(expr_kind_t::this_ex, sp, this_ty);
}

bool sema_t::try_odr_skip_func(decl_t* d) {
#ifdef XF_VERIFY_MEMO
    (void)d;
    return false;
#else
    if (m_odr_probe.contains == nullptr
        || (m_odr_probe.is_empty != nullptr && m_odr_probe.is_empty(m_odr_probe.ctx))
        || d == nullptr || d->kind != decl_kind_t::func_decl
        || d->fn.body != nullptr || d->is_deleted() || d->is_defaulted()
        || d->is_virtual() || (d->cxx_flags & (df_consteval | df_odr_cached)) != 0
        || m_in_unevaluated || m_speculating) {
        return false;
    }
    if ((d->storage & sc_static) != 0 && !d->is_method())
        return false;
    if (d->type == nullptr || !d->type->is_func()
        || (d->type->fn.ret != nullptr && d->type->fn.ret->non_ref()->unq->is_auto())) {
        return false;
    }

    // Skip ODR probe on tiny leaf bodies (< 14 tokens) where parsing is faster than mangling + lookup.
    if (d->fn.lazy_env != nullptr && d->fn.init_tok_end <= d->fn.init_tok_start
        && d->fn.body_tok_end > d->fn.body_tok_start
        && (d->fn.body_tok_end - d->fn.body_tok_start) < 14u) {
        return false;
    }
    if (d->tmpl_info != nullptr && d->tmpl_info->primary != nullptr
        && d->tmpl_info->primary->decl_tok_end > d->tmpl_info->primary->decl_tok_start
        && (d->tmpl_info->primary->decl_tok_end - d->tmpl_info->primary->decl_tok_start) < 20u) {
        return false;
    }

    u64 def_hash = hash_odr_decl_def(d, m_interner);
    if (def_hash == 0u)
        return false;

    bool hit = false;
    if (d->is_ctor()) {
        std::string s1 = mangle_ctor(d, ctor_kind_t::complete, m_interner);
        std::string s2 = mangle_ctor(d, ctor_kind_t::base, m_interner);
        hit = m_odr_probe.contains(m_odr_probe.ctx, def_hash, s1,
                                   m_odr_probe.lookup_digest, m_odr_probe.dialect_flags)
           && m_odr_probe.contains(m_odr_probe.ctx, def_hash, s2,
                                   m_odr_probe.lookup_digest, m_odr_probe.dialect_flags);
    } else if (d->is_dtor()) {
        std::string s1 = mangle_dtor(d, dtor_kind_t::complete, m_interner);
        std::string s2 = mangle_dtor(d, dtor_kind_t::base, m_interner);
        hit = m_odr_probe.contains(m_odr_probe.ctx, def_hash, s1,
                                   m_odr_probe.lookup_digest, m_odr_probe.dialect_flags)
           && m_odr_probe.contains(m_odr_probe.ctx, def_hash, s2,
                                   m_odr_probe.lookup_digest, m_odr_probe.dialect_flags);
    } else {
        std::string_view sym;
        if (d->mangled_name != nullptr) {
            sym = d->mangled_name;
        } else {
            std::string ms  = mangle_decl(d, m_interner);
            sym             = m_tu.sema_arena.copy_string(ms);
            d->mangled_name = sym.data();
        }
        hit = m_odr_probe.contains(m_odr_probe.ctx, def_hash, sym,
                                   m_odr_probe.lookup_digest, m_odr_probe.dialect_flags);
    }

    if (!hit)
        return false;

    d->cxx_flags |= df_odr_cached | df_is_defined;
    if (m_odr_probe.on_skip != nullptr)
        m_odr_probe.on_skip(m_odr_probe.ctx);

    return true;
#endif
}

void sema_t::materialize_odr_cached(decl_t* d) {
    if (d == nullptr || d->fn.body != nullptr || (d->cxx_flags & df_odr_cached) == 0
        || m_active_parser == nullptr) {
        return;
    }

    odr_probe_t saved_probe = m_odr_probe;
    m_odr_probe             = odr_probe_t{};
    d->cxx_flags           &= ~df_odr_cached;

    bool prev_unev = m_in_unevaluated;
    m_in_unevaluated = false;

    if (d->fn.lazy_env != nullptr) {
        m_active_parser->instantiate_lazy_method(d);
    } else if (d->tmpl_info != nullptr && d->tmpl_info->primary != nullptr
               && d->tmpl_info->primary->kind == tmpl_kind_t::func_tmpl) {
        m_active_parser->instantiate_func_template(
            d->tmpl_info->primary,
            std::span<const template_arg_t>(d->tmpl_info->args, d->tmpl_info->arg_count),
            d->span, false, d);
    } else if (d->parent_rec != nullptr) {
        m_active_parser->instantiate_ool_method(d);
    }

    m_in_unevaluated = prev_unev;
    m_odr_probe      = saved_probe;
}

void sema_t::ensure_lazy_defined(decl_t* d) {
    if (d != nullptr && d->kind == decl_kind_t::func_decl && d->is_defaulted() && !d->is_deleted()
        && d->op_kind == cxx_op_t::assign && d->parent_rec != nullptr && !m_speculating && !m_in_unevaluated) {
        bool           is_mv = (d->type != nullptr && d->type->is_func() && d->type->fn.param_count >= 1u
                                && d->type->fn.params[0]->is_rvalue_ref());
        record_decl_t* rec   = d->parent_rec;
        for (u32 bi = 0; bi < rec->base_count; ++bi) {
            if (record_decl_t* br = rec->bases[bi].base)
                ensure_lazy_defined(is_mv ? (br->move_assign ? br->move_assign : br->copy_assign) : br->copy_assign);
        }
        for (u32 fi = 0; fi < rec->field_count; ++fi) {
            type_t* ft = rec->fields[fi].type;
            if (ft != nullptr && ft->is_record() && ft->record != nullptr) {
                record_decl_t* fr = ft->record;
                ensure_lazy_defined(is_mv ? (fr->move_assign ? fr->move_assign : fr->copy_assign) : fr->copy_assign);
            }
        }
        return;
    }
    if (d != nullptr && d->kind == decl_kind_t::func_decl && d->fn.body == nullptr
        && !d->is_deleted() && !d->is_defaulted() && (d->cxx_flags & df_odr_cached) == 0
        && m_active_parser != nullptr) {
        bool need_ret_deduce = (d->type != nullptr && d->type->is_func()
                                && d->type->fn.ret->non_ref()->unq->is_auto());
        bool is_ce           = (d->cxx_flags & (df_constexpr | df_consteval)) != 0;
        if ((!m_in_unevaluated || is_ce || need_ret_deduce) && (!m_speculating || is_ce || need_ret_deduce)) {
            if (try_odr_skip_func(d))
                return;
            bool prev_unev = m_in_unevaluated;
            if (need_ret_deduce || is_ce)
                m_in_unevaluated = false;
            if (d->fn.lazy_env != nullptr)
                m_active_parser->instantiate_lazy_method(d);
            else if (d->parent_rec != nullptr)
                m_active_parser->instantiate_ool_method(d);
            m_in_unevaluated = prev_unev;
        }
    }
}

void sema_t::ensure_record_complete(record_decl_t* rec, span_t sp) const {
    if (rec != nullptr && !rec->is_complete && rec->tmpl_info != nullptr
        && rec->tmpl_info->primary != nullptr && m_active_parser != nullptr) {
        m_active_parser->instantiate_class_or_alias(
            rec->tmpl_info->primary,
            std::span<const template_arg_t>(rec->tmpl_info->args, rec->tmpl_info->arg_count), sp);
    }
}

expr_t* sema_t::make_decl_ref_direct(decl_t* d, span_t sp) {
    if (d == nullptr)
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* ty = d->type;
    if (ty != nullptr && ty->is_reference())
        ty = ty->pointee;

    expr_t* e   = make_expr(expr_kind_t::decl_ref, sp, ty);
    e->ref.decl = d;
    e->ref.sym  = d->name;

    if (d->kind == decl_kind_t::var_decl || d->kind == decl_kind_t::param_decl
        || (cpp_mode() && d->kind == decl_kind_t::func_decl)) {
        e->flags |= ef_lvalue;
    }

    return e;
}

expr_t* sema_t::make_derived_to_base(expr_t*        operand,
                                     record_decl_t* from_cls,
                                     record_decl_t* to_cls,
                                     span_t         sp) {
    if (from_cls == to_cls || operand == nullptr)
        return operand;

    base_path_t bp = m_tu.types.find_base_path(from_cls, to_cls);
    if (!bp.found) {
        error(sp, "invalid derived-to-base conversion");
        return operand;
    }
    if (bp.ambiguous) {
        error(sp, "ambiguous conversion from derived class to base class");
        return operand;
    }

    bool    is_ptr = operand->type->is_pointer();
    type_t* res_ty = is_ptr
                         ? m_tu.types.ptr_of(m_tu.types.qual_of(to_cls->self_type, operand->type->pointee->quals))
                         : m_tu.types.qual_of(to_cls->self_type, operand->type->quals);

    expr_t* e             = make_expr(expr_kind_t::derived_to_base, sp, res_ty);
    e->base_conv.operand  = operand;
    e->base_conv.from_cls = from_cls;
    e->base_conv.to_cls   = to_cls;
    e->base_conv.offset   = static_cast<i64>(bp.offset);
    e->flags             |= ef_implicit;
    if (!is_ptr && operand->is_lvalue())
        e->flags |= ef_lvalue;
    if (bp.is_virtual)
        e->op = 1u; // virtual base adjustment via vtable

    return e;
}

expr_t* sema_t::make_construct_expr(record_decl_t*           rec,
                                    std::span<expr_t* const> args,
                                    span_t                   sp,
                                    bool                     allow_explicit) {
    if (rec == nullptr)
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    ensure_record_complete(rec, sp);
    // C++20 [dcl.init.aggr] (P0960): parenthesized initialization of aggregates (`S s(a, b)`).
    if (!rec->has_user_ctor && !args.empty() && args.size() <= rec->field_count
        && !(args.size() == 1u && args[0] != nullptr && args[0]->type != nullptr
             && args[0]->type->non_ref()->is_record()
             && (args[0]->type->non_ref()->record == rec
                 || m_tu.types.is_derived_from(args[0]->type->non_ref()->record, rec)))) {
        bool all_ok = true;
        for (std::size_t i = 0u; i < args.size(); ++i) {
            conv_seq_t cs = rank_conversion(m_tu.types, rec->fields[i].type, args[i], true, this);
            if (!cs.viable()) {
                all_ok = false;
                break;
            }
        }
        if (all_ok) {
            expr_t* il           = make_expr(expr_kind_t::compound_lit, sp, rec->self_type);
            il->aux              = static_cast<u32>(args.size());
            il->init_list.target = rec->self_type;
            il->init_list.items  = m_tu.ast_arena.alloc_array<expr_t*>(args.size());
            for (std::size_t i = 0u; i < args.size(); ++i)
                il->init_list.items[i] = implicit_convert(args[i], rec->fields[i].type, args[i]->span);
            return il;
        }
    }
    decl_t* ctor = resolve_constructor(rec, args, sp, allow_explicit);
    if (ctor == nullptr)
        return make_expr(expr_kind_t::error_ex, sp, rec->self_type);

    ensure_lazy_defined(ctor);
    if (rec->dtor != nullptr)
        ensure_lazy_defined(rec->dtor);

    type_t*              fn_ty = ctor->type;
    std::vector<expr_t*> full_args(args.begin(), args.end());
    while (full_args.size() < fn_ty->fn.param_count && ctor->fn.default_args != nullptr) {
        expr_t* def = ctor->fn.default_args[full_args.size()];
        if (def == nullptr)
            break;
        full_args.push_back(def);
    }

    u32 conv_n = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
    for (u32 i = 0; i < conv_n; ++i) {
        type_t* pt = fn_ty->fn.params[i];
        type_t* at = full_args[i] != nullptr ? full_args[i]->type : nullptr;
        // Guard against re-entering `make_construct_expr(rec, ...)` if a self-typed ctor param
        // was bound to an unrelated argument; directly invoke matching (possibly explicit) conversion op.
        if (pt != nullptr && pt->non_ref()->is_record() && pt->non_ref()->record == rec
            && at != nullptr && (!at->non_ref()->is_record()
                                 || (at->non_ref()->record != rec
                                     && !m_tu.types.is_derived_from(at->non_ref()->record, rec)))) {
            decl_t* conv_m = nullptr;
            if (at->non_ref()->is_record() && at->non_ref()->record != nullptr) {
                for (u32 mi = 0; mi < at->non_ref()->record->method_count; ++mi) {
                    decl_t* cm = at->non_ref()->record->methods[mi];
                    if ((cm->cxx_flags & df_conv_op) != 0
                        && (allow_explicit || (cm->cxx_flags & df_explicit) == 0)
                        && !cm->is_deleted() && cm->type != nullptr && cm->type->is_func()
                        && cm->type->fn.ret != nullptr && cm->type->fn.ret->non_ref()->is_record()
                        && (cm->type->fn.ret->non_ref()->record == rec
                            || m_tu.types.is_derived_from(cm->type->fn.ret->non_ref()->record, rec))) {
                        conv_m = cm;
                        break;
                    }
                }
            }
            if (conv_m != nullptr) {
                ensure_lazy_defined(conv_m);
                type_t* mr         = conv_m->type->fn.ret;
                expr_t* mc         = make_expr(expr_kind_t::member_call, full_args[i]->span,
                                               mr->is_reference() ? mr->pointee : mr->unq);
                mc->mcall.base     = full_args[i];
                mc->mcall.method   = conv_m;
                mc->mcall.arg_count = 0u;
                full_args[i]       = mc;
            }
            continue;
        }
        full_args[i] = implicit_convert(full_args[i], pt, full_args[i]->span);
    }

    expr_t* e          = make_expr(expr_kind_t::construct_ex, sp, rec->self_type);
    e->ctor.ctor       = ctor;
    e->ctor.arg_count  = static_cast<u32>(full_args.size());
    if (!full_args.empty()) {
        e->ctor.args = m_tu.ast_arena.alloc_array<expr_t*>(full_args.size());
        std::memcpy(e->ctor.args, full_args.data(), full_args.size() * sizeof(expr_t*));
    }

    return e;
}

expr_t* sema_t::make_bind_temp(expr_t* operand) {
    if (operand == nullptr || operand->is_glvalue() || operand->type == nullptr)
        return operand;

    type_t* ty = operand->type->unq;
    if (!ty->is_record() || ty->record == nullptr || ty->record->is_trivially_destructible
        || ty->record->dtor == nullptr) {
        return operand;
    }

    expr_t* b            = make_expr(expr_kind_t::bind_temp, operand->span, operand->type);
    b->bind_temp.operand = operand;
    b->bind_temp.dtor    = ty->record->dtor;

    return b;
}

expr_t* sema_t::implicit_convert(expr_t* src, type_t* dst, span_t sp) {
    if (src == nullptr || dst == nullptr || src->type->is_error() || dst->is_error())
        return src;

    type_t* d_nonref = dst->non_ref();
    type_t* s_nonref = src->type->non_ref();

    // Ensure non-trivial copy/move constructors are instantiated when copying/moving a record by value.
    if (!dst->is_reference() && d_nonref->is_record() && d_nonref->record != nullptr
        && s_nonref->is_record() && s_nonref->record == d_nonref->record
        && !d_nonref->record->is_trivially_copyable) {
        bool    prefer_move = src->is_xvalue() || !src->is_lvalue();
        decl_t* chosen      = nullptr;
        if (prefer_move && d_nonref->record->move_ctor != nullptr && !d_nonref->record->move_ctor->is_deleted())
            chosen = d_nonref->record->move_ctor;
        else if (d_nonref->record->copy_ctor != nullptr && !d_nonref->record->copy_ctor->is_deleted())
            chosen = d_nonref->record->copy_ctor;
        else if (d_nonref->record->move_ctor != nullptr && !d_nonref->record->move_ctor->is_deleted())
            chosen = d_nonref->record->move_ctor;
        if (chosen != nullptr)
            ensure_lazy_defined(chosen);
    }

    // Braced-init-list `{...}` -> `std::initializer_list<E>` or aggregate/record type `T`!
    if (src->kind == expr_kind_t::init_list && d_nonref->is_record() && d_nonref->record != nullptr) {
        if (type_t* elem_ty = initializer_list_elem(d_nonref->record, this)) {
            for (u32 i = 0; i < src->aux; ++i)
                src->init_list.items[i] = implicit_convert(src->init_list.items[i], elem_ty, src->init_list.items[i]->span);
            src->type             = d_nonref->unq;
            src->init_list.target = d_nonref->unq;
            return src;
        }
        if (!d_nonref->record->has_user_ctor && src->aux <= d_nonref->record->field_count) {
            for (u32 i = 0; i < src->aux; ++i) {
                expr_t* item = src->init_list.items[i];
                if (item != nullptr && item->kind != expr_kind_t::designated_init)
                    src->init_list.items[i] = implicit_convert(item, d_nonref->record->fields[i].type, item->span);
            }
            src->type             = d_nonref->unq;
            src->init_list.target = d_nonref->unq;
            return make_bind_temp(src);
        }
        if (d_nonref->record->has_user_ctor) {
            // ISO C++ [over.match.list]: prefer `initializer_list<E>` constructor when passing `{...}`.
            std::vector<decl_t*> il_ctors;
            for (u32 i = 0; i < d_nonref->record->method_count; ++i) {
                decl_t* m = d_nonref->record->methods[i];
                if (!m->is_ctor() || m->is_deleted() || m->type == nullptr || !m->type->is_func())
                    continue;
                u32 np = m->type->fn.param_count;
                if (np >= 1u && m->type->fn.params[0] != nullptr) {
                    type_t* p0 = m->type->fn.params[0]->non_ref();
                    if (p0->is_record() && p0->record != nullptr && initializer_list_elem(p0->record, this) != nullptr)
                        il_ctors.push_back(m);
                }
            }
            if (!il_ctors.empty()) {
                expr_t*        single[1] = {src};
                overload_res_t ri        = resolve_overload(il_ctors, single);
                if (ri.best != nullptr) {
                    type_t* il_ty          = ri.best->type->fn.params[0]->non_ref();
                    expr_t* il_arg         = implicit_convert(src, il_ty, sp);
                    expr_t* conv_single[1] = {il_arg};
                    return make_bind_temp(make_construct_expr(d_nonref->record, conv_single, sp, false));
                }
            }
            std::span<expr_t* const> items(src->init_list.items, src->aux);
            return make_bind_temp(make_construct_expr(d_nonref->record, items, sp, false));
        }
    }

    // Derived* -> Base*
    if (d_nonref->is_pointer() && s_nonref->is_pointer()
        && d_nonref->pointee->is_record() && s_nonref->pointee->is_record()
        && d_nonref->pointee->record != s_nonref->pointee->record) {
        if (m_tu.types.find_base_path(s_nonref->pointee->record, d_nonref->pointee->record).found)
            return make_derived_to_base(src, s_nonref->pointee->record, d_nonref->pointee->record, sp);
    }

    // Derived& -> Base&
    if (dst->is_reference() && d_nonref->is_record() && s_nonref->is_record()
        && d_nonref->record != s_nonref->record) {
        if (m_tu.types.find_base_path(s_nonref->record, d_nonref->record).found)
            return make_derived_to_base(src, s_nonref->record, d_nonref->record, sp);
    }

    // User-defined conversion operator on source class -> target type.
    if (s_nonref->is_record() && s_nonref->record != nullptr && !m_tu.types.same_type(d_nonref, s_nonref, true)) {
        ensure_record_complete(s_nonref->record, sp);
        decl_t* exact_conv = nullptr;
        decl_t* std_conv   = nullptr;
        for (u32 i = 0; i < s_nonref->record->method_count; ++i) {
            decl_t* m = s_nonref->record->methods[i];
            if ((m->cxx_flags & df_conv_op) == 0 || m->is_deleted() || (m->cxx_flags & df_explicit) != 0
                || m->type == nullptr || !m->type->is_func() || m->type->fn.ret == nullptr) {
                continue;
            }
            type_t* mr = m->type->fn.ret->non_ref()->unq;
            if (m_tu.types.same_type(mr, d_nonref, true)) {
                exact_conv = m;
                break;
            }
            if (std_conv == nullptr
                && ((mr->is_arithmetic() && d_nonref->is_arithmetic())
                    || (mr->is_pointer() && d_nonref->is_pointer()
                        && m_tu.types.is_compatible_ptr(d_nonref, mr)))) {
                std_conv = m;
            }
        }
        if (decl_t* chosen = exact_conv != nullptr ? exact_conv : std_conv) {
            ensure_lazy_defined(chosen);
            type_t* mr         = chosen->type->fn.ret;
            expr_t* mc         = make_expr(expr_kind_t::member_call, sp,
                                           mr->is_reference() ? mr->pointee : mr->unq);
            mc->mcall.base     = src;
            mc->mcall.method   = chosen;
            mc->mcall.arg_count = 0u;
            if (!m_tu.types.same_type(mc->type, d_nonref, true)) {
                expr_t* c       = make_expr(expr_kind_t::cast, sp, d_nonref->unq);
                c->cast.operand = mc;
                c->cast.target  = d_nonref->unq;
                return c;
            }
            return mc;
        }
    }

    // Converting constructor when target is a class and source is a different type.
    if (d_nonref->is_record() && d_nonref->record != nullptr
        && (!s_nonref->is_record() || (s_nonref->record != d_nonref->record
                                       && !m_tu.types.find_base_path(s_nonref->record, d_nonref->record).found))) {
        expr_t* arr[1] = {src};
        std::vector<decl_t*> ctors;
        for (u32 i = 0; i < d_nonref->record->method_count; ++i) {
            decl_t* m = d_nonref->record->methods[i];
            if (m->is_ctor() && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                ctors.push_back(m);
        }
        if (m_active_parser != nullptr && d_nonref->record->member_template_count > 0u) {
            for (u32 mi = 0; mi < d_nonref->record->member_template_count; ++mi) {
                template_decl_t* mt = d_nonref->record->member_templates[mi];
                if (mt == nullptr || !mt->is_ctor)
                    continue;
                std::vector<decl_t*> insts;
                m_active_parser->resolve_func_template_call(mt, {}, arr, d_nonref->record, d_nonref, false, sp, &insts);
                for (decl_t* m : insts) {
                    if (m != nullptr && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                        ctors.push_back(m);
                }
            }
        }
        if (!ctors.empty()) {
            overload_res_t r = resolve_overload(ctors, arr);
            if (r.best != nullptr)
                return make_bind_temp(make_construct_expr(d_nonref->record, arr, sp, false));
        }
    }

    return src;
}

expr_t* sema_t::contextual_to_bool(expr_t* src, span_t sp) {
    if (!cpp_mode() || src == nullptr || src->type == nullptr || src->type->is_error())
        return src;

    type_t* u = src->type->non_ref()->unq;
    if (!u->is_record() || u->record == nullptr)
        return src;

    ensure_record_complete(u->record, sp);

    sym_id_t             conv_sym = m_interner.intern("operator_conv");
    std::vector<decl_t*> all_convs;
    m_tu.types.lookup_methods(u->record, conv_sym, all_convs);
    if (all_convs.empty())
        return src;

    // ISO C++ [conv]/4: contextual conversion to `bool` considers `explicit operator bool()` first,
    // then any conversion function to a scalar type (pointer / arithmetic / enum).
    std::vector<decl_t*> bool_cands;
    std::vector<decl_t*> scalar_cands;
    for (decl_t* m : all_convs) {
        if (m == nullptr || m->is_deleted() || m->type == nullptr || !m->type->is_func())
            continue;
        type_t* rt = m->type->fn.ret->non_ref()->unq;
        if (rt->is_bool())
            bool_cands.push_back(m);
        else if (rt->is_scalar())
            scalar_cands.push_back(m);
    }

    std::vector<decl_t*>& pick = !bool_cands.empty() ? bool_cands : scalar_cands;
    if (pick.empty())
        return src;

    overload_res_t r = resolve_overload(pick, {}, u, src->is_lvalue());
    if (r.best == nullptr || r.best->is_deleted())
        return src;

    ensure_lazy_defined(r.best);

    record_decl_t* target_cls = r.best->parent_rec;
    if ((r.best->cxx_flags & df_static_member) == 0 && target_cls != nullptr && target_cls != u->record) {
        src       = make_derived_to_base(src, u->record, target_cls, sp);
        src->type = m_tu.types.qual_of(target_cls->self_type, src->type->quals);
    }

    type_t* res_ty = r.best->type->fn.ret;
    expr_t* mc     = make_expr(expr_kind_t::member_call, sp,
                               res_ty->is_reference() ? res_ty->pointee : res_ty->unq);
    if (res_ty->is_lvalue_ref())
        mc->flags |= ef_lvalue;
    else if (res_ty->is_rvalue_ref())
        mc->flags |= ef_xvalue;
    mc->mcall.base      = src;
    mc->mcall.method    = r.best;
    mc->mcall.args      = nullptr;
    mc->mcall.arg_count = 0u;

    return mc;
}

expr_t* sema_t::check_member_ptr_op(expr_t* base, expr_t* mptr, bool is_arrow, span_t sp) {
    if (base == nullptr || mptr == nullptr || base->type->is_error() || mptr->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* mp_ty = mptr->type->non_ref()->unq;
    if (!mp_ty->is_member_ptr()) {
        error(sp, "right operand of '.*' / '->*' must be a pointer to member");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    type_t* rec_ty = is_arrow ? m_tu.types.decay(base->type) : base->type->non_ref();
    if (is_arrow) {
        if (!rec_ty->is_pointer()) {
            error(sp, "left operand of '->*' must be a pointer to class");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        rec_ty = rec_ty->pointee;
    }

    if (!rec_ty->is_record()) {
        error(sp, "left operand of '.*' / '->*' must be a class type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (rec_ty->record != mp_ty->mptr.cls) {
        base_path_t bp = m_tu.types.find_base_path(rec_ty->record, mp_ty->mptr.cls);
        if (!bp.found || bp.ambiguous) {
            error(sp, "incompatible class type for pointer-to-member");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        base = make_derived_to_base(base, rec_ty->record, mp_ty->mptr.cls, sp);
    }

    type_t* res_ty = mp_ty->mptr.member;
    if (!res_ty->is_func())
        res_ty = m_tu.types.qual_of(res_ty, rec_ty->quals);

    expr_t* e     = make_expr(expr_kind_t::member_ptr_op, sp, res_ty);
    e->binary.lhs = base;
    e->binary.rhs = mptr;
    if (is_arrow)
        e->flags |= ef_arrow;
    if (!res_ty->is_func() && (is_arrow || base->is_lvalue()))
        e->flags |= ef_lvalue;

    return e;
}

expr_t* sema_t::check_member_addr(record_decl_t* cls, sym_id_t name, span_t sp) {
    if (cls == nullptr || !cls->is_complete) {
        error(sp, "cannot form pointer to member of incomplete class");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    // Check data fields first.
    field_lookup_t flk = m_tu.types.lookup_field(cls, name);
    if (flk.found() && !flk.ambiguous && flk.vbase_cls == nullptr) {
        check_access(flk.owner != nullptr ? flk.owner : cls, flk.access, sp, m_interner.view(name));
        type_t* mpty         = m_tu.types.member_ptr_of(cls, flk.field->type);
        expr_t* e            = make_expr(expr_kind_t::member_addr, sp, mpty);
        e->maddr.cls         = cls;
        e->maddr.field       = flk.field;
        e->maddr.byte_offset = static_cast<u32>(flk.byte_offset);
        return e;
    }

    // Check member functions.
    std::vector<decl_t*> cands;
    m_tu.types.lookup_methods(cls, name, cands);
    if (!cands.empty()) {
        decl_t* m = cands[0];
        check_access(m->parent_rec, m->access, sp, m_interner.view(name));
        if ((m->cxx_flags & df_static_member) != 0)
            return check_unary(unary_op_t::addr_of, make_decl_ref_direct(m, sp), sp);

        type_t* mpty = m_tu.types.member_ptr_of(cls, m->type);
        expr_t* e    = make_expr(expr_kind_t::member_addr, sp, mpty);
        e->maddr.cls  = cls;
        e->maddr.decl = m;
        return e;
    }

    // Check static data members.
    if (decl_t* sm = lookup_in_record(cls, name)) {
        check_access(sm->parent_rec, sm->access, sp, m_interner.view(name));
        return check_unary(unary_op_t::addr_of, make_decl_ref_direct(sm, sp), sp);
    }

    error(sp, "no member named '" + std::string(m_interner.view(name)) + "' in class");

    return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
}

expr_t* sema_t::check_cxx_cast(cxx_cast_kind_t kind, type_t* target, expr_t* operand, span_t sp) {
    if (target == nullptr || operand == nullptr || target->is_error() || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* res_ty = target->is_reference() ? target->pointee : target->unq;
    expr_t* e      = make_expr(expr_kind_t::cxx_cast, sp, res_ty);
    e->op          = static_cast<u8>(kind);
    e->cast.operand = operand;
    e->cast.target  = target;

    if (target->is_lvalue_ref())
        e->flags |= ef_lvalue;
    else if (target->is_rvalue_ref())
        e->flags |= ef_xvalue;

    // Static cast derived <-> base adjustment, or explicit conversion operator / converting ctor!
    if (kind == cxx_cast_kind_t::static_c) {
        type_t* dst = target->non_ref();
        type_t* src = operand->type->non_ref();

        if (!dst->is_record() && !dst->is_void() && src->is_record() && src->record != nullptr) {
            ensure_record_complete(src->record, sp);
            decl_t* best_conv = nullptr;
            for (u32 i = 0u; i < src->record->method_count; ++i) {
                decl_t* m = src->record->methods[i];
                if ((m->cxx_flags & df_conv_op) == 0 || m->is_deleted() || m->type == nullptr)
                    continue;
                type_t* r = m->type->fn.ret->non_ref()->unq;
                if (m_tu.types.same_type(r, dst->unq, true)) {
                    best_conv = m;
                    break;
                }
                if (best_conv == nullptr
                    && ((dst->is_arithmetic() && (r->is_arithmetic() || r->is_enum()))
                        || (dst->is_bool() && r->is_scalar()))) {
                    best_conv = m;
                }
            }
            if (best_conv != nullptr) {
                ensure_lazy_defined(best_conv);
                type_t* ret_ty = best_conv->type->fn.ret;
                expr_t* mc     = make_expr(expr_kind_t::member_call, sp,
                                           ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
                mc->mcall.base   = operand;
                mc->mcall.method = best_conv;
                if (m_tu.types.same_type(mc->type->non_ref()->unq, dst->unq, true))
                    return mc;
                return check_cast(dst->unq, mc, sp);
            }
        }

        if (dst->is_pointer() && src->is_pointer()
            && dst->pointee->is_record() && src->pointee->is_record()) {
            record_decl_t* drec = dst->pointee->record;
            record_decl_t* srec = src->pointee->record;
            if (drec != srec) {
                if (m_tu.types.find_base_path(srec, drec).found)
                    return make_derived_to_base(operand, srec, drec, sp);
                base_path_t bp = m_tu.types.find_base_path(drec, srec);
                if (bp.found && !bp.is_virtual && !bp.ambiguous) {
                    expr_t* b2d             = make_expr(expr_kind_t::base_to_derived, sp, dst->unq);
                    b2d->base_conv.operand  = operand;
                    b2d->base_conv.from_cls = srec;
                    b2d->base_conv.to_cls   = drec;
                    b2d->base_conv.offset   = static_cast<i64>(bp.offset);
                    return b2d;
                }
            }
        } else if (target->is_reference() && dst->is_record() && src->is_record() && dst->record != src->record) {
            record_decl_t* drec = dst->record;
            record_decl_t* srec = src->record;
            if (m_tu.types.find_base_path(srec, drec).found) {
                expr_t* d2b = make_derived_to_base(operand, srec, drec, sp);
                if (target->is_rvalue_ref()) {
                    d2b->flags &= static_cast<u8>(~ef_lvalue);
                    d2b->flags |= ef_xvalue;
                }
                return d2b;
            }
            base_path_t bp = m_tu.types.find_base_path(drec, srec);
            if (bp.found && !bp.is_virtual && !bp.ambiguous) {
                expr_t* b2d             = make_expr(expr_kind_t::base_to_derived, sp, drec->self_type);
                b2d->base_conv.operand  = operand;
                b2d->base_conv.from_cls = srec;
                b2d->base_conv.to_cls   = drec;
                b2d->base_conv.offset   = static_cast<i64>(bp.offset);
                b2d->flags             |= target->is_lvalue_ref() ? ef_lvalue : ef_xvalue;
                return b2d;
            }
        }
    }

    if (kind == cxx_cast_kind_t::dynamic_c) {
        type_t* dst = target->non_ref();
        type_t* src = operand->type->non_ref();
        bool    ok  = (dst->is_pointer() && src->is_pointer() && src->pointee->is_record())
                   || (target->is_reference() && dst->is_record() && src->is_record());
        if (!ok) {
            error(sp, "invalid target or source type for dynamic_cast");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
    }

    return e;
}

expr_t* sema_t::check_typeid(type_t* target_ty, expr_t* operand, span_t sp) {
    // Result type is `const std::type_info&` (modeled as const void* / opaque const record ref).
    type_t* ti_ty = m_tu.types.qual_of(m_tu.types.void_ty(), qual_const);
    if (decl_t* std_ti = lookup_in_namespace(lookup_sub_namespace(m_tu.global_ns, m_interner.intern("std")),
                                             m_interner.intern("type_info"), true)) {
        if (std_ti->type != nullptr)
            ti_ty = m_tu.types.qual_of(std_ti->type, qual_const);
    }

    expr_t* e       = make_expr(expr_kind_t::typeid_ex, sp, ti_ty);
    e->flags       |= ef_lvalue;
    e->cast.operand = operand;
    e->cast.target  = target_ty != nullptr ? target_ty : (operand != nullptr ? operand->type : m_tu.types.void_ty());

    return e;
}

expr_t* sema_t::check_new(type_t*                  alloc_ty,
                          expr_t*                  arr_len,
                          expr_t*                  placement,
                          std::span<expr_t* const> args,
                          expr_t*                  init_ex,
                          bool                     is_array,
                          bool                     global_scope,
                          span_t                   sp) {
    if (alloc_ty == nullptr || alloc_ty->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    auto* nd         = m_tu.ast_arena.make<new_expr_data_t>();
    nd->alloc_ty     = alloc_ty;
    nd->array_len    = arr_len;
    nd->placement    = placement;
    nd->init_expr    = init_ex;
    nd->is_array     = is_array;
    nd->global_scope = global_scope;

    std::vector<expr_t*> full_args(args.begin(), args.end());

    if (alloc_ty->is_record() && alloc_ty->record != nullptr) {
        ensure_record_complete(alloc_ty->record, sp);
        if (alloc_ty->record->is_abstract) {
            error(sp, "cannot allocate object of abstract class type");
        } else if (!is_array || args.empty()) {
            nd->ctor = resolve_constructor(alloc_ty->record, args, sp, true);
            if (nd->ctor != nullptr) {
                type_t* fn_ty = nd->ctor->type;
                while (full_args.size() < fn_ty->fn.param_count && nd->ctor->fn.default_args != nullptr) {
                    expr_t* def = nd->ctor->fn.default_args[full_args.size()];
                    if (def == nullptr)
                        break;
                    full_args.push_back(def);
                }
                u32 conv_n = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
                for (u32 i = 0; i < conv_n; ++i)
                    full_args[i] = implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);
            }
        }
    }

    nd->arg_count = static_cast<u32>(full_args.size());
    if (!full_args.empty()) {
        nd->args = m_tu.ast_arena.alloc_array<expr_t*>(full_args.size());
        std::memcpy(nd->args, full_args.data(), full_args.size() * sizeof(expr_t*));
    }

    expr_t* e    = make_expr(expr_kind_t::new_ex, sp, m_tu.types.ptr_of(alloc_ty));
    e->new_ex    = nd;

    return e;
}

expr_t* sema_t::check_delete(expr_t* operand, bool is_array, span_t sp) {
    if (operand == nullptr || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.void_ty());

    type_t* pt = m_tu.types.decay(operand->type);
    if (!pt->is_pointer()) {
        error(sp, "cannot delete expression of non-pointer type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.void_ty());
    }

    decl_t* dtor = nullptr;
    if (pt->pointee != nullptr && pt->pointee->is_record() && pt->pointee->record != nullptr) {
        dtor = pt->pointee->record->dtor;
        if (dtor != nullptr)
            check_access(pt->pointee->record, dtor->access, sp, "~dtor");
    }

    expr_t* e            = make_expr(expr_kind_t::delete_ex, sp, m_tu.types.void_ty());
    e->op                = is_array ? 1u : 0u;
    e->bind_temp.operand = operand;
    e->bind_temp.dtor    = dtor;

    return e;
}

expr_t* sema_t::check_throw(expr_t* operand, span_t sp) {
    expr_t* e        = make_expr(expr_kind_t::throw_ex, sp, m_tu.types.void_ty());
    e->unary.operand = operand;

    return e;
}

type_t* sema_t::deduce_auto_type(type_t* pattern, const expr_t* init, span_t sp) {
    if (pattern == nullptr || init == nullptr || init->type == nullptr || init->type->is_error())
        return m_tu.types.error_ty();

    type_t* init_ty = init->type->non_ref();

    if (pattern->is_auto()) {
        // Plain `auto` decays arrays/functions and strips top-level cv; applies pattern's own cv.
        type_t* base = m_tu.types.decay(init_ty);
        return m_tu.types.qual_of(base, pattern->quals);
    }

    if (pattern->is_lvalue_ref() && pattern->pointee->is_auto()) {
        type_t* base = m_tu.types.qual_of(init_ty, pattern->pointee->quals);
        return m_tu.types.lref_of(base);
    }

    if (pattern->is_rvalue_ref() && pattern->pointee->is_auto()) {
        // Forwarding reference `auto&&`: lvalue -> T&, rvalue -> T&&.
        type_t* base = m_tu.types.qual_of(init_ty, pattern->pointee->quals);
        return init->is_lvalue() ? m_tu.types.lref_of(base) : m_tu.types.rref_of(base);
    }

    if (pattern->is_pointer() && pattern->pointee->is_auto()) {
        type_t* d = m_tu.types.decay(init_ty);
        if (!d->is_pointer()) {
            error(sp, "cannot deduce 'auto*' from non-pointer initializer");
            return m_tu.types.error_ty();
        }
        type_t* pt = m_tu.types.qual_of(d->pointee, pattern->pointee->quals);
        return m_tu.types.qual_of(m_tu.types.ptr_of(pt), pattern->quals);
    }

    return pattern;
}

} // namespace xf
