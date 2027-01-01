#include "xf/front/sema.hh"
#include "xf/front/sema_snapshot.hh"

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
    bool        is_ref_bind   = false;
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
    if (rec == nullptr || sema == nullptr)
        return nullptr;
    rec = sema->types().resolve_record(const_cast<record_decl_t*>(rec));
    if (rec == nullptr || rec->name == sym_invalid
        || rec->tmpl_info == nullptr || rec->tmpl_info->arg_count != 1u) {
        return nullptr;
    }
    if (sema->interner().view(rec->name) != "initializer_list")
        return nullptr;
    const template_arg_t& a0 = rec->tmpl_info->args[0];
    return a0.kind == tmpl_arg_kind_t::type_arg ? a0.type : nullptr;
}

conv_seq_t rank_conversion(const type_system_t& ts, type_t* param_ty, const expr_t* arg,
                           bool allow_user_conv = true, sema_t* sema = nullptr, u32 depth = 0u) {
    conv_seq_t res;
    if (depth > 8u || param_ty == nullptr || arg == nullptr || arg->type == nullptr)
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
                res.is_ref_bind   = true;
                res.non_const_ref = !ref_t->is_const();
                return res;
            }
            // Array-element cv qualification conversion: `T (&)[N]` -> `const T (&)[N]` (e.g. `std::span<T* const>`).
            if (ref_t->is_array() && src_t->is_array()
                && ((ref_t->flags & tyf_incomplete_array) != 0 || ref_t->arr.count == src_t->arr.count)
                && (src_t->arr.elem->quals & ~ref_t->arr.elem->quals) == 0u
                && ts.same_type(ref_t->arr.elem, src_t->arr.elem, true)) {
                res.rank          = (ref_t->arr.elem->quals == src_t->arr.elem->quals) ? conv_rank_t::exact : conv_rank_t::qual;
                res.is_ref_bind   = true;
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
                    res.is_ref_bind   = true;
                    res.non_const_ref = !ref_t->is_const();
                    return res;
                }
            }
            if (ref_t->is_const()) {
                // const T& can bind to temporary converted from arg.
                conv_seq_t sub = rank_conversion(ts, ref_t->unq, arg, allow_user_conv, sema);
                if (sub.viable()) {
                    res             = sub;
                    res.is_ref_bind = true;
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
                res.rank        = worst;
                res.is_ref_bind = true;
                res.rref_bind   = true;
                return res;
            }
            return res;
        }
        if (!ref_t->is_const() && src_t->is_const())
            return res;
        if (ts.same_type(ref_t, src_t, true)) {
            res.rank        = (ref_t->quals == src_t->quals) ? conv_rank_t::exact : conv_rank_t::qual;
            res.qual_diff   = added_qual_count(ref_t->quals, src_t->quals);
            res.is_ref_bind = true;
            res.rref_bind   = true;
            return res;
        }
        if (ref_t->is_record() && src_t->is_record()) {
            base_path_t bp = ts.find_base_path(src_t->record, ref_t->record);
            bool can_access = bp.accessible
                           || (sema != nullptr && sema->current_class() != nullptr
                               && (sema->current_class() == src_t->record
                                   || ts.is_derived_from(sema->current_class(), src_t->record)));
            if (bp.found && !bp.ambiguous && can_access) {
                res.rank        = conv_rank_t::std_conv;
                res.base_dist   = static_cast<u16>(std::min<u32>(bp.depth, 199u));
                res.qual_diff   = added_qual_count(ref_t->quals, src_t->quals);
                res.is_ref_bind = true;
                res.rref_bind   = true;
                return res;
            }
        }
        conv_seq_t sub = rank_conversion(ts, ref_t->unq, arg, allow_user_conv, sema);
        if (sub.viable()) {
            sub.is_ref_bind = true;
            sub.rref_bind   = true;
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
                conv_seq_t sub = rank_conversion(ts, elem_ty, arg->init_list.items[i], true, sema, depth + 1u);
                if (!sub.viable()) {
                    all_ok = false;
                    break;
                }
                if (sub.rank > worst)
                    worst = sub.rank;
            }
            if (all_ok) {
                // ISO C++ [over.ics.rank]/3.1: list-initialization of `std::initializer_list<E>` beats
                // converting `{...}` to a class type via a user-defined `initializer_list` constructor!
                res.rank = (worst == conv_rank_t::user_conv) ? conv_rank_t::std_conv : worst;
            }
            return res;
        }
        // Aggregate braced-init-list `{e0, e1, ...}` -> `StructType` (e.g. `vec.push_back({a, b, c})`).
        record_decl_t* prec = sema != nullptr ? sema->ensure_record_complete(pt->record) : ts.resolve_record(pt->record);
        if (!prec->has_user_ctor && arg->aux <= prec->field_count) {
            bool all_ok = true;
            for (u32 i = 0; i < arg->aux; ++i) {
                const expr_t* item = arg->init_list.items[i];
                if (item != nullptr && item->kind == expr_kind_t::designated_init)
                    continue;
                conv_seq_t sub = rank_conversion(ts, prec->fields[i].type, item, allow_user_conv, sema, depth + 1u);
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
        if (allow_user_conv && prec->has_user_ctor && sema != nullptr) {
            std::vector<decl_t*> ctors;
            for (u32 i = 0; i < prec->method_count; ++i) {
                decl_t* m = prec->methods[i];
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
                        conv_seq_t sub = rank_conversion(ts, p0, arg, false, sema, depth + 1u);
                        if (sub.viable()) {
                            res.rank = conv_rank_t::user_conv;
                            return res;
                        }
                    }
                }
            }
            std::span<expr_t* const> items(arg->init_list.items, arg->aux);
            if (sema->active_parser() != nullptr && prec->member_template_count > 0u) {
                for (u32 mi = 0; mi < prec->member_template_count; ++mi) {
                    template_decl_t* mt = prec->member_templates[mi];
                    if (mt == nullptr || !mt->is_ctor)
                        continue;
                    std::vector<decl_t*> insts;
                    sema->active_parser()->resolve_func_template_call(
                        mt, {}, items, prec, prec->self_type, false, arg->span, &insts, {}, true);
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
            // ISO C++ [conv.qual]: multi-level qualification conversion across pointer/array levels
            // (e.g. `int** -> const int* const*`, `T* (*)[] -> const T* const (*)[]` for `std::span`!).
            {
                const type_t* s_cur         = st->pointee;
                const type_t* d_cur         = pt->pointee;
                bool          all_prev_const = true;
                bool          qual_ok       = true;
                u16           qdiff         = 0u;
                while (s_cur != nullptr && d_cur != nullptr) {
                    u8 sq = s_cur->quals;
                    u8 dq = d_cur->quals;
                    if ((sq & ~dq) != 0u) {
                        qual_ok = false;
                        break;
                    }
                    if (dq != sq) {
                        if (!all_prev_const) {
                            qual_ok = false;
                            break;
                        }
                        qdiff = static_cast<u16>(qdiff + added_qual_count(dq, sq));
                    }
                    if (ts.same_type(s_cur, d_cur, true))
                        break;
                    if (s_cur->is_pointer() && d_cur->is_pointer()) {
                        if ((dq & qual_const) == 0u)
                            all_prev_const = false;
                        s_cur = s_cur->pointee;
                        d_cur = d_cur->pointee;
                    } else if (s_cur->is_array() && d_cur->is_array()
                               && ((d_cur->flags & tyf_incomplete_array) != 0
                                   || ((s_cur->flags & tyf_incomplete_array) == 0
                                       && s_cur->arr.count == d_cur->arr.count))) {
                        s_cur = s_cur->arr.elem;
                        d_cur = d_cur->arr.elem;
                    } else {
                        qual_ok = false;
                        break;
                    }
                }
                if (qual_ok && s_cur != nullptr && d_cur != nullptr && ts.same_type(s_cur, d_cur, true)) {
                    res.rank      = conv_rank_t::qual;
                    res.qual_diff = qdiff > 0u ? qdiff : 1u;
                    return res;
                }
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
                bool can_access = bp.accessible
                               || (sema != nullptr && sema->current_class() != nullptr
                                   && (sema->current_class() == st->pointee->record
                                       || ts.is_derived_from(sema->current_class(), st->pointee->record)));
                if (bp.found && !bp.ambiguous && can_access) {
                    res.rank      = conv_rank_t::std_conv;
                    res.base_dist = static_cast<u16>(std::min<u32>(bp.depth, 199u));
                    res.qual_diff = added_qual_count(pt->pointee->quals, st->pointee->quals);
                    return res;
                }
            }
        }
        if (!(allow_user_conv && st->is_record()))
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
        if (!(allow_user_conv && st->is_record()))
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
        bool can_access = bp.accessible
                       || (sema != nullptr && sema->current_class() != nullptr
                           && (sema->current_class() == st->record
                               || ts.is_derived_from(sema->current_class(), st->record)));
        if (bp.found && !bp.ambiguous && can_access) {
            res.rank      = conv_rank_t::std_conv;
            res.base_dist = static_cast<u16>(std::min<u32>(bp.depth, 199u));
            return res;
        }
    }

    // User-defined converting constructor or conversion operator (at most one per ICS!).
    if (allow_user_conv && pt->is_record() && pt->record != nullptr) {
        record_decl_t* prec = sema != nullptr ? sema->ensure_record_complete(pt->record) : ts.resolve_record(pt->record);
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
        for (u32 i = 0; i < prec->method_count; ++i) {
            decl_t* m = prec->methods[i];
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
        static thread_local u32 s_ctor_tmpl_conv_depth = 0u;
        if (sema != nullptr && sema->active_parser() != nullptr && prec->member_template_count > 0u
            && s_ctor_tmpl_conv_depth < 8u && sema->inst_depth() < 64u) {
            struct depth_guard_t {
                u32& d;
                explicit depth_guard_t(u32& x) : d(x) { ++d; }
                ~depth_guard_t() { --d; }
            } dg{s_ctor_tmpl_conv_depth};
            expr_t* a1[1] = {const_cast<expr_t*>(arg)};
            for (u32 mi = 0; mi < prec->member_template_count; ++mi) {
                template_decl_t* mt = prec->member_templates[mi];
                if (mt == nullptr || !mt->is_ctor)
                    continue;
                std::vector<decl_t*> insts;
                sema->active_parser()->resolve_func_template_call(mt, {}, a1, prec, prec->self_type, false, arg->span, &insts, {}, true);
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
        record_decl_t* srec = sema != nullptr ? sema->ensure_record_complete(st->record) : ts.resolve_record(st->record);
        u16 best_scs = 1000u;
        auto check_conv_rec = [&](auto&& self, record_decl_t* r) -> void {
            if (r == nullptr || best_scs == 0u)
                return;
            for (u32 i = 0; i < r->method_count; ++i) {
                decl_t* m = r->methods[i];
                if ((m->cxx_flags & df_conv_op) != 0 && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0
                    && m->type != nullptr && m->type->is_func() && m->type->fn.ret != nullptr) {
                    type_t* mr = m->type->fn.ret->non_ref()->unq;
                    if (ts.same_type(mr, pt, true)) {
                        best_scs = 0u;
                        return;
                    }
                    if (pt->is_pointer() && mr->is_pointer()
                        && (mr->pointee->quals & ~pt->pointee->quals) == 0u
                        && (ts.same_type(mr->pointee, pt->pointee, true) || pt->is_void_ptr()
                            || (pt->pointee->is_record() && mr->pointee->is_record()
                                && ts.find_base_path(mr->pointee->record, pt->pointee->record).found))) {
                        u16 sc = ts.same_type(mr->pointee, pt->pointee, true) ? 1u : 2u;
                        if (sc < best_scs)
                            best_scs = sc;
                    }
                    if (pt->is_arithmetic() && (mr->is_arithmetic() || mr->is_enum())) {
                        u16 sc = (pt->kind == type_kind_t::int_ty && mr->is_integer()
                                  && mr->integer_rank() < pt->integer_rank())
                                     ? 1u
                                     : 2u;
                        if (sc < best_scs)
                            best_scs = sc;
                    }
                }
            }
            for (u32 bi = 0; bi < r->base_count && best_scs > 0u; ++bi) {
                if (r->bases[bi].base != nullptr)
                    self(self, r->bases[bi].base);
            }
        };
        check_conv_rec(check_conv_rec, srec);
        if (best_scs < 1000u) {
            res.rank      = conv_rank_t::user_conv;
            res.base_dist = best_scs;
            return res;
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
    // ISO C++ [over.ics.rank]/3.2.3: reference-binding tie-breakers apply ONLY when BOTH
    // sequences are reference bindings (a by-value `T` and a reference `T&&` / `const T&` tie!).
    if (a.is_ref_bind && b.is_ref_bind) {
        if (a.non_const_ref != b.non_const_ref)
            return a.non_const_ref ? -1 : 1;
        if (a.rref_bind != b.rref_bind)
            return a.rref_bind ? -1 : 1;
    }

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
    res.is_ref_bind   = true;
    res.non_const_ref = !m_const;
    res.rref_bind     = m_rref;

    return res;
}

} // namespace

bool sema_t::same_param_sig(const type_t* a, const type_t* b) const noexcept {
    if (a == b)
        return a != nullptr && a->is_func();
    if (a == nullptr || b == nullptr || !a->is_func() || !b->is_func())
        return false;
    if (a->fn.param_count != b->fn.param_count)
        return false;

    u16 qmask = static_cast<u16>(tyf_variadic | tyf_const_method | tyf_volatile_method
                                 | tyf_lref_method | tyf_rref_method);
    if ((a->flags & qmask) != (b->flags & qmask))
        return false;
    for (u32 i = 0; i < a->fn.param_count; ++i) {
        if (a->fn.params[i] != b->fn.params[i]
            && !m_tu.types.same_type(a->fn.params[i], b->fn.params[i], true)) {
            return false;
        }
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

ns_decl_t* sema_t::resolve_mutable_ns_slow(ns_decl_t* ns) const noexcept {
    auto it = m_frozen_ns_map.find(ns);
    return it != m_frozen_ns_map.end() ? it->second : ns;
}

void sema_t::capture_snapshot_state(sema_snapshot_t& snap) const {
    snap.decl_seq           = m_decl_seq;
    snap.known_tmpl_bits    = m_known_tmpl_bits;
    snap.known_ns_decl_bits = m_known_ns_decl_bits;
    snap.known_type_bits    = m_known_type_bits;

    snap.file_ord_decls.clear();
    snap.file_tag_decls.clear();
    for (binding_t* b = scope_head(0u); b != nullptr; b = b->prev_in_scope) {
        if (b->decl == nullptr || b->sym == sym_invalid)
            continue;
        if (b->is_tag)
            snap.file_tag_decls.emplace_back(b->sym, b->decl);
        else
            snap.file_ord_decls.emplace_back(b->sym, b->decl);
    }
    std::reverse(snap.file_ord_decls.begin(), snap.file_ord_decls.end());
    std::reverse(snap.file_tag_decls.begin(), snap.file_tag_decls.end());

    snap.decl_requires.assign(m_decl_requires.begin(), m_decl_requires.end());
    snap.friend_tmpl_funcs.assign(m_friend_tmpl_funcs.begin(), m_friend_tmpl_funcs.end());
    snap.using_field_access.assign(m_using_field_access.begin(), m_using_field_access.end());
    snap.scoped_anon_next.assign(m_scoped_anon_next.begin(), m_scoped_anon_next.end());
    snap.pending_lazy_methods = m_pending_lazy_methods;
    snap.pending_func_tmpls   = m_pending_func_tmpls;
    snap.extern_tmpl_records.assign(m_tu.extern_tmpl_records.begin(), m_tu.extern_tmpl_records.end());
    snap.extern_tmpl_funcs.assign(m_tu.extern_tmpl_funcs.begin(), m_tu.extern_tmpl_funcs.end());
    snap.extern_tmpl_decls = m_tu.extern_tmpl_decls;

    snap.saved_inst_cache.clear();
    for (std::size_t i = 0u; i < m_inst_cache.size(); ++i) {
        if (m_inst_cache[i].tmpl != nullptr && m_inst_cache[i].inst_ent != nullptr)
            snap.saved_inst_cache.emplace_back(static_cast<u32>(i), m_inst_cache[i]);
    }
    snap.saved_concept_cache.clear();
    for (std::size_t i = 0u; i < m_concept_cache.size(); ++i) {
        if (m_concept_cache[i].concept_d != nullptr)
            snap.saved_concept_cache.emplace_back(static_cast<u32>(i), m_concept_cache[i]);
    }
}

void sema_t::mount_snapshot(const sema_snapshot_t& snap) {
    if (!snap.valid || snap.tu == nullptr)
        return;

    bump_persist_epoch();
    m_tu.types.mount_frozen_types(snap.tu->types);
    m_tu.decls          = snap.tu->decls;
    m_tu.records        = snap.tu->records;
    m_decl_seq          = snap.decl_seq;
    m_known_tmpl_bits   = snap.known_tmpl_bits;
    m_known_ns_decl_bits = snap.known_ns_decl_bits;
    m_known_type_bits   = snap.known_type_bits;

    // Shallow-clone namespace shells with `frozen_base` pointing to read-only snapshot namespaces.
    m_frozen_ns_map.clear();
    m_frozen_ns_map.reserve(snap.all_namespaces.size() * 2u + 8u);
    for (const ns_decl_t* orig : snap.all_namespaces) {
        auto* clone        = m_tu.sema_arena.make<ns_decl_t>();
        clone->name        = orig->name;
        clone->is_inline   = orig->is_inline;
        clone->is_anonymous = orig->is_anonymous;
        clone->span        = orig->span;
        clone->frozen_base = orig;
        m_frozen_ns_map.emplace(orig, clone);
    }
    for (const ns_decl_t* orig : snap.all_namespaces) {
        ns_decl_t* clone = m_frozen_ns_map[orig];
        if (orig->parent != nullptr)
            clone->parent = resolve_mutable_ns(orig->parent);
        if (orig->using_ns_count > 0u) {
            clone->using_ns_cap   = orig->using_ns_count;
            clone->using_ns_count = orig->using_ns_count;
            clone->using_ns       = m_tu.sema_arena.alloc_array<ns_decl_t*>(orig->using_ns_count);
            for (u32 i = 0u; i < orig->using_ns_count; ++i)
                clone->using_ns[i] = resolve_mutable_ns(orig->using_ns[i]);
        }
    }
    m_tu.global_ns = resolve_mutable_ns(snap.tu->global_ns);
    m_current_ns   = m_tu.global_ns;

    // Replay file-scope (depth 0) ordinary and tag bindings.
    auto replay_bind = [&](sym_id_t sym, decl_t* d, bool is_tag) {
        ensure_sym_slot(sym);
        auto* b          = alloc_binding();
        b->sym           = sym;
        b->depth         = 0u;
        b->is_tag        = is_tag;
        b->decl          = d;
        binding_t*& head = is_tag ? m_tag_head[sym] : m_ord_head[sym];
        b->prev_sym      = head;
        b->prev_in_scope = scope_head(0u);
        head             = b;
        scope_head(0u)   = b;
    };
    for (const auto& [sym, d] : snap.file_ord_decls)
        replay_bind(sym, d, false);
    for (const auto& [sym, d] : snap.file_tag_decls)
        replay_bind(sym, d, true);

    for (const auto& [d, req] : snap.decl_requires)
        m_decl_requires.emplace(d, req);
    for (const auto& [r, vec] : snap.friend_tmpl_funcs) {
        auto& dst = m_friend_tmpl_funcs[r];
        dst.reserve(vec.size());
        for (const auto& [fnm, fns] : vec)
            dst.emplace_back(fnm, resolve_mutable_ns(fns));
    }
    for (const auto& [r, vec] : snap.using_field_access)
        m_using_field_access.emplace(r, vec);
    for (const auto& [k, v] : snap.scoped_anon_next)
        m_scoped_anon_next.emplace(k, v);

    m_pending_lazy_methods = snap.pending_lazy_methods;
    m_pending_func_tmpls   = snap.pending_func_tmpls;
    for (const record_decl_t* er : snap.extern_tmpl_records)
        m_tu.extern_tmpl_records.insert(er);
    for (const decl_t* ef : snap.extern_tmpl_funcs)
        m_tu.extern_tmpl_funcs.insert(ef);
    if (!snap.extern_tmpl_decls.empty()) {
        m_tu.extern_tmpl_decls.reserve(snap.extern_tmpl_decls.size());
        for (tu_t::extern_tmpl_decl_t ed : snap.extern_tmpl_decls) {
            ed.ns = resolve_mutable_ns(ed.ns);
            m_tu.extern_tmpl_decls.push_back(ed);
        }
    }
    if (!snap.saved_inst_cache.empty()) {
        if (m_inst_cache.empty())
            m_inst_cache.resize(inst_cache_size);
        for (const auto& [slot, ent] : snap.saved_inst_cache) {
            if (slot < m_inst_cache.size())
                m_inst_cache[slot] = ent;
        }
    }
    if (!snap.saved_concept_cache.empty()) {
        if (m_concept_cache.empty())
            m_concept_cache.resize(concept_cache_size);
        for (const auto& [slot, ent] : snap.saved_concept_cache) {
            if (slot < m_concept_cache.size())
                m_concept_cache[slot] = ent;
        }
    }
    m_mounted_snap         = &snap;
    m_snapshot_mounted     = true;
    m_tu.has_snapshot      = true;
}

ns_decl_t* sema_t::enter_namespace(sym_id_t name, bool is_inline, bool is_anonymous, span_t sp) {
    ns_decl_t* parent = resolve_mutable_ns(m_current_ns != nullptr ? m_current_ns : m_tu.global_ns);

    // Reopen existing namespace with same name (or existing anonymous namespace in same parent).
    if (is_anonymous) {
        for (ns_member_t* m = parent->members; m != nullptr; m = m->next) {
            if (m->sub_ns != nullptr && m->sub_ns->is_anonymous) {
                m_current_ns = resolve_mutable_ns(m->sub_ns);
                return m_current_ns;
            }
        }
        if (parent->frozen_base != nullptr) {
            for (ns_member_t* m = parent->frozen_base->members; m != nullptr; m = m->next) {
                if (m->sub_ns != nullptr && m->sub_ns->is_anonymous) {
                    m_current_ns = resolve_mutable_ns(m->sub_ns);
                    return m_current_ns;
                }
            }
        }
    } else if (name != sym_invalid) {
        // ISO C++ [namespace.def]/2: reopening a namespace only matches a direct member of `parent`,
        // never a namespace made visible via a `using-directive` (e.g. `using namespace ast;` + `namespace detail`).
        if (const ns_hash_slot_t* sl = ns_hash_find(parent, name); sl != nullptr && sl->sub_ns != nullptr) {
            m_current_ns = resolve_mutable_ns(sl->sub_ns);
            return m_current_ns;
        }
        if (parent->frozen_base != nullptr) {
            if (const ns_hash_slot_t* sl = ns_hash_find(parent->frozen_base, name);
                sl != nullptr && sl->sub_ns != nullptr) {
                m_current_ns = resolve_mutable_ns(sl->sub_ns);
                return m_current_ns;
            }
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

void sema_t::bind_reopened_ns_members(ns_decl_t* ns) {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr)
        return;

    auto bind_one = [&](sym_id_t sym, decl_t* d, bool is_tag) {
        if (sym == sym_invalid || d == nullptr)
            return;
        ensure_sym_slot(sym);
        auto* b          = alloc_binding();
        b->sym           = sym;
        b->depth         = m_depth;
        b->is_tag        = is_tag;
        b->decl          = d;
        binding_t*& head = is_tag ? m_tag_head[sym] : m_ord_head[sym];
        b->prev_sym      = head;
        b->prev_in_scope = scope_head(m_depth);
        m_undo.save(head);
        m_undo.save(scope_head(m_depth));
        head                = b;
        scope_head(m_depth) = b;
    };

    auto scan_slots = [&](const ns_decl_t* src) {
        if (src == nullptr || src->hash_slots == nullptr)
            return;
        for (u32 i = 0u; i < src->hash_cap; ++i) {
            const ns_hash_slot_t& sl = src->hash_slots[i];
            if (sl.name == sym_invalid)
                continue;
            if (sl.tag != nullptr && lookup_tag_current(sl.name) == nullptr)
                bind_one(sl.name, sl.tag, true);
            if (sl.decl != nullptr && sl.decl != sl.tag
                && sl.decl->kind != decl_kind_t::record_decl && sl.decl->kind != decl_kind_t::enum_decl
                && lookup_ordinary_current(sl.name) == nullptr) {
                bind_one(sl.name, sl.decl, false);
            }
        }
    };

    // Walk live overlay hash slots first so newer definitions shadow any frozen forward declarations.
    scan_slots(ns);
    if (ns->frozen_base != nullptr)
        scan_slots(ns->frozen_base);
}

void sema_t::leave_namespace() noexcept {
    if (m_current_ns != nullptr && m_current_ns->parent != nullptr)
        m_current_ns = m_current_ns->parent;
}

void sema_t::add_ns_alias(ns_decl_t* ns, sym_id_t alias, ns_decl_t* target) {
    ns     = resolve_mutable_ns(ns);
    target = resolve_mutable_ns(target);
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

bool sema_t::is_func_defined(const decl_t* d) const noexcept {
    if (d == nullptr || d->kind != decl_kind_t::func_decl)
        return false;
    if (m_tu.fn_body(d) != nullptr)
        return true;
    const u32 fl = m_tu.fn_cxx_flags(d);
    return (fl & (df_is_defined | df_in_class_defined | df_defaulted | df_deleted)) != 0u;
}

bool sema_t::register_friend_func(ns_decl_t* ns, decl_t* fn, bool is_def) {
    if (fn == nullptr || fn->name == sym_invalid)
        return false;
    ns = resolve_mutable_ns(ns);
    decl_t* cur = lookup_in_namespace(ns, fn->name, false);
    if (is_def && cur != nullptr && cur->kind == decl_kind_t::func_decl
        && fn->type != nullptr && fn->type->is_func()) {
        for (const decl_t* cand = cur; cand != nullptr; cand = cand->next_overload) {
            if (cand == fn || cand->kind != decl_kind_t::func_decl
                || cand->type == nullptr || !cand->type->is_func()) {
                continue;
            }
            if (cand->type->fn.param_count == fn->type->fn.param_count
                && same_param_sig(cand->type, fn->type) && is_func_defined(cand)) {
                error(fn->span, "redefinition of function '" + std::string(m_interner.view(fn->name)) + "'");
                return false;
            }
        }
    }
    if (cur == nullptr || cur->kind == decl_kind_t::func_decl)
        add_ns_member(ns, fn->name, fn);
    return true;
}

void sema_t::add_ns_member(ns_decl_t* ns, sym_id_t name, decl_t* d) {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid || d == nullptr)
        return;

    mark_ns_decl_name(name);
    bump_persist_epoch();
    if (d->kind == decl_kind_t::typedef_decl || d->kind == decl_kind_t::record_decl
        || d->kind == decl_kind_t::enum_decl) {
        mark_type_name(name);
    }

    ns_hash_slot_t* sl = ns_hash_get_or_insert(ns, name, m_tu.sema_arena);
    decl_t* existing   = sl->decl;
    if (existing == nullptr && ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* fsl = ns_hash_find(ns->frozen_base, name); fsl != nullptr)
            existing = fsl->decl;
    }
    if (d->kind == decl_kind_t::record_decl || d->kind == decl_kind_t::enum_decl) {
        sl->tag = d;
        if (existing == nullptr || existing->kind == decl_kind_t::record_decl
            || existing->kind == decl_kind_t::enum_decl) {
            sl->decl = d;
        }
        auto* mem   = m_tu.sema_arena.make<ns_member_t>();
        mem->name   = name;
        mem->decl   = d;
        mem->next   = ns->members;
        ns->members = mem;
        return;
    }
    if (existing != nullptr) {
        if (existing == d)
            return;
        if (existing->kind == decl_kind_t::func_decl && d->kind == decl_kind_t::func_decl) {
            // Check both directions to guarantee `next_overload` remains strictly acyclic!
            for (const decl_t* c = existing; c != nullptr; c = c->next_overload) {
                if (c == d)
                    return;
            }
            bool    shares_node = false;
            decl_t* tail        = d;
            for (decl_t* c = d; c != nullptr; c = c->next_overload) {
                for (const decl_t* s = existing; s != nullptr; s = s->next_overload) {
                    if (c == s) {
                        shares_node = true;
                        break;
                    }
                }
                if (shares_node)
                    break;
                tail = c;
            }
            if (!shares_node) {
                if ((tail->flags & decl_flag_frozen) != 0) {
                    // Try appending `d` onto `existing`'s tail if `existing` has a mutable tail.
                    decl_t* ex_tail = existing;
                    while (ex_tail->next_overload != nullptr)
                        ex_tail = ex_tail->next_overload;
                    if ((ex_tail->flags & decl_flag_frozen) == 0) {
                        ex_tail->next_overload = d;
                        sl->decl               = existing;
                        return;
                    }
                    // Both chains end in frozen nodes (e.g. `using ::ceil;` into a frozen namespace
                    // overload set): clone `d`'s chain into mutable nodes and link to `existing`.
                    decl_t* chead = nullptr;
                    decl_t* cprev = nullptr;
                    for (decl_t* c = d; c != nullptr; c = c->next_overload) {
                        auto* copy          = m_tu.sema_arena.make<decl_t>(*c);
                        copy->flags        &= static_cast<u8>(~decl_flag_frozen);
                        copy->next_overload = nullptr;
                        if (chead == nullptr)
                            chead = copy;
                        else
                            cprev->next_overload = copy;
                        cprev = copy;
                    }
                    if (cprev != nullptr)
                        cprev->next_overload = existing;
                    sl->decl = chead != nullptr ? chead : existing;
                    return;
                }
                tail->next_overload = existing;
            }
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
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid || t == nullptr)
        return;

    mark_template_name(name);
    bump_persist_epoch();

    ns_hash_slot_t*  sl       = ns_hash_get_or_insert(ns, name, m_tu.sema_arena);
    template_decl_t* existing = sl->tmpl;
    if (existing == nullptr && ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* fsl = ns_hash_find(ns->frozen_base, name); fsl != nullptr)
            existing = fsl->tmpl;
    }
    if (existing != nullptr) {
        if (existing->kind == tmpl_kind_t::func_tmpl && t->kind == tmpl_kind_t::func_tmpl) {
            for (const template_decl_t* c = existing; c != nullptr; c = c->next_overload) {
                if (c == t)
                    return;
            }
            bool             shares_node = false;
            template_decl_t* tail        = t;
            for (template_decl_t* c = t; c != nullptr; c = c->next_overload) {
                for (const template_decl_t* s = existing; s != nullptr; s = s->next_overload) {
                    if (c == s) {
                        shares_node = true;
                        break;
                    }
                }
                if (shares_node)
                    break;
                tail = c;
            }
            if (!shares_node) {
                if (tail->is_frozen) {
                    template_decl_t* ex_tail = existing;
                    while (ex_tail->next_overload != nullptr)
                        ex_tail = ex_tail->next_overload;
                    if (!ex_tail->is_frozen) {
                        ex_tail->next_overload = t;
                        sl->tmpl               = existing;
                        return;
                    }
                    trigger_snapshot_bailout();
                    return;
                }
                tail->next_overload = existing;
            }
            sl->tmpl = t;
            return;
        }
        if (existing == t)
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

    // Check if an existing template of the same name exists in current scope (or reopened namespace).
    decl_t* prev_cur = lookup_ordinary_current(tmpl->name);
    if (prev_cur == nullptr && cpp_mode() && m_current_func == nullptr && m_class_stack.empty()
        && m_current_ns != nullptr && !m_in_tmpl_bind_scope && m_depth == m_ns_scope_depth) {
        if (decl_t* nprev = lookup_in_namespace(m_current_ns, tmpl->name, false);
            nprev != nullptr && nprev->kind != decl_kind_t::record_decl
            && nprev->kind != decl_kind_t::enum_decl) {
            prev_cur = nprev;
        }
    }
    if (decl_t* prev = prev_cur) {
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
                        if (tail->is_frozen) {
                            template_decl_t* ex_tail = c->tmpl;
                            while (ex_tail->next_overload != nullptr)
                                ex_tail = ex_tail->next_overload;
                            if (!ex_tail->is_frozen) {
                                m_undo.save(ex_tail->next_overload);
                                ex_tail->next_overload = tmpl;
                                if (m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr
                                    && !m_in_tmpl_bind_scope) {
                                    add_ns_template(m_current_ns, tmpl->name, c->tmpl);
                                }
                                return tmpl;
                            }
                            trigger_snapshot_bailout();
                            return tmpl;
                        }
                        m_undo.save(tail->next_overload);
                        tail->next_overload = c->tmpl;
                    }
                    if ((c->flags & decl_flag_frozen) != 0)
                        break; // Fall through to allocate a fresh mutable wrapper decl.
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

    decl_t* prev_ord = prev_cur;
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

template_decl_t* sema_t::lookup_template_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using,
                                                      const ns_decl_t* skip_ns) const noexcept {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid || ns == skip_ns)
        return nullptr;

    if (!maybe_template_name(name)) {
#ifdef XF_VERIFY_MEMO
        if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr)
            assert(sl->tmpl == nullptr && "XF_VERIFY_MEMO: missed template name in known_tmpl_bits (ns)");
        if (ns->frozen_base != nullptr) {
            if (const ns_hash_slot_t* sl = ns_hash_find(ns->frozen_base, name); sl != nullptr)
                assert(sl->tmpl == nullptr && "XF_VERIFY_MEMO: missed frozen template name in known_tmpl_bits (ns)");
        }
#endif
        return nullptr;
    }

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->tmpl != nullptr)
        return sl->tmpl;

    if (ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* sl = ns_hash_find(ns->frozen_base, name); sl != nullptr && sl->tmpl != nullptr)
            return sl->tmpl;
    }

    if (search_using) {
        for (u32 i = 0; i < ns->using_ns_count; ++i) {
            if (ns->using_ns[i] == skip_ns)
                continue;
            if (template_decl_t* found = lookup_template_in_namespace(ns->using_ns[i], name, true, skip_ns))
                return found;
        }
    }

    return nullptr;
}

void sema_t::collect_templates_in_namespace(ns_decl_t* ns, sym_id_t name,
                                            std::vector<template_decl_t*>& out) const {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid || !maybe_template_name(name))
        return;

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->tmpl != nullptr) {
        if (std::find(out.begin(), out.end(), sl->tmpl) == out.end())
            out.push_back(sl->tmpl);
    } else if (ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* fsl = ns_hash_find(ns->frozen_base, name); fsl != nullptr && fsl->tmpl != nullptr) {
            if (std::find(out.begin(), out.end(), fsl->tmpl) == out.end())
                out.push_back(fsl->tmpl);
        }
    }

    for (u32 i = 0; i < ns->using_ns_count; ++i)
        collect_templates_in_namespace(ns->using_ns[i], name, out);
}

void sema_t::collect_in_namespace(ns_decl_t* ns, sym_id_t name, std::vector<decl_t*>& out) const {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid)
        return;

    auto add_chain = [&](decl_t* head) {
        for (decl_t* c = head; c != nullptr; c = c->next_overload) {
            if (visible_in_phase1(c) && std::find(out.begin(), out.end(), c) == out.end())
                out.push_back(c);
        }
    };
    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->decl != nullptr)
        add_chain(sl->decl);
    else if (ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* fsl = ns_hash_find(ns->frozen_base, name); fsl != nullptr && fsl->decl != nullptr)
            add_chain(fsl->decl);
    }

    for (u32 i = 0; i < ns->using_ns_count; ++i)
        collect_in_namespace(ns->using_ns[i], name, out);
}

void sema_t::collect_unqualified_decls(sym_id_t name, std::vector<decl_t*>& out) const {
    if (name == sym_invalid)
        return;

    auto add_unique = [&](decl_t* d) {
        for (decl_t* c = d; c != nullptr; c = c->next_overload) {
            if (visible_in_phase1(c) && std::find(out.begin(), out.end(), c) == out.end())
                out.push_back(c);
        }
    };

    if (decl_t* d = lookup_ordinary(name))
        add_unique(d);

    if (cpp_mode()) {
        if (m_active_using_ns_count != 0u) {
            u32 lim = std::min<u32>(m_depth + 1u, static_cast<u32>(m_using_ns_scopes.size()));
            for (u32 depth = lim; depth > 0u; --depth) {
                for (ns_decl_t* uns : m_using_ns_scopes[depth - 1u])
                    collect_in_namespace(uns, name, out);
            }
        }
        for (ns_decl_t* ns = m_current_ns; ns != nullptr; ns = ns->parent)
            collect_in_namespace(ns, name, out);
    }
}

template_decl_t* sema_t::lookup_template_in_record(record_decl_t* rec, sym_id_t name) const noexcept {
    rec = m_tu.types.resolve_record(rec);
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
        if (!m_live_member_tmpls.empty()) {
            if (auto it = m_live_member_tmpls.find(rec); it != m_live_member_tmpls.end()) {
                for (template_decl_t* mt : it->second) {
                    if (mt != nullptr && !mt->is_ctor && mt->name == name)
                        return mt;
                }
            }
        }
    } else {
        u64 bh   = hash_u64(static_cast<u64>(name));
        u64 bits = (u64{1} << (bh & 63u)) | (u64{1} << ((bh >> 6) & 63u));
        if ((rec->member_bloom & bits) != bits) {
#ifdef XF_VERIFY_MEMO
            for (u32 i = 0; i < rec->member_template_count; ++i) {
                assert((rec->member_templates[i]->is_ctor || rec->member_templates[i]->name != name)
                       && "XF_VERIFY_MEMO: member_bloom false negative on member template");
            }
#endif
            return nullptr;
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
        // ISO C++ [temp.local]/1: the injected-class-name of a class template specialization
        // shadows any base-class member template with the same name (e.g. `toml::value<T>` vs `toml::node::value<T>()`).
        if ((*it)->name == name && (*it)->tmpl_info != nullptr && (*it)->tmpl_info->primary != nullptr)
            return (*it)->tmpl_info->primary;
        if (template_decl_t* mt = lookup_template_in_record(*it, name))
            return mt;
    }

    if (m_active_using_ns_count != 0u) {
        u32 lim = std::min<u32>(m_depth + 1u, static_cast<u32>(m_using_ns_scopes.size()));
        for (u32 depth = lim; depth > 0u; --depth) {
            for (ns_decl_t* uns : m_using_ns_scopes[depth - 1u]) {
                if (template_decl_t* t = lookup_template_in_namespace(uns, name, true))
                    return t;
            }
        }
    }

    const ns_decl_t* prev_ns = nullptr;
    for (ns_decl_t* ns = m_current_ns; ns != nullptr; prev_ns = ns, ns = ns->parent) {
        if (template_decl_t* t = lookup_template_in_namespace(ns, name, true, prev_ns))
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

bool sema_t::is_local_value_name(sym_id_t name) const noexcept {
    if (!cpp_mode() || name == sym_invalid || m_current_func == nullptr)
        return false;
    if (name < m_ord_head.size()) {
        for (binding_t* b = m_ord_head[name]; b != nullptr; b = b->prev_sym) {
            if (b->depth == 0u)
                break;
            for (decl_t* c = b->decl; c != nullptr; c = c->next_overload) {
                if (c->kind == decl_kind_t::typedef_decl || c->kind == decl_kind_t::template_decl)
                    return false;
                if (b->depth >= m_func_scope_depth
                    && (c->kind == decl_kind_t::var_decl || c->kind == decl_kind_t::param_decl)) {
                    return true;
                }
                if (c->kind == decl_kind_t::enum_const_decl)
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
                                    std::vector<template_decl_t*>& out_tmpls,
                                    bool                           phase1_only) const {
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

    auto add_fn_unique = [&](decl_t* fn, std::size_t dedup_end) {
        if (fn == nullptr || fn->kind != decl_kind_t::func_decl)
            return;
        if (phase1_only && !visible_in_phase1(fn))
            return;
        // Fast pass: pointer identity check (avoids O(N^2) signature comparisons when unqualified lookup
        // already inserted the exact same namespace overload chain).
        for (std::size_t i = 0u; i < dedup_end; ++i) {
            if (out_funcs[i] == fn)
                return;
        }
        // Slow pass: deduplicate `friend` declarations vs namespace-scope declarations of the same function.
        ns_decl_t* fn_ns = resolve_mutable_ns(fn->parent_ns);
        u32        fn_pc = (fn->type != nullptr && fn->type->is_func()) ? fn->type->fn.param_count : ~u32{0};
        for (std::size_t i = 0u; i < dedup_end; ++i) {
            decl_t*& e = out_funcs[i];
            if (e->name == fn->name
                && e->type != nullptr && e->type->is_func() && e->type->fn.param_count == fn_pc
                && (e->parent_ns == fn->parent_ns || resolve_mutable_ns(e->parent_ns) == fn_ns)
                && same_param_sig(e->type, fn->type)) {
                if (m_tu.fn_body(e) == nullptr && m_tu.fn_body(fn) != nullptr)
                    e = fn;
                return;
            }
        }
        out_funcs.push_back(fn);
    };

    auto add_tmpl_unique = [&](template_decl_t* t) {
        if (t == nullptr || t->kind != tmpl_kind_t::func_tmpl)
            return;
        if (phase1_only && m_phase1_max_seq != 0u
            && t->decl_seq > m_phase1_max_seq && t->decl_seq < m_phase1_inst_start) {
            return;
        }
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
            // Entries inside a single namespace's overload chain already have distinct signatures.
            std::size_t prev_end = out_funcs.size();
            for (decl_t* c = d; c != nullptr; c = c->next_overload)
                add_fn_unique(c, prev_end);
        }
        std::vector<template_decl_t*> ns_tmpls;
        collect_templates_in_namespace(ns, name, ns_tmpls);
        for (template_decl_t* th : ns_tmpls)
            add_tmpl_unique(th);
    }

    // Hidden friends declared inside associated classes!
    for (record_decl_t* cls : assoc_cls) {
        for (u32 i = 0; i < cls->friend_func_count; ++i) {
            decl_t* ff = cls->friend_funcs[i];
            if (ff != nullptr && ff->name == name)
                add_fn_unique(ff, out_funcs.size());
        }
    }
}

namespace {

constexpr std::uintptr_t k_inst_tomb_val = 1u;

template_inst_entry_t* inst_tombstone() noexcept {
    return reinterpret_cast<template_inst_entry_t*>(k_inst_tomb_val);
}

void inst_hash_insert(template_inst_entry_t**& slots,
                      u32&                     cap,
                      u32&                     count,
                      template_inst_entry_t*   head,
                      template_inst_entry_t*   ent,
                      arena_t&                 arena) {
    ++count;
    if (count < 8u)
        return;

    if (cap == 0u || (count + 1u) * 2u > cap) {
        u32                     ncap   = (cap == 0u) ? 64u : (cap < 1024u ? cap * 4u : cap * 2u);
        template_inst_entry_t** nslots = arena.alloc_zeroed_array<template_inst_entry_t*>(ncap);
        u32                     nmask  = ncap - 1u;
        for (template_inst_entry_t* e = head; e != nullptr; e = e->next) {
            u32 idx = static_cast<u32>(e->key_hash) & nmask;
            while (nslots[idx] != nullptr)
                idx = (idx + 1u) & nmask;
            nslots[idx] = e;
        }
        slots = nslots;
        cap   = ncap;
        return;
    }

    u32 mask = cap - 1u;
    u32 idx  = static_cast<u32>(ent->key_hash) & mask;
    for (;;) {
        template_inst_entry_t* cur = slots[idx];
        if (cur == nullptr || cur == inst_tombstone()) {
            slots[idx] = ent;
            return;
        }
        idx = (idx + 1u) & mask;
    }
}

void inst_hash_erase(template_inst_entry_t** slots, u32 cap, u32& count, template_inst_entry_t* ent) noexcept {
    if (count > 0u)
        --count;
    if (slots == nullptr || cap == 0u)
        return;
    u32 mask = cap - 1u;
    u32 idx  = static_cast<u32>(ent->key_hash) & mask;
    for (u32 step = 0u; step < cap; ++step) {
        template_inst_entry_t* cur = slots[idx];
        if (cur == nullptr)
            return;
        if (cur == ent) {
            slots[idx] = inst_tombstone();
            return;
        }
        idx = (idx + 1u) & mask;
    }
}

} // namespace

void sema_t::prepend_tmpl_inst(template_decl_t* t, template_inst_entry_t* ent) {
    if (t == nullptr || ent == nullptr)
        return;
    if (!t->is_frozen) {
        ent->next = t->insts;
        t->insts  = ent;
        inst_hash_insert(t->inst_hash_slots, t->inst_hash_cap, t->inst_count, t->insts, ent, m_tu.sema_arena);
    } else {
        frozen_tmpl_ext_t& ext = get_or_add_frozen_tmpl_ext(t);
        ent->next              = ext.insts;
        ext.insts              = ent;
        inst_hash_insert(ext.inst_hash_slots, ext.inst_hash_cap, ext.inst_count, ext.insts, ent, m_tu.sema_arena);
    }
}

void sema_t::pop_tmpl_inst(template_decl_t* t, template_inst_entry_t* ent) noexcept {
    if (t == nullptr || ent == nullptr)
        return;
    if (!t->is_frozen) {
        if (t->insts == ent) {
            t->insts = ent->next;
            inst_hash_erase(t->inst_hash_slots, t->inst_hash_cap, t->inst_count, ent);
        }
    } else if (frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t); ext != nullptr) {
        if (ext->insts == ent) {
            ext->insts = ent->next;
            inst_hash_erase(ext->inst_hash_slots, ext->inst_hash_cap, ext->inst_count, ent);
        }
    }
}

template_inst_entry_t* sema_t::find_tmpl_inst(const template_decl_t*          t,
                                              u64                             key,
                                              std::span<const template_arg_t> args,
                                              bool                            relax_hash,
                                              bool                            want_decl) const noexcept {
    if (t == nullptr)
        return nullptr;

    auto probe_one = [&](template_inst_entry_t* const* slots, u32 cap, template_inst_entry_t* head) noexcept
        -> template_inst_entry_t* {
        if (!relax_hash && slots != nullptr && cap != 0u) {
            u32 mask = cap - 1u;
            u32 idx  = static_cast<u32>(key) & mask;
            for (u32 step = 0u; step < cap; ++step) {
                template_inst_entry_t* e = slots[idx];
                if (e == nullptr)
                    return nullptr;
                if (e != inst_tombstone() && e->key_hash == key
                    && (want_decl ? (e->res_decl != nullptr) : (e->res_type != nullptr))
                    && same_template_args(m_tu.types, std::span<const template_arg_t>(e->args, e->arg_count), args)) {
                    return e;
                }
                idx = (idx + 1u) & mask;
            }
            return nullptr;
        }
        for (template_inst_entry_t* e = head; e != nullptr; e = e->next) {
            if ((e->key_hash == key || relax_hash)
                && (want_decl ? (e->res_decl != nullptr) : (e->res_type != nullptr))
                && same_template_args(m_tu.types, std::span<const template_arg_t>(e->args, e->arg_count), args)) {
                return e;
            }
        }
        return nullptr;
    };

    template_inst_entry_t* found = nullptr;
    if (!t->is_frozen) {
        found = probe_one(t->inst_hash_slots, t->inst_hash_cap, t->insts);
    } else {
        if (const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t); ext != nullptr)
            found = probe_one(ext->inst_hash_slots, ext->inst_hash_cap, ext->insts);
        if (found == nullptr)
            found = probe_one(t->inst_hash_slots, t->inst_hash_cap, t->insts);
    }

#ifdef XF_VERIFY_MEMO
    {
        template_inst_entry_t* slow     = nullptr;
        template_inst_entry_t* lists[2] = {tmpl_local_insts(t), tmpl_frozen_insts(t)};
        for (int li = 0; li < 2 && slow == nullptr; ++li) {
            for (template_inst_entry_t* e = lists[li]; e != nullptr; e = e->next) {
                if ((e->key_hash == key || relax_hash)
                    && (want_decl ? (e->res_decl != nullptr) : (e->res_type != nullptr))
                    && same_template_args(m_tu.types, std::span<const template_arg_t>(e->args, e->arg_count), args)) {
                    slow = e;
                    break;
                }
            }
        }
        assert(found == slow && "XF_VERIFY_MEMO: per-template inst hash table mismatch");
    }
#endif

    return found;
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
            auto check_chain     = [&](template_inst_entry_t* head) {
                for (template_inst_entry_t* e = head; e != nullptr && !found_canonical; e = e->next) {
                    if ((e->key_hash == key || m_tu.types.has_frozen_rec_defs())
                        && same_template_args(m_tu.types, std::span<const template_arg_t>(e->args, e->arg_count), args)) {
                        bool same_decl = (e->res_decl == entry.res_decl);
                        if (!same_decl && e->res_decl != nullptr && entry.res_decl != nullptr
                            && e->res_decl->kind == entry.res_decl->kind) {
                            if (e->res_decl->kind == decl_kind_t::record_decl) {
                                same_decl = (m_tu.types.resolve_record(e->res_decl->record)
                                             == m_tu.types.resolve_record(entry.res_decl->record));
                            } else if (e->res_decl->kind == decl_kind_t::enum_decl) {
                                same_decl = (m_tu.types.resolve_enum(e->res_decl->enm)
                                             == m_tu.types.resolve_enum(entry.res_decl->enm));
                            }
                        }
                        assert((e->res_type == entry.res_type
                                || m_tu.types.same_type(e->res_type, entry.res_type, false))
                               && same_decl
                               && "XF_VERIFY_MEMO: InstCache mismatch against canonical instantiation table");
                        found_canonical = true;
                    }
                }
            };
            check_chain(tmpl_local_insts(tmpl));
            if (!found_canonical)
                check_chain(tmpl_frozen_insts(tmpl));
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
    if (tmpl == nullptr || m_in_std_fast_verify)
        return;
    if (m_inst_cache.empty())
        m_inst_cache.resize(inst_cache_size);

    u64                 key   = hash_template_args(tmpl, args);
    std::size_t         slot  = static_cast<std::size_t>(key) & (inst_cache_size - 1u);
    inst_cache_entry_t& entry = m_inst_cache[slot];
    entry.key                 = key;
    entry.tmpl                = tmpl;
    entry.inst_ent            = inst_ent;
    entry.res_type            = res_ty;
    entry.res_decl            = res_decl;
}

bool sema_t::lookup_raw_inst_cache(const template_decl_t*          tmpl,
                                   std::span<const template_arg_t> supplied,
                                   type_t*&                        out_ty) const {
    if (tmpl == nullptr || m_raw_inst_cache.empty() || supplied.empty() || supplied.size() > 4u)
        return false;

    u64                           key   = hash_template_args(tmpl, supplied);
    std::size_t                   slot  = static_cast<std::size_t>(key) & (raw_inst_cache_size - 1u);
    const raw_inst_cache_entry_t& entry = m_raw_inst_cache[slot];
    if (entry.key == key && entry.tmpl == tmpl && entry.argc == supplied.size() && entry.res_type != nullptr) {
        for (u8 i = 0u; i < entry.argc; ++i) {
            const raw_arg_t&      ra = entry.args[i];
            const template_arg_t& sb = supplied[i];
            if (ra.kind != sb.kind)
                return false;
            switch (ra.kind) {
            case tmpl_arg_kind_t::type_arg:
                if (ra.type != sb.type && !m_tu.types.same_type(ra.type, sb.type, false))
                    return false;
                break;
            case tmpl_arg_kind_t::value_arg:
                if (ra.ival != sb.ival || ra.is_unsigned != sb.is_unsigned
                    || sb.ref_decl != nullptr
                    || (ra.type != sb.type && !m_tu.types.same_type(ra.type, sb.type, true))) {
                    return false;
                }
                break;
            case tmpl_arg_kind_t::template_arg:
                if (ra.tmpl != sb.tmpl)
                    return false;
                break;
            default:
                return false;
            }
        }
        out_ty = entry.res_type;
        return true;
    }

    return false;
}

void sema_t::store_raw_inst_cache(const template_decl_t*          tmpl,
                                  std::span<const template_arg_t> supplied,
                                  type_t*                         res_ty) {
    if (tmpl == nullptr || m_in_std_fast_verify
        || supplied.empty() || supplied.size() > 4u || res_ty == nullptr || res_ty->is_error()) {
        return;
    }
    for (const template_arg_t& a : supplied) {
        if (a.kind == tmpl_arg_kind_t::pack_arg || a.kind == tmpl_arg_kind_t::default_arg)
            return;
        if (a.kind == tmpl_arg_kind_t::type_arg && (a.type == nullptr || a.type->is_error()))
            return;
        if (a.kind == tmpl_arg_kind_t::value_arg && a.ref_decl != nullptr)
            return;
    }
    if (m_raw_inst_cache.empty())
        m_raw_inst_cache.resize(raw_inst_cache_size);

    u64                     key   = hash_template_args(tmpl, supplied);
    std::size_t             slot  = static_cast<std::size_t>(key) & (raw_inst_cache_size - 1u);
    raw_inst_cache_entry_t& entry = m_raw_inst_cache[slot];
    entry.key                     = key;
    entry.tmpl                    = tmpl;
    entry.res_type                = res_ty;
    entry.argc                    = static_cast<u8>(supplied.size());
    for (u8 i = 0u; i < entry.argc; ++i) {
        raw_arg_t&            ra = entry.args[i];
        const template_arg_t& sb = supplied[i];
        ra.kind                  = sb.kind;
        ra.is_unsigned           = sb.is_unsigned;
        ra.type                  = sb.type;
        if (sb.kind == tmpl_arg_kind_t::template_arg)
            ra.tmpl = sb.tmpl;
        else
            ra.ival = sb.ival;
    }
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
    if (concept_d == nullptr)
        return;

    // Never cache a concept result while any record/enum reachable from `args` is incomplete
    // (its members/destructibility/traits can change once the class or enum is completed!).
    auto has_incomplete = [](auto&& self, const type_t* ty, u32 depth) -> bool {
        if (ty == nullptr || depth >= 8u)
            return false;
        ty = ty->non_ref()->unq;
        if (ty->is_pointer())
            return self(self, ty->pointee, depth + 1u);
        if (ty->is_array())
            return self(self, ty->arr.elem, depth + 1u);
        if (ty->is_enum() && ty->enm != nullptr)
            return !ty->enm->is_complete;
        if (ty->is_record() && ty->record != nullptr) {
            if (!ty->record->is_complete)
                return true;
            if (ty->record->tmpl_info != nullptr) {
                for (u32 i = 0u; i < ty->record->tmpl_info->arg_count; ++i) {
                    const template_arg_t& ta = ty->record->tmpl_info->args[i];
                    if (ta.kind == tmpl_arg_kind_t::type_arg && self(self, ta.type, depth + 1u))
                        return true;
                }
            }
        }
        return false;
    };
    for (const template_arg_t& a : args) {
        if (a.kind == tmpl_arg_kind_t::type_arg && has_incomplete(has_incomplete, a.type, 0u))
            return;
    }

    if (m_concept_cache.empty())
        m_concept_cache.resize(concept_cache_size);
    u64                    key   = hash_template_args(concept_d, args);
    std::size_t            slot  = static_cast<std::size_t>(key) & (concept_cache_size - 1u);
    concept_cache_entry_t& entry = m_concept_cache[slot];
    entry.key                    = key;
    entry.concept_d              = concept_d;
    entry.satisfied              = sat;
}

namespace {

bool is_frozen_complete_type(const type_t* ty, u32 depth = 0u) noexcept {
    if (ty == nullptr || depth >= 8u || (ty->flags & tyf_frozen) == 0u || ty->is_error())
        return false;
    const type_t* u = ty->non_ref()->unq;
    if (u->is_pointer())
        return is_frozen_complete_type(u->pointee, depth + 1u);
    if (u->is_array())
        return is_frozen_complete_type(u->arr.elem, depth + 1u);
    if (u->is_enum() && u->enm != nullptr)
        return u->enm->is_complete;
    if (u->is_record() && u->record != nullptr) {
        if (!u->record->is_complete)
            return false;
        if (u->record->tmpl_info != nullptr) {
            for (u32 i = 0u; i < u->record->tmpl_info->arg_count; ++i) {
                const template_arg_t& ta = u->record->tmpl_info->args[i];
                if (ta.kind == tmpl_arg_kind_t::type_arg && !is_frozen_complete_type(ta.type, depth + 1u))
                    return false;
            }
        }
    }
    return true;
}

bool are_args_pure_frozen(std::span<const template_arg_t> args) noexcept {
    if (args.empty() || args.size() > 4u)
        return false;
    for (const template_arg_t& a : args) {
        switch (a.kind) {
        case tmpl_arg_kind_t::type_arg:
            if (!is_frozen_complete_type(a.type))
                return false;
            break;
        case tmpl_arg_kind_t::value_arg:
            if (a.ref_decl != nullptr)
                return false;
            if (a.type != nullptr && (a.type->flags & tyf_frozen) == 0u)
                return false;
            break;
        case tmpl_arg_kind_t::template_arg:
            if (a.tmpl == nullptr || !a.tmpl->is_frozen)
                return false;
            break;
        default:
            return false;
        }
    }
    return true;
}

bool shared_args_equal(const type_system_t&            ts,
                       const shared_tmpl_arg_t*        sa,
                       u8                              argc,
                       std::span<const template_arg_t> args) noexcept {
    if (argc != args.size())
        return false;
    for (u8 i = 0u; i < argc; ++i) {
        const shared_tmpl_arg_t& a = sa[i];
        const template_arg_t&    b = args[i];
        if (a.kind != b.kind)
            return false;
        switch (a.kind) {
        case tmpl_arg_kind_t::type_arg:
            if (a.type != b.type && !ts.same_type(a.type, b.type, false))
                return false;
            break;
        case tmpl_arg_kind_t::value_arg:
            if (a.ival != b.ival || a.is_unsigned != b.is_unsigned
                || (a.type != b.type && !ts.same_type(a.type, b.type, true))) {
                return false;
            }
            break;
        case tmpl_arg_kind_t::template_arg:
            if (a.tmpl != b.tmpl)
                return false;
            break;
        default:
            return false;
        }
    }
    return true;
}

void copy_to_shared_args(shared_tmpl_arg_t* dst, std::span<const template_arg_t> src) noexcept {
    for (std::size_t i = 0u; i < src.size(); ++i) {
        dst[i].kind        = src[i].kind;
        dst[i].is_unsigned = src[i].is_unsigned;
        dst[i].type        = src[i].type;
        if (src[i].kind == tmpl_arg_kind_t::template_arg)
            dst[i].tmpl = src[i].tmpl;
        else
            dst[i].ival = src[i].ival;
    }
}

constexpr std::size_t k_shared_shard_slots = 256u;

inline void mix_eval_h(u64& h1, u64& h2, u64 v) noexcept {
    h1 = hash_u64(h1 ^ v);
    h2 = hash_u64((h2 * 0x9e3779b97f4a7c15ULL) ^ (v + 0x517cc1b727220a95ULL));
}

inline void mix_eval_str(u64& h1, u64& h2, std::string_view sv) noexcept {
    u64 sh = hash_str(sv);
    mix_eval_h(h1, h2, sh ^ (static_cast<u64>(sv.size()) << 48));
}

bool mix_ns_chain(const ns_decl_t* ns, const interner_t& in, u64& h1, u64& h2, u32 depth = 0u) noexcept {
    if (ns == nullptr)
        return true;
    if (depth >= 12u || ns->is_anonymous)
        return false;
    if (ns->parent != nullptr && !mix_ns_chain(ns->parent, in, h1, h2, depth + 1u))
        return false;
    if (ns->name != sym_invalid)
        mix_eval_str(h1, h2, in.view(ns->name));
    return true;
}

bool mix_canonical_type(const type_t* ty, const type_system_t& ts, const interner_t& in,
                        u64& h1, u64& h2, u32 depth = 0u) noexcept;

bool mix_canonical_arg(const template_arg_t& a, const type_system_t& ts, const interner_t& in,
                       u64& h1, u64& h2, u32 depth) noexcept {
    if (depth >= 8u)
        return false;
    mix_eval_h(h1, h2, static_cast<u64>(a.kind) + 0x100u);
    switch (a.kind) {
    case tmpl_arg_kind_t::type_arg:
        return mix_canonical_type(a.type, ts, in, h1, h2, depth + 1u);
    case tmpl_arg_kind_t::value_arg:
        if (a.ref_decl != nullptr)
            return false;
        if (a.type != nullptr && !mix_canonical_type(a.type, ts, in, h1, h2, depth + 1u))
            return false;
        mix_eval_h(h1, h2, static_cast<u64>(a.ival));
        mix_eval_h(h1, h2, a.is_unsigned ? 1u : 0u);
        return true;
    case tmpl_arg_kind_t::pack_arg:
        if (a.pack_count > 6u)
            return false;
        mix_eval_h(h1, h2, a.pack_count + 0x300u);
        for (u32 i = 0u; i < a.pack_count; ++i) {
            if (!mix_canonical_arg(a.pack_items[i], ts, in, h1, h2, depth + 1u))
                return false;
        }
        return true;
    default:
        return false;
    }
}

bool mix_canonical_type(const type_t* ty, const type_system_t& ts, const interner_t& in,
                        u64& h1, u64& h2, u32 depth) noexcept {
    if (ty == nullptr || depth >= 8u || ty->is_error() || ty->is_auto())
        return false;
    u8 top_q = ty->quals;
    ty       = ts.resolve_type_unqual(ty);
    mix_eval_h(h1, h2, (static_cast<u64>(ty->kind) << 24)
                           | (static_cast<u64>(top_q) << 16)
                           | static_cast<u64>(ty->flags & ~tyf_frozen));
    if (ty->is_pointer() || ty->is_reference())
        return mix_canonical_type(ty->pointee, ts, in, h1, h2, depth + 1u);
    if (ty->is_array()) {
        if ((ty->flags & tyf_vla) != 0u)
            return false;
        mix_eval_h(h1, h2, ty->arr.count);
        return mix_canonical_type(ty->arr.elem, ts, in, h1, h2, depth + 1u);
    }
    if (ty->is_func()) {
        if (!mix_canonical_type(ty->fn.ret, ts, in, h1, h2, depth + 1u))
            return false;
        mix_eval_h(h1, h2, ty->fn.param_count);
        for (u32 i = 0u; i < ty->fn.param_count; ++i) {
            if (!mix_canonical_type(ty->fn.params[i], ts, in, h1, h2, depth + 1u))
                return false;
        }
        return true;
    }
    if (ty->is_member_ptr()) {
        if (ty->mptr.cls == nullptr)
            return false;
        if (!mix_canonical_type(ty->mptr.cls->self_type, ts, in, h1, h2, depth + 1u))
            return false;
        return mix_canonical_type(ty->mptr.member, ts, in, h1, h2, depth + 1u);
    }
    if (ty->is_enum()) {
        const enum_decl_t* e = ty->enm;
        if (e == nullptr || !e->is_complete || e->name == sym_invalid || e->parent_rec != nullptr)
            return false;
        if (!mix_ns_chain(e->parent_ns, in, h1, h2))
            return false;
        mix_eval_str(h1, h2, in.view(e->name));
        mix_eval_h(h1, h2, (e->is_scoped ? 1u : 0u) | (static_cast<u64>(e->item_count) << 8));
        if (e->underlying != nullptr && !mix_canonical_type(e->underlying, ts, in, h1, h2, depth + 1u))
            return false;
        return true;
    }
    if (ty->is_record()) {
        const record_decl_t* r = ty->record;
        if (r == nullptr || !r->is_complete || r->is_lambda || r->parent_func != nullptr
            || r->name == sym_invalid || r->anon_id != 0u) {
            return false;
        }
        if (r->parent_rec != nullptr) {
            if (!mix_canonical_type(r->parent_rec->self_type, ts, in, h1, h2, depth + 1u))
                return false;
        } else if (!mix_ns_chain(r->parent_ns, in, h1, h2)) {
            return false;
        }
        mix_eval_str(h1, h2, in.view(r->name));
        u64 rtraits = (r->is_union ? 1ULL : 0ULL)
                    | (r->is_polymorphic ? 2ULL : 0ULL)
                    | (r->is_abstract ? 4ULL : 0ULL)
                    | (r->is_empty ? 8ULL : 0ULL)
                    | (r->is_final ? 16ULL : 0ULL)
                    | (r->is_trivially_copyable ? 32ULL : 0ULL)
                    | (r->is_trivially_destructible ? 64ULL : 0ULL)
                    | (r->is_trivial ? 128ULL : 0ULL)
                    | (r->is_standard_layout ? 256ULL : 0ULL)
                    | (r->is_aggregate ? 512ULL : 0ULL)
                    | (r->has_user_ctor ? 1024ULL : 0ULL)
                    | (r->has_user_dtor ? 2048ULL : 0ULL)
                    | (static_cast<u64>(r->field_count) << 16)
                    | (static_cast<u64>(r->method_count) << 32)
                    | (static_cast<u64>(r->base_count) << 48);
        mix_eval_h(h1, h2, r->size ^ (static_cast<u64>(r->align) << 32));
        mix_eval_h(h1, h2, rtraits);
        if (r->tmpl_info != nullptr) {
            mix_eval_h(h1, h2, r->tmpl_info->arg_count + 0x700u);
            for (u32 i = 0u; i < r->tmpl_info->arg_count; ++i) {
                if (!mix_canonical_arg(r->tmpl_info->args[i], ts, in, h1, h2, depth + 1u))
                    return false;
            }
        }
        return true;
    }
    return true;
}

bool is_std_ns_chain(const ns_decl_t* ns, sym_id_t s_std) noexcept {
    for (; ns != nullptr; ns = ns->parent) {
        if (ns->name == s_std)
            return true;
    }
    return false;
}

bool build_canonical_eval_key(const sema_t&                   sema,
                              const type_system_t&            ts,
                              const interner_t&               in,
                              const template_decl_t*          tmpl,
                              std::span<const template_arg_t> args,
                              u64                             lookup_digest,
                              u64                             dialect_flags,
                              u64&                            out_h1,
                              u64&                            out_h2) noexcept {
    if (tmpl == nullptr || tmpl->parent_rec != nullptr || tmpl->name == sym_invalid
        || tmpl->tok_base == nullptr || tmpl->decl_tok_end <= tmpl->decl_tok_start
        || args.empty() || args.size() > 4u) {
        return false;
    }
    // Restrict to templates declared in `namespace std` (closed against user ADL / ODR drift)
    // and without TU-local specializations on variable templates.
    if (!is_std_ns_chain(tmpl->parent_ns, sema.parser_syms().s_std))
        return false;
    if (tmpl->kind == tmpl_kind_t::var_tmpl
        && (tmpl->specs != nullptr || sema.tmpl_local_specs(tmpl) != nullptr)) {
        return false;
    }

    u64               h1 = 0x243f6a8885a308d3ULL ^ lookup_digest;
    u64               h2 = 0x13198a2e03707344ULL ^ dialect_flags;

    u64 def_h = tmpl->odr_def_hash;
    if (def_h == 0u) {
        def_h = hash_token_spellings(0x6a09e667f3bcc908ULL,
                                     std::span<const token_t>(tmpl->tok_base + tmpl->decl_tok_start,
                                                              tmpl->decl_tok_end - tmpl->decl_tok_start),
                                     in);
        if (def_h == 0u)
            def_h = 1u;
        if (!tmpl->is_frozen)
            tmpl->odr_def_hash = def_h;
    }
    mix_eval_h(h1, h2, def_h ^ (static_cast<u64>(tmpl->kind) << 56));
    if (!mix_ns_chain(tmpl->parent_ns, in, h1, h2))
        return false;
    mix_eval_str(h1, h2, in.view(tmpl->name));
    mix_eval_h(h1, h2, static_cast<u64>(args.size()) ^ 0x428a2f98d728ae22ULL);

    for (const template_arg_t& a : args) {
        if (!mix_canonical_arg(a, ts, in, h1, h2, 0u))
            return false;
    }
    if (h1 == 0u)
        h1 = 1u;
    out_h1 = h1;
    out_h2 = h2;
    return true;
}

type_t* builtin_type_from_kind(type_system_t& ts, type_kind_t k, u8 quals) {
    type_t* base = nullptr;
    switch (k) {
    case type_kind_t::bool_ty:   base = ts.bool_ty();   break;
    case type_kind_t::char_ty:   base = ts.char_ty();   break;
    case type_kind_t::schar_ty:  base = ts.schar_ty();  break;
    case type_kind_t::uchar_ty:  base = ts.uchar_ty();  break;
    case type_kind_t::short_ty:  base = ts.short_ty();  break;
    case type_kind_t::ushort_ty: base = ts.ushort_ty(); break;
    case type_kind_t::int_ty:    base = ts.int_ty();    break;
    case type_kind_t::uint_ty:   base = ts.uint_ty();   break;
    case type_kind_t::long_ty:   base = ts.long_ty();   break;
    case type_kind_t::ulong_ty:  base = ts.ulong_ty();  break;
    case type_kind_t::llong_ty:  base = ts.llong_ty();  break;
    case type_kind_t::ullong_ty: base = ts.ullong_ty(); break;
    default:                     return nullptr;
    }
    return quals != qual_none ? ts.qual_of(base, quals) : base;
}

} // namespace

bool sema_t::lookup_shared_concept_cache(const template_decl_t*          concept_d,
                                         std::span<const template_arg_t> args,
                                         bool&                           out_sat) const {
    if (m_mounted_snap != nullptr && concept_d != nullptr && concept_d->is_frozen
        && m_frozen_spec_count == 0u && m_frozen_def_count == 0u && !m_tu.types.has_frozen_rec_defs()
        && are_args_pure_frozen(args)) {
        u64         key   = hash_template_args(concept_d, args);
        std::size_t sh_i  = static_cast<std::size_t>(key >> 16u) & (shared_tmpl_cache_t::num_shards - 1u);
        std::size_t slot  = static_cast<std::size_t>(key) & (k_shared_shard_slots - 1u);
        auto&       shard = m_mounted_snap->shared_tmpl_cache.shards[sh_i];
        std::lock_guard<std::mutex> lk(shard.mu);
        if (!shard.concepts.empty()) {
            const shared_concept_entry_t& e = shard.concepts[slot];
            if (e.key == key && e.concept_d == concept_d && shared_args_equal(m_tu.types, e.args, e.argc, args)) {
                out_sat = e.satisfied;
                m_mounted_snap->shared_tmpl_cache.concept_hits.fetch_add(1u, std::memory_order_relaxed);
                return true;
            }
        }
    }
    if (m_shared_eval_cache != nullptr) {
        u64 h1 = 0u;
        u64 h2 = 0u;
        if (build_canonical_eval_key(*this, m_tu.types, m_interner, concept_d, args,
                                     m_eval_lookup_digest, m_eval_dialect_flags, h1, h2)) {
            return m_shared_eval_cache->lookup_concept(h1, h2, out_sat);
        }
    }
    return false;
}

void sema_t::store_shared_concept_cache(const template_decl_t*          concept_d,
                                        std::span<const template_arg_t> args,
                                        bool                            sat) const {
    if (m_mounted_snap != nullptr && concept_d != nullptr && concept_d->is_frozen
        && m_frozen_spec_count == 0u && m_frozen_def_count == 0u && !m_tu.types.has_frozen_rec_defs()
        && are_args_pure_frozen(args)) {
        u64         key   = hash_template_args(concept_d, args);
        std::size_t sh_i  = static_cast<std::size_t>(key >> 16u) & (shared_tmpl_cache_t::num_shards - 1u);
        std::size_t slot  = static_cast<std::size_t>(key) & (k_shared_shard_slots - 1u);
        auto&       shard = m_mounted_snap->shared_tmpl_cache.shards[sh_i];
        std::lock_guard<std::mutex> lk(shard.mu);
        if (shard.concepts.empty())
            shard.concepts.resize(k_shared_shard_slots);
        shared_concept_entry_t& e = shard.concepts[slot];
        e.key                     = key;
        e.concept_d               = concept_d;
        e.argc                    = static_cast<u8>(args.size());
        e.satisfied               = sat;
        copy_to_shared_args(e.args, args);
    }
    if (m_shared_eval_cache != nullptr) {
        u64 h1 = 0u;
        u64 h2 = 0u;
        if (build_canonical_eval_key(*this, m_tu.types, m_interner, concept_d, args,
                                     m_eval_lookup_digest, m_eval_dialect_flags, h1, h2)) {
            m_shared_eval_cache->store_concept(h1, h2, sat);
        }
    }
}

bool sema_t::lookup_shared_var_cache(const template_decl_t*          tmpl,
                                     std::span<const template_arg_t> args,
                                     type_t*&                        out_ty,
                                     i64&                            out_ival,
                                     bool&                           out_unsigned) const {
    if (m_shared_eval_cache == nullptr)
        return false;
    u64 h1 = 0u;
    u64 h2 = 0u;
    if (!build_canonical_eval_key(*this, m_tu.types, m_interner, tmpl, args,
                                  m_eval_lookup_digest, m_eval_dialect_flags, h1, h2)) {
        return false;
    }
    shared_tmpl_eval_cache_t::var_val_t vv{};
    if (!m_shared_eval_cache->lookup_var(h1, h2, vv))
        return false;
    type_t* ty = builtin_type_from_kind(m_tu.types, vv.type_kind, vv.quals);
    if (ty == nullptr)
        return false;
    out_ty       = ty;
    out_ival     = vv.ival;
    out_unsigned = vv.is_unsigned;
    return true;
}

void sema_t::store_shared_var_cache(const template_decl_t*          tmpl,
                                    std::span<const template_arg_t> args,
                                    type_t*                         ty,
                                    i64                             ival,
                                    bool                            is_unsigned) const {
    if (m_shared_eval_cache == nullptr || ty == nullptr)
        return;
    type_kind_t tk = ty->kind;
    if (tk < type_kind_t::bool_ty || tk > type_kind_t::ullong_ty)
        return;
    u64 h1 = 0u;
    u64 h2 = 0u;
    if (!build_canonical_eval_key(*this, m_tu.types, m_interner, tmpl, args,
                                  m_eval_lookup_digest, m_eval_dialect_flags, h1, h2)) {
        return;
    }
    shared_tmpl_eval_cache_t::var_val_t vv{};
    vv.ival        = ival;
    vv.type_kind   = tk;
    vv.quals       = ty->quals;
    vv.is_unsigned = is_unsigned;
    m_shared_eval_cache->store_var(h1, h2, vv);
}

bool sema_t::lookup_shared_alias_cache(const template_decl_t*          tmpl,
                                       std::span<const template_arg_t> args,
                                       type_t*&                        out_ty) const {
    if (m_mounted_snap == nullptr || tmpl == nullptr || !tmpl->is_frozen || tmpl->kind != tmpl_kind_t::alias_tmpl
        || m_frozen_spec_count != 0u || m_frozen_def_count != 0u || m_tu.types.has_frozen_rec_defs()
        || !are_args_pure_frozen(args)) {
        return false;
    }
    u64         key   = hash_template_args(tmpl, args);
    std::size_t sh_i  = static_cast<std::size_t>(key >> 16u) & (shared_tmpl_cache_t::num_shards - 1u);
    std::size_t slot  = static_cast<std::size_t>(key) & (k_shared_shard_slots - 1u);
    auto&       shard = m_mounted_snap->shared_tmpl_cache.shards[sh_i];
    std::lock_guard<std::mutex> lk(shard.mu);
    if (shard.aliases.empty())
        return false;
    const shared_alias_entry_t& e = shard.aliases[slot];
    if (e.key == key && e.tmpl == tmpl && e.res_type != nullptr
        && shared_args_equal(m_tu.types, e.args, e.argc, args)) {
        out_ty = e.res_type;
        m_mounted_snap->shared_tmpl_cache.alias_hits.fetch_add(1u, std::memory_order_relaxed);
        return true;
    }
    return false;
}

void sema_t::store_shared_alias_cache(const template_decl_t*          tmpl,
                                      std::span<const template_arg_t> args,
                                      type_t*                         res_ty) const {
    if (m_mounted_snap == nullptr || tmpl == nullptr || !tmpl->is_frozen || tmpl->kind != tmpl_kind_t::alias_tmpl
        || res_ty == nullptr || res_ty->is_error() || (res_ty->flags & tyf_frozen) == 0u
        || m_frozen_spec_count != 0u || m_frozen_def_count != 0u || m_tu.types.has_frozen_rec_defs()
        || !are_args_pure_frozen(args)) {
        return;
    }
    u64         key   = hash_template_args(tmpl, args);
    std::size_t sh_i  = static_cast<std::size_t>(key >> 16u) & (shared_tmpl_cache_t::num_shards - 1u);
    std::size_t slot  = static_cast<std::size_t>(key) & (k_shared_shard_slots - 1u);
    auto&       shard = m_mounted_snap->shared_tmpl_cache.shards[sh_i];
    std::lock_guard<std::mutex> lk(shard.mu);
    if (shard.aliases.empty())
        shard.aliases.resize(k_shared_shard_slots);
    shared_alias_entry_t& e = shard.aliases[slot];
    e.key                   = key;
    e.tmpl                  = tmpl;
    e.res_type              = res_ty;
    e.argc                  = static_cast<u8>(args.size());
    copy_to_shared_args(e.args, args);
}

void sema_t::invalidate_overload_cache() noexcept {
    if (++m_overload_cache_gen == 0u) {
        m_overload_cache_gen = 1u;
        for (auto& e : m_overload_cache)
            e.gen = 0u;
    }
}

void sema_t::synthesize_defaulted_comparisons(record_decl_t* rec) {
    if (rec == nullptr || !rec->is_complete)
        return;

    auto synth_one = [&](decl_t* m, bool is_friend_fn) -> bool {
        if (m == nullptr || !m->is_defaulted() || m->fn.body != nullptr)
            return false;
        if (m->op_kind != cxx_op_t::eq && m->op_kind != cxx_op_t::spaceship)
            return false;
        u32 need_params = is_friend_fn ? 2u : 1u;
        if (m->fn.param_count < need_params || m->fn.params == nullptr || m->fn.params[0] == nullptr
            || (is_friend_fn && m->fn.params[1] == nullptr)) {
            return false;
        }

        decl_t* lhs_param = is_friend_fn ? m->fn.params[0] : nullptr;
        decl_t* rhs_param = is_friend_fn ? m->fn.params[1] : m->fn.params[0];
        span_t  sp        = m->span;

        std::vector<stmt_t*> stmts;
        push_class(rec);
        decl_t* prev_fn       = m_current_func;
        u32     prev_fn_depth = m_func_scope_depth;
        set_current_func(m);

        auto make_lhs_field = [&](sym_id_t fname) -> expr_t* {
            if (is_friend_fn)
                return check_member(make_decl_ref_direct(lhs_param, sp), fname, false, sp);
            return check_member(make_this_expr(sp), fname, true, sp);
        };

        if (m->op_kind == cxx_op_t::eq) {
            // Memberwise equality: `if (!(lhs.f == rhs.f)) return false; ... return true;`
            for (u32 fi = 0; fi < rec->field_count; ++fi) {
                const field_t& f = rec->fields[fi];
                if (f.name == sym_invalid)
                    continue;
                expr_t* lf  = make_lhs_field(f.name);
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
                expr_t* lf  = make_lhs_field(f.name);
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
            for (u32 k = 0; !has_eq && k < rec->friend_func_count; ++k) {
                if (rec->friend_funcs[k] != nullptr && rec->friend_funcs[k]->op_kind == cxx_op_t::eq) {
                    has_eq = true;
                    break;
                }
            }
            if (!has_eq) {
                if (is_friend_fn) {
                    type_t* ps[2] = {m->type->fn.params[0], m->type->fn.params[1]};
                    type_t* fty   = m_tu.types.func_of(m_tu.types.bool_ty(), std::span<type_t* const>(ps, 2u),
                                                       false, false, m->type->flags);
                    decl_t* eqd   = make_decl(decl_kind_t::func_decl, eq_sym, sp, fty);
                    eqd->parent_ns = rec->parent_ns;
                    eqd->storage   = sc_inline;
                    eqd->op_kind   = cxx_op_t::eq;
                    eqd->cxx_flags = df_operator | df_defaulted | df_in_class_defined
                                   | (m->is_constexpr() ? df_constexpr : df_none);
                    eqd->fn.params      = m_tu.sema_arena.alloc_array<decl_t*>(2u);
                    eqd->fn.param_count = 2u;
                    eqd->fn.params[0]   = make_decl(decl_kind_t::param_decl, m_interner.intern("__lhs"), sp, ps[0]);
                    eqd->fn.params[1]   = make_decl(decl_kind_t::param_decl, m_interner.intern("__rhs"), sp, ps[1]);

                    decl_t** nf = m_tu.sema_arena.alloc_array<decl_t*>(rec->friend_func_count + 1u);
                    if (rec->friend_func_count > 0u)
                        std::memcpy(nf, rec->friend_funcs, rec->friend_func_count * sizeof(decl_t*));
                    nf[rec->friend_func_count] = eqd;
                    rec->friend_funcs          = nf;
                    rec->friend_func_count    += 1u;
                    if (rec->parent_ns != nullptr)
                        add_ns_member(rec->parent_ns, eq_sym, eqd);
                    m_tu.decls.push_back(eqd);
                    synthesize_defaulted_comparisons(rec);
                    return true;
                }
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
                return true;
            }
        }
        return false;
    };

    for (u32 mi = 0; mi < rec->method_count; ++mi) {
        if (synth_one(rec->methods[mi], false))
            return;
    }
    for (u32 fi = 0; fi < rec->friend_func_count; ++fi) {
        if (synth_one(rec->friend_funcs[fi], true))
            return;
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
        if (m_depth >= m_using_ns_scopes.size())
            m_using_ns_scopes.resize(m_depth + 1u);
        m_using_ns_scopes[m_depth].push_back(target);
        ++m_active_using_ns_count;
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
    b->is_tmpl_dep   = m_in_tmpl_bind_scope;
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

    if (m_current_func == nullptr && m_class_stack.empty() && m_current_ns != nullptr && !m_in_tmpl_bind_scope)
        add_ns_member(m_current_ns, name, target);
}

ns_decl_t* sema_t::lookup_sub_namespace(ns_decl_t* ns, sym_id_t name) const noexcept {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid)
        return nullptr;

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->sub_ns != nullptr)
        return resolve_mutable_ns(sl->sub_ns);

    if (ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* sl = ns_hash_find(ns->frozen_base, name); sl != nullptr && sl->sub_ns != nullptr)
            return resolve_mutable_ns(sl->sub_ns);
    }

    for (u32 i = 0; i < ns->using_ns_count; ++i) {
        if (ns_decl_t* found = lookup_sub_namespace(ns->using_ns[i], name))
            return found;
    }

    return nullptr;
}

decl_t* sema_t::lookup_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using,
                                    const ns_decl_t* skip_ns) const noexcept {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid || ns == skip_ns)
        return nullptr;

    if (!maybe_ns_decl_name(name)) {
#ifdef XF_VERIFY_MEMO
        if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr)
            assert(sl->decl == nullptr && "XF_VERIFY_MEMO: missed ns decl in known_ns_decl_bits");
        if (ns->frozen_base != nullptr) {
            if (const ns_hash_slot_t* sl = ns_hash_find(ns->frozen_base, name); sl != nullptr)
                assert(sl->decl == nullptr && "XF_VERIFY_MEMO: missed frozen ns decl in known_ns_decl_bits");
        }
#endif
        return nullptr;
    }

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->decl != nullptr)
        return sl->decl;

    if (ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* sl = ns_hash_find(ns->frozen_base, name); sl != nullptr && sl->decl != nullptr)
            return sl->decl;
    }

    if (search_using) {
        for (u32 i = 0; i < ns->using_ns_count; ++i) {
            if (ns->using_ns[i] == skip_ns)
                continue;
            if (decl_t* found = lookup_in_namespace(ns->using_ns[i], name, true, skip_ns))
                return found;
        }
    }

    return nullptr;
}

decl_t* sema_t::lookup_tag_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using,
                                        const ns_decl_t* skip_ns) const noexcept {
    ns = resolve_mutable_ns(ns);
    if (ns == nullptr || name == sym_invalid || ns == skip_ns)
        return nullptr;

    if (!maybe_type_name(name) || !maybe_ns_decl_name(name))
        return nullptr;

    if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr && sl->tag != nullptr)
        return sl->tag;

    if (ns->frozen_base != nullptr) {
        if (const ns_hash_slot_t* sl = ns_hash_find(ns->frozen_base, name); sl != nullptr && sl->tag != nullptr)
            return sl->tag;
    }

    if (search_using) {
        for (u32 i = 0; i < ns->using_ns_count; ++i) {
            if (ns->using_ns[i] == skip_ns)
                continue;
            if (decl_t* found = lookup_tag_in_namespace(ns->using_ns[i], name, true, skip_ns))
                return found;
        }
    }

    return nullptr;
}

decl_t* sema_t::lookup_in_record(record_decl_t* rec, sym_id_t name) const noexcept {
    rec = m_tu.types.resolve_record(rec);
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

    if (rec->is_complete) {
        u64 h  = hash_u64(static_cast<u64>(name));
        u64 bm = (u64{1} << (h & 63u)) | (u64{1} << ((h >> 6) & 63u));
        if ((rec->member_bloom & bm) != bm) {
#ifdef XF_VERIFY_MEMO
            for (u32 i = 0; i < rec->nested_decl_count; ++i)
                assert(rec->nested_decls[i]->name != name && "XF_VERIFY_MEMO: member_bloom false negative on nested_decl");
            for (u32 i = 0; i < rec->static_member_count; ++i)
                assert(rec->static_members[i]->name != name && "XF_VERIFY_MEMO: member_bloom false negative on static_member");
            for (u32 i = 0; i < rec->method_count; ++i)
                assert(rec->methods[i]->name != name && "XF_VERIFY_MEMO: member_bloom false negative on method");
#endif
            return nullptr;
        }
    }

    for (u32 i = 0; i < rec->nested_decl_count; ++i) {
        if (rec->nested_decls[i]->name == name)
            return rec->nested_decls[i];
    }

    for (u32 i = 0; i < rec->static_member_count; ++i) {
        if (rec->static_members[i]->name == name)
            return rec->static_members[i];
    }

    if (rec->method_hash != nullptr) {
        u32 mask = rec->method_hash_mask;
        u32 pos  = static_cast<u32>(hash_u64(name)) & mask;
        for (;;) {
            u32 slot = rec->method_hash[pos];
            if (slot == 0u)
                break;
            decl_t* m = rec->methods[slot - 1u];
            if (m->name == name)
                return m;
            pos = (pos + 1u) & mask;
        }
    } else {
        for (u32 i = 0; i < rec->method_count; ++i) {
            if (rec->methods[i]->name == name)
                return rec->methods[i];
        }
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
    if (m_current_func != nullptr && name < m_ord_head.size() && m_ord_head[name] != nullptr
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

    // 2. Class-scope nested types and injected-class-names (shadow outer-namespace typedefs).
    for (auto it = m_class_stack.rbegin(); it != m_class_stack.rend(); ++it) {
        if (decl_t* nm = lookup_in_record(*it, name); nm != nullptr
            && (nm->kind == decl_kind_t::typedef_decl
                || nm->kind == decl_kind_t::record_decl
                || nm->kind == decl_kind_t::enum_decl)) {
            return nm;
        }
        if ((*it)->name == name && (*it)->self_decl != nullptr)
            return (*it)->self_decl;
    }

    binding_t* ord_b = (name < m_ord_head.size()) ? m_ord_head[name] : nullptr;
    if (ord_b != nullptr && ord_b->depth >= m_ns_scope_depth
        && ord_b->decl != nullptr && ord_b->decl->kind == decl_kind_t::typedef_decl) {
        return ord_b->decl;
    }

    binding_t* tag_b = (name < m_tag_head.size()) ? m_tag_head[name] : nullptr;
    if (tag_b != nullptr && tag_b->depth >= m_ns_scope_depth)
        return tag_b->decl;

    if (maybe_ns_decl_name(name)) {
        auto lookup_type_in_ns = [&](auto&& self, ns_decl_t* ns, const ns_decl_t* skip_ns) noexcept -> decl_t* {
            ns = resolve_mutable_ns(ns);
            if (ns == nullptr || ns == skip_ns)
                return nullptr;
            if (const ns_hash_slot_t* sl = ns_hash_find(ns, name); sl != nullptr) {
                if (sl->tag != nullptr)
                    return sl->tag;
                if (sl->decl != nullptr
                    && (sl->decl->kind == decl_kind_t::typedef_decl
                        || sl->decl->kind == decl_kind_t::record_decl
                        || sl->decl->kind == decl_kind_t::enum_decl)) {
                    return sl->decl;
                }
            }
            if (ns->frozen_base != nullptr) {
                if (const ns_hash_slot_t* sl = ns_hash_find(ns->frozen_base, name); sl != nullptr) {
                    if (sl->tag != nullptr)
                        return sl->tag;
                    if (sl->decl != nullptr
                        && (sl->decl->kind == decl_kind_t::typedef_decl
                            || sl->decl->kind == decl_kind_t::record_decl
                            || sl->decl->kind == decl_kind_t::enum_decl)) {
                        return sl->decl;
                    }
                }
            }
            for (u32 i = 0u; i < ns->using_ns_count; ++i) {
                if (ns->using_ns[i] == skip_ns)
                    continue;
                if (decl_t* found = self(self, ns->using_ns[i], skip_ns))
                    return found;
            }
            return nullptr;
        };

        if (m_active_using_ns_count != 0u) {
            u32 lim = std::min<u32>(m_depth + 1u, static_cast<u32>(m_using_ns_scopes.size()));
            for (u32 depth = lim; depth > 0u; --depth) {
                for (ns_decl_t* uns : m_using_ns_scopes[depth - 1u]) {
                    if (decl_t* d = lookup_type_in_ns(lookup_type_in_ns, uns, nullptr))
                        return d;
                }
            }
        }

        const ns_decl_t* prev_ns = nullptr;
        for (ns_decl_t* ns = m_current_ns; ns != nullptr; prev_ns = ns, ns = ns->parent) {
            if (decl_t* d = lookup_type_in_ns(lookup_type_in_ns, ns, prev_ns))
                return d;
        }
    }

    if (tag_b != nullptr && tag_b->depth < m_ns_scope_depth)
        return tag_b->decl;

    if (ord_b != nullptr && ord_b->depth < m_ns_scope_depth
        && ord_b->decl != nullptr && ord_b->decl->kind == decl_kind_t::typedef_decl) {
        return ord_b->decl;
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

bool sema_t::check_access(record_decl_t* owner, access_t acc, span_t sp, std::string_view what,
                          record_decl_t* naming_cls) {
    if (acc == access_t::pub || owner == nullptr)
        return true;

    auto matches_friend_of = [&](const record_decl_t* target, const record_decl_t* p) -> bool {
        if (target == nullptr || p == nullptr)
            return false;
        if (p == target)
            return true;
        for (u32 i = 0; i < target->friend_class_count; ++i) {
            const record_decl_t* fc = target->friend_classes[i];
            if (fc == p || (fc != nullptr && fc->name != sym_invalid && fc->name == p->name
                            && resolve_mutable_ns(fc->parent_ns) == resolve_mutable_ns(p->parent_ns))) {
                return true;
            }
        }
        for (u32 i = 0; i < target->friend_class_tmpl_count; ++i) {
            if (target->friend_class_tmpls[i] == p->name)
                return true;
        }
        return false;
    };
    auto matches_friend_class = [&](const record_decl_t* p) -> bool {
        if (matches_friend_of(owner, p))
            return true;
        // ISO C++ [class.protected]/1 + [class.friend]/2: a friend of a derived naming class
        // may access protected members of its base class through that derived class.
        if (acc == access_t::prot && naming_cls != nullptr && naming_cls != owner
            && m_tu.types.is_derived_from(naming_cls, owner)) {
            if (matches_friend_of(naming_cls, p))
                return true;
        }
        return false;
    };

    record_decl_t* cur = current_class();
    for (record_decl_t* p = cur; p != nullptr; p = p->parent_rec) {
        if (matches_friend_class(p))
            return true;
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
            if (matches_friend_class(p))
                return true;
        }
        for (u32 i = 0; i < owner->friend_func_count; ++i) {
            if (owner->friend_funcs[i] == fn
                || (owner->friend_funcs[i] != nullptr && owner->friend_funcs[i]->name == fn->name
                    && resolve_mutable_ns(owner->friend_funcs[i]->parent_ns) == resolve_mutable_ns(fn->parent_ns))) {
                return true;
            }
        }
        if (fn->tmpl_info != nullptr && fn->tmpl_info->primary != nullptr
            && fn->tmpl_info->primary->friend_of_rec == owner) {
            return true;
        }
        if (auto it = m_friend_tmpl_funcs.find(owner); it != m_friend_tmpl_funcs.end()) {
            ns_decl_t* fn_ns = resolve_mutable_ns(fn->parent_ns);
            for (const auto& [fnm, fns] : it->second) {
                if (fnm == fn->name && resolve_mutable_ns(fns) == fn_ns)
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
    clear_live_fields(rec);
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

    auto is_inherited_ctor = [](const decl_t* m) -> bool {
        return m != nullptr && m->is_ctor() && m->fn.ctor_init_count == 1u
            && m->fn.ctor_inits != nullptr && m->fn.ctor_inits[0].is_inherited;
    };
    // ISO C++17 [namespace.udecl]/15: a constructor declared directly in `rec` suppresses any
    // inherited constructor (`using Base::Base;`) with the same parameter-type-list.
    methods.erase(
        std::remove_if(methods.begin(), methods.end(), [&](const decl_t* m) {
            if (!is_inherited_ctor(m) || m->type == nullptr || !m->type->is_func())
                return false;
            for (const decl_t* other : methods) {
                if (other == m || other == nullptr || !other->is_ctor() || is_inherited_ctor(other)
                    || other->type == nullptr || !other->type->is_func()) {
                    continue;
                }
                if (other->type->fn.param_count != m->type->fn.param_count)
                    continue;
                bool same = true;
                for (u32 pi = 0u; pi < m->type->fn.param_count; ++pi) {
                    if (!m_tu.types.same_type(other->type->fn.params[pi], m->type->fn.params[pi], true)) {
                        same = false;
                        break;
                    }
                }
                if (same)
                    return true;
            }
            return false;
        }),
        methods.end());

    for (decl_t* m : methods) {
        if (m->is_ctor()) {
            rec->has_user_ctor = true;
            u32 pc             = m->type->fn.param_count;
            if (pc == 0u || (m->fn.default_args != nullptr && m->fn.default_args[0] != nullptr)) {
                if (rec->default_ctor == nullptr || (m->cxx_flags & df_constrained) != 0u)
                    rec->default_ctor = m;
            }
            // ISO C++ [class.copy.ctor]/1: a copy/move constructor may have additional defaulted parameters
            // (e.g. `sub_match(const sub_match& that, bool = true)`).
            bool is_copy_move_arity = (pc == 1u)
                                   || (pc > 1u
                                       && ((m->cxx_flags & df_has_def_p1) != 0u
                                           || (m->fn.default_args != nullptr && m->fn.default_args[1] != nullptr)));
            if (is_copy_move_arity) {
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

    // ISO C++ [dcl.fct.def.default]/2 & [except.spec]/8: apply deletedness and implicit `noexcept`
    // propagation to explicitly defaulted special members (e.g. `std::pair`'s `pair(const pair&) = default;`
    // and `pair(pair&&) = default;`) as well as implicitly declared ones!
    auto subobj_is_nothrow_copyable = [](const record_decl_t* sr) noexcept -> bool {
        if (sr == nullptr || sr->is_trivially_copyable)
            return true;
        if (sr->copy_ctor != nullptr && !sr->copy_ctor->is_deleted() && sr->copy_ctor->type != nullptr)
            return (sr->copy_ctor->type->flags & tyf_noexcept) != 0;
        return false;
    };
    auto subobj_is_nothrow_movable = [](const record_decl_t* sr) noexcept -> bool {
        if (sr == nullptr || sr->is_trivially_copyable)
            return true;
        if (sr->move_ctor != nullptr && !sr->move_ctor->is_deleted() && sr->move_ctor->type != nullptr)
            return (sr->move_ctor->type->flags & tyf_noexcept) != 0;
        if (sr->copy_ctor != nullptr && !sr->copy_ctor->is_deleted() && sr->copy_ctor->type != nullptr)
            return (sr->copy_ctor->type->flags & tyf_noexcept) != 0;
        return false;
    };
    auto mark_noexcept = [&](decl_t* m) {
        if (m == nullptr || m->type == nullptr || !m->type->is_func()
            || (m->type->flags & tyf_noexcept) != 0) {
            return;
        }
        std::span<type_t* const> ps(m->type->fn.params, m->type->fn.param_count);
        m->type = m_tu.types.func_of(m->type->fn.ret, ps,
                                     (m->type->flags & tyf_variadic) != 0, false,
                                     static_cast<u16>(m->type->flags | tyf_noexcept));
    };
    if (rec->copy_ctor != nullptr && rec->copy_ctor->is_defaulted() && !rec->copy_ctor->is_deleted()) {
        bool cdel = false;
        bool cnth = true;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_copyable(bs.base)) cdel = true;
            if (!subobj_is_nothrow_copyable(bs.base)) cnth = false;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_rvalue_ref()) {
                cdel = true;
            } else if (ft != nullptr && ft->is_record()) {
                if (!subobj_is_copyable(ft->record)) cdel = true;
                if (!subobj_is_nothrow_copyable(ft->record)) cnth = false;
            }
        }
        if (cdel) rec->copy_ctor->cxx_flags |= df_deleted;
        else if (cnth) mark_noexcept(rec->copy_ctor);
    }
    if (rec->move_ctor != nullptr && rec->move_ctor->is_defaulted() && !rec->move_ctor->is_deleted()) {
        bool mdel = false;
        bool mnth = true;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_movable(bs.base)) mdel = true;
            if (!subobj_is_nothrow_movable(bs.base)) mnth = false;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_record()) {
                if (!subobj_is_movable(ft->record)) mdel = true;
                if (!subobj_is_nothrow_movable(ft->record)) mnth = false;
            }
        }
        if (mdel) rec->move_ctor->cxx_flags |= df_deleted;
        else if (mnth) mark_noexcept(rec->move_ctor);
    }
    if (rec->copy_assign != nullptr && rec->copy_assign->is_defaulted() && !rec->copy_assign->is_deleted()) {
        bool cadel = false;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_copy_assignable(bs.base)) cadel = true;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            if (ft != nullptr && (ft->is_reference() || ft->is_const())) {
                cadel = true;
                continue;
            }
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_record() && !subobj_is_copy_assignable(ft->record))
                cadel = true;
        }
        if (cadel) rec->copy_assign->cxx_flags |= df_deleted;
    }
    if (rec->move_assign != nullptr && rec->move_assign->is_defaulted() && !rec->move_assign->is_deleted()) {
        bool madel = false;
        for (const base_spec_t& bs : bases) {
            if (!subobj_is_move_assignable(bs.base)) madel = true;
        }
        for (const field_t& f : fields) {
            type_t* ft = f.type;
            if (ft != nullptr && (ft->is_reference() || ft->is_const())) {
                madel = true;
                continue;
            }
            while (ft != nullptr && ft->is_array())
                ft = ft->arr.elem;
            if (ft != nullptr && ft->is_record() && !subobj_is_move_assignable(ft->record))
                madel = true;
        }
        if (madel) rec->move_assign->cxx_flags |= df_deleted;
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
    if (rec->method_count >= 8u && rec->method_hash == nullptr)
        m_tu.types.build_method_index(rec);
    synthesize_defaulted_comparisons(rec);
    m_tu.records.push_back(rec);
    if (rec->base_count > 0u || rec->method_count > 0u || rec->friend_func_count > 0u)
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

        auto is_better = [&](const viable_t& a, const viable_t& b) -> bool {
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

            // C++20 [over.match.best]/2.6: constrained beats unconstrained; more-constrained subsumes less-constrained.
            bool a_con = (a.fn->cxx_flags & df_constrained) != 0u;
            bool b_con = (b.fn->cxx_flags & df_constrained) != 0u;
            if (a_con && !b_con)
                return true;
            if (!a_con && b_con)
                return false;
            if (a_con && b_con) {
                auto ra = decl_requires(a.fn);
                auto rb = decl_requires(b.fn);
                if (!ra.empty() && !rb.empty()) {
                    ns_decl_t* a_ns = a.fn->parent_ns != nullptr
                                          ? a.fn->parent_ns
                                          : (a.fn->parent_rec != nullptr ? a.fn->parent_rec->parent_ns : nullptr);
                    ns_decl_t* b_ns = b.fn->parent_ns != nullptr
                                          ? b.fn->parent_ns
                                          : (b.fn->parent_rec != nullptr ? b.fn->parent_rec->parent_ns : nullptr);
                    constraint_dnf_t da = normalize_constraint(ra, *this, 0u, a_ns);
                    constraint_dnf_t db = normalize_constraint(rb, *this, 0u, b_ns);
                    bool a_sub_b = constraint_subsumes(da, db);
                    bool b_sub_a = constraint_subsumes(db, da);
                    if (a_sub_b && !b_sub_a)
                        return true;
                    if (b_sub_a && !a_sub_b)
                        return false;
                }
            }

            // ISO C++ [namespace.udecl]/15: derived-class member hides base-class member introduced
            // by a using-declaration when conversion sequences are otherwise tied.
            if (a.fn->parent_rec != nullptr && b.fn->parent_rec != nullptr
                && a.fn->parent_rec != b.fn->parent_rec) {
                if (m_tu.types.find_base_path(a.fn->parent_rec, b.fn->parent_rec).found)
                    return true;
                if (m_tu.types.find_base_path(b.fn->parent_rec, a.fn->parent_rec).found)
                    return false;
            }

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
    for (expr_t* a : args) {
        if (a != nullptr && a->kind == expr_kind_t::init_list)
            return compute();
    }
    for (decl_t* c : candidates) {
        if (c != nullptr && (c->cxx_flags & df_transient_tparam) != 0)
            return compute();
    }

    std::size_t slot = static_cast<std::size_t>(key) & (overload_cache_size - 1u);
    if (!m_overload_cache.empty()) {
        overload_cache_entry_t& entry = m_overload_cache[slot];
        if (entry.gen == m_overload_cache_gen && entry.key == key) {
            overload_res_t cached = entry.res;
#ifdef XF_VERIFY_MEMO
            overload_res_t check = compute();
            assert(check.best == cached.best && check.ambiguous == cached.ambiguous
                   && "XF_VERIFY_MEMO: OverloadCache mismatch");
#endif
            return cached;
        }
    }

    overload_res_t res = compute();
    if (m_overload_cache.empty())
        m_overload_cache.resize(overload_cache_size);
    m_overload_cache[slot].key = key;
    m_overload_cache[slot].gen = m_overload_cache_gen;
    m_overload_cache[slot].res = res;

    return res;
}

decl_t* sema_t::resolve_constructor(record_decl_t*           rec,
                                    std::span<expr_t* const> args,
                                    span_t                   sp,
                                    bool                     allow_explicit) {
    rec = m_tu.types.resolve_record(rec);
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
    std::vector<decl_t*>          cands = nt_cands;
    std::vector<std::pair<decl_t*, template_decl_t*>> tmpl_sig_map;
    if (m_active_parser != nullptr && rec->member_template_count > 0u) {
        for (u32 mi = 0; mi < rec->member_template_count; ++mi) {
            template_decl_t* mt = rec->member_templates[mi];
            if (mt == nullptr || !mt->is_ctor)
                continue;
            std::vector<decl_t*> insts;
            // Instantiate signatures ONLY during overload resolution so losing constructor templates
            // (e.g. `fmt::detail::value(const T&)` with `static_assert` when `value(const char*)` wins!)
            // never instantiate their bodies.
            m_active_parser->resolve_func_template_call(mt, {}, args, rec, rec->self_type, false, sp,
                                                        &insts, nt_cands, /*sig_only=*/true);
            for (decl_t* m : insts) {
                if (m != nullptr && (allow_explicit || (m->cxx_flags & df_explicit) == 0)
                    && !(skip_self_copy_move && is_self_copy_or_move(m))) {
                    cands.push_back(m);
                    tmpl_sig_map.push_back({m, mt});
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
    // If a template constructor signature won, now instantiate ONLY the winning constructor body!
    if (r.best != nullptr && !r.ambiguous) {
        template_decl_t* win_mt = nullptr;
        for (const auto& [sf, mt] : tmpl_sig_map) {
            if (sf == r.best) {
                win_mt = mt;
                break;
            }
        }
        if (win_mt != nullptr) {
            decl_t* real_ctor = m_active_parser->resolve_func_template_call(
                win_mt, {}, args, rec, rec->self_type, false, sp);
            if (real_ctor != nullptr) {
                if (real_ctor->parent_rec != nullptr && real_ctor->parent_rec != rec)
                    real_ctor = synthesize_inherited_ctor(rec, real_ctor, sp);
                r.best = real_ctor;
            }
        }
    }
    for (const auto& [sf, _] : tmpl_sig_map)
        recycle_transient_decl(sf);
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

decl_t* sema_t::synthesize_inherited_ctor(record_decl_t* rec, decl_t* base_ctor, span_t sp) {
    if (rec == nullptr || base_ctor == nullptr || base_ctor->parent_rec == rec)
        return base_ctor;

    auto& bucket = m_inherited_ctor_cache[rec];
    for (const auto& [bc, ic] : bucket) {
        if (bc == base_ctor)
            return ic;
    }

    record_decl_t* base_cls = base_ctor->parent_rec;
    // If `base_ctor` belongs to an indirect base (e.g. multi-level `using Base::Base;` in
    // `std::optional` / `std::variant`), chain forwarding constructors through the direct base
    // so `lower_ctor_variant` matches the direct base and runs every intermediate class's NSDMIs.
    bool is_direct_base = false;
    for (u32 bi = 0; bi < rec->base_count; ++bi) {
        if (rec->bases[bi].base == base_cls) {
            is_direct_base = true;
            break;
        }
    }
    if (!is_direct_base && base_cls != nullptr) {
        for (u32 bi = 0; bi < rec->base_count; ++bi) {
            record_decl_t* db = rec->bases[bi].base;
            if (db != nullptr && m_tu.types.find_base_path(db, base_cls).found) {
                base_ctor = synthesize_inherited_ctor(db, base_ctor, sp);
                base_cls  = db;
                break;
            }
        }
    }

    ensure_lazy_defined(base_ctor);

    decl_t*        ic       = make_decl(decl_kind_t::func_decl, rec->name, base_ctor->span, base_ctor->type);
    ic->parent_rec          = rec;
    ic->parent_ns           = rec->parent_ns;
    ic->access              = base_ctor->access;
    ic->storage             = sc_inline;
    ic->cxx_flags           = df_ctor | df_is_method | df_in_class_defined | df_is_defined | df_is_template_inst
                            | (base_ctor->cxx_flags & (df_explicit | df_constexpr | df_consteval | df_deleted | df_constrained));
    if (base_ctor->tmpl_info != nullptr) {
        auto* ti                  = m_tu.sema_arena.make<template_inst_info_t>(*base_ctor->tmpl_info);
        ti->is_ool_nested_nontmpl = false;
        ic->tmpl_info             = ti;
    }

    u32 pc             = (base_ctor->type != nullptr && base_ctor->type->is_func()) ? base_ctor->type->fn.param_count : 0u;
    ic->fn.param_count = pc;
    std::vector<expr_t*> fwd_args;
    fwd_args.reserve(pc);
    if (pc > 0u) {
        ic->fn.params = m_tu.sema_arena.alloc_array<decl_t*>(pc);
        for (u32 pi = 0u; pi < pc; ++pi) {
            type_t*  pty = base_ctor->type->fn.params[pi];
            sym_id_t pnm = (base_ctor->fn.params != nullptr && pi < base_ctor->fn.param_count
                            && base_ctor->fn.params[pi] != nullptr)
                               ? base_ctor->fn.params[pi]->name
                               : sym_invalid;
            decl_t*  pd  = make_decl(decl_kind_t::param_decl, pnm, sp, pty);
            ic->fn.params[pi] = pd;
            expr_t*  ref      = make_decl_ref_direct(pd, sp);
            if (pty != nullptr && !pty->is_lvalue_ref()
                && (pty->is_rvalue_ref() || pty->is_record())) {
                ref->flags &= ~ef_lvalue;
                ref->flags |= ef_xvalue;
            }
            fwd_args.push_back(ref);
        }
        if (base_ctor->fn.default_args != nullptr) {
            ic->fn.default_args = m_tu.sema_arena.alloc_array<expr_t*>(pc);
            std::memcpy(ic->fn.default_args, base_ctor->fn.default_args, pc * sizeof(expr_t*));
        }
    }

    expr_t* base_ce         = make_expr(expr_kind_t::construct_ex, sp, base_cls->self_type);
    base_ce->ctor.ctor      = base_ctor;
    base_ce->ctor.arg_count = static_cast<u32>(fwd_args.size());
    if (!fwd_args.empty()) {
        base_ce->ctor.args = m_tu.ast_arena.alloc_array<expr_t*>(fwd_args.size());
        std::memcpy(base_ce->ctor.args, fwd_args.data(), fwd_args.size() * sizeof(expr_t*));
    }

    ctor_init_t* ci        = m_tu.sema_arena.make<ctor_init_t>();
    ci->is_base            = true;
    ci->is_inherited       = true;
    ci->base_cls           = base_cls;
    ci->span               = sp;
    ci->init_expr          = base_ce;
    ic->fn.ctor_inits      = ci;
    ic->fn.ctor_init_count = 1u;
    ic->fn.body            = make_stmt(stmt_kind_t::compound_st, sp);

    bucket.push_back({base_ctor, ic});
    return ic;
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
        rec_ty = m_tu.types.resolve_type(rec_ty->pointee);
    } else {
        rec_ty = m_tu.types.resolve_type(rec_ty);
    }

    if (!rec_ty->is_record()) {
        // ISO C++ [expr.prim.id.dtor]: pseudo-destructor call (`p->~T()` where `T` is scalar) evaluates `p` and yields void.
        if (name != sym_invalid && !m_interner.view(name).empty() && m_interner.view(name)[0] == '~') {
            expr_t* noop       = make_expr(expr_kind_t::cast, sp, m_tu.types.void_ty());
            noop->cast.operand = base;
            noop->cast.target  = m_tu.types.void_ty();
            return noop;
        }
        error(sp, "member function call on non-class type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    record_decl_t* lookup_rec = ensure_record_complete(qual_cls != nullptr ? qual_cls : rec_ty->record, sp);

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

    check_access(r.best->parent_rec, r.best->access, sp, m_interner.view(name), lookup_rec);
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
    const bool has_ir_probe   = (m_odr_probe.contains != nullptr
                                 && (m_odr_probe.is_empty == nullptr || !m_odr_probe.is_empty(m_odr_probe.ctx)));
    const bool has_sema_probe = (m_allow_sema_odr_skip && m_shared_eval_cache != nullptr);
    if ((!has_ir_probe && !has_sema_probe)
        || d == nullptr || d->kind != decl_kind_t::func_decl
        || m_tu.fn_body(d) != nullptr || d->is_deleted() || d->is_defaulted()
        || d->is_virtual() || (m_tu.fn_cxx_flags(d) & (df_consteval | df_odr_cached)) != 0
        || m_in_unevaluated || m_speculating) {
        return false;
    }
    if ((d->storage & sc_static) != 0 && !d->is_method())
        return false;
    if (d->type == nullptr || !d->type->is_func()
        || (d->type->fn.ret != nullptr && d->type->fn.ret->contains_auto())) {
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

    auto probe_sym = [&](std::string_view sym) -> bool {
        if (has_ir_probe
            && m_odr_probe.contains(m_odr_probe.ctx, def_hash, sym,
                                    m_odr_probe.lookup_digest, m_odr_probe.dialect_flags)) {
            return true;
        }
        if (has_sema_probe) {
            u64 sh = hash_str(sym);
            u64 h1 = hash_u64(def_hash ^ sh ^ m_eval_lookup_digest);
            u64 h2 = hash_u64((sh * 0x9e3779b97f4a7c15ULL) ^ m_eval_dialect_flags ^ (def_hash >> 7u));
            if (h1 == 0u)
                h1 = 1u;
            if (m_shared_eval_cache->contains_sema_odr(h1, h2))
                return true;
        }
        return false;
    };

    bool hit        = false;
    bool unify_base = d->parent_rec != nullptr && !d->parent_rec->has_virtual_bases
                   && (m_tu.fn_cxx_flags(d) & df_explicit_inst) == 0;
    if (d->is_ctor()) {
        std::string s2 = mangle_ctor(d, ctor_kind_t::base, m_interner);
        hit            = probe_sym(s2);
        if (hit && !unify_base) {
            std::string s1 = mangle_ctor(d, ctor_kind_t::complete, m_interner);
            hit            = probe_sym(s1);
        }
    } else if (d->is_dtor()) {
        std::string s2 = mangle_dtor(d, dtor_kind_t::base, m_interner);
        hit            = probe_sym(s2);
        if (hit && !unify_base) {
            std::string s1 = mangle_dtor(d, dtor_kind_t::complete, m_interner);
            hit            = probe_sym(s1);
        }
    } else {
        std::string      ms_buf;
        std::string_view sym;
        if (d->mangled_name != nullptr) {
            sym = d->mangled_name;
        } else if ((d->flags & decl_flag_frozen) != 0 || m_tu.has_snapshot) {
            ms_buf = mangle_decl(d, m_interner);
            sym    = ms_buf;
        } else {
            std::string ms  = mangle_decl(d, m_interner);
            sym             = m_tu.sema_arena.copy_string(ms);
            d->mangled_name = sym.data();
        }
        hit = probe_sym(sym);
    }

    if (!hit)
        return false;

    m_tu.add_fn_cxx_flags(d, df_odr_cached | df_is_defined);
    if (m_odr_probe.on_skip != nullptr)
        m_odr_probe.on_skip(m_odr_probe.ctx);

    return true;
#endif
}

void sema_t::publish_sema_odr_verified(decl_t* d) {
#ifdef XF_VERIFY_MEMO
    (void)d;
#else
    if (!m_allow_sema_odr_skip || m_shared_eval_cache == nullptr || d == nullptr
        || d->kind != decl_kind_t::func_decl || m_diag.has_errors()
        || m_speculating || m_in_unevaluated || d->is_deleted() || d->is_defaulted()
        || d->is_virtual() || (m_tu.fn_cxx_flags(d) & (df_consteval | df_odr_cached)) != 0) {
        return;
    }
    if ((d->storage & sc_static) != 0 && !d->is_method())
        return;
    if (d->type == nullptr || !d->type->is_func()
        || (d->type->fn.ret != nullptr && d->type->fn.ret->contains_auto())) {
        return;
    }
    u64 def_hash = hash_odr_decl_def(d, m_interner);
    if (def_hash == 0u)
        return;

    auto pub_sym = [&](std::string_view sym) {
        u64 sh = hash_str(sym);
        u64 h1 = hash_u64(def_hash ^ sh ^ m_eval_lookup_digest);
        u64 h2 = hash_u64((sh * 0x9e3779b97f4a7c15ULL) ^ m_eval_dialect_flags ^ (def_hash >> 7u));
        if (h1 == 0u)
            h1 = 1u;
        m_shared_eval_cache->publish_sema_odr(h1, h2);
    };
    if (d->is_ctor()) {
        pub_sym(mangle_ctor(d, ctor_kind_t::base, m_interner));
        if (d->parent_rec != nullptr && d->parent_rec->has_virtual_bases)
            pub_sym(mangle_ctor(d, ctor_kind_t::complete, m_interner));
    } else if (d->is_dtor()) {
        pub_sym(mangle_dtor(d, dtor_kind_t::base, m_interner));
        if (d->parent_rec != nullptr && d->parent_rec->has_virtual_bases)
            pub_sym(mangle_dtor(d, dtor_kind_t::complete, m_interner));
    } else {
        std::string      ms_buf;
        std::string_view sym;
        if (d->mangled_name != nullptr) {
            sym = d->mangled_name;
        } else if ((d->flags & decl_flag_frozen) != 0 || m_tu.has_snapshot) {
            ms_buf = mangle_decl(d, m_interner);
            sym    = ms_buf;
        } else {
            std::string ms  = mangle_decl(d, m_interner);
            sym             = m_tu.sema_arena.copy_string(ms);
            d->mangled_name = sym.data();
        }
        pub_sym(sym);
    }
#endif
}

void sema_t::materialize_odr_cached(decl_t* d) {
    if (d == nullptr || m_tu.fn_body(d) != nullptr || (m_tu.fn_cxx_flags(d) & df_odr_cached) == 0
        || m_active_parser == nullptr) {
        return;
    }

    odr_probe_t saved_probe = m_odr_probe;
    m_odr_probe             = odr_probe_t{};
    m_tu.clear_fn_cxx_flags(d, df_odr_cached);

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
        && d->parent_rec != nullptr && !m_speculating && !m_in_unevaluated) {
        m_tu.add_fn_cxx_flags(d, df_is_defined);
        if (d->op_kind == cxx_op_t::assign) {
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
        return;
    }
    if (d != nullptr && d->kind == decl_kind_t::func_decl && m_tu.fn_body(d) == nullptr
        && !d->is_deleted() && !d->is_defaulted() && (m_tu.fn_cxx_flags(d) & df_odr_cached) == 0
        && m_active_parser != nullptr) {
        bool need_ret_deduce = (d->type != nullptr && d->type->is_func()
                                && d->type->fn.ret->contains_auto());
        bool is_ce           = (d->cxx_flags & (df_constexpr | df_consteval)) != 0;
        if (!m_in_tu_finalize && !is_ce && !need_ret_deduce && d->fn.lazy_env != nullptr
            && m_current_func != nullptr && !m_speculating && !m_in_unevaluated) {
            add_pending_lazy_method(d);
            return;
        }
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

record_decl_t* sema_t::ensure_record_complete(record_decl_t* rec, span_t sp) const {
    rec = m_tu.types.resolve_record(rec);
    if (rec != nullptr && !rec->is_complete && !rec->is_defining && !is_record_no_def(rec)
        && rec->tmpl_info != nullptr && rec->tmpl_info->primary != nullptr && m_active_parser != nullptr) {
        m_active_parser->instantiate_class_or_alias(
            rec->tmpl_info->primary,
            std::span<const template_arg_t>(rec->tmpl_info->args, rec->tmpl_info->arg_count), sp);
        rec = m_tu.types.resolve_record(rec);
    }
    return rec;
}

expr_t* sema_t::make_decl_ref_direct(decl_t* d, span_t sp) {
    if (d == nullptr)
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* ty = (d->kind == decl_kind_t::func_decl) ? m_tu.fn_type(d) : d->type;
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
    from_cls = m_tu.types.resolve_record(from_cls);
    to_cls   = m_tu.types.resolve_record(to_cls);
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
                                    bool                     allow_explicit,
                                    bool                     is_braced) {
    if (rec == nullptr)
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    rec = ensure_record_complete(rec, sp);
    // ISO C++17 [dcl.init.general]/16.6.1: guaranteed copy elision — initializing a class object from
    // a prvalue of the same (cv-unqualified) class type directly initializes the target without calling
    // a copy or move constructor (even if both are deleted, e.g. `std::expected`'s `__union_t`).
    if (args.size() == 1u && args[0] != nullptr && !args[0]->is_glvalue()
        && args[0]->type != nullptr && args[0]->type->non_ref()->unq->is_record()
        && m_tu.types.resolve_record(args[0]->type->non_ref()->unq->record) == rec) {
        if (rec->dtor != nullptr)
            ensure_lazy_defined(rec->dtor);
        return args[0];
    }
    // ISO C++ [over.match.list]/1: list-initialization `T{a, b, ...}` prefers `std::initializer_list<E>`
    // constructors over ordinary constructors when viable (e.g. `std::vector<const Type*>{&a, &b, &c}`).
    if (is_braced && rec->has_user_ctor && !args.empty()) {
        std::vector<decl_t*> il_ctors;
        for (u32 i = 0; i < rec->method_count; ++i) {
            decl_t* m = rec->methods[i];
            if (!m->is_ctor() || m->is_deleted() || m->type == nullptr || !m->type->is_func())
                continue;
            if (!allow_explicit && (m->cxx_flags & df_explicit) != 0)
                continue;
            if (m->type->fn.param_count >= 1u && m->type->fn.params[0] != nullptr) {
                bool rest_defaulted = true;
                for (u32 pi = 1u; pi < m->type->fn.param_count; ++pi) {
                    if (m->fn.default_args == nullptr || m->fn.default_args[pi] == nullptr) {
                        rest_defaulted = false;
                        break;
                    }
                }
                type_t* p0 = m->type->fn.params[0]->non_ref();
                if (rest_defaulted && p0->is_record() && p0->record != nullptr
                    && initializer_list_elem(p0->record, this) != nullptr) {
                    il_ctors.push_back(m);
                }
            }
        }
        if (!il_ctors.empty()) {
            expr_t* il           = make_expr(expr_kind_t::init_list, sp, m_tu.types.void_ty());
            il->aux              = static_cast<u32>(args.size());
            il->init_list.items  = m_tu.ast_arena.alloc_array<expr_t*>(args.size());
            std::memcpy(il->init_list.items, args.data(), args.size() * sizeof(expr_t*));
            expr_t*        single[1] = {il};
            overload_res_t ri        = resolve_overload(il_ctors, single);
            if (ri.best != nullptr) {
                type_t* il_ty          = ri.best->type->fn.params[0]->non_ref();
                expr_t* il_arg         = implicit_convert(il, il_ty, sp);
                expr_t* conv_single[1] = {il_arg};
                return make_construct_expr(rec, conv_single, sp, allow_explicit, false);
            }
        }
    }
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
    // Direct-initialization (`T{x}` / `T(x)`) may invoke an `explicit` conversion operator on `x`
    // returning `rec` (e.g. `local_days{year() / month() / day()}` -> `year_month_day::explicit operator local_days()`).
    if (allow_explicit && args.size() == 1u && args[0] != nullptr && args[0]->type != nullptr) {
        type_t* a0 = args[0]->type->non_ref();
        if (a0->is_record() && a0->record != nullptr && a0->record != rec
            && !m_tu.types.is_derived_from(a0->record, rec)) {
            ensure_record_complete(a0->record, sp);
            decl_t* exp_conv = nullptr;
            auto find_exp = [&](auto&& self, record_decl_t* r) -> void {
                if (r == nullptr || exp_conv != nullptr)
                    return;
                for (u32 mi = 0; mi < r->method_count; ++mi) {
                    decl_t* cm = r->methods[mi];
                    if ((cm->cxx_flags & df_conv_op) != 0 && (cm->cxx_flags & df_explicit) != 0
                        && !cm->is_deleted() && cm->type != nullptr && cm->type->is_func()
                        && cm->type->fn.ret != nullptr && cm->type->fn.ret->non_ref()->is_record()
                        && cm->type->fn.ret->non_ref()->record == rec) {
                        exp_conv = cm;
                        return;
                    }
                }
                // Also check conversion operator templates (e.g. `template <bool C = IsConst, ...> explicit operator const T()`).
                if (m_active_parser != nullptr && r->member_template_count > 0u) {
                    for (u32 mi = 0; mi < r->member_template_count && exp_conv == nullptr; ++mi) {
                        template_decl_t* mt = r->member_templates[mi];
                        if (mt == nullptr || mt->op_kind != cxx_op_t::conv)
                            continue;
                        std::vector<decl_t*> insts;
                        m_active_parser->resolve_func_template_call(
                            mt, {}, {}, r, r->self_type, false, sp, &insts, {}, true);
                        for (decl_t* cm : insts) {
                            if (cm != nullptr && (cm->cxx_flags & df_conv_op) != 0 && !cm->is_deleted()
                                && cm->type != nullptr && cm->type->is_func()
                                && cm->type->fn.ret != nullptr && cm->type->fn.ret->non_ref()->is_record()
                                && cm->type->fn.ret->non_ref()->record == rec) {
                                exp_conv = cm;
                                return;
                            }
                        }
                    }
                }
                for (u32 bi = 0; bi < r->base_count && exp_conv == nullptr; ++bi)
                    self(self, r->bases[bi].base);
            };
            find_exp(find_exp, a0->record);
            if (exp_conv != nullptr) {
                ensure_lazy_defined(exp_conv);
                type_t* mr          = exp_conv->type->fn.ret;
                expr_t* mc          = make_expr(expr_kind_t::member_call, sp,
                                                mr->is_reference() ? mr->pointee : mr->unq);
                mc->mcall.base      = args[0];
                mc->mcall.method    = exp_conv;
                mc->mcall.arg_count = 0u;
                return mc;
            }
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

    type_t* ty = m_tu.types.resolve_type(operand->type->unq);
    if (!ty->is_record() || ty->record == nullptr)
        return operand;
    record_decl_t* rec = ty->record;
    if (!m_in_unevaluated && !rec->is_complete)
        rec = ensure_record_complete(rec, operand->span);
    if (rec->is_trivially_destructible || rec->dtor == nullptr) {
        return operand;
    }

    expr_t* b            = make_expr(expr_kind_t::bind_temp, operand->span, rec->self_type);
    b->bind_temp.operand = operand;
    b->bind_temp.dtor    = rec->dtor;

    return b;
}

expr_t* sema_t::implicit_convert(expr_t* src, type_t* dst, span_t sp) {
    if (src == nullptr || dst == nullptr || src->type->is_error() || dst->is_error())
        return src;

    type_t* d_nonref = m_tu.types.resolve_type(dst->non_ref());
    type_t* s_nonref = m_tu.types.resolve_type(src->type->non_ref());
    if (d_nonref->is_record() && d_nonref->record != nullptr && !d_nonref->record->is_complete) {
        record_decl_t* dr = ensure_record_complete(d_nonref->record, sp);
        d_nonref          = m_tu.types.qual_of(dr->self_type, d_nonref->quals);
    }
    if (s_nonref->is_record() && s_nonref->record != nullptr && !s_nonref->record->is_complete) {
        record_decl_t* sr = ensure_record_complete(s_nonref->record, sp);
        s_nonref          = m_tu.types.qual_of(sr->self_type, s_nonref->quals);
    }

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

    // Braced-init-list `{}` / `{v}` -> scalar/enum/pointer (`state = {};` or `return {v};`).
    if (src->kind == expr_kind_t::init_list && (d_nonref->is_scalar() || d_nonref->is_enum())) {
        if (src->aux == 0u) {
            if (d_nonref->is_floating()) {
                expr_t* z = make_expr(expr_kind_t::float_lit, sp, d_nonref->unq);
                z->fval   = 0.0;
                return z;
            }
            return make_int_lit(0u, !d_nonref->is_signed(), sp, d_nonref->unq);
        }
        if (src->aux == 1u && src->init_list.items != nullptr && src->init_list.items[0] != nullptr)
            return implicit_convert(src->init_list.items[0], dst, sp);
    }

    // Braced-init-list `{...}` -> `std::initializer_list<E>` or aggregate/record type `T`!
    if (src->kind == expr_kind_t::init_list && d_nonref->is_record() && d_nonref->record != nullptr) {
        record_decl_t* drec = ensure_record_complete(d_nonref->record, sp);
        auto clone_init_list = [&](const expr_t* il) -> expr_t* {
            expr_t* cp = make_expr(expr_kind_t::init_list, il->span, il->type);
            cp->aux    = il->aux;
            cp->init_list.target = il->init_list.target;
            if (il->aux > 0u && il->init_list.items != nullptr) {
                cp->init_list.items = m_tu.ast_arena.alloc_array<expr_t*>(il->aux);
                std::memcpy(cp->init_list.items, il->init_list.items, il->aux * sizeof(expr_t*));
            }
            return cp;
        };
        if (type_t* elem_ty = initializer_list_elem(drec, this)) {
            expr_t* il = clone_init_list(src);
            for (u32 i = 0; i < il->aux; ++i)
                il->init_list.items[i] = implicit_convert(il->init_list.items[i], elem_ty, il->init_list.items[i]->span);
            il->type             = d_nonref->unq;
            il->init_list.target = d_nonref->unq;
            return il;
        }
        if (!drec->has_user_ctor && src->aux <= drec->field_count) {
            expr_t* il = clone_init_list(src);
            for (u32 i = 0; i < il->aux; ++i) {
                expr_t* item = il->init_list.items[i];
                if (item != nullptr && item->kind != expr_kind_t::designated_init)
                    il->init_list.items[i] = implicit_convert(item, drec->fields[i].type, item->span);
            }
            il->type             = d_nonref->unq;
            il->init_list.target = d_nonref->unq;
            return make_bind_temp(il);
        }
        if (drec->has_user_ctor) {
            // ISO C++ [over.match.list]: prefer `initializer_list<E>` constructor when passing `{...}`.
            std::vector<decl_t*> il_ctors;
            for (u32 i = 0; i < drec->method_count; ++i) {
                decl_t* m = drec->methods[i];
                if (!m->is_ctor() || m->is_deleted() || m->type == nullptr || !m->type->is_func())
                    continue;
                u32 np = m->type->fn.param_count;
                if (np >= 1u && m->type->fn.params[0] != nullptr) {
                    type_t* p0 = m->type->fn.params[0]->non_ref();
                    if (p0->is_record() && p0->record != nullptr && initializer_list_elem(m_tu.types.resolve_record(p0->record), this) != nullptr)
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
                    return make_bind_temp(make_construct_expr(drec, conv_single, sp, false));
                }
            }
            std::span<expr_t* const> items(src->init_list.items, src->aux);
            return make_bind_temp(make_construct_expr(drec, items, sp, false));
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

    // User-defined conversion operator on source class (or any base class) -> target type.
    if (s_nonref->is_record() && s_nonref->record != nullptr && !m_tu.types.same_type(d_nonref, s_nonref, true)) {
        ensure_record_complete(s_nonref->record, sp);
        decl_t* exact_conv = nullptr;
        decl_t* std_conv   = nullptr;
        auto scan_conv = [&](auto&& self, record_decl_t* r) -> void {
            if (r == nullptr || exact_conv != nullptr)
                return;
            for (u32 i = 0; i < r->method_count; ++i) {
                decl_t* m = r->methods[i];
                if ((m->cxx_flags & df_conv_op) == 0 || m->is_deleted() || (m->cxx_flags & df_explicit) != 0
                    || m->type == nullptr || !m->type->is_func() || m->type->fn.ret == nullptr) {
                    continue;
                }
                type_t* mr = m->type->fn.ret->non_ref()->unq;
                if (m_tu.types.same_type(mr, d_nonref, true)) {
                    exact_conv = m;
                    return;
                }
                if (std_conv == nullptr
                    && ((mr->is_arithmetic() && d_nonref->is_arithmetic())
                        || (mr->is_pointer() && d_nonref->is_pointer()
                            && m_tu.types.is_compatible_ptr(d_nonref, mr)))) {
                    std_conv = m;
                }
            }
            for (u32 bi = 0; bi < r->base_count && exact_conv == nullptr; ++bi) {
                if (r->bases[bi].base != nullptr)
                    self(self, r->bases[bi].base);
            }
        };
        scan_conv(scan_conv, s_nonref->record);
        if (exact_conv == nullptr && std_conv == nullptr && m_active_parser != nullptr)
            exact_conv = m_active_parser->resolve_conv_op_template(s_nonref->record, d_nonref, sp);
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
        std::vector<decl_t*> nt_ctors;
        for (u32 i = 0; i < d_nonref->record->method_count; ++i) {
            decl_t* m = d_nonref->record->methods[i];
            if (m->is_ctor() && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                nt_ctors.push_back(m);
        }
        std::vector<decl_t*> ctors = nt_ctors;
        std::vector<decl_t*> sig_tmpls;
        if (m_active_parser != nullptr && d_nonref->record->member_template_count > 0u) {
            for (u32 mi = 0; mi < d_nonref->record->member_template_count; ++mi) {
                template_decl_t* mt = d_nonref->record->member_templates[mi];
                if (mt == nullptr || !mt->is_ctor)
                    continue;
                std::vector<decl_t*> insts;
                // Instantiate signatures ONLY so losing converting ctor templates (e.g. `fmt::detail::value(const T&)`)
                // never instantiate bodies before `make_construct_expr` picks the actual winning constructor!
                m_active_parser->resolve_func_template_call(mt, {}, arr, d_nonref->record, d_nonref, false, sp,
                                                            &insts, nt_ctors, /*sig_only=*/true);
                for (decl_t* m : insts) {
                    if (m != nullptr && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0) {
                        ctors.push_back(m);
                        sig_tmpls.push_back(m);
                    } else if (m != nullptr) {
                        recycle_transient_decl(m);
                    }
                }
            }
        }
        if (!ctors.empty()) {
            overload_res_t r = resolve_overload(ctors, arr);
            if (r.ambiguous && !nt_ctors.empty() && nt_ctors.size() < ctors.size()) {
                overload_res_t rnt = resolve_overload(nt_ctors, arr);
                if (rnt.best != nullptr)
                    r = rnt;
            }
            bool matched = (r.best != nullptr);
            for (decl_t* sf : sig_tmpls)
                recycle_transient_decl(sf);
            if (matched)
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

        ensure_lazy_defined(m);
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
            record_decl_t* srec = ensure_record_complete(src->record, sp);
            decl_t* best_conv  = nullptr;
            bool    exact_conv = false;
            auto scan_cast_conv = [&](auto&& self, record_decl_t* r) -> void {
                if (r == nullptr || exact_conv)
                    return;
                for (u32 i = 0u; i < r->method_count; ++i) {
                    decl_t* m = r->methods[i];
                    if ((m->cxx_flags & df_conv_op) == 0 || m->is_deleted() || m->type == nullptr)
                        continue;
                    type_t* rty = m->type->fn.ret->non_ref()->unq;
                    if (m_tu.types.same_type(rty, dst->unq, true)) {
                        best_conv  = m;
                        exact_conv = true;
                        return;
                    }
                    if (best_conv == nullptr
                        && ((dst->is_arithmetic() && (rty->is_arithmetic() || rty->is_enum()))
                            || (dst->is_bool() && rty->is_scalar()))) {
                        best_conv = m;
                    }
                }
                for (u32 bi = 0u; bi < r->base_count && !exact_conv; ++bi) {
                    if (r->bases[bi].base != nullptr)
                        self(self, r->bases[bi].base);
                }
            };
            scan_cast_conv(scan_cast_conv, srec);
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
                          span_t                   sp,
                          bool                     is_braced) {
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
        record_decl_t* rec = ensure_record_complete(alloc_ty->record, sp);
        alloc_ty           = m_tu.types.qual_of(rec->self_type, alloc_ty->quals);
        nd->alloc_ty       = alloc_ty;
        if (rec->is_abstract) {
            error(sp, "cannot allocate object of abstract class type");
        } else if (!is_array || args.empty()) {
            // C++20 [dcl.init.aggr] (P0960): parenthesized aggregate initialization in `new`/`::new (p) Agg(a, b, ...)`.
            bool aggr_ok = false;
            if (!rec->has_user_ctor && !args.empty() && args.size() <= rec->field_count
                && !(args.size() == 1u && args[0] != nullptr && args[0]->type != nullptr
                     && args[0]->type->non_ref()->is_record()
                     && (args[0]->type->non_ref()->record == rec
                         || m_tu.types.is_derived_from(args[0]->type->non_ref()->record, rec)))) {
                aggr_ok = true;
                for (std::size_t i = 0u; i < args.size(); ++i) {
                    conv_seq_t cs = rank_conversion(m_tu.types, rec->fields[i].type, args[i], true, this);
                    if (!cs.viable()) {
                        aggr_ok = false;
                        break;
                    }
                }
                if (aggr_ok) {
                    expr_t* il           = make_expr(expr_kind_t::compound_lit, sp, rec->self_type);
                    il->aux              = static_cast<u32>(args.size());
                    il->init_list.target = rec->self_type;
                    il->init_list.items  = m_tu.ast_arena.alloc_array<expr_t*>(args.size());
                    for (std::size_t i = 0u; i < args.size(); ++i)
                        il->init_list.items[i] = implicit_convert(args[i], rec->fields[i].type, args[i]->span);
                    nd->init_expr = il;
                    full_args.clear();
                }
            }
            if (!aggr_ok) {
                // ISO C++ [over.match.list]/1: braced `new T{a, b, ...}` prefers `std::initializer_list<E>` ctors.
                if (is_braced && rec->has_user_ctor && !args.empty()) {
                    std::vector<decl_t*> il_ctors;
                    for (u32 i = 0; i < rec->method_count; ++i) {
                        decl_t* m = rec->methods[i];
                        if (!m->is_ctor() || m->is_deleted() || m->type == nullptr || !m->type->is_func())
                            continue;
                        if (m->type->fn.param_count >= 1u && m->type->fn.params[0] != nullptr) {
                            bool rest_defaulted = true;
                            for (u32 pi = 1u; pi < m->type->fn.param_count; ++pi) {
                                if (m->fn.default_args == nullptr || m->fn.default_args[pi] == nullptr) {
                                    rest_defaulted = false;
                                    break;
                                }
                            }
                            type_t* p0 = m->type->fn.params[0]->non_ref();
                            if (rest_defaulted && p0->is_record() && p0->record != nullptr
                                && initializer_list_elem(p0->record, this) != nullptr) {
                                il_ctors.push_back(m);
                            }
                        }
                    }
                    if (!il_ctors.empty()) {
                        expr_t* il          = make_expr(expr_kind_t::init_list, sp, m_tu.types.void_ty());
                        il->aux             = static_cast<u32>(args.size());
                        il->init_list.items = m_tu.ast_arena.alloc_array<expr_t*>(args.size());
                        std::memcpy(il->init_list.items, args.data(), args.size() * sizeof(expr_t*));
                        expr_t*        single[1] = {il};
                        overload_res_t ri        = resolve_overload(il_ctors, single);
                        if (ri.best != nullptr) {
                            type_t* il_ty  = ri.best->type->fn.params[0]->non_ref();
                            expr_t* il_arg = implicit_convert(il, il_ty, sp);
                            full_args.assign(1u, il_arg);
                        }
                    }
                }
                nd->ctor = resolve_constructor(rec, full_args, sp, true);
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
        record_decl_t* drec = ensure_record_complete(pt->pointee->record, sp);
        dtor                = drec->dtor;
        if (dtor != nullptr)
            check_access(drec, dtor->access, sp, "~dtor");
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

    if (pattern->is_auto() && init->kind == expr_kind_t::init_list && init->aux > 0u
        && init->init_list.items != nullptr && init->init_list.items[0] != nullptr
        && init->init_list.items[0]->type != nullptr && !init->init_list.items[0]->type->is_error()
        && m_active_parser != nullptr) {
        type_t* elem_ty = m_tu.types.decay(init->init_list.items[0]->type->non_ref());
        if (ns_decl_t* std_ns = lookup_sub_namespace(m_tu.global_ns, m_interner.intern("std"))) {
            if (template_decl_t* il_t = lookup_template_in_namespace(
                    std_ns, m_interner.intern("initializer_list"), true)) {
                template_arg_t arg{};
                arg.kind = tmpl_arg_kind_t::type_arg;
                arg.type = elem_ty;
                type_t* il_ty = m_active_parser->instantiate_class_or_alias(il_t, {&arg, 1u}, sp);
                if (il_ty != nullptr && !il_ty->is_error()) {
                    auto* mut_init             = const_cast<expr_t*>(init);
                    mut_init->type             = il_ty;
                    mut_init->init_list.target = il_ty;
                    return m_tu.types.qual_of(il_ty, pattern->quals);
                }
            }
        }
    }

    type_t* init_ty = init->type->non_ref();
    if (init_ty->is_void())
        return init_ty;

    if (pattern->is_decltype_auto()) {
        // ISO C++14 [dcl.type.decltype]/1.3 + [dcl.spec.auto]/7:
        // Unparenthesized id-expression or class member access yields the entity's declared type.
        if ((init->flags & ef_paren) == 0) {
            if (init->kind == expr_kind_t::decl_ref && init->ref.decl != nullptr && init->ref.decl->type != nullptr)
                return init->ref.decl->type;
            if (init->kind == expr_kind_t::member && init->member.field != nullptr && init->member.field->type != nullptr)
                return init->member.field->type;
        }
        // Otherwise: lvalue -> T&, xvalue -> T&&, prvalue -> T (exact cv/value category).
        if (init->is_lvalue())
            return m_tu.types.lref_of(init_ty);
        if (init->is_xvalue())
            return m_tu.types.rref_of(init_ty);
        return init_ty;
    }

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
