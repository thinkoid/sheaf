#include "xf/front/builtins.hh"

#include <algorithm>
#include <vector>

#include "xf/front/parser.hh"
#include "xf/front/sema.hh"

namespace xf {

namespace {

bool is_trivially_copyable_type(const type_t* ty) noexcept {
    if (ty == nullptr)
        return false;
    if (ty->is_reference() || ty->is_void() || ty->is_func())
        return false;
    while (ty->is_array())
        ty = ty->arr.elem;
    if (ty->is_scalar() || ty->is_enum() || ty->is_nullptr() || ty->is_member_ptr() || ty->is_vector())
        return true;
    if (ty->is_record() && ty->record != nullptr)
        return ty->record->is_trivially_copyable;
    return false;
}

bool is_trivially_destructible_type(const type_t* ty) noexcept {
    if (ty == nullptr)
        return false;
    if (ty->is_reference())
        return true;
    if (ty->is_void() || ty->is_func())
        return false;
    if (ty->is_array() && (ty->flags & tyf_incomplete_array) != 0)
        return false;
    while (ty->is_array())
        ty = ty->arr.elem;
    if (ty->is_scalar() || ty->is_enum() || ty->is_nullptr() || ty->is_member_ptr() || ty->is_vector())
        return true;
    if (ty->is_record() && ty->record != nullptr)
        return ty->record->is_trivially_destructible
            && (ty->record->dtor == nullptr || !ty->record->dtor->is_deleted());
    return false;
}

bool is_destructible_type(const type_t* ty) noexcept {
    if (ty == nullptr)
        return false;
    if (ty->is_reference())
        return true;
    if (ty->is_void() || ty->is_func())
        return false;
    if (ty->is_array() && (ty->flags & tyf_incomplete_array) != 0)
        return false;
    while (ty->is_array())
        ty = ty->arr.elem;
    if (ty->is_scalar() || ty->is_enum() || ty->is_nullptr() || ty->is_member_ptr() || ty->is_vector())
        return true;
    if (ty->is_record() && ty->record != nullptr)
        return ty->record->is_complete
            && (ty->record->dtor == nullptr || !ty->record->dtor->is_deleted());
    return false;
}

bool is_nothrow_destructible_type(const type_t* ty) noexcept {
    if (!is_destructible_type(ty))
        return false;
    if (ty->is_reference())
        return true;
    while (ty->is_array())
        ty = ty->arr.elem;
    if (ty->is_record() && ty->record != nullptr && ty->record->dtor != nullptr)
        return (ty->record->dtor->type->flags & tyf_noexcept) != 0 || ty->record->is_trivially_destructible;
    return true;
}

bool is_trivial_type(const type_t* ty) noexcept {
    if (ty == nullptr || ty->is_reference() || ty->is_void() || ty->is_func())
        return false;
    while (ty->is_array())
        ty = ty->arr.elem;
    if (ty->is_scalar() || ty->is_enum() || ty->is_nullptr() || ty->is_member_ptr() || ty->is_vector())
        return true;
    if (ty->is_record() && ty->record != nullptr)
        return ty->record->is_trivial;
    return false;
}

bool is_standard_layout_type(const type_t* ty) noexcept {
    if (ty == nullptr || ty->is_reference() || ty->is_void() || ty->is_func())
        return false;
    while (ty->is_array())
        ty = ty->arr.elem;
    if (ty->is_scalar() || ty->is_enum() || ty->is_nullptr() || ty->is_member_ptr() || ty->is_vector())
        return true;
    if (ty->is_record() && ty->record != nullptr)
        return ty->record->is_standard_layout;
    return false;
}

expr_t* make_dummy_expr(type_t* ty, sema_t& sema) {
    if (ty == nullptr)
        return sema.make_expr(expr_kind_t::error_ex, span_t{}, sema.types().error_ty());
    type_t* val_ty = ty->non_ref();
    expr_t* e      = sema.make_expr(expr_kind_t::decl_ref, span_t{}, val_ty);
    if (ty->is_lvalue_ref())
        e->flags |= ef_lvalue;
    else if (ty->is_rvalue_ref())
        e->flags |= ef_xvalue;
    return e;
}

bool check_convertible_types(type_t* from, type_t* to, sema_t& sema, bool allow_user_conv = true) {
    if (from == nullptr || to == nullptr)
        return false;
    if (from->is_void() && to->is_void())
        return true;
    if (from->is_void() || to->is_void() || to->is_array() || to->is_func())
        return false;

    type_system_t& ts = sema.types();
    if (ts.same_type(from->non_ref(), to->non_ref(), true)) {
        if (to->is_lvalue_ref()) {
            if (!to->pointee->is_const() && (!from->is_lvalue_ref() || from->pointee->is_const()))
                return false;
        } else if (to->is_rvalue_ref()) {
            if (from->is_lvalue_ref())
                return false;
            if (!to->pointee->is_const() && from->non_ref()->is_const())
                return false;
        }
        return true;
    }

    type_t* fnr = from->non_ref();
    type_t* tnr = to->non_ref();

    if (to->is_reference()) {
        if (to->is_lvalue_ref() && !to->pointee->is_const()) {
            if (!from->is_lvalue_ref())
                return false;
            if (fnr->is_const())
                return false;
            if (fnr->is_record() && tnr->is_record()) {
                base_path_t bp = ts.find_base_path(fnr->record, tnr->record);
                return bp.found && !bp.ambiguous && bp.accessible;
            }
            return false;
        }
        if (to->is_rvalue_ref() && from->is_lvalue_ref())
            return false;
        if (fnr->is_record() && tnr->is_record()) {
            base_path_t bp = ts.find_base_path(fnr->record, tnr->record);
            if (bp.found && !bp.ambiguous && bp.accessible)
                return true;
        }
        return check_convertible_types(from, tnr->unq, sema, allow_user_conv);
    }

    type_t* fd = ts.decay(from);
    type_t* tu = to->unq;

    if (ts.same_type(fd, tu, true))
        return true;
    if (fd->is_arithmetic() && tu->is_arithmetic())
        return true;
    if (fd->is_enum() && !fd->is_scoped_enum() && tu->is_arithmetic())
        return true;
    if (tu->is_bool() && (fd->is_pointer() || fd->is_member_ptr() || fd->is_nullptr()))
        return true;
    if (tu->is_pointer()) {
        if (fd->is_nullptr())
            return true;
        if (fd->is_pointer()) {
            if ((fd->pointee->quals & ~tu->pointee->quals) != 0u)
                return false;
            if (ts.same_type(fd->pointee, tu->pointee, true))
                return true;
            // ISO C++ [conv.qual]: multi-level qualification conversion across pointer/array levels
            // (e.g. `int** -> const int* const*`, `T* (*)[] -> const T* const (*)[]` for `std::span`!).
            {
                const type_t* s_cur          = fd->pointee;
                const type_t* d_cur          = tu->pointee;
                bool          all_prev_const = true;
                bool          qual_ok        = true;
                while (s_cur != nullptr && d_cur != nullptr) {
                    u8 sq = s_cur->quals;
                    u8 dq = d_cur->quals;
                    if ((sq & ~dq) != 0u) {
                        qual_ok = false;
                        break;
                    }
                    if (dq != sq && !all_prev_const) {
                        qual_ok = false;
                        break;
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
                if (qual_ok && s_cur != nullptr && d_cur != nullptr && ts.same_type(s_cur, d_cur, true))
                    return true;
            }
            if (tu->is_void_ptr() && !fd->pointee->is_func())
                return true;
            if (fd->pointee->is_record() && tu->pointee->is_record()) {
                base_path_t bp = ts.find_base_path(fd->pointee->record, tu->pointee->record);
                return bp.found && !bp.ambiguous && bp.accessible;
            }
        }
        if (!(allow_user_conv && fnr->is_record()))
            return false;
    }
    if (tu->is_member_ptr() && fd->is_nullptr())
        return true;

    // Converting constructor or conversion operator (at most one user-defined conversion per ICS!).
    if (allow_user_conv && tu->is_record() && tu->record != nullptr) {
        if (fnr->is_record() && fnr->record != nullptr) {
            base_path_t bp = ts.find_base_path(fnr->record, tu->record);
            if (bp.found && !bp.ambiguous && bp.accessible)
                return true;
        }
        expr_t*              dummy = make_dummy_expr(from, sema);
        expr_t*              a[1]  = {dummy};
        std::vector<decl_t*> ctors;
        for (u32 i = 0; i < tu->record->method_count; ++i) {
            decl_t* m = tu->record->methods[i];
            if (m->is_ctor() && !m->is_deleted() && (m->cxx_flags & df_explicit) == 0)
                ctors.push_back(m);
        }
        if (!ctors.empty()) {
            overload_res_t r = sema.resolve_overload(ctors, a);
            if (r.best != nullptr && !r.best->is_deleted())
                return true;
        }
    }

    if (allow_user_conv && fnr->is_record() && fnr->record != nullptr) {
        for (u32 i = 0; i < fnr->record->method_count; ++i) {
            decl_t* m = fnr->record->methods[i];
            if ((m->cxx_flags & df_conv_op) != 0 && (m->cxx_flags & df_explicit) == 0
                && !m->is_deleted() && m->type != nullptr) {
                if (check_convertible_types(m->type->fn.ret, to, sema, false))
                    return true;
            }
        }
    }

    return false;
}

bool check_constructible_types(std::span<type_t* const> args,
                               bool                     require_trivial,
                               bool                     require_nothrow,
                               sema_t&                  sema) {
    if (args.empty() || args[0] == nullptr)
        return false;

    type_t* target = args[0];
    if (target->is_void() || target->is_func()
        || (target->is_array() && (target->flags & tyf_incomplete_array) != 0)) {
        return false;
    }

    if (target->is_array()) {
        if (args.size() != 1u)
            return false;
        type_t* elem = target->arr.elem;
        return check_constructible_types(std::span<type_t* const>(&elem, 1u),
                                         require_trivial, require_nothrow, sema);
    }

    if (target->is_reference()) {
        if (args.size() != 2u)
            return false;
        return check_convertible_types(args[1], target, sema);
    }

    if (!target->is_record()) {
        if (args.size() == 1u)
            return true;
        if (args.size() == 2u) {
            if (check_convertible_types(args[1], target, sema))
                return true;
            // Explicit static_cast construction (e.g. enum from int, arithmetic from arithmetic).
            type_t* s = args[1]->non_ref()->unq;
            type_t* d = target->unq;
            if ((d->is_arithmetic() || d->is_enum()) && (s->is_arithmetic() || s->is_enum()))
                return true;
            if (d->is_bool() && s->is_scalar())
                return true;
        }
        return false;
    }

    record_decl_t* rec = target->record;
    if (rec == nullptr)
        return false;
    rec = sema.ensure_record_complete(rec);
    if (!rec->is_complete || rec->is_abstract)
        return false;

    bool prev_unev = sema.in_unevaluated();
    sema.set_in_unevaluated(true);
    struct unev_guard_t {
        sema_t& s;
        bool    prev;
        ~unev_guard_t() { s.set_in_unevaluated(prev); }
    } ug{sema, prev_unev};

    std::vector<expr_t*> dummy_args;
    dummy_args.reserve(args.size() - 1u);
    for (std::size_t i = 1u; i < args.size(); ++i)
        dummy_args.push_back(make_dummy_expr(args[i], sema));

    std::vector<decl_t*> ctors;
    for (u32 i = 0; i < rec->method_count; ++i) {
        if (rec->methods[i]->is_ctor())
            ctors.push_back(rec->methods[i]);
    }
    if (sema.active_parser() != nullptr && rec->member_template_count > 0u) {
        for (u32 mi = 0; mi < rec->member_template_count; ++mi) {
            template_decl_t* mt = rec->member_templates[mi];
            if (mt == nullptr || !mt->is_ctor)
                continue;
            std::vector<decl_t*> insts;
            sema.active_parser()->resolve_func_template_call(
                mt, {}, dummy_args, rec, rec->self_type, false, span_t{}, &insts, {}, true);
            for (decl_t* m : insts) {
                if (m != nullptr && !m->is_deleted() && m->access == access_t::pub)
                    ctors.push_back(m);
            }
        }
    }

    overload_res_t r = sema.resolve_overload(ctors, dummy_args);
    if (r.best == nullptr) {
        // Implicitly-declared default constructor when no user constructor is declared.
        if (args.size() == 1u && !rec->has_user_ctor && rec->default_ctor == nullptr) {
            if (require_trivial && !rec->is_trivial)
                return false;
            if (require_nothrow && !rec->is_trivially_copyable)
                return false;
            return true;
        }
        // Implicitly-declared copy/move constructor for trivially-copyable or un-synthesized records.
        if (args.size() == 2u && rec->copy_ctor == nullptr && rec->move_ctor == nullptr) {
            type_t* src_nr = args[1]->non_ref();
            if (src_nr->is_record() && src_nr->record != nullptr
                && (src_nr->record == rec || sema.types().is_derived_from(src_nr->record, rec))) {
                if (require_trivial && !rec->is_trivial_abi)
                    return false;
                if (require_nothrow && !rec->is_trivial_abi)
                    return false;
                return true;
            }
        }
        return false;
    }
    if (r.best->is_deleted())
        return false;
    if (require_trivial) {
        if ((r.best->cxx_flags & df_defaulted) == 0 && (r.best->cxx_flags & df_implicit) == 0)
            return false;
        if (args.size() == 1u && !rec->is_trivial)
            return false;
        if (args.size() == 2u && !rec->is_trivial_abi)
            return false;
    }
    if (require_nothrow) {
        bool is_nt = (r.best->type->flags & tyf_noexcept) != 0
                  || ((r.best->cxx_flags & (df_defaulted | df_implicit)) != 0 && rec->is_trivially_copyable);
        if (!is_nt && args.size() == 1u && (r.best->cxx_flags & (df_defaulted | df_implicit)) != 0) {
            bool all_nt = true;
            for (u32 bi = 0u; bi < rec->base_count && all_nt; ++bi) {
                if (rec->bases[bi].base != nullptr) {
                    type_t* bt = rec->bases[bi].base->self_type;
                    if (!check_constructible_types(std::span<type_t* const>(&bt, 1u), false, true, sema))
                        all_nt = false;
                }
            }
            for (u32 fi = 0u; fi < rec->field_count && all_nt; ++fi) {
                type_t* ft = rec->fields[fi].type;
                if (ft == nullptr)
                    continue;
                while (ft->is_array())
                    ft = ft->arr.elem;
                if (ft->is_record() && ft->record != nullptr && !ft->record->is_trivially_copyable) {
                    if (!check_constructible_types(std::span<type_t* const>(&ft, 1u), false, true, sema))
                        all_nt = false;
                }
            }
            is_nt = all_nt;
        }
        if (!is_nt)
            return false;
    }

    return true;
}

bool check_assignable_types(type_t* lhs, type_t* rhs,
                            bool require_trivial, bool require_nothrow,
                            sema_t& sema) {
    if (lhs == nullptr || rhs == nullptr)
        return false;
    if (lhs->is_void() || rhs->is_void() || lhs->is_func() || lhs->non_ref()->is_array())
        return false;
    if (!lhs->is_lvalue_ref() && !lhs->is_rvalue_ref())
        return false; // scalar prvalue is not assignable

    type_t* lnr = lhs->non_ref();
    if (!lnr->is_record()) {
        if (!lhs->is_lvalue_ref() || lnr->is_const())
            return false;
        return check_convertible_types(rhs, lnr->unq, sema);
    }

    record_decl_t* rec = lnr->record;
    if (rec == nullptr)
        return false;
    rec = sema.ensure_record_complete(rec);
    if (!rec->is_complete)
        return false;

    bool prev_unev = sema.in_unevaluated();
    sema.set_in_unevaluated(true);
    struct unev_guard_t {
        sema_t& s;
        bool    prev;
        ~unev_guard_t() { s.set_in_unevaluated(prev); }
    } ug{sema, prev_unev};

    sym_id_t             op_eq = sema.interner().intern("operator=");
    std::vector<decl_t*> ops;
    sema.types().lookup_methods(rec, op_eq, ops);

    expr_t* da[1] = {make_dummy_expr(rhs, sema)};
    if (sema.active_parser() != nullptr) {
        if (template_decl_t* mt = sema.lookup_template_in_record(rec, op_eq)) {
            std::vector<decl_t*> insts;
            sema.active_parser()->resolve_func_template_call(
                mt, {}, da, rec, lnr, lhs->is_lvalue_ref(), span_t{}, &insts, {}, true);
            for (decl_t* m : insts) {
                if (m != nullptr)
                    ops.push_back(m);
            }
        }
    }

    if (ops.empty()) {
        // Implicit copy/move assignment when not user-declared.
        if (lnr->is_const())
            return false;
        type_t* rnr = rhs->non_ref();
        if (rnr->is_record() && (rnr->record == rec || sema.types().is_derived_from(rnr->record, rec))) {
            if (require_trivial && !rec->is_trivially_copyable)
                return false;
            return true;
        }
        return false;
    }

    overload_res_t r     = sema.resolve_overload(ops, da, lnr, lhs->is_lvalue_ref());
    if (r.best == nullptr || r.best->is_deleted())
        return false;
    if (require_trivial) {
        if ((r.best->cxx_flags & (df_defaulted | df_implicit)) == 0 || !rec->is_trivially_copyable)
            return false;
    }
    if (require_nothrow) {
        bool is_nt = (r.best->type->flags & tyf_noexcept) != 0
                  || ((r.best->cxx_flags & (df_defaulted | df_implicit)) != 0 && rec->is_trivially_copyable);
        if (!is_nt)
            return false;
    }

    return true;
}

} // namespace

namespace {

struct trait_name_entry_t {
    std::string_view     name;
    builtin_trait_kind_t kind;
};

struct xform_name_entry_t {
    std::string_view     name;
    builtin_type_xform_t kind;
};

constexpr trait_name_entry_t k_trait_names[] = {
    {"__is_void",                               builtin_trait_kind_t::is_void},
    {"__is_null_pointer",                       builtin_trait_kind_t::is_null_pointer},
    {"__is_integral",                           builtin_trait_kind_t::is_integral},
    {"__is_floating_point",                     builtin_trait_kind_t::is_floating_point},
    {"__is_array",                              builtin_trait_kind_t::is_array},
    {"__is_bounded_array",                      builtin_trait_kind_t::is_bounded_array},
    {"__is_unbounded_array",                    builtin_trait_kind_t::is_unbounded_array},
    {"__is_pointer",                            builtin_trait_kind_t::is_pointer},
    {"__is_lvalue_reference",                   builtin_trait_kind_t::is_lvalue_reference},
    {"__is_rvalue_reference",                   builtin_trait_kind_t::is_rvalue_reference},
    {"__is_reference",                          builtin_trait_kind_t::is_reference},
    {"__is_member_object_pointer",              builtin_trait_kind_t::is_member_object_pointer},
    {"__is_member_function_pointer",            builtin_trait_kind_t::is_member_function_pointer},
    {"__is_member_pointer",                     builtin_trait_kind_t::is_member_pointer},
    {"__is_enum",                               builtin_trait_kind_t::is_enum},
    {"__is_scoped_enum",                        builtin_trait_kind_t::is_scoped_enum},
    {"__is_union",                              builtin_trait_kind_t::is_union},
    {"__is_class",                              builtin_trait_kind_t::is_class},
    {"__is_function",                           builtin_trait_kind_t::is_function},
    {"__is_fundamental",                        builtin_trait_kind_t::is_fundamental},
    {"__is_arithmetic",                         builtin_trait_kind_t::is_arithmetic},
    {"__is_scalar",                             builtin_trait_kind_t::is_scalar},
    {"__is_object",                             builtin_trait_kind_t::is_object},
    {"__is_compound",                           builtin_trait_kind_t::is_compound},
    {"__is_const",                              builtin_trait_kind_t::is_const},
    {"__is_volatile",                           builtin_trait_kind_t::is_volatile},
    {"__is_trivial",                            builtin_trait_kind_t::is_trivial},
    {"__is_trivially_copyable",                 builtin_trait_kind_t::is_trivially_copyable},
    {"__is_standard_layout",                    builtin_trait_kind_t::is_standard_layout},
    {"__is_pod",                                builtin_trait_kind_t::is_pod},
    {"__is_literal_type",                       builtin_trait_kind_t::is_literal_type},
    {"__is_literal",                            builtin_trait_kind_t::is_literal_type},
    {"__is_empty",                              builtin_trait_kind_t::is_empty},
    {"__is_polymorphic",                        builtin_trait_kind_t::is_polymorphic},
    {"__is_abstract",                           builtin_trait_kind_t::is_abstract},
    {"__is_final",                              builtin_trait_kind_t::is_final},
    {"__is_aggregate",                          builtin_trait_kind_t::is_aggregate},
    {"__is_signed",                             builtin_trait_kind_t::is_signed},
    {"__is_unsigned",                           builtin_trait_kind_t::is_unsigned},
    {"__has_virtual_destructor",                builtin_trait_kind_t::has_virtual_destructor},
    {"__has_unique_object_representations",     builtin_trait_kind_t::has_unique_object_representations},
    {"__is_destructible",                       builtin_trait_kind_t::is_destructible},
    {"__is_trivially_destructible",             builtin_trait_kind_t::is_trivially_destructible},
    {"__is_nothrow_destructible",               builtin_trait_kind_t::is_nothrow_destructible},
    {"__is_trivially_relocatable",              builtin_trait_kind_t::is_trivially_relocatable},
    {"__builtin_is_cpp_trivially_relocatable",  builtin_trait_kind_t::is_trivially_relocatable},
    {"__is_trivially_equality_comparable",      builtin_trait_kind_t::is_trivially_equality_comparable},
    {"__builtin_is_implicit_lifetime",          builtin_trait_kind_t::is_implicit_lifetime},
    {"__has_trivial_constructor",               builtin_trait_kind_t::has_trivial_constructor},
    {"__has_trivial_copy",                      builtin_trait_kind_t::has_trivial_copy},
    {"__has_trivial_assign",                    builtin_trait_kind_t::has_trivial_assign},
    {"__has_trivial_destructor",                builtin_trait_kind_t::has_trivial_destructor},
    {"__has_nothrow_constructor",               builtin_trait_kind_t::has_nothrow_constructor},
    {"__has_nothrow_copy",                      builtin_trait_kind_t::has_nothrow_copy},
    {"__has_nothrow_assign",                    builtin_trait_kind_t::has_nothrow_assign},
    {"__is_same",                               builtin_trait_kind_t::is_same},
    {"__is_same_as",                            builtin_trait_kind_t::is_same},
    {"__is_base_of",                            builtin_trait_kind_t::is_base_of},
    {"__builtin_is_virtual_base_of",            builtin_trait_kind_t::is_virtual_base_of},
    {"__is_convertible",                        builtin_trait_kind_t::is_convertible},
    {"__is_convertible_to",                     builtin_trait_kind_t::is_convertible},
    {"__is_nothrow_convertible",                builtin_trait_kind_t::is_nothrow_convertible},
    {"__is_assignable",                         builtin_trait_kind_t::is_assignable},
    {"__is_trivially_assignable",               builtin_trait_kind_t::is_trivially_assignable},
    {"__is_nothrow_assignable",                 builtin_trait_kind_t::is_nothrow_assignable},
    {"__is_constructible",                      builtin_trait_kind_t::is_constructible},
    {"__is_trivially_constructible",            builtin_trait_kind_t::is_trivially_constructible},
    {"__is_nothrow_constructible",              builtin_trait_kind_t::is_nothrow_constructible},
    {"__is_layout_compatible",                  builtin_trait_kind_t::is_layout_compatible},
    {"__is_pointer_interconvertible_base_of",   builtin_trait_kind_t::is_pointer_interconvertible_base_of},
    {"__reference_binds_to_temporary",          builtin_trait_kind_t::reference_binds_to_temporary},
    {"__reference_constructs_from_temporary",   builtin_trait_kind_t::reference_binds_to_temporary},
    {"__reference_converts_from_temporary",     builtin_trait_kind_t::reference_binds_to_temporary},
    {"__is_invocable",                          builtin_trait_kind_t::is_invocable},
    {"__is_nothrow_invocable",                  builtin_trait_kind_t::is_nothrow_invocable},
    {"__array_rank",                            builtin_trait_kind_t::array_rank},
    {"__array_extent",                          builtin_trait_kind_t::array_extent},
    {"__datasizeof",                            builtin_trait_kind_t::datasizeof},
};

constexpr xform_name_entry_t k_xform_names[] = {
    {"__remove_cv",              builtin_type_xform_t::remove_cv},
    {"__remove_const",           builtin_type_xform_t::remove_const},
    {"__remove_volatile",        builtin_type_xform_t::remove_volatile},
    {"__remove_reference",       builtin_type_xform_t::remove_reference},
    {"__remove_reference_t",     builtin_type_xform_t::remove_reference},
    {"__remove_cvref",           builtin_type_xform_t::remove_cvref},
    {"__remove_pointer",         builtin_type_xform_t::remove_pointer},
    {"__remove_extent",          builtin_type_xform_t::remove_extent},
    {"__remove_all_extents",     builtin_type_xform_t::remove_all_extents},
    {"__add_pointer",            builtin_type_xform_t::add_pointer},
    {"__add_lvalue_reference",   builtin_type_xform_t::add_lvalue_reference},
    {"__add_rvalue_reference",   builtin_type_xform_t::add_rvalue_reference},
    {"__decay",                  builtin_type_xform_t::decay},
    {"__make_signed",            builtin_type_xform_t::make_signed},
    {"__make_unsigned",          builtin_type_xform_t::make_unsigned},
    {"__underlying_type",        builtin_type_xform_t::underlying_type},
    {"__type_pack_element",      builtin_type_xform_t::type_pack_element},
};

} // namespace

builtin_trait_kind_t classify_builtin_trait(std::string_view name) noexcept {
    if (!name.starts_with("__"))
        return builtin_trait_kind_t::none;

    for (const trait_name_entry_t& e : k_trait_names) {
        if (name == e.name)
            return e.kind;
    }

    return builtin_trait_kind_t::none;
}

builtin_type_xform_t classify_builtin_type_xform(std::string_view name) noexcept {
    if (!name.starts_with("__"))
        return builtin_type_xform_t::none;

    for (const xform_name_entry_t& e : k_xform_names) {
        if (name == e.name)
            return e.kind;
    }

    return builtin_type_xform_t::none;
}

void init_builtin_sym_tables(interner_t&      interner,
                             std::vector<u8>& out_traits,
                             std::vector<u8>& out_xforms) {
    for (const trait_name_entry_t& e : k_trait_names) {
        sym_id_t s = interner.intern(e.name);
        if (s >= out_traits.size())
            out_traits.resize(static_cast<std::size_t>(s) + 1u, 0u);
        out_traits[s] = static_cast<u8>(e.kind);
    }
    for (const xform_name_entry_t& e : k_xform_names) {
        sym_id_t s = interner.intern(e.name);
        if (s >= out_xforms.size())
            out_xforms.resize(static_cast<std::size_t>(s) + 1u, 0u);
        out_xforms[s] = static_cast<u8>(e.kind);
    }
}

bool has_compiler_builtin(std::string_view name) noexcept {
    if (classify_builtin_trait(name) != builtin_trait_kind_t::none)
        return true;
    if (classify_builtin_type_xform(name) != builtin_type_xform_t::none)
        return true;

    return name == "__builtin_is_constant_evaluated"
        || name == "__builtin_addressof"
        || name == "__builtin_bit_cast"
        || name == "__builtin_launder"
        || name == "__builtin_assume"
        || name == "__builtin_expect"
        || name == "__builtin_unreachable"
        || name == "__builtin_trap"
        || name == "__builtin_offsetof"
        || name == "__builtin_memcpy"
        || name == "__builtin_memmove"
        || name == "__builtin_memset"
        || name == "__builtin_memcmp"
        || name == "__builtin_strlen"
        || name == "__builtin_strcmp"
        || name == "__builtin_strncmp"
        || name == "__builtin_clz"
        || name == "__builtin_clzl"
        || name == "__builtin_clzll"
        || name == "__builtin_ctz"
        || name == "__builtin_ctzl"
        || name == "__builtin_ctzll"
        || name == "__builtin_popcount"
        || name == "__builtin_popcountl"
        || name == "__builtin_popcountll"
        || name == "__builtin_bswap16"
        || name == "__builtin_bswap32"
        || name == "__builtin_bswap64"
        || name == "__builtin_huge_val"
        || name == "__builtin_huge_valf"
        || name == "__builtin_huge_vall"
        || name == "__builtin_inf"
        || name == "__builtin_inff"
        || name == "__builtin_infl"
        || name == "__builtin_nan"
        || name == "__builtin_nanf"
        || name == "__builtin_nanl"
        || name == "__builtin_fabs"
        || name == "__builtin_fabsf"
        || name == "__builtin_fabsl"
        || name == "__builtin_isnan"
        || name == "__builtin_isinf"
        || name == "__builtin_isfinite"
        || name == "__builtin_signbit"
        || name == "__builtin_alloca"
        || name == "__builtin_va_start"
        || name == "__builtin_va_end"
        || name == "__builtin_va_copy"
        || name == "__builtin_va_arg"
        || name == "__make_integer_seq"
        || name == "__integer_pack";
}

bool has_compiler_feature(std::string_view name) noexcept {
    return name == "cxx_exceptions"
        || name == "cxx_rtti"
        || name == "cxx_constexpr"
        || name == "cxx_constexpr_string_builtins"
        || name == "cxx_decltype"
        || name == "cxx_auto_type"
        || name == "cxx_lambdas"
        || name == "cxx_rvalue_references"
        || name == "cxx_variadic_templates"
        || name == "cxx_alias_templates"
        || name == "cxx_defaulted_functions"
        || name == "cxx_deleted_functions"
        || name == "cxx_noexcept"
        || name == "cxx_nullptr"
        || name == "cxx_override_control"
        || name == "cxx_range_for"
        || name == "cxx_static_assert"
        || name == "cxx_strong_enums"
        || name == "cxx_trailing_return"
        || name == "cxx_concepts"
        || name == "cxx_atomic";
}

bool has_compiler_attribute(std::string_view name) noexcept {
    return name == "packed" || name == "__packed__"
        || name == "aligned" || name == "__aligned__"
        || name == "always_inline" || name == "__always_inline__"
        || name == "noinline" || name == "__noinline__"
        || name == "unused" || name == "__unused__"
        || name == "visibility" || name == "__visibility__"
        || name == "noreturn" || name == "__noreturn__"
        || name == "deprecated" || name == "__deprecated__"
        || name == "nodiscard" || name == "__nodiscard__"
        || name == "maybe_unused" || name == "__maybe_unused__"
        || name == "fallthrough" || name == "__fallthrough__"
        || name == "no_unique_address" || name == "__no_unique_address__"
        || name == "likely" || name == "unlikely";
}

u64 eval_builtin_trait(builtin_trait_kind_t     kind,
                       std::span<type_t* const> type_args,
                       u64                      extra_dim,
                       sema_t&                  sema) {
    if (type_args.empty() || type_args[0] == nullptr)
        return 0u;

    type_t*        t0 = type_args[0];
    type_t*        u0 = t0->unq;
    type_system_t& ts = sema.types();

    // Complete deferred record types for traits that inspect class layout/special members.
    auto ensure_elem_complete = [&](type_t* ty) {
        if (ty == nullptr)
            return;
        type_t* e = ty->non_ref()->unq;
        while (e->is_array())
            e = e->arr.elem->unq;
        if (e->is_record() && e->record != nullptr && !e->record->is_complete)
            sema.ensure_record_complete(e->record);
    };
    switch (kind) {
    case builtin_trait_kind_t::is_trivial:
    case builtin_trait_kind_t::is_trivially_copyable:
    case builtin_trait_kind_t::is_trivially_relocatable:
    case builtin_trait_kind_t::is_implicit_lifetime:
    case builtin_trait_kind_t::is_standard_layout:
    case builtin_trait_kind_t::is_pod:
    case builtin_trait_kind_t::is_literal_type:
    case builtin_trait_kind_t::is_empty:
    case builtin_trait_kind_t::is_polymorphic:
    case builtin_trait_kind_t::is_abstract:
    case builtin_trait_kind_t::is_final:
    case builtin_trait_kind_t::is_aggregate:
    case builtin_trait_kind_t::has_virtual_destructor:
    case builtin_trait_kind_t::has_unique_object_representations:
    case builtin_trait_kind_t::is_destructible:
    case builtin_trait_kind_t::is_trivially_destructible:
    case builtin_trait_kind_t::has_trivial_destructor:
    case builtin_trait_kind_t::is_nothrow_destructible:
    case builtin_trait_kind_t::datasizeof:
    case builtin_trait_kind_t::is_invocable:
    case builtin_trait_kind_t::is_nothrow_invocable:
        ensure_elem_complete(t0);
        break;
    case builtin_trait_kind_t::is_base_of:
    case builtin_trait_kind_t::is_virtual_base_of:
    case builtin_trait_kind_t::is_pointer_interconvertible_base_of:
    case builtin_trait_kind_t::is_convertible:
    case builtin_trait_kind_t::is_nothrow_convertible:
    case builtin_trait_kind_t::reference_binds_to_temporary:
        ensure_elem_complete(t0);
        if (type_args.size() >= 2u)
            ensure_elem_complete(type_args[1]);
        break;
    default:
        break;
    }

    t0 = ts.resolve_type(t0);
    u0 = t0->unq;

    switch (kind) {
    case builtin_trait_kind_t::is_void:
        return u0->is_void() ? 1u : 0u;
    case builtin_trait_kind_t::is_null_pointer:
        return u0->is_nullptr() ? 1u : 0u;
    case builtin_trait_kind_t::is_integral:
        return (u0->is_integer() && !u0->is_enum()) ? 1u : 0u;
    case builtin_trait_kind_t::is_floating_point:
        return u0->is_floating() ? 1u : 0u;
    case builtin_trait_kind_t::is_array:
        return u0->is_array() ? 1u : 0u;
    case builtin_trait_kind_t::is_bounded_array:
        return (u0->is_array() && (u0->flags & tyf_incomplete_array) == 0) ? 1u : 0u;
    case builtin_trait_kind_t::is_unbounded_array:
        return (u0->is_array() && (u0->flags & tyf_incomplete_array) != 0) ? 1u : 0u;
    case builtin_trait_kind_t::is_pointer:
        return u0->is_pointer() ? 1u : 0u;
    case builtin_trait_kind_t::is_lvalue_reference:
        return t0->is_lvalue_ref() ? 1u : 0u;
    case builtin_trait_kind_t::is_rvalue_reference:
        return t0->is_rvalue_ref() ? 1u : 0u;
    case builtin_trait_kind_t::is_reference:
        return t0->is_reference() ? 1u : 0u;
    case builtin_trait_kind_t::is_member_object_pointer:
        return u0->is_member_data_ptr() ? 1u : 0u;
    case builtin_trait_kind_t::is_member_function_pointer:
        return u0->is_member_func_ptr() ? 1u : 0u;
    case builtin_trait_kind_t::is_member_pointer:
        return u0->is_member_ptr() ? 1u : 0u;
    case builtin_trait_kind_t::is_enum:
        return u0->is_enum() ? 1u : 0u;
    case builtin_trait_kind_t::is_scoped_enum:
        return u0->is_scoped_enum() ? 1u : 0u;
    case builtin_trait_kind_t::is_union:
        return (u0->is_record() && u0->record != nullptr && u0->record->is_union) ? 1u : 0u;
    case builtin_trait_kind_t::is_class:
        return (u0->is_record() && u0->record != nullptr && !u0->record->is_union) ? 1u : 0u;
    case builtin_trait_kind_t::is_function:
        return (!t0->is_reference() && u0->is_func()) ? 1u : 0u;
    case builtin_trait_kind_t::is_fundamental:
        return (u0->is_void() || u0->is_nullptr() || (u0->is_arithmetic() && !u0->is_enum())) ? 1u : 0u;
    case builtin_trait_kind_t::is_arithmetic:
        return (u0->is_arithmetic() && !u0->is_enum()) ? 1u : 0u;
    case builtin_trait_kind_t::is_scalar:
        return (!t0->is_reference()
                && (u0->is_arithmetic() || u0->is_enum() || u0->is_pointer()
                    || u0->is_member_ptr() || u0->is_nullptr())) ? 1u : 0u;
    case builtin_trait_kind_t::is_object:
        return (!t0->is_reference() && !u0->is_void() && !u0->is_func()) ? 1u : 0u;
    case builtin_trait_kind_t::is_compound:
        return (t0->is_reference() || !(u0->is_void() || u0->is_nullptr() || (u0->is_arithmetic() && !u0->is_enum()))) ? 1u : 0u;
    case builtin_trait_kind_t::is_const:
        return (!t0->is_reference() && t0->is_const()) ? 1u : 0u;
    case builtin_trait_kind_t::is_volatile:
        return (!t0->is_reference() && t0->is_volatile()) ? 1u : 0u;
    case builtin_trait_kind_t::is_trivial:
        return is_trivial_type(t0) ? 1u : 0u;
    case builtin_trait_kind_t::is_trivially_copyable:
    case builtin_trait_kind_t::is_trivially_relocatable:
    case builtin_trait_kind_t::is_implicit_lifetime:
        return is_trivially_copyable_type(t0) ? 1u : 0u;
    case builtin_trait_kind_t::is_standard_layout:
        return is_standard_layout_type(t0) ? 1u : 0u;
    case builtin_trait_kind_t::is_pod:
        return (is_trivial_type(t0) && is_standard_layout_type(t0)) ? 1u : 0u;
    case builtin_trait_kind_t::is_literal_type:
        return (t0->is_reference() || u0->is_void() || u0->is_scalar()
                || (u0->is_record() && u0->record != nullptr && u0->record->is_trivially_destructible)) ? 1u : 0u;
    case builtin_trait_kind_t::is_empty:
        return (u0->is_record() && u0->record != nullptr && !u0->record->is_union && u0->record->is_empty) ? 1u : 0u;
    case builtin_trait_kind_t::is_polymorphic:
        return (u0->is_record() && u0->record != nullptr && u0->record->is_polymorphic) ? 1u : 0u;
    case builtin_trait_kind_t::is_abstract:
        return (u0->is_record() && u0->record != nullptr && u0->record->is_abstract) ? 1u : 0u;
    case builtin_trait_kind_t::is_final:
        return (u0->is_record() && u0->record != nullptr && u0->record->is_final) ? 1u : 0u;
    case builtin_trait_kind_t::is_aggregate:
        return (u0->is_array() || (u0->is_record() && u0->record != nullptr && u0->record->is_aggregate)) ? 1u : 0u;
    case builtin_trait_kind_t::is_signed:
        if (!u0->is_arithmetic() || u0->is_enum() || u0->is_bool())
            return 0u;
        if (u0->is_floating())
            return 1u;
        if (u0->kind == type_kind_t::char_ty)
            return ts.char_is_signed() ? 1u : 0u;
        return u0->is_signed() ? 1u : 0u;
    case builtin_trait_kind_t::is_unsigned:
        if (!u0->is_integer() || u0->is_enum())
            return 0u;
        if (u0->is_bool())
            return 1u;
        if (u0->kind == type_kind_t::char_ty)
            return ts.char_is_signed() ? 0u : 1u;
        return u0->is_signed() ? 0u : 1u;
    case builtin_trait_kind_t::has_virtual_destructor:
        return (u0->is_record() && u0->record != nullptr && u0->record->dtor != nullptr
                && u0->record->dtor->is_virtual()) ? 1u : 0u;
    case builtin_trait_kind_t::has_unique_object_representations:
        if (u0->is_integer() || u0->is_enum() || u0->is_pointer())
            return 1u;
        if (u0->is_record() && u0->record != nullptr && u0->record->is_trivially_copyable && !u0->record->is_empty) {
            u64 sum = 0u;
            for (u32 i = 0; i < u0->record->field_count; ++i)
                sum += u0->record->fields[i].type->size;
            return sum == u0->record->size ? 1u : 0u;
        }
        return 0u;
    case builtin_trait_kind_t::is_trivially_equality_comparable:
        return (u0->is_integer() || u0->is_enum() || u0->is_pointer()) ? 1u : 0u;
    case builtin_trait_kind_t::is_destructible:
        return is_destructible_type(t0) ? 1u : 0u;
    case builtin_trait_kind_t::is_trivially_destructible:
    case builtin_trait_kind_t::has_trivial_destructor:
        return is_trivially_destructible_type(t0) ? 1u : 0u;
    case builtin_trait_kind_t::is_nothrow_destructible:
        return is_nothrow_destructible_type(t0) ? 1u : 0u;
    case builtin_trait_kind_t::has_trivial_constructor:
        return check_constructible_types(type_args.subspan(0, 1u), true, false, sema) ? 1u : 0u;
    case builtin_trait_kind_t::has_nothrow_constructor:
        return check_constructible_types(type_args.subspan(0, 1u), false, true, sema) ? 1u : 0u;
    case builtin_trait_kind_t::has_trivial_copy: {
        type_t* ca[2] = {t0, ts.lref_of(ts.qual_of(t0, qual_const))};
        return check_constructible_types(ca, true, false, sema) ? 1u : 0u;
    }
    case builtin_trait_kind_t::has_nothrow_copy: {
        type_t* ca[2] = {t0, ts.lref_of(ts.qual_of(t0, qual_const))};
        return check_constructible_types(ca, false, true, sema) ? 1u : 0u;
    }
    case builtin_trait_kind_t::has_trivial_assign:
        return check_assignable_types(ts.lref_of(t0), ts.lref_of(ts.qual_of(t0, qual_const)),
                                      true, false, sema) ? 1u : 0u;
    case builtin_trait_kind_t::has_nothrow_assign:
        return check_assignable_types(ts.lref_of(t0), ts.lref_of(ts.qual_of(t0, qual_const)),
                                      false, true, sema) ? 1u : 0u;

    case builtin_trait_kind_t::is_same:
        return (type_args.size() >= 2u && ts.same_type(t0, type_args[1], false)) ? 1u : 0u;

    case builtin_trait_kind_t::is_base_of: {
        if (type_args.size() < 2u || type_args[1] == nullptr)
            return 0u;
        type_t* b = t0->unq;
        type_t* d = type_args[1]->unq;
        if (!b->is_record() || !d->is_record() || b->record == nullptr || d->record == nullptr)
            return 0u;
        if (b->record->is_union || d->record->is_union)
            return 0u;
        if (b->record == d->record)
            return 1u;
        return ts.is_derived_from(d->record, b->record) ? 1u : 0u;
    }

    case builtin_trait_kind_t::is_virtual_base_of: {
        if (type_args.size() < 2u || type_args[1] == nullptr)
            return 0u;
        type_t* b = t0->unq;
        type_t* d = type_args[1]->unq;
        if (!b->is_record() || !d->is_record() || b->record == nullptr || d->record == nullptr)
            return 0u;
        base_path_t bp = ts.find_base_path(d->record, b->record);
        return (bp.found && bp.is_virtual) ? 1u : 0u;
    }

    case builtin_trait_kind_t::is_convertible:
    case builtin_trait_kind_t::is_nothrow_convertible:
        return (type_args.size() >= 2u && check_convertible_types(t0, type_args[1], sema)) ? 1u : 0u;

    case builtin_trait_kind_t::is_assignable:
        return (type_args.size() >= 2u && check_assignable_types(t0, type_args[1], false, false, sema)) ? 1u : 0u;
    case builtin_trait_kind_t::is_trivially_assignable:
        return (type_args.size() >= 2u && check_assignable_types(t0, type_args[1], true, false, sema)) ? 1u : 0u;
    case builtin_trait_kind_t::is_nothrow_assignable:
        return (type_args.size() >= 2u && check_assignable_types(t0, type_args[1], false, true, sema)) ? 1u : 0u;

    case builtin_trait_kind_t::is_constructible:
        return check_constructible_types(type_args, false, false, sema) ? 1u : 0u;
    case builtin_trait_kind_t::is_trivially_constructible:
        return check_constructible_types(type_args, true, false, sema) ? 1u : 0u;
    case builtin_trait_kind_t::is_nothrow_constructible:
        return check_constructible_types(type_args, false, true, sema) ? 1u : 0u;

    case builtin_trait_kind_t::is_layout_compatible:
        if (type_args.size() < 2u || type_args[1] == nullptr)
            return 0u;
        return ts.same_type(t0->unq, type_args[1]->unq, true) ? 1u : 0u;

    case builtin_trait_kind_t::is_pointer_interconvertible_base_of: {
        if (type_args.size() < 2u || type_args[1] == nullptr)
            return 0u;
        type_t* b = t0->unq;
        type_t* d = type_args[1]->unq;
        if (!b->is_record() || !d->is_record() || b->record == nullptr || d->record == nullptr)
            return 0u;
        if (!b->record->is_standard_layout || !d->record->is_standard_layout)
            return 0u;
        if (b->record == d->record)
            return 1u;
        base_path_t bp = ts.find_base_path(d->record, b->record);
        return (bp.found && !bp.is_virtual && bp.offset == 0u) ? 1u : 0u;
    }

    case builtin_trait_kind_t::reference_binds_to_temporary: {
        if (type_args.size() < 2u || type_args[1] == nullptr || !t0->is_reference())
            return 0u;
        type_t* ref_u = t0->pointee->unq;
        type_t* src_u = type_args[1]->non_ref()->unq;
        if (ts.same_type(ref_u, src_u, true))
            return 0u;
        if (ref_u->is_record() && src_u->is_record() && ts.is_derived_from(src_u->record, ref_u->record))
            return 0u;
        return check_convertible_types(type_args[1], t0, sema) ? 1u : 0u;
    }

    case builtin_trait_kind_t::is_invocable:
    case builtin_trait_kind_t::is_nothrow_invocable: {
        type_t* fn = ts.decay(t0);
        if (fn->is_pointer() && fn->pointee->is_func()) {
            type_t* fty = fn->pointee;
            if (kind == builtin_trait_kind_t::is_nothrow_invocable && (fty->flags & tyf_noexcept) == 0)
                return 0u;
            u32 argc = static_cast<u32>(type_args.size() - 1u);
            if (argc != fty->fn.param_count && (fty->flags & tyf_variadic) == 0)
                return 0u;
            for (u32 i = 0; i < std::min(argc, fty->fn.param_count); ++i) {
                if (!check_convertible_types(type_args[i + 1u], fty->fn.params[i], sema))
                    return 0u;
            }
            return 1u;
        }
        if (t0->non_ref()->is_record() && t0->non_ref()->record != nullptr) {
            sym_id_t             op_call = sema.interner().intern("operator()");
            std::vector<decl_t*> cands;
            ts.lookup_methods(t0->non_ref()->record, op_call, cands);
            std::vector<expr_t*> dargs;
            for (std::size_t i = 1u; i < type_args.size(); ++i)
                dargs.push_back(make_dummy_expr(type_args[i], sema));
            overload_res_t r = sema.resolve_overload(cands, dargs, t0->non_ref(), !t0->is_rvalue_ref());
            if (r.best == nullptr || r.best->is_deleted())
                return 0u;
            if (kind == builtin_trait_kind_t::is_nothrow_invocable && (r.best->type->flags & tyf_noexcept) == 0)
                return 0u;
            return 1u;
        }
        return 0u;
    }

    case builtin_trait_kind_t::array_rank: {
        u64     rank = 0u;
        type_t* cur  = u0;
        while (cur != nullptr && cur->is_array()) {
            ++rank;
            cur = cur->arr.elem;
        }
        return rank;
    }

    case builtin_trait_kind_t::array_extent: {
        type_t* cur = u0;
        u64     d   = 0u;
        while (cur != nullptr && cur->is_array()) {
            if (d == extra_dim)
                return (cur->flags & tyf_incomplete_array) != 0 ? 0u : cur->arr.count;
            ++d;
            cur = cur->arr.elem;
        }
        return 0u;
    }

    case builtin_trait_kind_t::datasizeof:
        if (u0->is_record() && u0->record != nullptr)
            return u0->record->dsize > 0u ? u0->record->dsize : u0->record->size;
        return u0->size;

    default:
        return 0u;
    }
}

type_t* eval_builtin_type_xform(builtin_type_xform_t     kind,
                                std::span<type_t* const> type_args,
                                u64                      extra_idx,
                                sema_t&                  sema) {
    type_system_t& ts = sema.types();
    if (type_args.empty() || type_args[0] == nullptr)
        return ts.error_ty();

    type_t* t0 = ts.resolve_type(type_args[0]);

    switch (kind) {
    case builtin_type_xform_t::remove_cv:
        return t0->is_reference() ? t0 : t0->unq;
    case builtin_type_xform_t::remove_const:
        return t0->is_reference() ? t0 : ts.qual_of(t0->unq, static_cast<u8>(t0->quals & ~qual_const));
    case builtin_type_xform_t::remove_volatile:
        return t0->is_reference() ? t0 : ts.qual_of(t0->unq, static_cast<u8>(t0->quals & ~qual_volatile));
    case builtin_type_xform_t::remove_reference:
        return t0->non_ref();
    case builtin_type_xform_t::remove_cvref:
        return t0->non_ref()->unq;
    case builtin_type_xform_t::remove_pointer:
        return (!t0->is_reference() && t0->unq->is_pointer()) ? t0->unq->pointee : t0;
    case builtin_type_xform_t::remove_extent:
        return (!t0->is_reference() && t0->unq->is_array()) ? t0->unq->arr.elem : t0;
    case builtin_type_xform_t::remove_all_extents: {
        type_t* cur = t0;
        while (!cur->is_reference() && cur->unq->is_array())
            cur = cur->unq->arr.elem;
        return cur;
    }
    case builtin_type_xform_t::add_pointer:
        if (t0->is_func() && ((t0->flags & (tyf_const_method | tyf_volatile_method | tyf_lref_method | tyf_rref_method)) != 0))
            return t0;
        return ts.ptr_of(t0->non_ref());
    case builtin_type_xform_t::add_lvalue_reference:
        if (t0->is_void())
            return t0;
        if (t0->is_reference())
            return ts.lref_of(t0->pointee); // reference collapsing!
        return ts.lref_of(t0);
    case builtin_type_xform_t::add_rvalue_reference:
        if (t0->is_void())
            return t0;
        if (t0->is_lvalue_ref())
            return t0; // T& && -> T&
        if (t0->is_rvalue_ref())
            return t0; // T&& && -> T&&
        return ts.rref_of(t0);
    case builtin_type_xform_t::decay:
        return ts.decay(t0);
    case builtin_type_xform_t::make_signed: {
        u8      q = t0->quals;
        type_t* u = t0->unq;
        type_t* r = u;
        if (u->kind == type_kind_t::char_ty || u->kind == type_kind_t::uchar_ty || u->kind == type_kind_t::schar_ty
            || u->kind == type_kind_t::char8_ty)
            r = ts.schar_ty();
        else if (u->kind == type_kind_t::ushort_ty || u->kind == type_kind_t::short_ty
                 || u->kind == type_kind_t::char16_ty)
            r = ts.short_ty();
        else if (u->kind == type_kind_t::uint_ty || u->kind == type_kind_t::int_ty
                 || u->kind == type_kind_t::wchar_ty || u->kind == type_kind_t::char32_ty)
            r = ts.int_ty();
        else if (u->kind == type_kind_t::ulong_ty || u->kind == type_kind_t::long_ty)
            r = ts.long_ty();
        else if (u->kind == type_kind_t::ullong_ty || u->kind == type_kind_t::llong_ty)
            r = ts.llong_ty();
        else if (u->kind == type_kind_t::uint128_ty || u->kind == type_kind_t::int128_ty)
            r = ts.int128_ty();
        else if (u->is_enum()) {
            if (u->size == 1u) r = ts.schar_ty();
            else if (u->size == 2u) r = ts.short_ty();
            else if (u->size == 4u) r = ts.int_ty();
            else r = ts.long_ty();
        }
        return ts.qual_of(r, q);
    }
    case builtin_type_xform_t::make_unsigned: {
        u8      q = t0->quals;
        type_t* u = t0->unq;
        type_t* r = u;
        if (u->kind == type_kind_t::char_ty || u->kind == type_kind_t::schar_ty || u->kind == type_kind_t::uchar_ty
            || u->kind == type_kind_t::char8_ty)
            r = ts.uchar_ty();
        else if (u->kind == type_kind_t::short_ty || u->kind == type_kind_t::ushort_ty
                 || u->kind == type_kind_t::char16_ty)
            r = ts.ushort_ty();
        else if (u->kind == type_kind_t::int_ty || u->kind == type_kind_t::uint_ty
                 || u->kind == type_kind_t::wchar_ty || u->kind == type_kind_t::char32_ty)
            r = ts.uint_ty();
        else if (u->kind == type_kind_t::long_ty || u->kind == type_kind_t::ulong_ty)
            r = ts.ulong_ty();
        else if (u->kind == type_kind_t::llong_ty || u->kind == type_kind_t::ullong_ty)
            r = ts.ullong_ty();
        else if (u->kind == type_kind_t::int128_ty || u->kind == type_kind_t::uint128_ty)
            r = ts.uint128_ty();
        else if (u->is_enum()) {
            if (u->size == 1u) r = ts.uchar_ty();
            else if (u->size == 2u) r = ts.ushort_ty();
            else if (u->size == 4u) r = ts.uint_ty();
            else r = ts.ulong_ty();
        }
        return ts.qual_of(r, q);
    }
    case builtin_type_xform_t::underlying_type:
        if (t0->unq->is_enum() && t0->unq->enm != nullptr)
            return t0->unq->enm->underlying != nullptr ? t0->unq->enm->underlying : ts.int_ty();
        return ts.int_ty();
    case builtin_type_xform_t::type_pack_element:
        if (extra_idx < type_args.size())
            return type_args[static_cast<std::size_t>(extra_idx)];
        return ts.error_ty();
    default:
        return ts.error_ty();
    }
}

} // namespace xf
