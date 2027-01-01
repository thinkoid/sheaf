#include "xf/front/parser.hh"

#include <algorithm>
#include <cstring>
#include <string>
#include <unordered_set>

#include "xf/front/constexpr.hh"

namespace xf {

void parser_t::parse_arg_list(std::vector<expr_t*>& args, tok_kind_t close_tok) {
    if (kind() != close_tok) {
        for (;;) {
            if (kind() == tok_kind_t::l_brace)
                args.push_back(parse_init_list(nullptr));
            else
                args.push_back(parse_assignment_expr());
            if (!match(tok_kind_t::comma))
                break;
            if (close_tok == tok_kind_t::r_brace && kind() == tok_kind_t::r_brace)
                break;
        }
    }
    expect(close_tok, close_tok == tok_kind_t::r_brace ? "'}'" : "')'");
}

bool parser_t::tokens_have_dependent_name(std::size_t lo, std::size_t hi) const noexcept {
    if (m_sema.phase1_max_seq() == 0u)
        return true;

    record_decl_t* cur_cls = m_sema.current_class();
    if (cur_cls != nullptr && cur_cls->is_lambda) {
        field_lookup_t tlk = m_sema.types().lookup_field(cur_cls, m_syms.s___this);
        if (tlk.found() && tlk.field != nullptr && tlk.field->type != nullptr
            && tlk.field->type->non_ref()->unq->is_pointer()) {
            type_t* pt = tlk.field->type->non_ref()->unq->pointee->unq;
            if (pt->is_record() && pt->record != nullptr)
                cur_cls = pt->record;
        }
    }
    const bool in_tmpl_cls = (cur_cls != nullptr && cur_cls->tmpl_info != nullptr);
    const std::size_t end  = hi < m_tok_len ? hi : m_tok_len;

    for (std::size_t i = lo; i < end; ++i) {
        const token_t& tk = m_tok_ptr[i];
        if (tk.kind != tok_kind_t::ident)
            continue;
        if (i > lo) {
            tok_kind_t prev_k = m_tok_ptr[i - 1u].kind;
            if (prev_k == tok_kind_t::dot || prev_k == tok_kind_t::arrow || prev_k == tok_kind_t::colon_colon)
                continue;
        }
        if (tk.sym == sym_kw_this) {
            if (in_tmpl_cls)
                return true;
            continue;
        }
        if (m_sema.is_tmpl_dep_sym(tk.sym))
            return true;
        if (in_tmpl_cls) {
            for (record_decl_t* cr = cur_cls; cr != nullptr; cr = cr->parent_rec) {
                if (m_sema.types().lookup_field(cr, tk.sym).found()
                    || m_sema.lookup_in_record(cr, tk.sym) != nullptr
                    || m_sema.lookup_template_in_record(cr, tk.sym) != nullptr) {
                    return true;
                }
            }
        }
        if (m_sema.maybe_template_name(tk.sym)) {
            if (template_decl_t* t = m_sema.lookup_template(tk.sym); t != nullptr && t->is_tmpl_param)
                return true;
        }
    }

    return false;
}

bool parser_t::try_parse_qualified_scope(qual_scope_t& out) {
    out = {};
    if (!cpp_mode())
        return false;

    parse_tx_t tx(*this);

    bool           global_root = false;
    ns_decl_t*     cur_ns      = nullptr;
    record_decl_t* cur_rec     = nullptr;
    enum_decl_t*   cur_enm     = nullptr;
    sym_id_t       last_sym    = sym_invalid;

    if (match(tok_kind_t::colon_colon)) {
        global_root = true;
        cur_ns      = m_sema.tu().global_ns;
    }

    bool any_step = global_root;

    // C++11 `decltype(expr)::` nested-name-specifier root!
    if (!any_step && at_sym(sym_kw_decltype) && peek().kind == tok_kind_t::l_paren) {
        parse_tx_t dt_tx(*this);
        decl_spec_t dds = parse_decl_specs();
        if (dds.base_type != nullptr && !dds.base_type->is_error() && match(tok_kind_t::colon_colon)) {
            type_t* dt = dds.base_type->non_ref()->unq;
            if (dt->is_record() && dt->record != nullptr) {
                dt_tx.commit();
                cur_rec  = m_sema.ensure_record_complete(dt->record);
                any_step = true;
            } else if (dt->is_enum() && dt->enm != nullptr) {
                dt_tx.commit();
                cur_enm  = dt->enm;
                any_step = true;
            }
        }
    }

    for (;;) {
        if (cur_rec != nullptr)
            cur_rec = m_sema.ensure_record_complete(cur_rec);
        if (any_step && at_sym(sym_kw_template))
            advance();
        // Qualified template-id scope segment: `ns::Box<int>::` or `Box<int>::`!
        if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less) {
            template_decl_t* td = nullptr;
            if (cur_rec != nullptr)
                td = m_sema.lookup_template_in_record(cur_rec, cur().sym);
            else if (cur_ns != nullptr)
                td = m_sema.lookup_template_in_namespace(cur_ns, cur().sym, true);
            else
                td = m_sema.lookup_template(cur().sym);
            if (td != nullptr && (td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)) {
                parse_tx_t step_tx(*this);
                span_t tsp{cur().offset, cur().offset + cur().len};
                advance();
                std::vector<template_arg_t> targs;
                if (parse_template_arg_list(targs) && m_pending_gt == 0u && match(tok_kind_t::colon_colon)) {
                    step_tx.commit();
                    type_t* inst = instantiate_class_or_alias(td, targs, tsp);
                    if (inst != nullptr && inst->is_record()) {
                        cur_rec  = inst->record;
                        cur_ns   = nullptr;
                        cur_enm  = nullptr;
                        last_sym = td->name;
                        any_step = true;
                        continue;
                    }
                    if (inst != nullptr && inst->is_enum()) {
                        cur_enm  = inst->enm;
                        cur_rec  = nullptr;
                        cur_ns   = nullptr;
                        last_sym = td->name;
                        any_step = true;
                        continue;
                    }
                }
                break;
            }
        }

        if (kind() != tok_kind_t::ident || peek().kind != tok_kind_t::colon_colon)
            break;

        sym_id_t seg = cur().sym;
        last_sym     = seg;

        if (cur_rec != nullptr) {
            decl_t* sub = m_sema.lookup_in_record(cur_rec, seg);
            if (sub == nullptr && cur_rec == m_sema.current_class()) {
                sub = m_sema.lookup_ordinary(seg);
                if (sub == nullptr)
                    sub = m_sema.lookup_tag(seg);
            }
            if (sub != nullptr && sub->kind == decl_kind_t::record_decl) {
                cur_rec = sub->record;
                advance();
                advance();
                any_step = true;
                continue;
            }
            if (sub != nullptr && sub->kind == decl_kind_t::enum_decl) {
                cur_enm = sub->enm;
                cur_rec = nullptr;
                advance();
                advance();
                any_step = true;
                continue;
            }
            if (sub != nullptr && sub->kind == decl_kind_t::typedef_decl && sub->type != nullptr && sub->type->is_record()) {
                cur_rec = sub->type->record;
                advance();
                advance();
                any_step = true;
                continue;
            }
            if (sub != nullptr && sub->kind == decl_kind_t::typedef_decl && sub->type != nullptr && sub->type->is_enum()) {
                cur_enm = sub->type->enm;
                cur_rec = nullptr;
                advance();
                advance();
                any_step = true;
                continue;
            }
            break;
        }

        if (cur_enm != nullptr)
            break;

        if (cur_ns != nullptr) {
            if (ns_decl_t* sub_ns = m_sema.lookup_sub_namespace(cur_ns, seg)) {
                cur_ns = sub_ns;
                advance();
                advance();
                any_step = true;
                continue;
            }
            if (decl_t* d = m_sema.lookup_in_namespace(cur_ns, seg, true)) {
                if (d->kind == decl_kind_t::record_decl) {
                    cur_rec = d->record;
                    cur_ns  = nullptr;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
                if (d->kind == decl_kind_t::enum_decl) {
                    cur_enm = d->enm;
                    cur_ns  = nullptr;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
                if (d->kind == decl_kind_t::typedef_decl && d->type != nullptr && d->type->is_record()) {
                    cur_rec = d->type->record;
                    cur_ns  = nullptr;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
                if (d->kind == decl_kind_t::typedef_decl && d->type != nullptr && d->type->is_enum()) {
                    cur_enm = d->type->enm;
                    cur_ns  = nullptr;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
            }
            break;
        }

        // First unqualified segment before `::`: search current class, lexical scopes, enclosing namespaces.
        if (record_decl_t* cc = m_sema.current_class()) {
            if (cc->name == seg) {
                cur_rec = cc;
                advance();
                advance();
                any_step = true;
                continue;
            }
            if (decl_t* d = m_sema.lookup_in_record(cc, seg)) {
                if (d->kind == decl_kind_t::record_decl) {
                    cur_rec = d->record;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
                if (d->kind == decl_kind_t::enum_decl) {
                    cur_enm = d->enm;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
                if (d->kind == decl_kind_t::typedef_decl && d->type != nullptr && d->type->is_record()) {
                    cur_rec = d->type->record;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
                if (d->kind == decl_kind_t::typedef_decl && d->type != nullptr && d->type->is_enum()) {
                    cur_enm = d->type->enm;
                    advance();
                    advance();
                    any_step = true;
                    continue;
                }
            }
        }

        bool resolved = false;
        for (ns_decl_t* ns = m_sema.current_ns(); ns != nullptr; ns = ns->parent) {
            if (ns_decl_t* sub_ns = m_sema.lookup_sub_namespace(ns, seg)) {
                cur_ns   = sub_ns;
                resolved = true;
                break;
            }
        }
        if (!resolved) {
            if (decl_t* td = m_sema.lookup_type(seg)) {
                if (td->kind == decl_kind_t::record_decl) {
                    cur_rec  = td->record;
                    resolved = true;
                } else if (td->kind == decl_kind_t::enum_decl) {
                    cur_enm  = td->enm;
                    resolved = true;
                } else if (td->kind == decl_kind_t::typedef_decl && td->type != nullptr && td->type->is_record()) {
                    cur_rec  = td->type->record;
                    resolved = true;
                } else if (td->kind == decl_kind_t::typedef_decl && td->type != nullptr && td->type->is_enum()) {
                    cur_enm  = td->type->enm;
                    resolved = true;
                }
            }
        }

        if (!resolved)
            break;

        advance(); // seg
        advance(); // ::
        any_step = true;
    }

    if (!any_step)
        return false;

    if (cur_rec != nullptr)
        cur_rec = m_sema.ensure_record_complete(cur_rec);

    out.global_root = global_root;
    out.ns          = cur_ns;
    out.rec         = cur_rec;
    out.enm         = cur_enm;
    out.last_sym    = last_sym;
    out.found       = true;
    tx.commit();

    return true;
}

type_t* parser_t::try_parse_qualified_type() {
    if (!cpp_mode())
        return nullptr;

    parse_tx_t tx(*this);

    qual_scope_t qs;
    if (!try_parse_qualified_scope(qs))
        return nullptr;

    if (at_sym(sym_kw_template))
        advance();

    if (kind() != tok_kind_t::ident)
        return nullptr;

    sym_id_t leaf = cur().sym;
    span_t   lsp{cur().offset, cur().offset + cur().len};

    if (peek().kind == tok_kind_t::less) {
        template_decl_t* td = nullptr;
        if (qs.rec != nullptr)
            td = m_sema.lookup_template_in_record(qs.rec, leaf);
        else if (qs.ns != nullptr)
            td = m_sema.lookup_template_in_namespace(qs.ns, leaf, true);
        if (td != nullptr && (td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)) {
            advance();
            std::vector<template_arg_t> targs;
            if (parse_template_arg_list(targs)) {
                bool defer_self = (td->kind == tmpl_kind_t::class_tmpl
                                   && (m_pending_gt > 0u || kind() != tok_kind_t::colon_colon));
                type_t* inst = instantiate_class_or_alias(td, targs, lsp, defer_self);
                if (inst != nullptr) {
                    if (!inst->is_error())
                        tx.commit();
                    return inst;
                }
            }
            return nullptr;
        }
    }

    decl_t*  d    = nullptr;
    if (qs.rec != nullptr) {
        d = m_sema.lookup_in_record(qs.rec, leaf);
        if (d == nullptr && qs.rec == m_sema.current_class()) {
            d = m_sema.lookup_ordinary(leaf);
            if (d == nullptr)
                d = m_sema.lookup_tag(leaf);
        }
    } else if (qs.ns != nullptr) {
        d = m_sema.lookup_in_namespace(qs.ns, leaf, true);
    }

    if (d != nullptr && (d->kind == decl_kind_t::record_decl || d->kind == decl_kind_t::enum_decl
                         || d->kind == decl_kind_t::typedef_decl)) {
        advance();
        tx.commit();
        return d->type;
    }

    return nullptr;
}

sym_id_t parser_t::parse_operator_name(cxx_op_t& out_op, type_t*& out_conv_ty) {
    out_op      = cxx_op_t::none;
    out_conv_ty = nullptr;
    advance(); // 'operator'

    interner_t& in = m_sema.interner();

    if (at_sym(sym_kw_new)) {
        advance();
        if (match(tok_kind_t::l_bracket)) {
            expect(tok_kind_t::r_bracket, "']'");
            out_op = cxx_op_t::op_new_arr;
            return in.intern("operator new[]");
        }
        out_op = cxx_op_t::op_new;
        return in.intern("operator new");
    }

    if (at_sym(sym_kw_delete)) {
        advance();
        if (match(tok_kind_t::l_bracket)) {
            expect(tok_kind_t::r_bracket, "']'");
            out_op = cxx_op_t::op_delete_arr;
            return in.intern("operator delete[]");
        }
        out_op = cxx_op_t::op_delete;
        return in.intern("operator delete");
    }

    if (kind() == tok_kind_t::str_lit) {
        // C++11 user-defined literal operator: `operator""sv` or `operator"" _km`
        std::string nm = "operator\"\"";
        std::string_view sv = in.view(cur().sym);
        std::size_t q1 = sv.rfind('"');
        if (q1 != std::string_view::npos && q1 + 1u < sv.size())
            nm += sv.substr(q1 + 1u);
        advance();
        if (kind() == tok_kind_t::ident) {
            nm += in.view(cur().sym);
            advance();
        }
        out_op = cxx_op_t::none;
        return in.intern(nm);
    }

    switch (kind()) {
    case tok_kind_t::plus:               advance(); out_op = cxx_op_t::plus;       return in.intern("operator+");
    case tok_kind_t::minus:              advance(); out_op = cxx_op_t::minus;      return in.intern("operator-");
    case tok_kind_t::star:               advance(); out_op = cxx_op_t::mul;        return in.intern("operator*");
    case tok_kind_t::slash:              advance(); out_op = cxx_op_t::div;        return in.intern("operator/");
    case tok_kind_t::percent:            advance(); out_op = cxx_op_t::mod;        return in.intern("operator%");
    case tok_kind_t::caret:              advance(); out_op = cxx_op_t::bit_xor;    return in.intern("operator^");
    case tok_kind_t::amp:                advance(); out_op = cxx_op_t::bit_and;    return in.intern("operator&");
    case tok_kind_t::pipe:               advance(); out_op = cxx_op_t::bit_or;     return in.intern("operator|");
    case tok_kind_t::tilde:              advance(); out_op = cxx_op_t::bit_not;    return in.intern("operator~");
    case tok_kind_t::bang:               advance(); out_op = cxx_op_t::log_not;    return in.intern("operator!");
    case tok_kind_t::eq:                 advance(); out_op = cxx_op_t::assign;     return in.intern("operator=");
    case tok_kind_t::less:               advance(); out_op = cxx_op_t::lt;         return in.intern("operator<");
    case tok_kind_t::greater:            advance(); out_op = cxx_op_t::gt;         return in.intern("operator>");
    case tok_kind_t::plus_eq:            advance(); out_op = cxx_op_t::plus_eq;    return in.intern("operator+=");
    case tok_kind_t::minus_eq:           advance(); out_op = cxx_op_t::minus_eq;   return in.intern("operator-=");
    case tok_kind_t::star_eq:            advance(); out_op = cxx_op_t::mul_eq;     return in.intern("operator*=");
    case tok_kind_t::slash_eq:           advance(); out_op = cxx_op_t::div_eq;     return in.intern("operator/=");
    case tok_kind_t::percent_eq:         advance(); out_op = cxx_op_t::mod_eq;     return in.intern("operator%=");
    case tok_kind_t::caret_eq:           advance(); out_op = cxx_op_t::bit_xor_eq; return in.intern("operator^=");
    case tok_kind_t::amp_eq:             advance(); out_op = cxx_op_t::bit_and_eq; return in.intern("operator&=");
    case tok_kind_t::pipe_eq:            advance(); out_op = cxx_op_t::bit_or_eq;  return in.intern("operator|=");
    case tok_kind_t::less_less:          advance(); out_op = cxx_op_t::shl;        return in.intern("operator<<");
    case tok_kind_t::greater_greater:    advance(); out_op = cxx_op_t::shr;        return in.intern("operator>>");
    case tok_kind_t::less_less_eq:       advance(); out_op = cxx_op_t::shl_eq;     return in.intern("operator<<=");
    case tok_kind_t::greater_greater_eq: advance(); out_op = cxx_op_t::shr_eq;     return in.intern("operator>>=");
    case tok_kind_t::eq_eq:              advance(); out_op = cxx_op_t::eq;         return in.intern("operator==");
    case tok_kind_t::bang_eq:            advance(); out_op = cxx_op_t::ne;         return in.intern("operator!=");
    case tok_kind_t::less_eq:            advance(); out_op = cxx_op_t::le;         return in.intern("operator<=");
    case tok_kind_t::greater_eq:         advance(); out_op = cxx_op_t::ge;         return in.intern("operator>=");
    case tok_kind_t::spaceship:          advance(); out_op = cxx_op_t::spaceship;  return in.intern("operator<=>");
    case tok_kind_t::amp_amp:            advance(); out_op = cxx_op_t::log_and;    return in.intern("operator&&");
    case tok_kind_t::pipe_pipe:          advance(); out_op = cxx_op_t::log_or;     return in.intern("operator||");
    case tok_kind_t::plus_plus:          advance(); out_op = cxx_op_t::inc;        return in.intern("operator++");
    case tok_kind_t::minus_minus:        advance(); out_op = cxx_op_t::dec;        return in.intern("operator--");
    case tok_kind_t::comma:              advance(); out_op = cxx_op_t::comma;      return in.intern("operator,");
    case tok_kind_t::arrow_star:         advance(); out_op = cxx_op_t::arrow_star; return in.intern("operator->*");
    case tok_kind_t::arrow:              advance(); out_op = cxx_op_t::arrow;      return in.intern("operator->");
    case tok_kind_t::l_paren:
        advance();
        expect(tok_kind_t::r_paren, "')'");
        out_op = cxx_op_t::call;
        return in.intern("operator()");
    case tok_kind_t::l_bracket:
        advance();
        expect(tok_kind_t::r_bracket, "']'");
        out_op = cxx_op_t::subscript;
        return in.intern("operator[]");
    default: {
        // Conversion operator: `operator Type()`
        decl_spec_t ds = parse_decl_specs();
        type_t*     ct = ds.base_type;
        while (kind() == tok_kind_t::star || kind() == tok_kind_t::amp || kind() == tok_kind_t::amp_amp) {
            if (match(tok_kind_t::star)) {
                ct = m_sema.types().ptr_of(ct);
                if (at_sym(sym_kw_const)) { advance(); ct = m_sema.types().qual_of(ct, qual_const); }
            } else if (match(tok_kind_t::amp)) {
                ct = m_sema.types().lref_of(ct);
            } else if (match(tok_kind_t::amp_amp)) {
                ct = m_sema.types().rref_of(ct);
            }
        }
        out_op      = cxx_op_t::conv;
        out_conv_ty = ct;
        return in.intern("operator_conv");
    }
    }
}

void parser_t::parse_namespace_decl(std::vector<decl_t*>& out, bool is_inline) {
    u32 start_off = cur().offset;
    advance(); // 'namespace'
    skip_attributes();

    // Namespace alias: `namespace Alias = A::B;`
    if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::eq) {
        sym_id_t alias = cur().sym;
        advance(); // alias
        advance(); // '='

        ns_decl_t* target = match(tok_kind_t::colon_colon) ? m_sema.tu().global_ns : m_sema.current_ns();
        while (kind() == tok_kind_t::ident) {
            sym_id_t seg = cur().sym;
            advance();
            ns_decl_t* next = m_sema.lookup_sub_namespace(target, seg);
            if (next == nullptr) {
                for (ns_decl_t* up = target; up != nullptr && next == nullptr; up = up->parent)
                    next = m_sema.lookup_sub_namespace(up, seg);
            }
            target = next;
            if (!match(tok_kind_t::colon_colon))
                break;
        }
        expect(tok_kind_t::semi, "';'");

        if (target != nullptr)
            m_sema.add_ns_alias(m_sema.current_ns(), alias, target);
        return;
    }

    // Anonymous or nested namespace: `namespace A::B::inline C { ... }`
    u32 depth_pushed = 0u;
    if (kind() == tok_kind_t::l_brace) {
        m_sema.enter_namespace(sym_invalid, is_inline, true, span_t{start_off, cur().offset});
        m_sema.push_scope();
        ++depth_pushed;
    } else {
        for (;;) {
            bool seg_inline = is_inline;
            is_inline       = false;
            if (at_sym(sym_kw_inline)) {
                seg_inline = true;
                advance();
            }
            skip_attributes();
            sym_id_t nm = sym_invalid;
            if (kind() == tok_kind_t::ident) {
                nm = cur().sym;
                advance();
            }
            skip_attributes();
            m_sema.enter_namespace(nm, seg_inline, false, span_t{start_off, cur().offset});
            m_sema.push_scope();
            ++depth_pushed;

            if (!match(tok_kind_t::colon_colon))
                break;
        }
    }

    // Track innermost namespace scope depth so reopened namespaces resolve in O(1) via ns_hash_find
    // without copying all existing namespace members into lexical binding_t/UndoLog chains.
    const u32 prev_ns_depth = m_sema.ns_scope_depth();
    m_sema.set_ns_scope_depth(m_sema.scope_depth());

    expect(tok_kind_t::l_brace, "'{'");
    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        std::size_t before = m_pos;
        parse_top_level_decl(out);
        if (m_pos == before && !at_eof() && kind() != tok_kind_t::r_brace)
            sync_to_stmt_or_semi();
    }
    expect(tok_kind_t::r_brace, "'}'");

    m_sema.set_ns_scope_depth(prev_ns_depth);
    for (u32 i = 0; i < depth_pushed; ++i) {
        m_sema.pop_scope();
        m_sema.leave_namespace();
    }
}

void parser_t::parse_using_decl(std::vector<decl_t*>& out,
                                std::vector<template_decl_t*>* out_member_tmpls,
                                std::vector<decl_t*>*          out_methods,
                                access_t                       cur_acc) {
    u32 start_off = cur().offset;
    advance(); // 'using'

    // `using namespace A::B;`
    if (at_sym(sym_kw_namespace)) {
        advance();
        ns_decl_t* cur_ns = match(tok_kind_t::colon_colon) ? m_sema.tu().global_ns : nullptr;
        while (kind() == tok_kind_t::ident) {
            sym_id_t seg = cur().sym;
            advance();
            if (cur_ns != nullptr) {
                cur_ns = m_sema.lookup_sub_namespace(cur_ns, seg);
            } else {
                for (ns_decl_t* ns = m_sema.current_ns(); ns != nullptr; ns = ns->parent) {
                    if (ns_decl_t* sub = m_sema.lookup_sub_namespace(ns, seg)) {
                        cur_ns = sub;
                        break;
                    }
                }
            }
            if (!match(tok_kind_t::colon_colon))
                break;
        }
        expect(tok_kind_t::semi, "';'");
        if (cur_ns != nullptr)
            m_sema.add_using_namespace(cur_ns);
        return;
    }

    // Type alias: `using Alias [attrs] = Type;`
    if (kind() == tok_kind_t::ident) {
        std::size_t save_u = m_pos;
        sym_id_t    alias_name = cur().sym;
        span_t      sp{cur().offset, cur().offset + cur().len};
        advance(); // name
        skip_attributes();
        if (match(tok_kind_t::eq)) {
            std::size_t rhs_lo = m_pos;
            type_t*     ty     = nullptr;
            // ISO C++ [temp.inst]/2: inside a class body, `using Alias = [qual::]ClassTmpl<Args>;`
            // does NOT require `ClassTmpl<Args>` to be complete (e.g. `vector<bool>::pointer = __bit_iterator<vector, false>`
            // declared before `vector<bool>::__storage_pointer`!). Defer body instantiation until needed!
            if (m_sema.current_class() != nullptr) {
                parse_tx_t   dtx(*this);
                qual_scope_t dqs;
                bool         has_dq = false;
                if (kind() == tok_kind_t::colon_colon
                    || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
                    has_dq = try_parse_qualified_scope(dqs);
                }
                if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less) {
                    template_decl_t* dtd = has_dq
                                               ? (dqs.rec ? m_sema.lookup_template_in_record(dqs.rec, cur().sym)
                                                          : m_sema.lookup_template_in_namespace(dqs.ns, cur().sym, true))
                                               : m_sema.lookup_template(cur().sym);
                    while (dtd != nullptr && dtd->alias_target != nullptr)
                        dtd = dtd->alias_target;
                    if (dtd != nullptr && dtd->kind == tmpl_kind_t::class_tmpl) {
                        span_t tsp{cur().offset, cur().offset + cur().len};
                        advance();
                        std::vector<template_arg_t> dtargs;
                        if (parse_template_arg_list(dtargs) && m_pending_gt == 0u
                            && kind() == tok_kind_t::semi) {
                            ty = instantiate_class_or_alias(dtd, dtargs, tsp, true);
                            dtx.commit();
                        }
                    }
                }
            }
            if (ty == nullptr)
                ty = parse_type_name();
            expect(tok_kind_t::semi, "';'");

            decl_t* td     = m_sema.make_decl(decl_kind_t::typedef_decl, alias_name, sp, ty);
            td->storage    = sc_typedef;
            td->parent_ns  = m_sema.current_ns();
            td->parent_rec = m_sema.current_class();
            if (m_sema.phase1_max_seq() != 0u && tokens_have_dependent_name(rhs_lo, m_pos))
                td->flags |= decl_flag_tmpl_dep;
            m_sema.declare_ordinary(td);
            out.push_back(td);
            return;
        }
        m_pos = save_u;
    }

    // Using-declaration (C++17 comma-separated declarator list): `using [typename] A::B::sym, C::sym;`
    for (;;) {
        if (at_sym(sym_kw_typename))
            advance();
        qual_scope_t qs;
        try_parse_qualified_scope(qs);
        sym_id_t leaf = sym_invalid;
        if (at_sym(sym_kw_operator)) {
            cxx_op_t opk{};
            type_t*  cty = nullptr;
            leaf         = parse_operator_name(opk, cty);
        } else if (kind() == tok_kind_t::ident) {
            leaf = cur().sym;
            advance();
        }
        skip_attributes();

        decl_t*                       target = nullptr;
        template_decl_t*              tmpl   = nullptr;
        std::vector<template_decl_t*> ns_tmpls;
        bool                          inherited_ctors = false;
        if (qs.rec != nullptr) {
            bool is_inherited_ctor = false;
            if (m_sema.current_class() != nullptr && leaf != sym_invalid) {
                if (leaf == qs.rec->name || leaf == qs.last_sym) {
                    is_inherited_ctor = true;
                } else if (decl_t* lt = m_sema.lookup_type(leaf);
                           lt != nullptr && lt->type != nullptr && lt->type->unq->is_record()
                           && lt->type->unq->record == qs.rec) {
                    is_inherited_ctor = true;
                }
            }
            if (is_inherited_ctor) {
                // C++11 inheriting constructors: `using Base::Base;` or `using Alias::Alias;`
                // Synthesize a derived-owned constructor forwarding to `Base`'s constructor so that
                // `Derived`'s vtable pointer, other bases, and default member initializers are set up!
                inherited_ctors = true;
                record_decl_t* cur_cls = m_sema.current_class();
                if (out_methods != nullptr && cur_cls != nullptr) {
                    for (u32 mi = 0; mi < qs.rec->method_count; ++mi) {
                        decl_t* m = qs.rec->methods[mi];
                        if (m == nullptr || !m->is_ctor() || (m->cxx_flags & df_implicit) != 0)
                            continue;
                        if (m == qs.rec->copy_ctor || m == qs.rec->move_ctor)
                            continue;
                        if (m->type == nullptr || !m->type->is_func())
                            continue;
                        decl_t* ic     = m_sema.make_decl(decl_kind_t::func_decl, cur_cls->name, m->span, m->type);
                        ic->parent_rec = cur_cls;
                        ic->parent_ns  = cur_cls->parent_ns;
                        // ISO C++17 [namespace.udecl]/15 (P0136R1): an inherited constructor retains the access
                        // of the base class constructor, not the access of the using-declaration.
                        ic->access     = m->access;
                        ic->storage    = sc_inline;
                        ic->cxx_flags  = df_ctor | df_is_method | df_in_class_defined | df_is_defined
                                       | (m->cxx_flags & (df_explicit | df_constexpr | df_consteval | df_deleted | df_constrained));
                        u32 pc         = m->type->fn.param_count;
                        ic->fn.param_count = pc;
                        std::vector<expr_t*> fwd_args;
                        fwd_args.reserve(pc);
                        if (pc > 0u) {
                            ic->fn.params = m_sema.tu().sema_arena.alloc_array<decl_t*>(pc);
                            for (u32 pi = 0u; pi < pc; ++pi) {
                                type_t*  pty = m->type->fn.params[pi];
                                sym_id_t pnm = (m->fn.params != nullptr && pi < m->fn.param_count && m->fn.params[pi] != nullptr)
                                                   ? m->fn.params[pi]->name
                                                   : sym_invalid;
                                decl_t*  pd  = m_sema.make_decl(decl_kind_t::param_decl, pnm, m->span, pty);
                                ic->fn.params[pi] = pd;
                                expr_t*  ref      = m_sema.make_decl_ref_direct(pd, m->span);
                                if (pty != nullptr && !pty->is_lvalue_ref()
                                    && (pty->is_rvalue_ref() || pty->is_record())) {
                                    ref->flags &= ~ef_lvalue;
                                    ref->flags |= ef_xvalue;
                                }
                                fwd_args.push_back(ref);
                            }
                            if (m->fn.default_args != nullptr) {
                                ic->fn.default_args = m_sema.tu().sema_arena.alloc_array<expr_t*>(pc);
                                std::memcpy(ic->fn.default_args, m->fn.default_args, pc * sizeof(expr_t*));
                            }
                        }
                        expr_t* base_ce      = m_sema.make_expr(expr_kind_t::construct_ex, m->span, qs.rec->self_type);
                        base_ce->ctor.ctor   = m;
                        base_ce->ctor.arg_count = static_cast<u32>(fwd_args.size());
                        if (!fwd_args.empty()) {
                            base_ce->ctor.args = m_sema.tu().ast_arena.alloc_array<expr_t*>(fwd_args.size());
                            std::memcpy(base_ce->ctor.args, fwd_args.data(), fwd_args.size() * sizeof(expr_t*));
                        }
                        ctor_init_t* ci      = m_sema.tu().sema_arena.make<ctor_init_t>();
                        ci->is_base          = true;
                        ci->is_inherited     = true;
                        ci->base_cls         = qs.rec;
                        ci->span             = m->span;
                        ci->init_expr        = base_ce;
                        ic->fn.ctor_inits    = ci;
                        ic->fn.ctor_init_count = 1u;
                        ic->fn.body          = m_sema.make_stmt(stmt_kind_t::compound_st, m->span);
                        out_methods->push_back(ic);
                    }
                }
                if (out_member_tmpls != nullptr) {
                    for (u32 mi = 0; mi < qs.rec->member_template_count; ++mi) {
                        for (template_decl_t* t = qs.rec->member_templates[mi]; t != nullptr; t = t->next_overload) {
                            if (!t->is_ctor)
                                continue;
                            auto* cp            = m_sema.tu().sema_arena.make<template_decl_t>(*t);
                            cp->next_overload   = nullptr;
                            cp->insts           = nullptr;
                            cp->inst_hash_slots = nullptr;
                            cp->inst_hash_cap   = 0u;
                            cp->inst_count      = 0u;
                            cp->alias_target    = t->alias_target != nullptr ? t->alias_target : t;
                            out_member_tmpls->push_back(cp);
                            m_sema.add_live_member_tmpl(m_sema.current_class(), cp);
                        }
                    }
                }
            } else {
                target = m_sema.lookup_in_record(qs.rec, leaf);
                tmpl   = m_sema.lookup_template_in_record(qs.rec, leaf);
                if (m_sema.current_class() != nullptr && leaf != sym_invalid) {
                    if (m_sema.types().lookup_field(qs.rec, leaf).found()) {
                        inherited_ctors = true;
                        m_sema.add_using_field_access(m_sema.current_class(), leaf, cur_acc);
                    }
                    std::vector<decl_t*> base_ms;
                    m_sema.types().lookup_methods(qs.rec, leaf, base_ms);
                    if (!base_ms.empty() || m_sema.interner().view(leaf) == "operator=") {
                        inherited_ctors = true;
                        if (out_methods != nullptr) {
                            for (decl_t* bm : base_ms) {
                                if (bm == nullptr || bm->is_ctor() || bm->is_dtor())
                                    continue;
                                if (bm == qs.rec->copy_assign || bm == qs.rec->move_assign)
                                    continue;
                                out_methods->push_back(bm);
                            }
                        }
                    }
                }
            }
        } else if (qs.ns != nullptr) {
            target = m_sema.lookup_in_namespace(qs.ns, leaf, true);
            m_sema.collect_templates_in_namespace(qs.ns, leaf, ns_tmpls);
            if (!ns_tmpls.empty())
                tmpl = ns_tmpls[0];
        }

        if (target != nullptr)
            m_sema.add_using_decl(target, leaf);
        if (tmpl != nullptr) {
            if (m_sema.current_class() != nullptr && out_member_tmpls != nullptr) {
                for (template_decl_t* t = tmpl; t != nullptr; t = t->next_overload) {
                    auto* cp            = m_sema.tu().sema_arena.make<template_decl_t>(*t);
                    cp->next_overload   = nullptr;
                    cp->insts           = nullptr;
                    cp->inst_hash_slots = nullptr;
                    cp->inst_hash_cap   = 0u;
                    cp->inst_count      = 0u;
                    cp->alias_target    = t->alias_target != nullptr ? t->alias_target : t;
                    out_member_tmpls->push_back(cp);
                    m_sema.add_live_member_tmpl(m_sema.current_class(), cp);
                }
            } else if (ns_tmpls.size() > 1u) {
                // Multiple namespace overload lists (e.g. `namespace std` + `inline namespace __1` for `using std::swap;`):
                // chain shallow arena copies so neither namespace's overload list is mutated.
                template_decl_t* head = nullptr;
                template_decl_t* tail = nullptr;
                for (template_decl_t* th : ns_tmpls) {
                    for (template_decl_t* t = th; t != nullptr; t = t->next_overload) {
                        auto* cp            = m_sema.tu().sema_arena.make<template_decl_t>(*t);
                        cp->next_overload   = nullptr;
                        cp->insts           = nullptr;
                        cp->inst_hash_slots = nullptr;
                        cp->inst_hash_cap   = 0u;
                        cp->inst_count      = 0u;
                        cp->alias_target    = t->alias_target != nullptr ? t->alias_target : t;
                        if (tail != nullptr)
                            tail->next_overload = cp;
                        else
                            head = cp;
                        tail = cp;
                    }
                }
                if (head != nullptr)
                    m_sema.declare_template(head);
            } else {
                m_sema.declare_template(tmpl);
            }
        }
        if (!inherited_ctors && target == nullptr && tmpl == nullptr && leaf != sym_invalid)
            m_sema.error(span_t{start_off, cur().offset}, "cannot resolve using-declaration");

        if (!match(tok_kind_t::comma))
            break;
    }
    expect(tok_kind_t::semi, "';'");
}

void parser_t::parse_extern_c(std::vector<decl_t*>& out) {
    advance(); // 'extern'
    std::string_view lang = m_sema.interner().view(cur().sym);
    advance(); // "C" or "C++"

    bool is_c = (lang.find("\"C\"") != std::string_view::npos);
    bool prev = m_sema.in_extern_c();
    m_sema.set_extern_c(is_c);

    if (match(tok_kind_t::l_brace)) {
        while (!at_eof() && kind() != tok_kind_t::r_brace) {
            std::size_t before = m_pos;
            parse_top_level_decl(out);
            if (m_pos == before && !at_eof() && kind() != tok_kind_t::r_brace)
                sync_to_stmt_or_semi();
        }
        expect(tok_kind_t::r_brace, "'}'");
    } else {
        parse_top_level_decl(out);
    }

    m_sema.set_extern_c(prev);
}

void parser_t::parse_structured_binding(const decl_spec_t& ds, std::vector<decl_t*>& out) {
    u32  start_off = cur().offset;
    bool is_lref   = match(tok_kind_t::amp);
    bool is_rref   = !is_lref && match(tok_kind_t::amp_amp);
    bool is_ref    = is_lref || is_rref;

    expect(tok_kind_t::l_bracket, "'['");
    std::vector<std::pair<sym_id_t, span_t>> names;
    while (!at_eof() && kind() != tok_kind_t::r_bracket) {
        if (kind() == tok_kind_t::ident) {
            names.emplace_back(cur().sym, span_t{cur().offset, cur().offset + cur().len});
            advance();
        }
        if (!match(tok_kind_t::comma))
            break;
    }
    expect(tok_kind_t::r_bracket, "']'");

    expr_t* init = nullptr;
    if (match(tok_kind_t::eq)) {
        init = parse_initializer(nullptr);
    } else if (match(tok_kind_t::l_paren)) {
        init = parse_assignment_expr();
        expect(tok_kind_t::r_paren, "')'");
    } else if (kind() == tok_kind_t::l_brace) {
        expr_t* il = parse_init_list(nullptr);
        init       = il->aux > 0u ? il->init_list.items[0] : il;
    }

    if (init == nullptr) {
        m_sema.error(span_t{start_off, cur().offset}, "structured binding requires an initializer");
        return;
    }

    type_t* pat = ds.base_type;
    if (is_lref)
        pat = m_sema.types().lref_of(pat);
    else if (is_rref)
        pat = m_sema.types().rref_of(pat);

    type_t* back_ty = m_sema.deduce_auto_type(pat, init, init->span);
    sym_id_t bname  = m_sema.interner().intern("__sb_" + std::to_string(start_off));
    decl_t*  bvar   = m_sema.make_decl(decl_kind_t::var_decl, bname, span_t{start_off, cur().offset}, back_ty);
    bvar->init      = init;
    bvar->cxx_flags = ds.cxx_flags;

    type_t*              val_ty = back_ty->non_ref();
    std::vector<decl_t*> bindings;
    bindings.reserve(names.size());

    if (val_ty->is_array()) {
        for (std::size_t i = 0; i < names.size(); ++i) {
            type_t* ety = m_sema.types().qual_of(val_ty->arr.elem, val_ty->quals);
            type_t* bty = is_ref ? m_sema.types().lref_of(ety) : ety;
            expr_t* br  = m_sema.make_decl_ref_direct(bvar, names[i].second);
            expr_t* idx = m_sema.make_int_lit(i, true, names[i].second, m_sema.types().size_ty());
            expr_t* sub = m_sema.check_subscript(br, idx, names[i].second);

            decl_t* bd  = m_sema.make_decl(decl_kind_t::var_decl, names[i].first, names[i].second, bty);
            bd->init    = sub;
            bd->cxx_flags = ds.cxx_flags | (is_ref ? df_ref_binding : df_none);
            m_sema.declare_ordinary(bd);
            bindings.push_back(bd);
        }
    } else if (val_ty->is_record() && val_ty->record != nullptr) {
        // ISO C++17 [dcl.struct.bind]/3: tuple-like protocol (`std::tuple_size<E>` + `get<I>`).
        if (!decompose_tuple_binding(bvar, val_ty, is_ref, ds.cxx_flags, names, bindings,
                                     span_t{start_off, cur().offset})) {
            record_decl_t* rec = val_ty->record;
            if (names.size() != rec->field_count) {
                m_sema.error(span_t{start_off, cur().offset}, "structured binding count does not match record fields");
            }
            u32 n = std::min<u32>(static_cast<u32>(names.size()), rec->field_count);
            for (u32 i = 0; i < n; ++i) {
                const field_t& f   = rec->fields[i];
                type_t*        fty = f.type->is_reference() ? f.type : m_sema.types().qual_of(f.type, val_ty->quals);
                type_t*        bty = (is_ref || f.type->is_reference())
                                         ? m_sema.types().lref_of(fty->non_ref())
                                         : fty;
                expr_t*        br  = m_sema.make_decl_ref_direct(bvar, names[i].second);
                expr_t*        mem = m_sema.check_member(br, f.name, false, names[i].second);

                decl_t* bd    = m_sema.make_decl(decl_kind_t::var_decl, names[i].first, names[i].second, bty);
                bd->init      = mem;
                bd->cxx_flags = ds.cxx_flags | (is_ref ? df_ref_binding : df_none);
                m_sema.declare_ordinary(bd);
                bindings.push_back(bd);
            }
        }
    } else {
        m_sema.error(span_t{start_off, cur().offset}, "cannot decompose non-array, non-class type");
    }

    auto* sb          = m_sema.tu().sema_arena.make<structured_binding_data_t>();
    sb->backing_var   = bvar;
    sb->binding_count = static_cast<u32>(bindings.size());
    sb->is_ref        = is_ref;
    sb->is_const      = val_ty->is_const();
    if (!bindings.empty()) {
        sb->bindings = m_sema.tu().sema_arena.alloc_array<decl_t*>(bindings.size());
        std::memcpy(sb->bindings, bindings.data(), bindings.size() * sizeof(decl_t*));
    }

    decl_t* sbd = m_sema.make_decl(decl_kind_t::structured_binding_decl, sym_invalid,
                                   span_t{start_off, cur().offset}, back_ty);
    sbd->sbind  = sb;
    out.push_back(sbd);
}

bool parser_t::decompose_tuple_binding(decl_t*                                      bvar,
                                       type_t*                                      val_ty,
                                       bool                                         is_ref,
                                       u32                                          cxx_flags,
                                       std::span<const std::pair<sym_id_t, span_t>> names,
                                       std::vector<decl_t*>&                        out_bindings,
                                       span_t                                       sp) {
    if (bvar == nullptr || val_ty == nullptr || !val_ty->is_record() || val_ty->record == nullptr)
        return false;

    ns_decl_t* std_ns = m_sema.lookup_sub_namespace(m_sema.tu().global_ns, m_syms.s_std);
    if (std_ns == nullptr)
        return false;
    template_decl_t* ts_tmpl = m_sema.lookup_template_in_namespace(
        std_ns, m_sema.interner().intern("tuple_size"), true);
    if (ts_tmpl == nullptr)
        return false;

    // Speculatively instantiate `std::tuple_size<E>` and check for `::value`.
    type_t* ts_ty  = nullptr;
    i64     ts_val = -1;
    {
        bool prev_spec = m_sema.speculating();
        bool prev_err  = m_sema.spec_had_error();
        m_sema.set_speculating(true);
        m_sema.clear_spec_error();
        template_arg_t arg{tmpl_arg_kind_t::type_arg, false, val_ty->unq, 0, nullptr, nullptr, 0};
        ts_ty = instantiate_class_or_alias(ts_tmpl, {&arg, 1u}, sp);
        if (ts_ty != nullptr && !ts_ty->is_error() && ts_ty->is_record() && ts_ty->record != nullptr
            && !m_sema.spec_had_error()) {
            m_sema.ensure_record_complete(ts_ty->record, sp);
            if (decl_t* vd = m_sema.lookup_in_record(ts_ty->record, m_sema.interner().intern("value"))) {
                if (vd->init != nullptr) {
                    if (const_val_t iv = m_sema.eval_const_int(vd->init); iv.valid)
                        ts_val = iv.val;
                }
            }
        }
        m_sema.set_speculating(prev_spec);
        if (!prev_err)
            m_sema.clear_spec_error();
    }
    if (ts_val < 0)
        return false;

    if (static_cast<std::size_t>(ts_val) != names.size()) {
        m_sema.error(sp, "structured binding count does not match tuple_size");
        return true;
    }

    sym_id_t         sym_get = m_sema.interner().intern("get");
    record_decl_t*   rec     = val_ty->record;
    template_decl_t* mem_get = m_sema.lookup_template_in_record(rec, sym_get);
    std::vector<template_decl_t*> free_gets;
    if (mem_get == nullptr) {
        expr_t*              probe = m_sema.make_decl_ref_direct(bvar, sp);
        std::vector<decl_t*> dummy_fns;
        m_sema.collect_adl_candidates(sym_get, {&probe, 1u}, dummy_fns, free_gets);
        m_sema.collect_templates_in_namespace(std_ns, sym_get, free_gets);
    }

    for (std::size_t i = 0u; i < names.size(); ++i) {
        span_t         nsp = names[i].second;
        template_arg_t iarg{tmpl_arg_kind_t::value_arg, true, m_sema.types().size_ty(),
                            static_cast<i64>(i), nullptr, nullptr, 0};
        expr_t*        br       = m_sema.make_decl_ref_direct(bvar, nsp);
        expr_t*        get_call = nullptr;
        type_t*        ret_ty   = nullptr;

        if (mem_get != nullptr) {
            decl_t* inst = resolve_func_template_call(mem_get, {&iarg, 1u}, {}, rec, val_ty, true, nsp);
            if (inst != nullptr && inst->type != nullptr && inst->type->is_func()) {
                ret_ty             = inst->type->fn.ret;
                expr_t* mc         = m_sema.make_expr(expr_kind_t::member_call, nsp,
                                                      ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
                if (ret_ty->is_lvalue_ref()) mc->flags |= ef_lvalue;
                else if (ret_ty->is_rvalue_ref()) mc->flags |= ef_xvalue;
                mc->mcall.base      = br;
                mc->mcall.method    = inst;
                mc->mcall.arg_count = 0u;
                get_call            = m_sema.make_bind_temp(mc);
            }
        } else {
            for (template_decl_t* gt : free_gets) {
                decl_t* inst = resolve_func_template_call(gt, {&iarg, 1u}, {&br, 1u}, nullptr, nullptr, true, nsp);
                if (inst != nullptr && inst->type != nullptr && inst->type->is_func()) {
                    ret_ty   = inst->type->fn.ret;
                    expr_t* ce = m_sema.make_decl_ref_direct(inst, nsp);
                    get_call = m_sema.check_call(ce, {&br, 1u}, nsp);
                    break;
                }
            }
        }

        if (get_call == nullptr || ret_ty == nullptr) {
            m_sema.error(nsp, "cannot resolve 'get<I>' for tuple-like structured binding");
            return true;
        }
        type_t* bty = ret_ty;
        if (!is_ref && !ret_ty->is_reference())
            bty = ret_ty->unq;
        decl_t* bd    = m_sema.make_decl(decl_kind_t::var_decl, names[i].first, nsp, bty);
        bd->init      = get_call;
        bd->cxx_flags = cxx_flags | (bty->is_reference() ? df_ref_binding : df_none);
        m_sema.declare_ordinary(bd);
        out_bindings.push_back(bd);
    }

    return true;
}

void parser_t::parse_ctor_init_list(decl_t* ctor, record_decl_t* rec) {
    if (!match(tok_kind_t::colon))
        return;

    std::vector<ctor_init_t> inits;

    for (;;) {
        span_t sp{cur().offset, cur().offset + cur().len};

        // Might be qualified base name (`ns::Base(...)`), direct base name, delegating ctor, or field name.
        record_decl_t* base_cls = nullptr;
        sym_id_t       name     = sym_invalid;

        if (type_t* qty = try_parse_qualified_type()) {
            if (qty->is_record())
                base_cls = qty->record;
        }
        if (base_cls == nullptr
            && (kind() == tok_kind_t::colon_colon
                || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon))) {
            // Qualified injected-class-name base initializer: `ParserBase::ParserBase(...)` (ISO C++ [class.qual]/2).
            parse_tx_t   qtx(*this);
            qual_scope_t bqs;
            if (try_parse_qualified_scope(bqs) && bqs.rec != nullptr
                && kind() == tok_kind_t::ident && cur().sym == bqs.rec->name) {
                advance();
                if (kind() == tok_kind_t::less)
                    skip_template_angle_bracket();
                base_cls = bqs.rec;
                qtx.commit();
            }
        }
        if (base_cls == nullptr && kind() == tok_kind_t::ident) {
            name = cur().sym;
            advance();
            if (kind() == tok_kind_t::less) {
                // Unqualified class template base initializer: `: basic_ostream<_CharT, _Traits>(...)`!
                template_decl_t* bt = m_sema.lookup_template(name);
                if (bt != nullptr && bt->kind == tmpl_kind_t::class_tmpl) {
                    std::vector<template_arg_t> targs;
                    parse_template_arg_list(targs);
                    type_t* it = instantiate_class_or_alias(bt, targs, sp);
                    if (it != nullptr && it->is_record() && it->record != nullptr)
                        base_cls = it->record;
                } else {
                    skip_template_angle_bracket();
                }
            }
            if (base_cls == nullptr && name == rec->name) {
                base_cls = rec; // delegating ctor
            } else if (base_cls == nullptr) {
                // Check direct bases & virtual bases.
                for (u32 i = 0; i < rec->base_count; ++i) {
                    if (rec->bases[i].base != nullptr && rec->bases[i].base->name == name) {
                        base_cls = rec->bases[i].base;
                        break;
                    }
                }
                if (base_cls == nullptr) {
                    for (u32 vi = 0; vi < rec->vbase_count; ++vi) {
                        if (rec->vbases[vi].base != nullptr && rec->vbases[vi].base->name == name) {
                            base_cls = rec->vbases[vi].base;
                            break;
                        }
                    }
                }
                if (base_cls == nullptr) {
                    // Typedef / alias for a base class: e.g. `using __base = ...; : __base(...)` in `std::optional`!
                    if (decl_t* td = m_sema.lookup_type(name);
                        td != nullptr && td->type != nullptr && td->type->unq->is_record()
                        && td->type->unq->record != nullptr) {
                        record_decl_t* cand = td->type->unq->record;
                        if (cand == rec || m_sema.types().find_base_path(rec, cand).found)
                            base_cls = cand;
                    }
                }
            }
        }

        std::vector<expr_t*> args;
        bool                 is_brace_init = false;
        if (match(tok_kind_t::l_paren)) {
            parse_arg_list(args, tok_kind_t::r_paren);
        } else if (match(tok_kind_t::l_brace)) {
            is_brace_init = true;
            parse_arg_list(args, tok_kind_t::r_brace);
        }

        ctor_init_t ci;
        ci.span      = sp;
        ci.arg_count = static_cast<u32>(args.size());
        if (!args.empty()) {
            ci.args = m_sema.tu().ast_arena.alloc_array<expr_t*>(args.size());
            std::memcpy(ci.args, args.data(), args.size() * sizeof(expr_t*));
        }

        if (base_cls == rec) {
            ci.is_delegating = true;
            ci.base_cls      = rec;
            ci.init_expr     = m_sema.make_construct_expr(rec, args, sp, true, is_brace_init);
        } else if (base_cls != nullptr) {
            ci.is_base   = true;
            ci.base_cls  = base_cls;
            ci.init_expr = m_sema.make_construct_expr(base_cls, args, sp, true, is_brace_init);
        } else if (name != sym_invalid) {
            field_t* fld = nullptr;
            for (u32 i = 0; i < rec->field_count; ++i) {
                if (rec->fields[i].name == name) {
                    fld = &rec->fields[i];
                    break;
                }
            }
            if (fld == nullptr) {
                field_lookup_t flk = m_sema.types().lookup_field(rec, name);
                if (flk.found() && !flk.ambiguous)
                    fld = flk.field;
            }
            ci.field = fld;
            if (fld != nullptr) {
                if (fld->type->is_record() && fld->type->record != nullptr) {
                    if (args.size() == 1u && args[0]->kind == expr_kind_t::init_list)
                        ci.init_expr = m_sema.implicit_convert(args[0], fld->type, sp);
                    else
                        ci.init_expr = m_sema.make_construct_expr(fld->type->record, args, sp, true, is_brace_init);
                } else if (fld->type->is_array()) {
                    if (args.size() == 1u && args[0]->kind == expr_kind_t::str_lit
                        && fld->type->arr.elem != nullptr && fld->type->arr.elem->is_integer()) {
                        ci.init_expr = args[0];
                    } else {
                        expr_t* il = m_sema.make_expr(expr_kind_t::init_list, sp, fld->type);
                        il->aux    = static_cast<u32>(args.size());
                        if (!args.empty()) {
                            il->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(args.size());
                            type_t* ety         = fld->type->arr.elem;
                            for (std::size_t ai = 0; ai < args.size(); ++ai) {
                                il->init_list.items[ai] = (ety != nullptr && args[ai] != nullptr)
                                                              ? m_sema.implicit_convert(args[ai], ety, args[ai]->span)
                                                              : args[ai];
                            }
                        }
                        ci.init_expr = il;
                    }
                } else if (args.size() == 1u) {
                    ci.init_expr = m_sema.implicit_convert(args[0], fld->type, sp);
                } else if (args.empty()) {
                    // ISO C++ [dcl.init]/8: empty member-initializer `field()` / `field{}` value-initializes
                    // scalar/pointer/array members to zero (e.g. `libc++` `__tree_end_node() : __left_() {}`).
                    ci.init_expr = m_sema.make_expr(expr_kind_t::init_list, sp, fld->type);
                }
            } else {
                m_sema.error(sp, "unknown member or base '" + std::string(m_sema.interner().view(name))
                                     + "' in member initializer");
            }
        }

        inits.push_back(ci);

        if (!match(tok_kind_t::comma))
            break;
    }

    if (!inits.empty()) {
        ctor_init_t* arr = m_sema.tu().sema_arena.alloc_array<ctor_init_t>(inits.size());
        std::memcpy(arr, inits.data(), inits.size() * sizeof(ctor_init_t));
        m_sema.tu().set_fn_ctor_inits(ctor, arr, static_cast<u32>(inits.size()));
    }
}

void parser_t::parse_deferred_method_body(decl_t* method, record_decl_t* rec) {
    if (method == nullptr || method->fn.body_tok_start == 0u)
        return;

    std::size_t saved_pos = m_pos;

    sema_t::class_stack_t saved_cls;
    if (rec != nullptr)
        saved_cls = m_sema.swap_class_stack(rec);
    m_sema.push_scope();
    decl_t* prev_fn       = m_sema.current_func();
    u32     prev_fn_depth = m_sema.func_scope_depth();
    m_sema.set_current_func(method);

    // Bind method parameters into scope.
    for (u32 i = 0; i < method->fn.param_count; ++i) {
        if (method->fn.params != nullptr && method->fn.params[i] != nullptr)
            m_sema.declare_ordinary(method->fn.params[i]);
    }

    if (rec != nullptr && method->is_ctor() && method->fn.init_tok_start > 0u) {
        m_pos = method->fn.init_tok_start;
        parse_ctor_init_list(method, rec);
    }

    m_pos            = method->fn.body_tok_start;
    stmt_t* body     = parse_compound_stmt(false);
    m_sema.tu().set_fn_body(method, body);

    // Deduce `auto` / `auto&&` / `decltype(auto)` return type for in-class/lazy member functions
    // (e.g. libc++ `<variant>` `__base::__as_base() const& { return *this; }`)!
    type_t* cur_mty = m_sema.tu().fn_type(method);
    if (cur_mty != nullptr && cur_mty->is_func()
        && cur_mty->fn.ret->contains_auto() && body != nullptr) {
        type_t* deduced_ret = nullptr;
        auto    find_ret    = [&](auto&& self, const stmt_t* st) -> void {
            if (st == nullptr || deduced_ret != nullptr)
                return;
            if (st->kind == stmt_kind_t::return_st && st->expr != nullptr) {
                deduced_ret = m_sema.deduce_auto_type(cur_mty->fn.ret, st->expr, st->span);
                return;
            }
            if (st->kind == stmt_kind_t::compound_st) {
                for (u32 i = 0; i < st->count; ++i)
                    self(self, st->items[i]);
            } else if (st->kind == stmt_kind_t::if_st || st->kind == stmt_kind_t::if_consteval_st) {
                self(self, st->if_s.then_st);
                self(self, st->if_s.else_st);
            } else if (st->kind == stmt_kind_t::while_st || st->kind == stmt_kind_t::do_while_st
                       || st->kind == stmt_kind_t::switch_st) {
                self(self, st->loop_s.body);
            } else if (st->kind == stmt_kind_t::for_st) {
                self(self, st->for_s.body);
            } else if (st->kind == stmt_kind_t::label_st) {
                self(self, st->label_s.body);
            } else if (st->kind == stmt_kind_t::case_st || st->kind == stmt_kind_t::default_st) {
                self(self, st->case_s.body);
            } else if (st->kind == stmt_kind_t::try_st && st->try_s != nullptr) {
                self(self, st->try_s->try_body);
                for (u32 hi = 0u; hi < st->try_s->handler_count; ++hi)
                    self(self, st->try_s->handlers[hi].body);
            }
        };
        find_ret(find_ret, body);
        if (deduced_ret == nullptr)
            deduced_ret = m_sema.types().void_ty();
        std::vector<type_t*> ptypes(cur_mty->fn.params,
                                    cur_mty->fn.params + cur_mty->fn.param_count);
        m_sema.tu().set_fn_type(method, m_sema.types().func_of(deduced_ret, ptypes,
                                                               (cur_mty->flags & tyf_variadic) != 0,
                                                               false, cur_mty->flags));
    }

    m_sema.restore_current_func(prev_fn, prev_fn_depth);
    m_sema.pop_scope();
    if (rec != nullptr)
        m_sema.restore_class_stack(std::move(saved_cls));

    m_pos = saved_pos;
}

type_t* parser_t::parse_cxx_class_spec(bool is_union, bool is_class, lazy_method_env_t* lazy_env) {
    u32 kw_off   = cur().offset;
    u16 rec_pack = m_cur_pack;
    advance(); // 'class' / 'struct' / 'union'
    skip_attributes();

    bool packed_attr = false;
    u32  min_align   = 1u;

    while (at_sym(sym_kw_alignas) || at_sym(m_syms.s_Alignas)) {
        advance();
        if (kind() == tok_kind_t::l_paren) {
            type_t* aln_ty = nullptr;
            if (try_parse_paren_type_name(aln_ty)) {
                min_align = std::max(min_align, aln_ty->align);
            } else {
                advance();
                expr_t*     e  = parse_assignment_expr();
                const_val_t cv = m_sema.eval_const_int(e);
                if (cv.valid && cv.val > 0)
                    min_align = std::max(min_align, static_cast<u32>(cv.val));
                expect(tok_kind_t::r_paren, "')'");
            }
        }
        skip_attributes();
    }

    // Optional qualified outer scope for out-of-line nested class definitions: `class locale::facet { ... };`
    qual_scope_t outer_qs;
    bool         has_outer_qs = false;
    if (cpp_mode() && (kind() == tok_kind_t::colon_colon
                       || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon))) {
        has_outer_qs = try_parse_qualified_scope(outer_qs);
    }

    sym_id_t tag_name = sym_invalid;
    if (kind() == tok_kind_t::ident && !at_sym(m_syms.s_final)) {
        tag_name = cur().sym;
        advance();
    }

    bool is_final = false;
    if (at_sym(m_syms.s_final) && (peek().kind == tok_kind_t::l_brace || peek().kind == tok_kind_t::colon)) {
        is_final = true;
        advance();
    }

    bool has_body = (kind() == tok_kind_t::l_brace || kind() == tok_kind_t::colon);

    record_decl_t* rec = nullptr;
    if (has_outer_qs && outer_qs.rec != nullptr && tag_name != sym_invalid) {
        decl_t* existing = m_sema.lookup_in_record(outer_qs.rec, tag_name);
        if (existing != nullptr && existing->kind == decl_kind_t::record_decl) {
            rec = existing->record;
        } else {
            rec              = m_sema.types().make_record(tag_name, is_union, span_t{kw_off, kw_off + 5u}, is_class);
            rec->parent_ns   = outer_qs.rec->parent_ns;
            rec->parent_rec  = outer_qs.rec;
            rec->parent_func = m_sema.current_func();
        }
    } else if (tag_name != sym_invalid) {
        decl_t* existing = has_body ? m_sema.lookup_tag_current(tag_name) : m_sema.lookup_tag(tag_name);
        if (existing != nullptr && existing->kind == decl_kind_t::record_decl) {
            rec = existing->record;
        } else {
            rec             = m_sema.types().make_record(tag_name, is_union, span_t{kw_off, kw_off + 5u}, is_class);
            rec->parent_ns  = m_sema.current_ns();
            rec->parent_rec = m_sema.current_class();
            rec->parent_func = m_sema.current_func();
            decl_t* tagd    = m_sema.make_decl(decl_kind_t::record_decl, tag_name,
                                               span_t{kw_off, kw_off + 5u}, rec->self_type);
            tagd->record    = rec;
            tagd->parent_ns = m_sema.current_ns();
            tagd->parent_rec = m_sema.current_class();
            m_sema.declare_tag(tagd);
        }
    } else {
        rec              = m_sema.types().make_record(sym_invalid, is_union, span_t{kw_off, kw_off + 5u}, is_class);
        rec->parent_ns   = m_sema.current_ns();
        rec->parent_rec  = m_sema.current_class();
        rec->parent_func = m_sema.current_func();
        const void* sk   = rec->parent_func != nullptr
                               ? static_cast<const void*>(rec->parent_func)
                               : (rec->parent_rec != nullptr ? static_cast<const void*>(rec->parent_rec)
                                                             : static_cast<const void*>(rec->parent_ns));
        rec->anon_id     = m_sema.next_scoped_anon_id(sk);
    }

    if (!has_body)
        return m_sema.types().resolve_record(rec)->self_type;

    rec = m_sema.types().resolve_record(rec);
    if (rec->is_frozen) {
        if (rec->is_complete) {
            m_sema.trigger_snapshot_bailout();
            return rec->self_type;
        }
        record_decl_t* frozen_inc = rec;
        rec                       = m_sema.types().make_record(tag_name, is_union, span_t{kw_off, kw_off + 5u}, is_class);
        rec->parent_ns            = frozen_inc->parent_ns;
        rec->parent_rec           = frozen_inc->parent_rec;
        rec->parent_func          = frozen_inc->parent_func;
        rec->anon_id              = frozen_inc->anon_id;
        m_sema.types().bind_frozen_record_def(frozen_inc, rec);
        if (tag_name != sym_invalid && !has_outer_qs) {
            decl_t* tagd    = m_sema.make_decl(decl_kind_t::record_decl, tag_name,
                                               span_t{kw_off, kw_off + 5u}, rec->self_type);
            tagd->record    = rec;
            tagd->parent_ns = m_sema.current_ns();
            tagd->parent_rec = m_sema.current_class();
            m_sema.declare_tag(tagd);
        }
    }

    bool pushed_outer_cls = (has_outer_qs && outer_qs.rec != nullptr && m_sema.current_class() != outer_qs.rec);
    if (pushed_outer_cls)
        m_sema.push_class(outer_qs.rec);

    rec->is_final = is_final;

    // Parse base-clause: `: [access] [virtual] Base, ...`
    std::vector<base_spec_t> bases;
    if (match(tok_kind_t::colon)) {
        for (;;) {
            base_spec_t bs;
            bs.access = is_class ? access_t::priv : access_t::pub;

            for (;;) {
                if (at_sym(sym_kw_public))         { bs.access = access_t::pub;  advance(); }
                else if (at_sym(sym_kw_protected)) { bs.access = access_t::prot; advance(); }
                else if (at_sym(sym_kw_private))   { bs.access = access_t::priv; advance(); }
                else if (at_sym(sym_kw_virtual))   { bs.is_virtual = true;       advance(); }
                else break;
            }

            type_t* bty = try_parse_qualified_type();
            if (bty == nullptr && at_sym(sym_kw_decltype)) {
                decl_spec_t bds = parse_decl_specs();
                bty             = bds.base_type;
            }
            if (bty == nullptr && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less) {
                if (template_decl_t* btd = m_sema.lookup_template(cur().sym);
                    btd != nullptr && (btd->kind == tmpl_kind_t::class_tmpl || btd->kind == tmpl_kind_t::alias_tmpl)) {
                    span_t bsp{cur().offset, cur().offset + cur().len};
                    advance();
                    std::vector<template_arg_t> bargs;
                    parse_template_arg_list(bargs);
                    bty = instantiate_class_or_alias(btd, bargs, bsp);
                }
            }
            if (bty == nullptr && kind() == tok_kind_t::ident) {
                sym_id_t bname = cur().sym;
                advance();
                if (decl_t* d = m_sema.lookup_tag(bname))
                    bty = d->type;
                else if (decl_t* d = m_sema.lookup_ordinary(bname))
                    bty = d->type;
                else if (decl_t* d = m_sema.lookup_type(bname))
                    bty = d->type;
            }

            if (bty != nullptr && bty->is_record() && bty->record != nullptr) {
                record_decl_t* brec = m_sema.ensure_record_complete(bty->record, span_t{cur().offset, cur().offset + cur().len});
                if (brec->is_final)
                    m_sema.error(span_t{cur().offset, cur().offset + cur().len}, "cannot derive from 'final' class");
                bs.base = brec;
                bases.push_back(bs);
            } else {
                m_sema.error(span_t{cur().offset, cur().offset + cur().len}, "expected base class name");
            }

            if (!match(tok_kind_t::comma))
                break;
        }
    }

    expect(tok_kind_t::l_brace, "'{'");

    // Expose parsed base classes on `rec` immediately so inherited nested types/typedefs are visible inside the body!
    if (!bases.empty()) {
        rec->base_count = static_cast<u32>(bases.size());
        rec->bases      = m_sema.tu().sema_arena.alloc_array<base_spec_t>(bases.size());
        std::memcpy(rec->bases, bases.data(), bases.size() * sizeof(base_spec_t));
    }

    lazy_method_env_t* prev_lazy_env = m_cur_lazy_env;
    if (lazy_env != nullptr)
        m_cur_lazy_env = lazy_env;
    lazy_method_env_t* eff_lazy_env = m_cur_lazy_env;

    m_sema.push_class(rec);
    m_sema.push_scope();
    if (pushed_outer_cls && rec->name != sym_invalid) {
        bool prev_tbs = m_sema.in_tmpl_bind_scope();
        m_sema.set_in_tmpl_bind_scope(true);
        decl_t* icn_tag  = m_sema.make_transient_decl(decl_kind_t::record_decl, rec->name, rec->span, rec->self_type);
        icn_tag->record  = rec;
        m_sema.declare_tag(icn_tag);
        m_sema.set_in_tmpl_bind_scope(prev_tbs);
    }

    access_t                     cur_acc = is_class ? access_t::priv : access_t::pub;
    std::vector<field_t>         fields;
    std::vector<decl_t*>         methods;
    std::vector<decl_t*>         static_members;
    std::vector<decl_t*>         nested_decls;
    std::vector<record_decl_t*>   friend_classes;
    std::vector<sym_id_t>         friend_class_tmpls;
    std::vector<decl_t*>          friend_funcs;
    std::vector<decl_t*>          deferred_methods;
    std::vector<template_decl_t*> member_templates;
    struct deferred_field_init_t { u32 field_idx; std::size_t tok_start; bool is_brace; };
    std::vector<deferred_field_init_t> deferred_inits;
    struct deferred_def_arg_t { decl_t* method; u32 param_idx; u32 tok_start; };
    std::vector<deferred_def_arg_t> deferred_def_args;

    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (match(tok_kind_t::semi))
            continue;

        // Access specifiers.
        if ((at_sym(sym_kw_public) || at_sym(sym_kw_protected) || at_sym(sym_kw_private))
            && peek().kind == tok_kind_t::colon) {
            if (at_sym(sym_kw_public))         cur_acc = access_t::pub;
            else if (at_sym(sym_kw_protected)) cur_acc = access_t::prot;
            else                               cur_acc = access_t::priv;
            advance(); // keyword
            advance(); // ':'
            continue;
        }

        if (at_sym(sym_kw_static_assert) || at_sym(m_syms.s_Static_assert)) {
            parse_static_assert();
            continue;
        }

        if (at_sym(sym_kw_using)) {
            std::size_t prev_n = nested_decls.size();
            parse_using_decl(nested_decls, &member_templates, &methods, cur_acc);
            for (std::size_t ni = prev_n; ni < nested_decls.size(); ++ni)
                m_sema.add_live_nested(rec, nested_decls[ni]);
            continue;
        }

        if (at_sym(sym_kw_template)) {
            // Check for friend class template declaration: `template <...> friend class [qual::]Name;`
            {
                std::size_t save_ft = m_pos;
                advance(); // 'template'
                if (kind() == tok_kind_t::less) {
                    skip_template_angle_bracket();
                    skip_attributes();
                    if (at_sym(sym_kw_friend)) {
                        advance();
                        skip_attributes();
                        if (at_sym(sym_kw_class) || at_sym(sym_kw_struct) || at_sym(sym_kw_union)) {
                            advance();
                            skip_attributes();
                            while (kind() == tok_kind_t::colon_colon
                                   || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
                                if (kind() == tok_kind_t::ident)
                                    advance();
                                advance(); // '::'
                            }
                            if (kind() == tok_kind_t::ident) {
                                sym_id_t ftn = cur().sym;
                                advance();
                                if (kind() == tok_kind_t::less)
                                    skip_template_angle_bracket();
                                if (match(tok_kind_t::semi)) {
                                    friend_class_tmpls.push_back(ftn);
                                    continue;
                                }
                            }
                        } else {
                            // Friend function template declaration: `template <...> friend [specs] name(...) [noexcept] ;`
                            // Scan for the declarator name (identifier or `operator<op>`) before `(`.
                            sym_id_t fname    = sym_invalid;
                            span_t   fsp{cur().offset, cur().offset + cur().len};
                            bool     saw_semi = false;
                            while (!at_eof() && kind() != tok_kind_t::semi && kind() != tok_kind_t::l_brace
                                   && kind() != tok_kind_t::r_brace) {
                                if (at_sym(sym_kw_operator)) {
                                    cxx_op_t opk     = cxx_op_t::none;
                                    type_t*  conv_ty = nullptr;
                                    fsp              = span_t{cur().offset, cur().offset + cur().len};
                                    fname            = parse_operator_name(opk, conv_ty);
                                    if (kind() == tok_kind_t::less)
                                        skip_template_angle_bracket();
                                    if (kind() == tok_kind_t::l_paren)
                                        skip_balanced();
                                    continue;
                                }
                                if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::l_paren) {
                                    fname = cur().sym;
                                    fsp   = span_t{cur().offset, cur().offset + cur().len};
                                    advance();
                                    skip_balanced();
                                    continue;
                                }
                                if (kind() == tok_kind_t::less)
                                    skip_template_angle_bracket();
                                else if (is_open_bracket(kind()))
                                    skip_balanced();
                                else
                                    advance();
                            }
                            if (match(tok_kind_t::semi))
                                saw_semi = true;
                            if (saw_semi && fname != sym_invalid) {
                                decl_t* ffd     = m_sema.make_decl(decl_kind_t::func_decl, fname, fsp, m_sema.types().void_ty());
                                ffd->parent_ns  = m_sema.current_ns();
                                friend_funcs.push_back(ffd);
                                continue;
                            }
                        }
                    }
                }
                m_pos = save_ft;
            }
            std::size_t prev_mt = member_templates.size();
            parse_template_decl(nested_decls, rec, cur_acc, &member_templates);
            for (std::size_t mi = prev_mt; mi < member_templates.size(); ++mi) {
                m_sema.add_live_member_tmpl(rec, member_templates[mi]);
                if (member_templates[mi] != nullptr && member_templates[mi]->is_ctor)
                    rec->has_user_ctor = true;
            }
            continue;
        }

        // Skip leading attributes (e.g. `[[nodiscard]] [[no_unique_address]] __attribute__((...)) ...`).
        std::size_t member_start = m_pos;
        skip_attributes();
        bool leading_no_unique_addr = false;
        for (std::size_t ak = member_start; ak < m_pos; ++ak) {
            if (m_toks[ak].kind == tok_kind_t::ident) {
                std::string_view av = m_sema.interner().view(m_toks[ak].sym);
                if (av == "no_unique_address" || av == "__no_unique_address__")
                    leading_no_unique_addr = true;
            }
        }

        // `friend` declaration (including `constexpr friend ...` / `inline friend ...`!).
        bool is_friend_decl     = at_sym(sym_kw_friend);
        u32  lead_friend_cflags = df_none;
        u16  lead_friend_stor   = sc_none;
        if (!is_friend_decl && (at_sym(sym_kw_constexpr) || at_sym(sym_kw_consteval) || at_sym(sym_kw_inline))) {
            std::size_t save_fr = m_pos;
            while (at_sym(sym_kw_constexpr) || at_sym(sym_kw_consteval) || at_sym(sym_kw_inline)) {
                if (at_sym(sym_kw_constexpr))      lead_friend_cflags |= df_constexpr;
                else if (at_sym(sym_kw_consteval)) lead_friend_cflags |= df_consteval;
                else if (at_sym(sym_kw_inline))    lead_friend_stor   |= sc_inline;
                advance();
                skip_attributes();
            }
            if (at_sym(sym_kw_friend)) {
                is_friend_decl = true;
            } else {
                m_pos              = save_fr;
                lead_friend_cflags = df_none;
                lead_friend_stor   = sc_none;
            }
        }
        if (is_friend_decl) {
            advance();
            if (at_sym(sym_kw_class) || at_sym(sym_kw_struct) || at_sym(sym_kw_union)) {
                advance();
                skip_attributes();
                qual_scope_t fqs;
                bool         has_fqs = false;
                if (kind() == tok_kind_t::colon_colon
                    || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
                    has_fqs = try_parse_qualified_scope(fqs);
                }
                if (kind() == tok_kind_t::ident) {
                    sym_id_t fname = cur().sym;
                    advance();
                    bool has_targs = false;
                    if (kind() == tok_kind_t::less) {
                        skip_template_angle_bracket();
                        has_targs = true;
                    }
                    expect(tok_kind_t::semi, "';'");
                    if (has_targs) {
                        friend_class_tmpls.push_back(fname);
                    } else {
                        decl_t* ft = has_fqs
                                         ? (fqs.rec ? m_sema.lookup_in_record(fqs.rec, fname)
                                                    : m_sema.lookup_in_namespace(fqs.ns, fname, true))
                                         : m_sema.lookup_tag(fname);
                        if (ft != nullptr && ft->kind == decl_kind_t::record_decl) {
                            friend_classes.push_back(ft->record);
                        } else if (!has_fqs && m_sema.lookup_template(fname) == nullptr) {
                            record_decl_t* frec = m_sema.types().make_record(fname, false, span_t{}, true);
                            frec->parent_ns     = m_sema.current_ns();
                            decl_t*        ftd  = m_sema.make_decl(decl_kind_t::record_decl, fname, span_t{}, frec->self_type);
                            ftd->record         = frec;
                            m_sema.declare_tag(ftd);
                            friend_classes.push_back(frec);
                        }
                    }
                    continue;
                }
            }
            if (at_sym(sym_kw_template)) {
                parse_template_decl(nested_decls, nullptr, access_t::pub, nullptr);
                continue;
            }
            // C++11 elaborated-less friend class declaration: `friend ios_base;` or `friend typename _Cp::__self;`
            {
                std::size_t  save_f = m_pos;
                bool         saw_tn = at_sym(sym_kw_typename);
                if (saw_tn)
                    advance();
                qual_scope_t fqs;
                bool         has_fqs = false;
                if (kind() == tok_kind_t::colon_colon
                    || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
                    has_fqs = try_parse_qualified_scope(fqs);
                }
                if (kind() == tok_kind_t::ident) {
                    sym_id_t fname = cur().sym;
                    advance();
                    bool has_targs = false;
                    if (kind() == tok_kind_t::less) {
                        skip_template_angle_bracket();
                        has_targs = true;
                    }
                    if (kind() == tok_kind_t::semi) {
                        advance();
                        if (!has_targs) {
                            decl_t* ft = has_fqs
                                             ? (fqs.rec ? m_sema.lookup_in_record(fqs.rec, fname)
                                                        : m_sema.lookup_in_namespace(fqs.ns, fname, true))
                                             : m_sema.lookup_tag(fname);
                            if (ft == nullptr && !has_fqs)
                                ft = m_sema.lookup_unqualified(fname);
                            if (ft != nullptr && ft->kind == decl_kind_t::record_decl && ft->record != nullptr)
                                friend_classes.push_back(ft->record);
                            else if (ft != nullptr && ft->kind == decl_kind_t::typedef_decl
                                     && ft->type != nullptr && ft->type->unq->is_record())
                                friend_classes.push_back(ft->type->unq->record);
                        }
                        continue;
                    }
                }
                m_pos = save_f;
            }
            // Friend function declaration / inline definition / `= default` / `= delete`.
            decl_spec_t      fds = parse_decl_specs();
            fds.cxx_flags       |= lead_friend_cflags;
            fds.storage         |= lead_friend_stor;
            declarator_res_t fd  = parse_declarator(fds.base_type, false, false, true);
            decl_t*          fn  = m_sema.make_decl(decl_kind_t::func_decl, fd.name, fd.name_span, fd.type);
            fn->parent_ns        = m_sema.current_ns();
            fn->op_kind          = fd.op_kind;
            fn->cxx_flags        = fds.cxx_flags | (fd.op_kind != cxx_op_t::none ? df_operator : df_none);
            // Optional C++20 trailing `requires` clause on friend function (e.g. `friend void swap(...) requires requires { ... } { ... }`).
            bool freq_satisfied = true;
            if (at_sym(sym_kw_requires)) {
                advance();
                u32 r0 = static_cast<u32>(m_pos);
                while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi
                       && kind() != tok_kind_t::eq) {
                    if (at_sym(sym_kw_requires)) {
                        advance();
                        if (kind() == tok_kind_t::l_paren)
                            skip_balanced();
                        if (kind() == tok_kind_t::l_brace)
                            skip_balanced();
                    } else if (is_open_bracket(kind())) {
                        skip_balanced();
                    } else {
                        advance();
                    }
                }
                u32 r1 = static_cast<u32>(m_pos);
                m_sema.push_scope();
                for (const auto& pi : fd.fn_params) {
                    if (pi.name != sym_invalid && pi.type != nullptr) {
                        decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
                        m_sema.declare_ordinary(pd);
                    }
                }
                freq_satisfied = evaluate_requires_clause(m_toks.data(), static_cast<u32>(m_toks.size()), r0, r1);
                m_sema.pop_scope();
            }

            if (match(tok_kind_t::eq)) {
                if (at_sym(sym_kw_default)) {
                    if (!fd.fn_params.empty()) {
                        fn->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(fd.fn_params.size());
                        fn->fn.param_count = static_cast<u32>(fd.fn_params.size());
                        for (u32 pi = 0; pi < fd.fn_params.size(); ++pi) {
                            decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, fd.fn_params[pi].name,
                                                          fd.fn_params[pi].span, fd.fn_params[pi].type);
                            if (fd.fn_params[pi].is_tmpl_dep)
                                pd->flags |= decl_flag_tmpl_dep;
                            fn->fn.params[pi] = pd;
                        }
                    }
                    fn->storage   |= sc_inline;
                    fn->cxx_flags |= df_defaulted | df_in_class_defined;
                    advance();
                } else if (at_sym(sym_kw_delete)) {
                    fn->cxx_flags |= df_deleted;
                    advance();
                }
                expect(tok_kind_t::semi, "';'");
                if (freq_satisfied) {
                    friend_funcs.push_back(fn);
                    if (m_sema.register_friend_func(m_sema.current_ns(), fn, true) && fn->is_defaulted())
                        m_sema.tu().decls.push_back(fn);
                }
            } else if (kind() == tok_kind_t::l_brace) {
                if (!fd.fn_params.empty()) {
                    fn->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(fd.fn_params.size());
                    fn->fn.param_count = static_cast<u32>(fd.fn_params.size());
                    for (u32 pi = 0; pi < fd.fn_params.size(); ++pi) {
                        decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, fd.fn_params[pi].name,
                                                      fd.fn_params[pi].span, fd.fn_params[pi].type);
                        if (fd.fn_params[pi].is_tmpl_dep)
                            pd->flags |= decl_flag_tmpl_dep;
                        fn->fn.params[pi] = pd;
                    }
                }
                fn->storage           |= sc_inline;
                fn->cxx_flags         |= df_in_class_defined;
                fn->fn.body_tok_start  = static_cast<u32>(m_pos);
                skip_balanced();
                fn->fn.body_tok_end    = static_cast<u32>(m_pos);
                if (freq_satisfied) {
                    friend_funcs.push_back(fn);
                    if (m_sema.register_friend_func(m_sema.current_ns(), fn, true)) {
                        deferred_methods.push_back(fn);
                        m_sema.tu().decls.push_back(fn);
                    }
                }
            } else {
                expect(tok_kind_t::semi, "';'");
                if (freq_satisfied)
                    friend_funcs.push_back(fn);
                decl_t* existing = nullptr;
                if (fd.qual_scope.rec != nullptr)
                    existing = m_sema.lookup_in_record(fd.qual_scope.rec, fd.name);
                else if (fd.qual_scope.ns != nullptr)
                    existing = m_sema.lookup_in_namespace(fd.qual_scope.ns, fd.name, true);
                else
                    existing = m_sema.lookup_unqualified(fd.name);
                if (existing != nullptr) {
                    for (decl_t* c = existing; c != nullptr; c = c->next_overload)
                        friend_funcs.push_back(c);
                }
            }
            continue;
        }

        // Check for constructor (`ClsName(...)`), destructor (`[virtual] ~ClsName()`),
        // or conversion operator (`[explicit] [virtual] operator Type()`).
        std::size_t ctor_decl_start  = m_pos;
        u32         m_cxx_flags      = df_none;
        u16         m_storage        = sc_none;
        bool        is_ctor_or_dtor_or_conv = false;

        {
            parse_tx_t tx(*this);

            for (;;) {
                skip_attributes();
                if (at_sym(sym_kw_virtual))        { m_cxx_flags |= df_virtual;   advance(); }
                else if (at_sym(sym_kw_explicit))  {
                    m_cxx_flags |= df_explicit;
                    advance();
                    if (kind() == tok_kind_t::l_paren) skip_balanced();
                }
                else if (at_sym(sym_kw_constexpr)) { m_cxx_flags |= df_constexpr; advance(); }
                else if (at_sym(sym_kw_consteval)) { m_cxx_flags |= df_consteval; advance(); }
                else if (at_sym(sym_kw_inline))    { m_storage   |= sc_inline;    advance(); }
                else break;
            }

            if (kind() == tok_kind_t::tilde && peek().kind == tok_kind_t::ident && peek().sym == rec->name) {
                is_ctor_or_dtor_or_conv = true;
                tx.commit();
            } else if (tag_name != sym_invalid && at_sym(tag_name) && peek().kind == tok_kind_t::l_paren) {
                // Check for C++20 abbreviated constructor template (`constexpr _Empty(auto) noexcept {}` or
                // `constexpr subrange(__convertible_to_non_slicing<_Iter> auto __iter, _Sent __sent)`).
                std::size_t lp_pos = m_pos + 1u;
                std::size_t rp_pos = lp_pos;
                {
                    u32 dp = 0u;
                    for (std::size_t k = lp_pos; k < m_toks.size(); ++k) {
                        if (m_toks[k].kind == tok_kind_t::l_paren) ++dp;
                        else if (m_toks[k].kind == tok_kind_t::r_paren) {
                            if (--dp == 0u) { rp_pos = k; break; }
                        }
                    }
                }
                bool        has_auto_param = false;
                u32         pdepth = 0u;
                for (std::size_t k = lp_pos + 1u; k < rp_pos; ++k) {
                    tok_kind_t tk = m_toks[k].kind;
                    if (tk == tok_kind_t::l_paren || tk == tok_kind_t::l_bracket || tk == tok_kind_t::l_brace)
                        ++pdepth;
                    else if ((tk == tok_kind_t::r_paren || tk == tok_kind_t::r_bracket || tk == tok_kind_t::r_brace) && pdepth > 0u)
                        --pdepth;
                    else if (pdepth == 0u && tk == tok_kind_t::ident && m_toks[k].sym == sym_kw_auto) {
                        has_auto_param = true;
                        break;
                    }
                }
                if (has_auto_param) {
                    span_t csp{cur().offset, cur().offset + cur().len};
                    m_pos = rp_pos + 1u;
                    bool has_body = false;
                    while (!at_eof() && kind() != tok_kind_t::semi) {
                        if (kind() == tok_kind_t::l_brace) {
                            skip_balanced();
                            has_body = true;
                            break;
                        }
                        if (at_sym(sym_kw_requires)) {
                            advance();
                            if (kind() == tok_kind_t::l_paren) skip_balanced();
                            if (kind() == tok_kind_t::l_brace) skip_balanced();
                        } else if (is_open_bracket(kind())) {
                            skip_balanced();
                        } else {
                            advance();
                        }
                    }
                    std::size_t ctor_end = m_pos;
                    if (!has_body)
                        match(tok_kind_t::semi);
                    else
                        match(tok_kind_t::semi);

                    // Synthesize a member constructor template replacing each parameter `auto` with `__auto_N`.
                    std::vector<token_t>          ctoks;
                    std::vector<template_param_t> cparams;
                    ctoks.reserve(ctor_end - ctor_decl_start + 2u);
                    u32 pdep2     = 0u;
                    u32 auto_idx  = 0u;
                    std::size_t seg_start = lp_pos + 1u;
                    for (std::size_t k = ctor_decl_start; k < ctor_end; ++k) {
                        if (k > lp_pos && k < rp_pos) {
                            tok_kind_t tk = m_toks[k].kind;
                            if (tk == tok_kind_t::l_paren || tk == tok_kind_t::l_bracket || tk == tok_kind_t::l_brace)
                                ++pdep2;
                            else if ((tk == tok_kind_t::r_paren || tk == tok_kind_t::r_bracket || tk == tok_kind_t::r_brace) && pdep2 > 0u)
                                --pdep2;
                            else if (pdep2 == 0u && tk == tok_kind_t::comma) {
                                seg_start = k + 1u;
                            } else if (pdep2 == 0u && tk == tok_kind_t::ident && m_toks[k].sym == sym_kw_auto) {
                                sym_id_t pname = m_sema.interner().intern("__auto_" + std::to_string(auto_idx++));
                                template_param_t tp{};
                                tp.kind = tmpl_param_kind_t::type_param;
                                tp.name = pname;
                                // Detect optional type-constraint before `auto` (skipping leading `const`/`volatile`).
                                std::size_t c_lo = seg_start;
                                while (c_lo < k && m_toks[c_lo].kind == tok_kind_t::ident
                                       && (m_toks[c_lo].sym == sym_kw_const || m_toks[c_lo].sym == sym_kw_volatile)) {
                                    ++c_lo;
                                }
                                if (c_lo < k) {
                                    // Strip the concept tokens already pushed to `ctoks` and attach as parameter constraint.
                                    std::size_t nstrip = k - c_lo;
                                    if (ctoks.size() >= nstrip)
                                        ctoks.resize(ctoks.size() - nstrip);
                                    tp.has_constraint       = true;
                                    tp.constraint_tok_start = static_cast<u32>(c_lo);
                                    tp.constraint_tok_end   = static_cast<u32>(k);
                                }
                                cparams.push_back(tp);
                                token_t repl = m_toks[k];
                                repl.sym     = pname;
                                ctoks.push_back(repl);
                                continue;
                            }
                        }
                        ctoks.push_back(m_toks[k]);
                    }
                    ctoks.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
                    {
                        std::vector<u32> bstk;
                        for (u32 bi = 0u; bi < ctoks.size(); ++bi) {
                            if (is_open_bracket(ctoks[bi].kind)) {
                                ctoks[bi].ival = 0;
                                bstk.push_back(bi);
                            } else if (is_close_bracket(ctoks[bi].kind)) {
                                ctoks[bi].ival = 0;
                                if (!bstk.empty()) {
                                    u32 oi = bstk.back();
                                    bstk.pop_back();
                                    i64 d = static_cast<i64>(bi - oi);
                                    ctoks[oi].ival = d;
                                    ctoks[bi].ival = -d;
                                }
                            }
                        }
                    }

                    // Copy both constraint source tokens (if any) and rewritten ctor tokens into sema_arena.
                    bool has_constr = false;
                    for (const auto& tp : cparams) {
                        if (tp.has_constraint)
                            has_constr = true;
                    }
                    u32 tok_base_len = static_cast<u32>(ctoks.size());
                    std::vector<token_t> combined = std::move(ctoks);
                    if (has_constr) {
                        for (auto& tp : cparams) {
                            if (tp.has_constraint) {
                                u32 new_lo = static_cast<u32>(combined.size());
                                for (u32 ci = tp.constraint_tok_start; ci < tp.constraint_tok_end; ++ci)
                                    combined.push_back(m_toks[ci]);
                                u32 new_hi = static_cast<u32>(combined.size());
                                tp.constraint_tok_start = new_lo;
                                tp.constraint_tok_end   = new_hi;
                            }
                        }
                    }
                    token_t* arena_toks = m_sema.tu().sema_arena.alloc_array<token_t>(combined.size());
                    std::memcpy(arena_toks, combined.data(), combined.size() * sizeof(token_t));

                    auto* td            = m_sema.tu().sema_arena.make<template_decl_t>();
                    td->kind            = tmpl_kind_t::func_tmpl;
                    td->name            = tag_name;
                    td->decl_seq        = m_sema.current_decl_seq();
                    td->span            = csp;
                    td->parent_ns       = m_sema.current_ns();
                    td->parent_rec      = rec;
                    td->access          = cur_acc;
                    td->is_member       = true;
                    td->is_ctor         = true;
                    td->decl_tok_start  = 0u;
                    td->decl_tok_end    = tok_base_len - 1u;
                    td->tok_base        = arena_toks;
                    td->tok_len         = static_cast<u32>(combined.size());
                    td->param_count     = static_cast<u32>(cparams.size());
                    td->params          = m_sema.tu().sema_arena.alloc_array<template_param_t>(cparams.size());
                    std::memcpy(td->params, cparams.data(), cparams.size() * sizeof(template_param_t));
                    if (lazy_env != nullptr && lazy_env->param_count > 0u) {
                        td->enclosing_params = const_cast<template_param_t*>(lazy_env->params);
                        td->enclosing_pc     = lazy_env->param_count;
                        td->enclosing_args   = const_cast<template_arg_t*>(lazy_env->args);
                        td->enclosing_argc   = lazy_env->arg_count;
                    }
                    member_templates.push_back(td);
                    m_sema.add_live_member_tmpl(rec, td);
                    rec->has_user_ctor = true;
                    tx.commit();
                    continue;
                }
                is_ctor_or_dtor_or_conv = true;
                tx.commit();
            } else if (at_sym(sym_kw_operator)) {
                is_ctor_or_dtor_or_conv = true;
                tx.commit();
            }
        }

        if (is_ctor_or_dtor_or_conv) {
            bool     is_dtor = false;
            bool     is_ctor = false;
            bool     is_conv = false;
            cxx_op_t opk     = cxx_op_t::none;
            type_t*  ret_ty  = m_sema.types().void_ty();
            sym_id_t mname   = sym_invalid;
            span_t   msp{cur().offset, cur().offset + cur().len};

            if (match(tok_kind_t::tilde)) {
                is_dtor = true;
                mname   = m_sema.interner().intern("~" + std::string(m_sema.interner().view(cur().sym)));
                advance();
            } else if (at_sym(sym_kw_operator)) {
                is_conv = true;
                type_t* conv_ty = nullptr;
                mname   = parse_operator_name(opk, conv_ty);
                if (conv_ty != nullptr)
                    ret_ty = conv_ty;
            } else {
                is_ctor = true;
                mname   = cur().sym;
                advance();
            }

            bool             prev_defer_da = m_defer_member_def_args;
            m_defer_member_def_args        = true;
            declarator_res_t d             = parse_declarator(ret_ty, true, true);
            m_defer_member_def_args        = prev_defer_da;
            // ISO C++11 [class.dtor]/3: destructors are implicitly `noexcept(true)` unless `noexcept(false)` is specified.
            if (is_dtor && !d.explicit_noexcept_false && d.type != nullptr && d.type->is_func()
                && (d.type->flags & tyf_noexcept) == 0) {
                std::span<type_t* const> dparams(d.type->fn.params, d.type->fn.param_count);
                d.type = m_sema.types().func_of(d.type->fn.ret, dparams,
                                                (d.type->flags & tyf_variadic) != 0,
                                                false,
                                                static_cast<u16>(d.type->flags | tyf_noexcept));
            }
            decl_t* md         = m_sema.make_decl(decl_kind_t::func_decl, mname, msp, d.type);
            md->parent_rec     = rec;
            md->parent_ns      = m_sema.current_ns();
            md->access         = cur_acc;
            md->storage        = m_storage;
            md->op_kind        = opk;
            md->cxx_flags      = m_cxx_flags | df_is_method
                               | (is_ctor ? df_ctor : df_none)
                               | (is_dtor ? df_dtor : df_none)
                               | (is_conv ? (df_conv_op | df_operator) : df_none)
                               | (d.is_override ? df_override : df_none)
                               | (d.is_final ? df_final : df_none);

            if (!d.fn_params.empty()) {
                md->fn.params       = m_sema.tu().sema_arena.alloc_array<decl_t*>(d.fn_params.size());
                md->fn.param_count  = static_cast<u32>(d.fn_params.size());
                bool any_def        = false;
                for (u32 pi = 0; pi < d.fn_params.size(); ++pi) {
                    decl_t* pd       = m_sema.make_decl(decl_kind_t::param_decl, d.fn_params[pi].name,
                                                        d.fn_params[pi].span, d.fn_params[pi].type);
                    if (d.fn_params[pi].is_tmpl_dep)
                        pd->flags |= decl_flag_tmpl_dep;
                    md->fn.params[pi] = pd;
                    if (d.fn_params[pi].default_arg != nullptr || d.fn_params[pi].def_tok_start > 0u)
                        any_def = true;
                }
                if (any_def) {
                    md->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                    for (u32 pi = 0; pi < d.fn_params.size(); ++pi) {
                        md->fn.default_args[pi] = d.fn_params[pi].default_arg;
                        if (d.fn_params[pi].def_tok_start > 0u) {
                            deferred_def_args.push_back(deferred_def_arg_t{md, pi, d.fn_params[pi].def_tok_start});
                            if (pi == 1u)
                                md->cxx_flags |= df_has_def_p1;
                        }
                    }
                }
            }

            // Optional C++20 trailing `requires` clause on constructor / destructor / conversion op.
            bool req_satisfied   = true;
            bool has_req_clause  = false;
            if (at_sym(sym_kw_requires)) {
                has_req_clause = true;
                advance();
                u32 r0 = static_cast<u32>(m_pos);
                while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi
                       && kind() != tok_kind_t::eq && kind() != tok_kind_t::colon) {
                    if (at_sym(sym_kw_requires)) {
                        advance();
                        if (kind() == tok_kind_t::l_paren)
                            skip_balanced();
                        if (kind() == tok_kind_t::l_brace)
                            skip_balanced();
                    } else if (is_open_bracket(kind())) {
                        skip_balanced();
                    } else {
                        advance();
                    }
                }
                u32 r1        = static_cast<u32>(m_pos);
                req_satisfied = evaluate_requires_clause(m_toks.data(), static_cast<u32>(m_toks.size()), r0, r1);
                if (req_satisfied) {
                    md->cxx_flags |= df_constrained;
                    if (r1 > r0)
                        m_sema.set_decl_requires(md, std::span<const token_t>(m_toks.data() + r0, r1 - r0));
                }
            }

            // `= default;`, `= delete;`, `= 0;`, or inline `: inits { ... }` / `{ ... }`!
            if (match(tok_kind_t::eq)) {
                if (at_sym(sym_kw_default)) {
                    md->cxx_flags |= df_defaulted | df_in_class_defined;
                    md->storage   |= sc_inline;
                    advance();
                } else if (at_sym(sym_kw_delete)) {
                    md->cxx_flags |= df_deleted;
                    advance();
                } else if (kind() == tok_kind_t::pp_number) {
                    md->cxx_flags |= df_pure;
                    advance();
                }
                expect(tok_kind_t::semi, "';'");
            } else if (kind() == tok_kind_t::colon || kind() == tok_kind_t::l_brace) {
                md->storage   |= sc_inline;
                md->cxx_flags |= df_in_class_defined;
                if (kind() == tok_kind_t::colon) {
                    md->fn.init_tok_start = static_cast<u32>(m_pos);
                    advance(); // ':'
                    while (!at_eof()) {
                        // Skip one member/base initializer: `[qual::]name[<args>](...)` or `{...}` `[...]`
                        while (!at_eof() && kind() != tok_kind_t::l_paren && kind() != tok_kind_t::l_brace
                               && kind() != tok_kind_t::semi) {
                            if (kind() == tok_kind_t::less)
                                skip_template_angle_bracket();
                            else if (is_open_bracket(kind()))
                                skip_balanced();
                            else
                                advance();
                        }
                        if (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)
                            skip_balanced();
                        match(tok_kind_t::ellipsis);
                        if (!match(tok_kind_t::comma))
                            break;
                    }
                    md->fn.init_tok_end = static_cast<u32>(m_pos);
                }
                if (kind() == tok_kind_t::l_brace) {
                    md->fn.body_tok_start = static_cast<u32>(m_pos);
                    skip_balanced();
                    md->fn.body_tok_end = static_cast<u32>(m_pos);
                    if (req_satisfied)
                        deferred_methods.push_back(md);
                }
                match(tok_kind_t::semi);
            } else {
                expect(tok_kind_t::semi, "';'");
            }

            if (req_satisfied) {
                methods.push_back(md);
                if (is_ctor)
                    m_sema.add_live_ctor(rec, md);
            }
            (void)has_req_clause;
            continue;
        }

        // General member declaration (nested type, field, static data member, or member function).
        m_pos = member_start;
        bool        starts_tag_def = at_sym(sym_kw_enum) || at_sym(sym_kw_struct)
                                  || at_sym(sym_kw_class) || at_sym(sym_kw_union);
        decl_spec_t mspec = parse_decl_specs();
        if (mspec.align_override > min_align)
            min_align = mspec.align_override;
        if (mspec.is_packed)
            packed_attr = true;

        // Standalone nested class/struct/union/enum declaration (`struct Inner { ... };`).
        if (match(tok_kind_t::semi)) {
            if (mspec.base_type != nullptr && mspec.base_type->is_record()) {
                record_decl_t* nrec = mspec.base_type->record;
                if (nrec->name != sym_invalid) {
                    decl_t* nd     = m_sema.make_decl(decl_kind_t::record_decl, nrec->name, nrec->span, mspec.base_type);
                    nd->record     = nrec;
                    nd->access     = cur_acc;
                    nd->parent_rec = rec;
                    nested_decls.push_back(nd);
                    m_sema.add_live_nested(rec, nd);
                } else {
                    nrec->parent_rec = rec;
                    field_t f;
                    f.name           = sym_invalid;
                    f.type           = mspec.base_type;
                    f.is_anon_record = true;
                    f.access         = cur_acc;
                    fields.push_back(f);
                    m_sema.add_live_field(rec, f);
                }
            } else if (mspec.base_type != nullptr && mspec.base_type->is_enum() && mspec.base_type->enm->name != sym_invalid) {
                decl_t* nd     = m_sema.make_decl(decl_kind_t::enum_decl, mspec.base_type->enm->name,
                                                  mspec.base_type->enm->span, mspec.base_type);
                nd->enm        = mspec.base_type->enm;
                nd->access     = cur_acc;
                nd->parent_rec = rec;
                nested_decls.push_back(nd);
                m_sema.add_live_nested(rec, nd);
            }
            if (mspec.base_type != nullptr && mspec.base_type->is_enum() && mspec.base_type->enm != nullptr
                && !mspec.base_type->enm->is_scoped) {
                enum_decl_t* en = mspec.base_type->enm;
                for (u32 ei = 0; ei < en->item_count; ++ei) {
                    decl_t* ec     = m_sema.make_decl(decl_kind_t::enum_const_decl, en->items[ei].name,
                                                      en->items[ei].span, mspec.base_type);
                    ec->enum_value = en->items[ei].value;
                    ec->access     = cur_acc;
                    ec->parent_rec = rec;
                    nested_decls.push_back(ec);
                    m_sema.add_live_nested(rec, ec);
                }
            }
            continue;
        }

        // Register inline nested enum/struct/class/union defined alongside a field declarator
        // (`enum Kind { Packed, Unpacked } kind;`, `enum class State : uint8_t { ... } state = State::A;`).
        if (starts_tag_def && mspec.base_type != nullptr) {
            if (mspec.base_type->is_enum() && mspec.base_type->enm != nullptr
                && mspec.base_type->enm->name != sym_invalid) {
                sym_id_t ename = mspec.base_type->enm->name;
                bool     dup   = false;
                for (const decl_t* nd : nested_decls) {
                    if (nd->kind == decl_kind_t::enum_decl && nd->name == ename) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    decl_t* nd     = m_sema.make_decl(decl_kind_t::enum_decl, ename,
                                                      mspec.base_type->enm->span, mspec.base_type);
                    nd->enm        = mspec.base_type->enm;
                    nd->access     = cur_acc;
                    nd->parent_rec = rec;
                    nested_decls.push_back(nd);
                    m_sema.add_live_nested(rec, nd);
                }
            } else if (mspec.base_type->is_record() && mspec.base_type->record != nullptr
                       && mspec.base_type->record->name != sym_invalid) {
                record_decl_t* nrec = mspec.base_type->record;
                bool           dup  = false;
                for (const decl_t* nd : nested_decls) {
                    if (nd->kind == decl_kind_t::record_decl && nd->name == nrec->name) {
                        dup = true;
                        break;
                    }
                }
                if (!dup && nrec != rec && nrec->parent_rec == rec) {
                    decl_t* nd     = m_sema.make_decl(decl_kind_t::record_decl, nrec->name,
                                                      nrec->span, mspec.base_type);
                    nd->record     = nrec;
                    nd->access     = cur_acc;
                    nd->parent_rec = rec;
                    nested_decls.push_back(nd);
                    m_sema.add_live_nested(rec, nd);
                }
            }
        }

        if (mspec.base_type != nullptr && mspec.base_type->is_enum() && mspec.base_type->enm != nullptr
            && !mspec.base_type->enm->is_scoped) {
            enum_decl_t* en = mspec.base_type->enm;
            for (u32 ei = 0; ei < en->item_count; ++ei) {
                decl_t* ec     = m_sema.make_decl(decl_kind_t::enum_const_decl, en->items[ei].name,
                                                  en->items[ei].span, mspec.base_type);
                ec->enum_value = en->items[ei].value;
                ec->access     = cur_acc;
                ec->parent_rec = rec;
                nested_decls.push_back(ec);
                m_sema.add_live_nested(rec, ec);
            }
        }

        // Check for C++20 abbreviated non-constructor member function template
        // (e.g. `static bool allMatching(std::ranges::range auto&& leftParams, ...);`).
        if ((mspec.storage & sc_typedef) == 0 && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::l_paren) {
            std::size_t lp_pos = m_pos + 1u;
            std::size_t rp_pos = lp_pos;
            {
                u32 dp = 0u;
                for (std::size_t k = lp_pos; k < m_toks.size(); ++k) {
                    if (m_toks[k].kind == tok_kind_t::l_paren) ++dp;
                    else if (m_toks[k].kind == tok_kind_t::r_paren) {
                        if (--dp == 0u) { rp_pos = k; break; }
                    }
                }
            }
            bool has_auto_param = false;
            u32  pdepth         = 0u;
            for (std::size_t k = lp_pos + 1u; k < rp_pos; ++k) {
                tok_kind_t tk = m_toks[k].kind;
                if (tk == tok_kind_t::l_paren || tk == tok_kind_t::l_bracket || tk == tok_kind_t::l_brace)
                    ++pdepth;
                else if ((tk == tok_kind_t::r_paren || tk == tok_kind_t::r_bracket || tk == tok_kind_t::r_brace) && pdepth > 0u)
                    --pdepth;
                else if (pdepth == 0u && tk == tok_kind_t::ident && m_toks[k].sym == sym_kw_auto) {
                    has_auto_param = true;
                    break;
                }
            }
            if (has_auto_param) {
                sym_id_t fname = cur().sym;
                span_t   fsp{cur().offset, cur().offset + cur().len};
                m_pos = rp_pos + 1u;
                while (!at_eof() && kind() != tok_kind_t::semi) {
                    if (kind() == tok_kind_t::l_brace) {
                        skip_balanced();
                        break;
                    }
                    if (at_sym(sym_kw_requires)) {
                        advance();
                        if (kind() == tok_kind_t::l_paren) skip_balanced();
                        if (kind() == tok_kind_t::l_brace) skip_balanced();
                    } else if (is_open_bracket(kind())) {
                        skip_balanced();
                    } else {
                        advance();
                    }
                }
                std::size_t fn_end = m_pos;
                match(tok_kind_t::semi);

                std::vector<token_t>          ftoks;
                std::vector<template_param_t> fparams;
                ftoks.reserve(fn_end - member_start + 2u);
                u32         pdep2     = 0u;
                u32         auto_idx  = 0u;
                std::size_t seg_start = lp_pos + 1u;
                for (std::size_t k = member_start; k < fn_end; ++k) {
                    if (k > lp_pos && k < rp_pos) {
                        tok_kind_t tk = m_toks[k].kind;
                        if (tk == tok_kind_t::l_paren || tk == tok_kind_t::l_bracket || tk == tok_kind_t::l_brace)
                            ++pdep2;
                        else if ((tk == tok_kind_t::r_paren || tk == tok_kind_t::r_bracket || tk == tok_kind_t::r_brace) && pdep2 > 0u)
                            --pdep2;
                        else if (pdep2 == 0u && tk == tok_kind_t::comma) {
                            seg_start = k + 1u;
                        } else if (pdep2 == 0u && tk == tok_kind_t::ident && m_toks[k].sym == sym_kw_auto) {
                            sym_id_t         pname = m_sema.interner().intern("__auto_" + std::to_string(auto_idx++));
                            template_param_t tp{};
                            tp.kind = tmpl_param_kind_t::type_param;
                            tp.name = pname;
                            std::size_t c_lo = seg_start;
                            while (c_lo < k && m_toks[c_lo].kind == tok_kind_t::ident
                                   && (m_toks[c_lo].sym == sym_kw_const || m_toks[c_lo].sym == sym_kw_volatile)) {
                                ++c_lo;
                            }
                            if (c_lo < k) {
                                std::size_t nstrip = k - c_lo;
                                if (ftoks.size() >= nstrip)
                                    ftoks.resize(ftoks.size() - nstrip);
                                tp.has_constraint       = true;
                                tp.constraint_tok_start = static_cast<u32>(c_lo);
                                tp.constraint_tok_end   = static_cast<u32>(k);
                            }
                            fparams.push_back(tp);
                            token_t repl = m_toks[k];
                            repl.sym     = pname;
                            ftoks.push_back(repl);
                            continue;
                        }
                    }
                    ftoks.push_back(m_toks[k]);
                }
                ftoks.push_back(token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0});
                {
                    std::vector<u32> bstk;
                    for (u32 bi = 0u; bi < ftoks.size(); ++bi) {
                        if (is_open_bracket(ftoks[bi].kind)) {
                            ftoks[bi].ival = 0;
                            bstk.push_back(bi);
                        } else if (is_close_bracket(ftoks[bi].kind)) {
                            ftoks[bi].ival = 0;
                            if (!bstk.empty()) {
                                u32 oi = bstk.back();
                                bstk.pop_back();
                                i64 d = static_cast<i64>(bi - oi);
                                ftoks[oi].ival = d;
                                ftoks[bi].ival = -d;
                            }
                        }
                    }
                }
                u32                  tok_base_len = static_cast<u32>(ftoks.size());
                std::vector<token_t> combined     = std::move(ftoks);
                for (auto& tp : fparams) {
                    if (tp.has_constraint) {
                        u32 new_lo = static_cast<u32>(combined.size());
                        for (u32 ci = tp.constraint_tok_start; ci < tp.constraint_tok_end; ++ci)
                            combined.push_back(m_toks[ci]);
                        u32 new_hi              = static_cast<u32>(combined.size());
                        tp.constraint_tok_start = new_lo;
                        tp.constraint_tok_end   = new_hi;
                    }
                }
                token_t* arena_toks = m_sema.tu().sema_arena.alloc_array<token_t>(combined.size());
                std::memcpy(arena_toks, combined.data(), combined.size() * sizeof(token_t));

                auto* td             = m_sema.tu().sema_arena.make<template_decl_t>();
                td->kind             = tmpl_kind_t::func_tmpl;
                td->name             = fname;
                td->decl_seq         = m_sema.current_decl_seq();
                td->span             = fsp;
                td->parent_ns        = m_sema.current_ns();
                td->parent_rec       = rec;
                td->access           = cur_acc;
                td->is_member        = true;
                td->is_static_member = (mspec.storage & sc_static) != 0;
                td->decl_tok_start   = 0u;
                td->decl_tok_end     = tok_base_len - 1u;
                td->tok_base         = arena_toks;
                td->tok_len          = static_cast<u32>(combined.size());
                td->param_count      = static_cast<u32>(fparams.size());
                td->params           = m_sema.tu().sema_arena.alloc_array<template_param_t>(fparams.size());
                std::memcpy(td->params, fparams.data(), fparams.size() * sizeof(template_param_t));
                if (lazy_env != nullptr && lazy_env->param_count > 0u) {
                    td->enclosing_params = const_cast<template_param_t*>(lazy_env->params);
                    td->enclosing_pc     = lazy_env->param_count;
                    td->enclosing_args   = const_cast<template_arg_t*>(lazy_env->args);
                    td->enclosing_argc   = lazy_env->arg_count;
                }
                member_templates.push_back(td);
                m_sema.add_live_member_tmpl(rec, td);
                continue;
            }
        }

        for (bool first = true; ; first = false) {
            if (kind() == tok_kind_t::colon) {
                advance();
                field_t f;
                f.name        = sym_invalid;
                f.type        = mspec.base_type;
                f.is_bitfield = true;
                f.access      = cur_acc;
                expr_t*     w = parse_ternary_expr();
                const_val_t c = m_sema.eval_const_int(w);
                if (c.valid && c.val >= 0)
                    f.bit_width = static_cast<u16>(c.val);
                fields.push_back(f);
            } else {
                bool             prev_defer_da = m_defer_member_def_args;
                m_defer_member_def_args        = true;
                declarator_res_t d             = parse_declarator(mspec.base_type, false);
                m_defer_member_def_args        = prev_defer_da;
                skip_attributes();

                bool is_td   = (mspec.storage & sc_typedef) != 0;
                bool is_fn   = !is_td && d.type != nullptr && d.type->is_func();
                bool is_stat = (mspec.storage & sc_static) != 0;

                if (is_td) {
                    decl_t* td     = m_sema.make_decl(decl_kind_t::typedef_decl, d.name, d.name_span, d.type);
                    td->storage    = sc_typedef;
                    td->access     = cur_acc;
                    td->parent_rec = rec;
                    m_sema.declare_ordinary(td);
                    nested_decls.push_back(td);
                    m_sema.add_live_nested(rec, td);
                } else if (is_fn) {
                    decl_t* md     = m_sema.make_decl(decl_kind_t::func_decl, d.name, d.name_span, d.type);
                    md->parent_rec = rec;
                    md->parent_ns  = m_sema.current_ns();
                    md->access     = cur_acc;
                    md->storage    = mspec.storage;
                    md->op_kind    = d.op_kind;
                    md->cxx_flags  = mspec.cxx_flags | df_is_method
                                   | (is_stat ? df_static_member : df_none)
                                   | (d.has_explicit_obj ? df_explicit_obj : df_none)
                                   | (d.op_kind != cxx_op_t::none ? df_operator : df_none)
                                   | (d.is_override ? df_override : df_none)
                                   | (d.is_final ? df_final : df_none);

                    if (!d.fn_params.empty()) {
                        md->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(d.fn_params.size());
                        md->fn.param_count = static_cast<u32>(d.fn_params.size());
                        bool any_def       = false;
                        for (u32 pi = 0; pi < d.fn_params.size(); ++pi) {
                            decl_t* pd       = m_sema.make_decl(decl_kind_t::param_decl, d.fn_params[pi].name,
                                                                d.fn_params[pi].span, d.fn_params[pi].type);
                            if (d.fn_params[pi].is_tmpl_dep)
                                pd->flags |= decl_flag_tmpl_dep;
                            md->fn.params[pi] = pd;
                            if (d.fn_params[pi].default_arg != nullptr || d.fn_params[pi].def_tok_start > 0u)
                                any_def = true;
                        }
                        if (any_def) {
                            md->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                            for (u32 pi = 0; pi < d.fn_params.size(); ++pi) {
                                md->fn.default_args[pi] = d.fn_params[pi].default_arg;
                                if (d.fn_params[pi].def_tok_start > 0u)
                                    deferred_def_args.push_back(deferred_def_arg_t{md, pi, d.fn_params[pi].def_tok_start});
                            }
                        }
                    }

                    // Optional C++20 trailing `requires` clause on member function inside a class template!
                    bool req_satisfied = true;
                    if (at_sym(sym_kw_requires)) {
                        advance();
                        u32 r0 = static_cast<u32>(m_pos);
                        while (!at_eof() && kind() != tok_kind_t::l_brace && kind() != tok_kind_t::semi
                               && kind() != tok_kind_t::eq) {
                            if (at_sym(sym_kw_requires)) {
                                advance();
                                if (kind() == tok_kind_t::l_paren)
                                    skip_balanced();
                                if (kind() == tok_kind_t::l_brace)
                                    skip_balanced();
                            } else if (is_open_bracket(kind())) {
                                skip_balanced();
                            } else {
                                advance();
                            }
                        }
                        u32 r1        = static_cast<u32>(m_pos);
                        req_satisfied = evaluate_requires_clause(m_toks.data(), static_cast<u32>(m_toks.size()), r0, r1);
                        if (req_satisfied) {
                            md->cxx_flags |= df_constrained;
                            if (r1 > r0)
                                m_sema.set_decl_requires(md, std::span<const token_t>(m_toks.data() + r0, r1 - r0));
                        }
                    }

                    if (first && kind() == tok_kind_t::l_brace) {
                        md->storage   |= sc_inline;
                        md->cxx_flags |= df_in_class_defined;
                        md->fn.body_tok_start = static_cast<u32>(m_pos);
                        skip_balanced();
                        md->fn.body_tok_end = static_cast<u32>(m_pos);
                        if (req_satisfied) {
                            deferred_methods.push_back(md);
                            methods.push_back(md);
                    if (is_stat)
                        m_sema.add_live_nested(rec, md);
                            if (is_stat) {
                                m_sema.add_live_nested(rec, md);
                                if (eff_lazy_env != nullptr)
                                    md->fn.lazy_env = eff_lazy_env;
                            }
                        }
                        match(tok_kind_t::semi);
                        goto next_member;
                    }

                    if (!req_satisfied) {
                        if (match(tok_kind_t::eq)) {
                            if (at_sym(sym_kw_default) || at_sym(sym_kw_delete))
                                advance();
                            else if (kind() == tok_kind_t::pp_number)
                                advance();
                        }
                        expect(tok_kind_t::semi, "';' after member declaration");
                        goto next_member;
                    }

                    if (match(tok_kind_t::eq)) {
                        if (at_sym(sym_kw_default)) {
                            md->cxx_flags |= df_defaulted | df_in_class_defined;
                            md->storage   |= sc_inline;
                            advance();
                        } else if (at_sym(sym_kw_delete)) {
                            md->cxx_flags |= df_deleted;
                            advance();
                        } else if (kind() == tok_kind_t::pp_number) {
                            md->cxx_flags |= df_pure;
                            advance();
                        }
                    }

                    methods.push_back(md);
                    if (is_stat)
                        m_sema.add_live_nested(rec, md);
                } else if (is_stat) {
                    decl_t* sm     = m_sema.make_decl(decl_kind_t::var_decl, d.name, d.name_span, d.type);
                    sm->parent_rec = rec;
                    sm->parent_ns  = m_sema.current_ns();
                    sm->access     = cur_acc;
                    sm->storage    = mspec.storage;
                    sm->cxx_flags  = mspec.cxx_flags | df_static_member;
                    bool is_auto_sm = sm->type != nullptr
                                   && (sm->type->is_auto()
                                       || (sm->type->is_reference() && sm->type->pointee->is_auto())
                                       || (sm->type->is_pointer() && sm->type->pointee->is_auto()));
                    if (match(tok_kind_t::eq)) {
                        sm->init = parse_initializer(is_auto_sm ? nullptr : sm->type);
                        if ((mspec.storage & sc_inline) != 0 || (mspec.cxx_flags & df_constexpr) != 0)
                            sm->cxx_flags |= df_is_defined | df_in_class_defined;
                    } else if (kind() == tok_kind_t::l_brace) {
                        sm->init = parse_init_list(is_auto_sm ? nullptr : sm->type);
                        if ((mspec.storage & sc_inline) != 0 || (mspec.cxx_flags & df_constexpr) != 0)
                            sm->cxx_flags |= df_is_defined | df_in_class_defined;
                    }
                    if (is_auto_sm && sm->init != nullptr)
                        sm->type = m_sema.deduce_auto_type(sm->type, sm->init, d.name_span);
                    static_members.push_back(sm);
                    m_sema.add_live_nested(rec, sm);
                    m_sema.declare_ordinary(sm);
                    if ((sm->cxx_flags & df_is_defined) != 0)
                        m_sema.tu().decls.push_back(sm);
                } else {
                    field_t f;
                    f.name                 = d.name;
                    f.type                 = d.type;
                    f.span                 = d.name_span;
                    f.access               = cur_acc;
                    f.is_mutable           = (mspec.storage & sc_mutable) != 0;
                    f.is_no_unique_address = leading_no_unique_addr || mspec.is_no_unique_address;

                    if (match(tok_kind_t::colon)) {
                        f.is_bitfield = true;
                        expr_t*     w = parse_ternary_expr();
                        const_val_t c = m_sema.eval_const_int(w);
                        if (c.valid && c.val >= 0)
                            f.bit_width = static_cast<u16>(c.val);
                    }

                    u32 fidx = static_cast<u32>(fields.size());
                    if (match(tok_kind_t::eq)) {
                        f.has_default_init = true;
                        deferred_inits.push_back(deferred_field_init_t{fidx, m_pos, false});
                        while (!at_eof() && kind() != tok_kind_t::comma && kind() != tok_kind_t::semi) {
                            if (is_open_bracket(kind()))
                                skip_balanced();
                            else
                                advance();
                        }
                    } else if (kind() == tok_kind_t::l_brace) {
                        f.has_default_init = true;
                        deferred_inits.push_back(deferred_field_init_t{fidx, m_pos, true});
                        skip_balanced();
                    }

                    fields.push_back(f);
                    m_sema.add_live_field(rec, f);
                }
            }

            if (!match(tok_kind_t::comma))
                break;
        }

        expect(tok_kind_t::semi, "';' after member declaration");
    next_member:;
        if (m_pos == member_start && !at_eof() && kind() != tok_kind_t::r_brace)
            sync_to_stmt_or_semi();
    }

    expect(tok_kind_t::r_brace, "'}' after class body");

    m_sema.pop_scope();
    m_sema.pop_class();

    if (packed_attr)
        rec->is_packed = true;
    if (rec_pack > 0u)
        rec->pack_align = rec_pack;

    if (!friend_classes.empty()) {
        rec->friend_class_count = static_cast<u32>(friend_classes.size());
        rec->friend_classes     = m_sema.tu().sema_arena.alloc_array<record_decl_t*>(friend_classes.size());
        std::memcpy(rec->friend_classes, friend_classes.data(), friend_classes.size() * sizeof(record_decl_t*));
    }
    if (!friend_class_tmpls.empty()) {
        rec->friend_class_tmpl_count = static_cast<u32>(friend_class_tmpls.size());
        rec->friend_class_tmpls      = m_sema.tu().sema_arena.alloc_array<sym_id_t>(friend_class_tmpls.size());
        std::memcpy(rec->friend_class_tmpls, friend_class_tmpls.data(), friend_class_tmpls.size() * sizeof(sym_id_t));
    }
    if (!friend_funcs.empty()) {
        rec->friend_func_count = static_cast<u32>(friend_funcs.size());
        rec->friend_funcs      = m_sema.tu().sema_arena.alloc_array<decl_t*>(friend_funcs.size());
        std::memcpy(rec->friend_funcs, friend_funcs.data(), friend_funcs.size() * sizeof(decl_t*));
    }
    if (!member_templates.empty()) {
        // Link overloaded member function templates with the same name via `next_overload`.
        std::vector<template_decl_t*> heads;
        heads.reserve(member_templates.size());
        for (template_decl_t* mt : member_templates) {
            template_decl_t* existing = nullptr;
            if (mt->kind == tmpl_kind_t::func_tmpl) {
                for (template_decl_t* h : heads) {
                    if (h->kind == tmpl_kind_t::func_tmpl && h->name == mt->name) {
                        existing = h;
                        break;
                    }
                }
            }
            if (existing != nullptr) {
                template_decl_t* tail = existing;
                bool             dup  = (tail == mt);
                while (tail->next_overload != nullptr) {
                    tail = tail->next_overload;
                    if (tail == mt) {
                        dup = true;
                        break;
                    }
                }
                if (!dup)
                    tail->next_overload = mt;
            } else {
                heads.push_back(mt);
            }
        }
        rec->member_template_count = static_cast<u32>(heads.size());
        rec->member_templates      = m_sema.tu().sema_arena.alloc_array<template_decl_t*>(heads.size());
        std::memcpy(rec->member_templates, heads.data(), heads.size() * sizeof(template_decl_t*));
        for (template_decl_t* mt : heads)
            m_sema.mark_template_name(mt->name);
    }

    for (field_t& f : fields) {
        if (f.type != nullptr && f.type->is_record() && f.type->record != nullptr) {
            record_decl_t* frec = m_sema.ensure_record_complete(f.type->record, f.span);
            f.type              = m_sema.types().qual_of(frec->self_type, f.type->quals);
        }
    }

    m_sema.finalize_class(rec, bases, fields, methods, static_members, nested_decls, min_align);

    // Pass 2: parse deferred default member initializers, deferred member default args,
    // and inline method bodies now that `rec` is complete!
    if (!deferred_def_args.empty()) {
        std::size_t saved         = m_pos;
        decl_t*     prev_fn       = m_sema.current_func();
        u32         prev_fn_depth = m_sema.func_scope_depth();
        m_sema.set_current_func(nullptr);
        m_sema.push_class(rec);
        for (const auto& da : deferred_def_args) {
            if (da.method == nullptr || da.method->type == nullptr || !da.method->type->is_func()
                || da.param_idx >= da.method->type->fn.param_count || da.method->fn.default_args == nullptr) {
                continue;
            }
            m_pos = da.tok_start;
            type_t* param_ty = da.method->type->fn.params[da.param_idx];
            if (param_ty != nullptr && param_ty->non_ref()->is_record() && param_ty->non_ref()->record != nullptr
                && !param_ty->non_ref()->record->is_complete) {
                m_sema.ensure_record_complete(param_ty->non_ref()->record, da.method->span);
            }
            if (lazy_env != nullptr) {
                // ISO C++ [temp.inst]/12: default arguments of member functions of class templates are only
                // instantiated when actually used (e.g. `const Allocator& = Allocator()` on non-default-constructible
                // `StackAllocator`); parse speculatively and leave unset if instantiation fails.
                bool prev_spec = m_sema.speculating();
                bool prev_serr = m_sema.spec_had_error();
                auto tx        = m_sema.undo().begin();
                m_sema.set_speculating(true);
                m_sema.clear_spec_error();
                expr_t* def_e = parse_initializer(param_ty);
                if (def_e != nullptr && param_ty != nullptr)
                    def_e = m_sema.implicit_convert(def_e, param_ty, def_e->span);
                bool    ok    = !m_sema.spec_had_error() && def_e != nullptr && !def_e->type->is_error();
                m_sema.set_speculating(prev_spec);
                if (!prev_serr)
                    m_sema.clear_spec_error();
                if (ok) {
                    tx.commit();
                    da.method->fn.default_args[da.param_idx] = def_e;
                } else {
                    tx.rollback();
                    da.method->fn.default_args[da.param_idx] = nullptr;
                }
            } else {
                expr_t* def_e = parse_initializer(param_ty);
                if (def_e != nullptr && param_ty != nullptr)
                    def_e = m_sema.implicit_convert(def_e, param_ty, def_e->span);
                da.method->fn.default_args[da.param_idx] = def_e;
            }
            // ISO C++ [class.default.ctor]/1: a constructor whose first parameter has a default argument
            // (all subsequent parameters must also have default arguments) is a default constructor.
            if (da.param_idx == 0u && da.method->is_ctor() && da.method->fn.default_args[0] != nullptr
                && (rec->default_ctor == nullptr || (da.method->cxx_flags & df_constrained) != 0u)) {
                rec->default_ctor = da.method;
            }
        }
        m_sema.pop_class();
        m_sema.restore_current_func(prev_fn, prev_fn_depth);
        m_pos = saved;
    }

    if (!deferred_inits.empty()) {
        rec->is_trivial           = false;
        std::size_t saved         = m_pos;
        decl_t*     prev_fn       = m_sema.current_func();
        u32         prev_fn_depth = m_sema.func_scope_depth();
        m_sema.set_current_func(nullptr);
        m_sema.push_class(rec);
        for (const auto& di : deferred_inits) {
            m_pos = di.tok_start;
            field_t& fld = rec->fields[di.field_idx];
            auto parse_one_dmi = [&]() -> expr_t* {
                if (di.is_brace) {
                    if (fld.type != nullptr && fld.type->is_record() && fld.type->record != nullptr) {
                        record_decl_t* frec = m_sema.ensure_record_complete(fld.type->record, fld.span);
                        fld.type            = m_sema.types().qual_of(frec->self_type, fld.type->quals);
                    }
                    if (fld.type != nullptr && fld.type->is_record() && fld.type->record != nullptr
                        && fld.type->record->has_user_ctor) {
                        advance(); // '{'
                        std::vector<expr_t*> args;
                        parse_arg_list(args, tok_kind_t::r_brace);
                        return m_sema.make_construct_expr(fld.type->record, args, fld.span, true, true);
                    }
                    expr_t* il = parse_init_list(fld.type);
                    expr_t* e  = (il->aux == 1u && !fld.type->is_record() && !fld.type->is_array())
                                     ? il->init_list.items[0]
                                     : il;
                    if (e != nullptr && fld.type != nullptr && !fld.type->contains_auto())
                        e = m_sema.implicit_convert(e, fld.type, e->span);
                    return e;
                }
                expr_t* e = parse_initializer(fld.type);
                if (e != nullptr && fld.type != nullptr && !fld.type->contains_auto())
                    e = m_sema.implicit_convert(e, fld.type, e->span);
                return e;
            };
            if (lazy_env != nullptr) {
                // ISO C++ [temp.inst]/2: default member initializers of class templates are only
                // instantiated when used by a constructor that omits that member (e.g. `reverse_view<ref_view>`).
                bool prev_spec = m_sema.speculating();
                bool prev_serr = m_sema.spec_had_error();
                auto tx        = m_sema.undo().begin();
                m_sema.set_speculating(true);
                m_sema.clear_spec_error();
                expr_t* init_e = parse_one_dmi();
                bool    ok     = !m_sema.spec_had_error() && init_e != nullptr && !init_e->type->is_error();
                m_sema.set_speculating(prev_spec);
                if (!prev_serr)
                    m_sema.clear_spec_error();
                if (ok) {
                    tx.commit();
                    fld.default_init = init_e;
                } else {
                    tx.rollback();
                    fld.default_init = nullptr;
                }
            } else {
                fld.default_init = parse_one_dmi();
            }
        }
        m_sema.pop_class();
        m_sema.restore_current_func(prev_fn, prev_fn_depth);
        m_pos = saved;
    }

    // ISO C++ [temp.inst]/2: non-virtual member functions of class templates (and nested classes inside them!)
    // are instantiated lazily on odr-use.  Also defer non-virtual, non-constexpr, non-auto-return inline
    // methods of non-template classes inside `namespace std` so unused host stdlib bodies are never parsed!
    lazy_method_env_t* std_lazy_env = nullptr;
    if (eff_lazy_env == nullptr && !deferred_methods.empty() && m_sema.current_func() == nullptr
        && !m_sema.speculating()) {
        bool in_std = false;
        for (ns_decl_t* ns = m_sema.current_ns(); ns != nullptr; ns = ns->parent) {
            if (ns->name == m_syms.s_std) {
                in_std = true;
                break;
            }
        }
        if (in_std) {
            std_lazy_env           = m_sema.tu().sema_arena.make<lazy_method_env_t>();
            std_lazy_env->tok_base = m_toks.data();
            std_lazy_env->tok_len  = static_cast<u32>(m_toks.size());
            std_lazy_env->decl_seq = m_sema.current_decl_seq();
            std_lazy_env->rec      = rec;
            std_lazy_env->ns       = m_sema.current_ns();
        }
    }

    // Parse deferred methods with deduced `auto`/`decltype(auto)` return type first so earlier
    // methods calling a later `auto`-returning helper see its deduced return type!
    if (deferred_methods.size() > 1u) {
        std::stable_partition(deferred_methods.begin(), deferred_methods.end(), [](decl_t* dm) {
            return dm != nullptr && dm->type != nullptr && dm->type->is_func()
                && dm->type->fn.ret->contains_auto();
        });
    }

    bool enclosing_incomplete = (m_sema.current_class() != nullptr && !m_sema.current_class()->is_complete);
    for (decl_t* dm : deferred_methods) {
        if (eff_lazy_env != nullptr && !dm->is_virtual()) {
            dm->fn.lazy_env = eff_lazy_env;
            dm->cxx_flags  &= ~df_is_defined;
        } else if (std_lazy_env != nullptr && !dm->is_virtual() && !dm->is_constexpr()
                   && (dm->cxx_flags & df_consteval) == 0
                   && !(dm->type != nullptr && dm->type->is_func()
                        && dm->type->fn.ret->contains_auto())) {
            dm->fn.lazy_env = std_lazy_env;
            dm->cxx_flags  &= ~df_is_defined;
        } else if (enclosing_incomplete) {
            m_pending_nested_methods.push_back(pending_nested_method_t{dm, rec, eff_lazy_env});
        } else {
            parse_deferred_method_body(dm, rec);
        }
    }

    if (!enclosing_incomplete && !m_pending_nested_methods.empty()) {
        std::vector<pending_nested_method_t> pending;
        pending.swap(m_pending_nested_methods);
        for (const pending_nested_method_t& pm : pending)
            parse_deferred_method_body(pm.dm, pm.rec);
    }

    m_cur_lazy_env = prev_lazy_env;
    if (pushed_outer_cls)
        m_sema.pop_class();

    return rec->self_type;
}

void parser_t::parse_out_of_line_member_def(const decl_spec_t&      ds,
                                            const declarator_res_t& d,
                                            std::vector<decl_t*>&   out) {
    record_decl_t* rec = d.qual_scope.rec;
    if (rec == nullptr)
        return;

    // Static data member definition: `int Foo::s = 42;`
    if (d.type == nullptr || !d.type->is_func()) {
        decl_t* sm = nullptr;
        for (u32 i = 0; i < rec->static_member_count; ++i) {
            if (rec->static_members[i]->name == d.name) {
                sm = rec->static_members[i];
                break;
            }
        }
        if (sm == nullptr) {
            sm             = m_sema.make_decl(decl_kind_t::var_decl, d.name, d.name_span, d.type);
            sm->parent_rec = rec;
            sm->parent_ns  = rec->parent_ns;
            sm->cxx_flags  = ds.cxx_flags | df_static_member;
        }
        if ((sm->flags & decl_flag_frozen) == 0)
            sm->storage |= ds.storage;
        m_sema.tu().add_fn_cxx_flags(sm, ds.cxx_flags | df_is_defined);
        ns_decl_t* saved_sm_ns  = m_sema.current_ns();
        if (rec->parent_ns != nullptr)
            m_sema.set_current_ns(rec->parent_ns);
        auto saved_sm_cls = m_sema.swap_class_stack(rec);
        expr_t* sm_init = nullptr;
        if (match(tok_kind_t::eq)) {
            sm_init = parse_initializer(sm->type);
            if (sm_init != nullptr && sm->type != nullptr && !sm->type->contains_auto())
                sm_init = m_sema.implicit_convert(sm_init, sm->type, sm_init->span);
        } else if (match(tok_kind_t::l_paren)) {
            std::vector<expr_t*> args;
            parse_arg_list(args, tok_kind_t::r_paren);
            if (sm->type->is_record())
                sm_init = m_sema.make_construct_expr(sm->type->record, args, d.name_span, true);
            else if (!args.empty())
                sm_init = args[0];
        } else if (kind() == tok_kind_t::l_brace) {
            record_decl_t* srec = (sm->type != nullptr && sm->type->is_record() && sm->type->record != nullptr)
                                      ? m_sema.ensure_record_complete(sm->type->record, d.name_span)
                                      : nullptr;
            if (srec != nullptr && srec->has_user_ctor) {
                advance(); // '{'
                std::vector<expr_t*> args;
                parse_arg_list(args, tok_kind_t::r_brace);
                sm_init = m_sema.make_construct_expr(srec, args, d.name_span, true, true);
            } else {
                sm_init = parse_init_list(srec != nullptr ? srec->self_type : sm->type);
                if (sm_init != nullptr && sm->type != nullptr && !sm->type->contains_auto())
                    sm_init = m_sema.implicit_convert(sm_init, srec != nullptr ? srec->self_type : sm->type, sm_init->span);
            }
        } else if (sm->type != nullptr && sm->type->is_record() && sm->type->record != nullptr) {
            record_decl_t* srec = m_sema.ensure_record_complete(sm->type->record, d.name_span);
            if (!srec->is_trivial
                && (srec->default_ctor != nullptr || srec->member_template_count > 0u)) {
                sm_init = m_sema.make_construct_expr(srec, {}, d.name_span, true);
            }
        }
        if (sm_init != nullptr)
            m_sema.tu().set_var_init(sm, sm_init);
        m_sema.restore_class_stack(std::move(saved_sm_cls));
        m_sema.set_current_ns(saved_sm_ns);
        expect(tok_kind_t::semi, "';'");
        out.push_back(sm);
        return;
    }

    // Match declared method/ctor/dtor in `rec`.
    decl_t* target = nullptr;
    for (u32 i = 0; i < rec->method_count; ++i) {
        decl_t* m = rec->methods[i];
        if (d.is_dtor) {
            if (m->is_dtor()) {
                target = m;
                break;
            }
            continue;
        }
        if (d.name == rec->name && !ds.has_type_spec) {
            if (m->is_ctor() && m->type->fn.param_count == d.type->fn.param_count) {
                bool ok = true;
                for (u32 pi = 0; pi < m->type->fn.param_count; ++pi) {
                    if (!m_sema.types().same_type(m->type->fn.params[pi], d.type->fn.params[pi], true)) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    target = m;
                    break;
                }
            }
            continue;
        }
        if (m->name == d.name && m_sema.types().same_type(m->type, d.type, true)) {
            target = m;
            break;
        }
    }

    if (target == nullptr) {
        m_sema.error(d.name_span, "out-of-line definition does not match any declaration in class");
        if (kind() == tok_kind_t::colon) {
            while (!at_eof() && kind() != tok_kind_t::l_brace)
                advance();
        }
        if (kind() == tok_kind_t::l_brace)
            skip_balanced();
        else
            match(tok_kind_t::semi);
        return;
    }

    m_sema.tu().add_fn_cxx_flags(target, ds.cxx_flags);
    if ((target->flags & decl_flag_frozen) == 0)
        target->storage |= ds.storage;

    if (match(tok_kind_t::eq)) {
        if (at_sym(sym_kw_default)) {
            m_sema.tu().add_fn_cxx_flags(target, df_defaulted | df_is_defined);
            advance();
        } else if (at_sym(sym_kw_delete)) {
            m_sema.tu().add_fn_cxx_flags(target, df_deleted);
            advance();
        }
        expect(tok_kind_t::semi, "';'");
        out.push_back(target);
        return;
    }

    ns_decl_t* saved_fn_ns = m_sema.current_ns();
    if (rec->parent_ns != nullptr)
        m_sema.set_current_ns(rec->parent_ns);
    auto saved_fn_cls = m_sema.swap_class_stack(rec);
    m_sema.push_scope();
    decl_t* prev_fn       = m_sema.current_func();
    u32     prev_fn_depth = m_sema.func_scope_depth();
    m_sema.set_current_func(target);

    std::vector<decl_t*> pdecls;
    pdecls.reserve(d.fn_params.size());
    for (const auto& pi : d.fn_params) {
        decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
        m_sema.declare_ordinary(pd);
        pdecls.push_back(pd);
    }
    if (!pdecls.empty()) {
        decl_t** parr = m_sema.tu().sema_arena.alloc_array<decl_t*>(pdecls.size());
        std::memcpy(parr, pdecls.data(), pdecls.size() * sizeof(decl_t*));
        m_sema.tu().set_fn_params(target, parr, static_cast<u32>(pdecls.size()));
    }

    if (target->is_ctor() && kind() == tok_kind_t::colon)
        parse_ctor_init_list(target, rec);

    m_sema.tu().set_fn_body(target, parse_compound_stmt(false));
    m_sema.tu().add_fn_cxx_flags(target, df_is_defined);

    m_sema.restore_current_func(prev_fn, prev_fn_depth);
    m_sema.pop_scope();
    m_sema.restore_class_stack(std::move(saved_fn_cls));
    m_sema.set_current_ns(saved_fn_ns);

    out.push_back(target);
}

bool parser_t::is_cxx_decl_stmt_start() {
    if (!cpp_mode())
        return is_decl_spec_start();

    if (at_sym(sym_kw_using) || at_sym(sym_kw_namespace)
        || at_sym(sym_kw_static_assert) || at_sym(m_syms.s_Static_assert)) {
        return true;
    }

    // `auto [a, b] = ...`, `const auto& [a, b] = ...`, or `alignas(...) T x;`
    if (at_sym(sym_kw_auto) || at_sym(sym_kw_constexpr) || at_sym(sym_kw_consteval)
        || at_sym(sym_kw_constinit) || at_sym(sym_kw_class)
        || at_sym(sym_kw_alignas) || at_sym(m_syms.s_Alignas)) {
        return true;
    }

    // Qualified type name or qualified CTAD class template starting a declaration (`ns::Foo x;`, `std::shared_lock lk(m);`).
    // Exclude `const ::ns::Type x;` / `static ::ns::Type x;` (handled by `is_decl_spec_start()` below!).
    if (kind() == tok_kind_t::colon_colon
        || (kind() == tok_kind_t::ident && !is_type_qualifier(cur().sym) && !is_storage_spec(cur().sym)
            && peek().kind == tok_kind_t::colon_colon)) {
        parse_tx_t tx(*this);
        bool prev_spec = m_sema.speculating();
        m_sema.set_speculating(true);
        std::size_t qsave = m_pos;
        type_t* qty = try_parse_qualified_type();
        bool    is_decl = false;
        if (qty != nullptr) {
            // Followed by `*`, `&`, `&&`, identifier (not `(` expression call unless `T(x);`).
            is_decl = (kind() == tok_kind_t::star || kind() == tok_kind_t::amp
                       || kind() == tok_kind_t::amp_amp || kind() == tok_kind_t::ident);
        } else {
            m_pos = qsave;
            qual_scope_t cqs;
            if (try_parse_qualified_scope(cqs) && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::ident) {
                template_decl_t* ct = cqs.rec ? m_sema.lookup_template_in_record(cqs.rec, cur().sym)
                                              : m_sema.lookup_template_in_namespace(cqs.ns, cur().sym, true);
                while (ct != nullptr && ct->alias_target != nullptr)
                    ct = ct->alias_target;
                if (ct != nullptr && (ct->kind == tmpl_kind_t::class_tmpl || ct->kind == tmpl_kind_t::alias_tmpl))
                    is_decl = true;
            }
        }
        m_sema.set_speculating(prev_spec);
        return is_decl;
    }

    if (is_decl_spec_start()) {
        // An identifier immediately followed by `=` (e.g. `hash = child.token();` where `hash`
        // is a member field that collides with namespace template `slang::hash`) is an assignment!
        if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::eq)
            return false;
        // Distinguish template-id temporary `Tmpl<Args>(...)` / `Tmpl<Args>{...}` or static member call
        // `Tmpl<Args>::func(...)` from a variable declaration `Tmpl<Args> x;` or `Tmpl<Args>::Type x;`!
        if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less && m_sema.is_template_name(cur().sym)) {
            parse_tx_t tx(*this);
            advance(); // template name
            skip_template_angle_bracket();
            if (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)
                return false; // temporary construction `Tmpl<Args>(...)` or `Tmpl<Args>{...}`
            if (kind() == tok_kind_t::colon_colon) {
                // Check if `Tmpl<Args>::...` ends in a type followed by a declarator (`*`, `&`, `ident`),
                // vs a static member call (`Tmpl<Args>::construct(...)`)!
                std::size_t save_after = m_pos;
                while (match(tok_kind_t::colon_colon)) {
                    if (at_sym(sym_kw_template))
                        advance();
                    if (kind() != tok_kind_t::ident)
                        break;
                    advance();
                    if (kind() == tok_kind_t::less)
                        skip_template_angle_bracket();
                }
                if (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)
                    return false;
                m_pos = save_after;
            }
        }
        // Distinguish functional cast expression `Foo(1);` or `__destroy_vector (*this)();`
        // from declaration `Foo x;`, `decltype(e) x;`, `int (*fp)(int);`, or `int (C::*mp)()`.
        if (kind() == tok_kind_t::ident && !at_sym(sym_kw_decltype) && peek().kind == tok_kind_t::l_paren) {
            const token_t& t2 = peek(2u);
            if (t2.kind == tok_kind_t::star || t2.kind == tok_kind_t::amp || t2.kind == tok_kind_t::amp_amp) {
                // Skip leading pointer/ref/paren/cv tokens; a valid parenthesized declarator must
                // name a non-keyword identifier (rejecting expressions like `T (*this)()` or `T (*ptr).foo()`).
                std::size_t k = 2u;
                while (m_pos + k < m_toks.size()) {
                    const token_t& tk = m_toks[m_pos + k];
                    if (tk.kind == tok_kind_t::star || tk.kind == tok_kind_t::amp
                        || tk.kind == tok_kind_t::amp_amp || tk.kind == tok_kind_t::l_paren) {
                        ++k;
                        continue;
                    }
                    if (tk.kind == tok_kind_t::ident
                        && (tk.sym == sym_kw_const || tk.sym == sym_kw_volatile
                            || tk.sym == sym_kw_restrict || tk.sym == m_syms.s___restrict
                            || tk.sym == m_syms.s___restrict__)) {
                        ++k;
                        continue;
                    }
                    break;
                }
                if (m_pos + k >= m_toks.size())
                    return false;
                const token_t& nm = m_toks[m_pos + k];
                if (nm.kind != tok_kind_t::ident || nm.sym < sym_kw_end)
                    return false;
                // Find the matching `)` for `peek(1)`; if followed by `.` or `->`, it is an expression.
                std::size_t rp = m_pos + 1u;
                u32         dp = 0u;
                while (rp < m_toks.size()) {
                    if (m_toks[rp].kind == tok_kind_t::l_paren) ++dp;
                    else if (m_toks[rp].kind == tok_kind_t::r_paren) {
                        if (--dp == 0u) break;
                    }
                    ++rp;
                }
                if (rp + 1u < m_toks.size()
                    && (m_toks[rp + 1u].kind == tok_kind_t::dot || m_toks[rp + 1u].kind == tok_kind_t::arrow)) {
                    return false;
                }
                return true;
            }
            // Member-function pointer declarator: `Ret (Cls::*name)(...)` or `Ret (ns::Cls::*name)(...)`.
            for (std::size_t k = 2u; m_pos + k + 1u < m_toks.size(); ++k) {
                tok_kind_t tk = m_toks[m_pos + k].kind;
                if (tk == tok_kind_t::r_paren || tk == tok_kind_t::semi || tk == tok_kind_t::eof)
                    break;
                if (tk == tok_kind_t::colon_colon && m_toks[m_pos + k + 1u].kind == tok_kind_t::star)
                    return true;
            }
            return false;
        }
        if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::l_brace
            && cur().sym != sym_kw_struct && cur().sym != sym_kw_class
            && cur().sym != sym_kw_union && cur().sym != sym_kw_enum) {
            return false; // temporary `Foo{...}` expression
        }
        return true;
    }

    return false;
}

stmt_t* parser_t::parse_try_stmt() {
    u32 start_off = cur().offset;
    advance(); // 'try'

    stmt_t* try_body = parse_compound_stmt(true);

    std::vector<catch_handler_t> handlers;
    while (at_sym(sym_kw_catch)) {
        u32 choff = cur().offset;
        advance(); // 'catch'
        expect(tok_kind_t::l_paren, "'('");

        catch_handler_t ch;
        ch.span = span_t{choff, cur().offset};

        m_sema.push_scope();
        if (match(tok_kind_t::ellipsis)) {
            ch.is_catch_all = true;
        } else {
            decl_spec_t      ds = parse_decl_specs();
            declarator_res_t d  = parse_declarator(ds.base_type, true);
            ch.catch_type       = d.type;
            if (d.name != sym_invalid) {
                decl_t* pd = m_sema.make_decl(decl_kind_t::var_decl, d.name, d.name_span, d.type);
                m_sema.declare_ordinary(pd);
                ch.param = pd;
            }
        }
        expect(tok_kind_t::r_paren, "')'");

        ch.body = parse_compound_stmt(false);
        m_sema.pop_scope();
        handlers.push_back(ch);
    }

    if (handlers.empty())
        m_sema.error(span_t{start_off, cur().offset}, "'try' statement requires at least one 'catch' handler");

    auto* td          = m_sema.tu().ast_arena.make<try_stmt_data_t>();
    td->try_body      = try_body;
    td->handler_count = static_cast<u32>(handlers.size());
    if (!handlers.empty()) {
        td->handlers = m_sema.tu().ast_arena.alloc_array<catch_handler_t>(handlers.size());
        std::memcpy(td->handlers, handlers.data(), handlers.size() * sizeof(catch_handler_t));
    }

    stmt_t* s = m_sema.make_stmt(stmt_kind_t::try_st, span_t{start_off, cur().offset});
    s->try_s  = td;

    return s;
}

stmt_t* parser_t::parse_range_for_stmt(u32 start_off) {
    // Caller already consumed `for (` and pushed scope, and confirmed `:` appears before `;`.
    decl_spec_t ds = parse_decl_specs();

    bool is_sb = false;
    bool sb_lref = false;
    bool sb_rref = false;
    std::vector<std::pair<sym_id_t, span_t>> sb_names;
    declarator_res_t elem_decl;

    if (kind() == tok_kind_t::l_bracket
        || ((kind() == tok_kind_t::amp || kind() == tok_kind_t::amp_amp) && peek().kind == tok_kind_t::l_bracket)) {
        is_sb   = true;
        sb_lref = match(tok_kind_t::amp);
        sb_rref = !sb_lref && match(tok_kind_t::amp_amp);
        expect(tok_kind_t::l_bracket, "'['");
        while (!at_eof() && kind() != tok_kind_t::r_bracket) {
            if (kind() == tok_kind_t::ident) {
                sb_names.emplace_back(cur().sym, span_t{cur().offset, cur().offset + cur().len});
                advance();
            }
            if (!match(tok_kind_t::comma))
                break;
        }
        expect(tok_kind_t::r_bracket, "']'");
    } else {
        elem_decl = parse_declarator(ds.base_type, false);
    }

    expect(tok_kind_t::colon, "':'");
    expr_t* range_ex = nullptr;
    if (kind() == tok_kind_t::l_brace) {
        // Range-based for over braced-init-list: `for (T x : {a, b, c})` -> local array `const Elem __rng[N] = {...};`!
        span_t               bsp{cur().offset, cur().offset + 1u};
        advance(); // '{'
        std::vector<expr_t*> items;
        while (!at_eof() && kind() != tok_kind_t::r_brace) {
            items.push_back(parse_assignment_expr());
            if (!match(tok_kind_t::comma))
                break;
            if (kind() == tok_kind_t::r_brace)
                break;
        }
        expect(tok_kind_t::r_brace, "'}'");
        type_t* ety = (!is_sb && elem_decl.type != nullptr && !elem_decl.type->non_ref()->is_auto())
                          ? elem_decl.type->non_ref()->unq
                          : (!items.empty() && items[0] != nullptr ? m_sema.types().decay(items[0]->type)
                                                                   : m_sema.types().int_ty());
        type_t* arr_ty = m_sema.types().array_of(ety, static_cast<u64>(items.size()), true);
        expr_t* il     = m_sema.make_expr(expr_kind_t::init_list, bsp, arr_ty);
        il->aux        = static_cast<u32>(items.size());
        il->init_list.target = arr_ty;
        if (!items.empty()) {
            il->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(items.size());
            for (std::size_t ii = 0u; ii < items.size(); ++ii)
                il->init_list.items[ii] = m_sema.implicit_convert(items[ii], ety, items[ii]->span);
        }
        range_ex = il;
    } else {
        range_ex = parse_expression();
    }
    expect(tok_kind_t::r_paren, "')'");

    type_t* rty = range_ex->type->non_ref();

    // Desugar into: { auto&& __rng = range_ex; for (...) { Elem = ...; body } }
    type_t*  rng_ref_ty = (range_ex->kind == expr_kind_t::init_list)
                              ? rty
                              : (range_ex->is_lvalue() ? m_sema.types().lref_of(rty) : m_sema.types().rref_of(rty));
    sym_id_t rng_sym    = m_sema.interner().intern("__rng_" + std::to_string(start_off));
    decl_t*  rng_var    = m_sema.make_decl(decl_kind_t::var_decl, rng_sym, range_ex->span, rng_ref_ty);
    rng_var->init       = range_ex;

    stmt_t* rng_decl_st  = m_sema.make_stmt(stmt_kind_t::decl_st, range_ex->span);
    rng_decl_st->count   = 1u;
    rng_decl_st->decls   = m_sema.tu().ast_arena.alloc_array<decl_t*>(1u);
    rng_decl_st->decls[0] = rng_var;

    stmt_t* loop_st = nullptr;

    auto make_elem_decl_stmt = [&](expr_t* elem_expr) -> stmt_t* {
        if (is_sb) {
            type_t* pat = ds.base_type;
            if (sb_lref) pat = m_sema.types().lref_of(pat);
            else if (sb_rref) pat = m_sema.types().rref_of(pat);
            type_t*  bty  = m_sema.deduce_auto_type(pat, elem_expr, elem_expr->span);
            sym_id_t bnm  = m_sema.interner().intern("__rf_sb_" + std::to_string(start_off));
            decl_t*  bvar = m_sema.make_decl(decl_kind_t::var_decl, bnm, elem_expr->span, bty);
            bvar->init    = elem_expr;

            type_t*              vt = bty->non_ref();
            std::vector<decl_t*> bds;
            if (vt->is_record() && vt->record != nullptr) {
                if (!decompose_tuple_binding(bvar, vt, sb_lref || sb_rref, df_none, sb_names, bds, elem_expr->span)) {
                    u32 n = std::min<u32>(static_cast<u32>(sb_names.size()), vt->record->field_count);
                    for (u32 i = 0; i < n; ++i) {
                        const field_t& f   = vt->record->fields[i];
                        type_t*        fty = (sb_lref || sb_rref) ? m_sema.types().lref_of(f.type->non_ref()) : f.type;
                        expr_t*        mem = m_sema.check_member(m_sema.make_decl_ref_direct(bvar, sb_names[i].second),
                                                                 f.name, false, sb_names[i].second);
                        decl_t*        bd  = m_sema.make_decl(decl_kind_t::var_decl, sb_names[i].first, sb_names[i].second, fty);
                        bd->init           = mem;
                        m_sema.declare_ordinary(bd);
                        bds.push_back(bd);
                    }
                }
            }
            auto* sb          = m_sema.tu().sema_arena.make<structured_binding_data_t>();
            sb->backing_var   = bvar;
            sb->binding_count = static_cast<u32>(bds.size());
            sb->is_ref        = sb_lref || sb_rref;
            if (!bds.empty()) {
                sb->bindings = m_sema.tu().sema_arena.alloc_array<decl_t*>(bds.size());
                std::memcpy(sb->bindings, bds.data(), bds.size() * sizeof(decl_t*));
            }
            decl_t* sbd = m_sema.make_decl(decl_kind_t::structured_binding_decl, sym_invalid, elem_expr->span, bty);
            sbd->sbind  = sb;

            stmt_t* st   = m_sema.make_stmt(stmt_kind_t::decl_st, elem_expr->span);
            st->count    = 1u;
            st->decls    = m_sema.tu().ast_arena.alloc_array<decl_t*>(1u);
            st->decls[0] = sbd;
            return st;
        }

        type_t* ety = elem_decl.type;
        if (ety->is_auto() || (ety->is_reference() && ety->pointee->is_auto())
            || (ety->is_pointer() && ety->pointee->is_auto())) {
            ety = m_sema.deduce_auto_type(ety, elem_expr, elem_decl.name_span);
        }
        decl_t* ed = m_sema.make_decl(decl_kind_t::var_decl, elem_decl.name, elem_decl.name_span, ety);
        ed->init   = m_sema.implicit_convert(elem_expr, ety, elem_decl.name_span);
        m_sema.declare_ordinary(ed);

        stmt_t* st   = m_sema.make_stmt(stmt_kind_t::decl_st, elem_decl.name_span);
        st->count    = 1u;
        st->decls    = m_sema.tu().ast_arena.alloc_array<decl_t*>(1u);
        st->decls[0] = ed;
        return st;
    };

    if (rty->is_array()) {
        sym_id_t idx_sym = m_sema.interner().intern("__idx_" + std::to_string(start_off));
        decl_t*  idx_var = m_sema.make_decl(decl_kind_t::var_decl, idx_sym, range_ex->span, m_sema.types().size_ty());
        idx_var->init    = m_sema.make_int_lit(0u, true, range_ex->span, m_sema.types().size_ty());

        stmt_t* init_st   = m_sema.make_stmt(stmt_kind_t::decl_st, range_ex->span);
        init_st->count    = 1u;
        init_st->decls    = m_sema.tu().ast_arena.alloc_array<decl_t*>(1u);
        init_st->decls[0] = idx_var;

        expr_t* cond = m_sema.check_binary(
            binary_op_t::lt,
            m_sema.make_decl_ref_direct(idx_var, range_ex->span),
            m_sema.make_int_lit(rty->arr.count, true, range_ex->span, m_sema.types().size_ty()),
            range_ex->span);

        expr_t* step = m_sema.check_unary(
            unary_op_t::pre_inc,
            m_sema.make_decl_ref_direct(idx_var, range_ex->span),
            range_ex->span);

        expr_t* elem_ex = m_sema.check_subscript(
            m_sema.make_decl_ref_direct(rng_var, range_ex->span),
            m_sema.make_decl_ref_direct(idx_var, range_ex->span),
            range_ex->span);

        m_sema.push_scope();
        stmt_t* ed_st   = make_elem_decl_stmt(elem_ex);
        stmt_t* user_st = parse_statement();
        m_sema.pop_scope();

        stmt_t* body   = m_sema.make_stmt(stmt_kind_t::compound_st, user_st->span);
        body->count    = 2u;
        body->items    = m_sema.tu().ast_arena.alloc_array<stmt_t*>(2u);
        body->items[0] = ed_st;
        body->items[1] = user_st;

        loop_st             = m_sema.make_stmt(stmt_kind_t::for_st, span_t{start_off, cur().offset});
        loop_st->for_s.init = init_st;
        loop_st->for_s.cond = cond;
        loop_st->for_s.step = step;
        loop_st->for_s.body = body;
    } else if (rty->is_record()) {
        sym_id_t beg_sym = m_sema.interner().intern("begin");
        sym_id_t end_sym = m_sema.interner().intern("end");
        m_sema.ensure_record_complete(rty->record, range_ex->span);
        std::vector<decl_t*> mem_beg;
        m_sema.types().lookup_methods(rty->record, beg_sym, mem_beg);
        bool has_member_begin = !mem_beg.empty()
                             || (m_sema.lookup_template_in_record(rty->record, beg_sym) != nullptr);
        expr_t* beg_ex = nullptr;
        expr_t* end_ex = nullptr;
        if (has_member_begin) {
            beg_ex = m_sema.resolve_member_call(
                m_sema.make_decl_ref_direct(rng_var, range_ex->span),
                beg_sym, false, false, nullptr, {}, range_ex->span);
            end_ex = m_sema.resolve_member_call(
                m_sema.make_decl_ref_direct(rng_var, range_ex->span),
                end_sym, false, false, nullptr, {}, range_ex->span);
        } else {
            // ISO C++ [stmt.ranged]/1.3: unqualified/ADL free `begin(__range)` and `end(__range)`.
            auto resolve_adl_range_fn = [&](sym_id_t fn_sym) -> expr_t* {
                expr_t*              arg = m_sema.make_decl_ref_direct(rng_var, range_ex->span);
                expr_t*              arr[1] = {arg};
                std::vector<decl_t*> cands;
                auto add_fn = [&](decl_t* d) {
                    for (decl_t* c = d; c != nullptr; c = c->next_overload) {
                        if (c->kind == decl_kind_t::func_decl
                            && std::find(cands.begin(), cands.end(), c) == cands.end()) {
                            cands.push_back(c);
                        }
                    }
                };
                if (rty->record->parent_ns != nullptr)
                    add_fn(m_sema.lookup_in_namespace(rty->record->parent_ns, fn_sym, true));
                add_fn(m_sema.lookup_ordinary(fn_sym));
                overload_res_t r = m_sema.resolve_overload(cands, arr);
                if (r.best == nullptr && rty->record->parent_ns != nullptr) {
                    std::vector<template_decl_t*> tmpls;
                    m_sema.collect_templates_in_namespace(rty->record->parent_ns, fn_sym, tmpls);
                    for (template_decl_t* th : tmpls) {
                        if (decl_t* inst = resolve_func_template_call(th, {}, arr, nullptr, nullptr, true, range_ex->span))
                            cands.push_back(inst);
                    }
                    r = m_sema.resolve_overload(cands, arr);
                }
                if (r.best != nullptr) {
                    expr_t* ref = m_sema.make_decl_ref_direct(r.best, range_ex->span);
                    return m_sema.check_call(ref, arr, range_ex->span);
                }
                return m_sema.resolve_member_call(arg, fn_sym, false, false, nullptr, {}, range_ex->span);
            };
            beg_ex = resolve_adl_range_fn(beg_sym);
            end_ex = resolve_adl_range_fn(end_sym);
        }

        decl_t* it_var  = m_sema.make_decl(decl_kind_t::var_decl,
                                           m_sema.interner().intern("__it_" + std::to_string(start_off)),
                                           range_ex->span, beg_ex->type);
        it_var->init    = beg_ex;
        decl_t* end_var = m_sema.make_decl(decl_kind_t::var_decl,
                                           m_sema.interner().intern("__end_" + std::to_string(start_off)),
                                           range_ex->span, end_ex->type);
        end_var->init   = end_ex;

        stmt_t* init_st   = m_sema.make_stmt(stmt_kind_t::decl_st, range_ex->span);
        init_st->count    = 2u;
        init_st->decls    = m_sema.tu().ast_arena.alloc_array<decl_t*>(2u);
        init_st->decls[0] = it_var;
        init_st->decls[1] = end_var;

        expr_t* cond = m_sema.check_binary(
            binary_op_t::ne,
            m_sema.make_decl_ref_direct(it_var, range_ex->span),
            m_sema.make_decl_ref_direct(end_var, range_ex->span),
            range_ex->span);
        expr_t* step = m_sema.check_unary(
            unary_op_t::pre_inc,
            m_sema.make_decl_ref_direct(it_var, range_ex->span),
            range_ex->span);
        expr_t* elem_ex = m_sema.check_unary(
            unary_op_t::deref,
            m_sema.make_decl_ref_direct(it_var, range_ex->span),
            range_ex->span);

        m_sema.push_scope();
        stmt_t* ed_st   = make_elem_decl_stmt(elem_ex);
        stmt_t* user_st = parse_statement();
        m_sema.pop_scope();

        stmt_t* body   = m_sema.make_stmt(stmt_kind_t::compound_st, user_st->span);
        body->count    = 2u;
        body->items    = m_sema.tu().ast_arena.alloc_array<stmt_t*>(2u);
        body->items[0] = ed_st;
        body->items[1] = user_st;

        loop_st             = m_sema.make_stmt(stmt_kind_t::for_st, span_t{start_off, cur().offset});
        loop_st->for_s.init = init_st;
        loop_st->for_s.cond = cond;
        loop_st->for_s.step = step;
        loop_st->for_s.body = body;
    } else {
        m_sema.error(range_ex->span, "range-based for requires an array or class with begin()/end()");
        parse_statement();
        m_sema.pop_scope();
        return m_sema.make_stmt(stmt_kind_t::empty_st, span_t{start_off, cur().offset});
    }

    m_sema.pop_scope();

    stmt_t* wrap   = m_sema.make_stmt(stmt_kind_t::compound_st, span_t{start_off, cur().offset});
    wrap->count    = 2u;
    wrap->items    = m_sema.tu().ast_arena.alloc_array<stmt_t*>(2u);
    wrap->items[0] = rng_decl_st;
    wrap->items[1] = loop_st;

    return wrap;
}

expr_t* parser_t::parse_pm_tail(expr_t* lhs) {
    while (kind() == tok_kind_t::dot_star || kind() == tok_kind_t::arrow_star) {
        bool is_arrow = (kind() == tok_kind_t::arrow_star);
        advance();
        expr_t* rhs = (kind() == tok_kind_t::l_paren) ? parse_cast_expr() : parse_unary_expr();
        lhs         = m_sema.check_member_ptr_op(lhs, rhs, is_arrow, span_t{lhs->span.begin, rhs->span.end});
    }

    return lhs;
}

expr_t* parser_t::parse_pm_expr() {
    expr_t* lhs = (kind() == tok_kind_t::l_paren) ? parse_cast_expr() : parse_unary_expr();
    if (kind() == tok_kind_t::dot_star || kind() == tok_kind_t::arrow_star)
        return parse_pm_tail(lhs);
    return lhs;
}

expr_t* parser_t::parse_cxx_cast_expr(cxx_cast_kind_t k) {
    u32 start_off = cur().offset;
    advance(); // *_cast
    expect(tok_kind_t::less, "'<'");
    bool    prev_stop = m_stop_at_gt;
    m_stop_at_gt      = true;
    type_t* target    = parse_type_name();
    expect_template_gt("'>'");
    m_stop_at_gt      = prev_stop;
    expect(tok_kind_t::l_paren, "'('");
    // ISO C++ [over.over]: `static_cast<Ret(&)(Args...)>(ns::func_tmpl)` or `static_cast<Ret(*)(Args...)>(&ns::func_tmpl)`
    // (e.g. `static_cast<std::ostream& (&)(std::ostream&)>(std::endl)` in `BS_thread_pool.hpp`).
    if (k == cxx_cast_kind_t::static_c && target != nullptr
        && (target->is_pointer() || target->is_reference())
        && target->pointee != nullptr && target->pointee->is_func()) {
        parse_tx_t tx(*this);
        bool       took_addr = match(tok_kind_t::amp);
        qual_scope_t qs;
        bool         has_q = try_parse_qualified_scope(qs);
        if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::r_paren) {
            sym_id_t leaf = cur().sym;
            span_t   lsp{cur().offset, cur().offset + cur().len};
            template_decl_t* td = nullptr;
            if (has_q) {
                if (qs.rec != nullptr)      td = m_sema.lookup_template_in_record(qs.rec, leaf);
                else if (qs.ns != nullptr)  td = m_sema.lookup_template_in_namespace(qs.ns, leaf, true);
            } else {
                td = m_sema.lookup_template(leaf);
            }
            if (td != nullptr && td->kind == tmpl_kind_t::func_tmpl) {
                advance(); // leaf
                u32 eo = cur().offset + cur().len;
                advance(); // ')'
                type_t*              fn_ty = target->pointee;
                std::vector<expr_t*> dargs;
                dargs.reserve(fn_ty->fn.param_count);
                for (u32 pi = 0u; pi < fn_ty->fn.param_count; ++pi) {
                    type_t* pty = fn_ty->fn.params[pi];
                    expr_t* de  = m_sema.make_expr(expr_kind_t::int_lit, lsp,
                                                   pty != nullptr ? pty->non_ref() : m_sema.types().int_ty());
                    if (pty != nullptr && pty->is_lvalue_ref())
                        de->flags |= ef_lvalue;
                    else if (pty != nullptr && pty->is_rvalue_ref())
                        de->flags |= ef_xvalue;
                    dargs.push_back(de);
                }
                if (decl_t* inst = resolve_func_template_call(td, {}, dargs, qs.rec,
                                                              qs.rec ? qs.rec->self_type : nullptr,
                                                              true, span_t{start_off, eo})) {
                    tx.commit();
                    expr_t* ref = m_sema.make_decl_ref_direct(inst, lsp);
                    if (target->is_pointer() || took_addr)
                        return m_sema.check_unary(unary_op_t::addr_of, ref, span_t{start_off, eo});
                    return ref;
                }
            }
        }
    }
    expr_t* op = parse_expression();
    u32     eo = cur().offset + cur().len;
    expect(tok_kind_t::r_paren, "')'");

    return m_sema.check_cxx_cast(k, target, op, span_t{start_off, eo});
}

expr_t* parser_t::parse_typeid_expr() {
    u32 start_off = cur().offset;
    advance(); // 'typeid'

    type_t* ty = nullptr;
    if (try_parse_paren_type_name(ty))
        return m_sema.check_typeid(ty, nullptr, span_t{start_off, cur().offset});

    expect(tok_kind_t::l_paren, "'('");
    expr_t* op = parse_expression();
    u32     eo = cur().offset + cur().len;
    expect(tok_kind_t::r_paren, "')'");

    return m_sema.check_typeid(nullptr, op, span_t{start_off, eo});
}

expr_t* parser_t::parse_noexcept_expr() {
    u32 start_off = cur().offset;
    advance(); // 'noexcept'
    expect(tok_kind_t::l_paren, "'('");
    bool prev_unev = m_sema.in_unevaluated();
    m_sema.set_in_unevaluated(true);
    expr_t* op = parse_expression();
    m_sema.set_in_unevaluated(prev_unev);
    u32 eo = cur().offset + cur().len;
    expect(tok_kind_t::r_paren, "')'");

    bool is_nt = true;
    auto check_nt = [&](auto&& self, const expr_t* e) -> void {
        if (e == nullptr || !is_nt)
            return;
        if (e->kind == expr_kind_t::throw_ex || e->kind == expr_kind_t::new_ex) {
            is_nt = false;
            return;
        }
        if (e->kind == expr_kind_t::call && e->call.callee != nullptr) {
            if (e->call.callee->kind == expr_kind_t::decl_ref && e->call.callee->ref.decl != nullptr) {
                if ((e->call.callee->ref.decl->type->flags & tyf_noexcept) == 0)
                    is_nt = false;
            } else {
                is_nt = false;
            }
            for (u32 i = 0; i < e->aux; ++i)
                self(self, e->call.args[i]);
            return;
        }
        if (e->kind == expr_kind_t::member_call && e->mcall.method != nullptr) {
            if ((e->mcall.method->type->flags & tyf_noexcept) == 0)
                is_nt = false;
            self(self, e->mcall.base);
            for (u32 i = 0; i < e->mcall.arg_count; ++i)
                self(self, e->mcall.args[i]);
            return;
        }
        if (e->kind == expr_kind_t::construct_ex && e->ctor.ctor != nullptr) {
            if ((e->ctor.ctor->type->flags & tyf_noexcept) == 0)
                is_nt = false;
            return;
        }
        if (e->kind == expr_kind_t::binary || e->kind == expr_kind_t::assign) {
            self(self, e->binary.lhs);
            self(self, e->binary.rhs);
        } else if (e->kind == expr_kind_t::unary) {
            self(self, e->unary.operand);
        } else if (e->kind == expr_kind_t::ternary) {
            self(self, e->ternary.cond);
            self(self, e->ternary.then_ex);
            self(self, e->ternary.else_ex);
        } else if (e->kind == expr_kind_t::cast || e->kind == expr_kind_t::cxx_cast) {
            self(self, e->cast.operand);
        }
    };
    check_nt(check_nt, op);

    expr_t* e = m_sema.make_expr(expr_kind_t::noexcept_ex, span_t{start_off, eo}, m_sema.types().bool_ty());
    e->uval   = is_nt ? 1u : 0u;

    return e;
}

expr_t* parser_t::parse_builtin_bit_cast() {
    u32 start_off = cur().offset;
    advance(); // '__builtin_bit_cast'
    expect(tok_kind_t::l_paren, "'('");
    type_t* dst_ty = parse_type_name();
    expect(tok_kind_t::comma, "','");
    expr_t* src_ex = parse_assignment_expr();
    u32     eo     = cur().offset + cur().len;
    expect(tok_kind_t::r_paren, "')'");

    expr_t* e       = m_sema.make_expr(expr_kind_t::bit_cast_ex, span_t{start_off, eo}, dst_ty);
    e->cast.operand = src_ex;
    e->cast.target  = dst_ty;

    return e;
}

expr_t* parser_t::parse_new_expr(bool global_scope) {
    u32 start_off = cur().offset;
    advance(); // 'new'

    expr_t* placement = nullptr;
    if (kind() == tok_kind_t::l_paren) {
        // Could be placement-new `new (ptr) T` OR parenthesized type-id `new (int)`.
        parse_tx_t tx(*this);
        type_t* test_ty = nullptr;
        bool    is_ty   = try_parse_paren_type_name(test_ty);
        if (!is_ty) {
            // Placement expression!
            advance(); // '('
            placement = parse_expression();
            expect(tok_kind_t::r_paren, "')'");
            tx.commit();
        }
    }

    type_t*              alloc_ty = nullptr;
    bool                 is_array = false;
    expr_t*              arr_len  = nullptr;
    std::vector<expr_t*> args;
    expr_t*              init_ex  = nullptr;
    bool                 ctad_done = false;
    bool                 is_braced = false;

    if (kind() == tok_kind_t::l_paren) {
        if (!try_parse_paren_type_name(alloc_ty))
            alloc_ty = m_sema.types().error_ty();
    } else {
        // C++17 [expr.new]/2: CTAD in new-expressions (`new value{ expr }`, `new ns::Box(expr)`).
        template_decl_t* ctad_tmpl = nullptr;
        {
            parse_tx_t   ctx(*this);
            qual_scope_t qs;
            bool         has_q = try_parse_qualified_scope(qs);
            if (kind() == tok_kind_t::ident && (peek().kind == tok_kind_t::l_brace || peek().kind == tok_kind_t::l_paren)) {
                // ISO C++ [temp.local]/1: inside a class template `C<T>`, unqualified `C` without `<`
                // names the injected-class-name `C<T>`, NOT CTAD (`new wrapexcept(*this)`!).
                bool is_icn = false;
                if (!has_q) {
                    for (record_decl_t* cc = m_sema.current_class(); cc != nullptr; cc = cc->parent_rec) {
                        if (cc->name == cur().sym) {
                            is_icn = true;
                            break;
                        }
                    }
                }
                template_decl_t* td = is_icn
                                          ? nullptr
                                          : (has_q
                                                 ? (qs.rec ? m_sema.lookup_template_in_record(qs.rec, cur().sym)
                                                           : m_sema.lookup_template_in_namespace(qs.ns, cur().sym, true))
                                                 : m_sema.lookup_template(cur().sym));
                if (td != nullptr && td->kind == tmpl_kind_t::class_tmpl) {
                    advance();
                    ctx.commit();
                    ctad_tmpl = td;
                }
            }
        }
        if (ctad_tmpl != nullptr) {
            is_braced          = (kind() == tok_kind_t::l_brace);
            tok_kind_t close_k = is_braced ? (advance(), tok_kind_t::r_brace) : (advance(), tok_kind_t::r_paren);
            parse_arg_list(args, close_k);
            alloc_ty  = deduce_class_template_ctad(ctad_tmpl, args, span_t{start_off, cur().offset}, is_braced);
            ctad_done = true;
        } else {
            decl_spec_t ds = parse_decl_specs();
            alloc_ty       = ds.base_type;
            while (match(tok_kind_t::star)) {
                alloc_ty = m_sema.types().ptr_of(alloc_ty);
                if (at_sym(sym_kw_const)) { advance(); alloc_ty = m_sema.types().qual_of(alloc_ty, qual_const); }
            }
        }
    }

    if (!ctad_done) {
        if (match(tok_kind_t::l_bracket)) {
            is_array = true;
            arr_len  = parse_expression();
            expect(tok_kind_t::r_bracket, "']'");
        }

        if (match(tok_kind_t::l_paren)) {
            parse_arg_list(args, tok_kind_t::r_paren);
            if (args.empty()) {
                // ISO C++ [expr.new]/18: `new T()`, `new T[n]()` value-initializes (zero-inits scalars/aggregates).
                init_ex = m_sema.make_expr(expr_kind_t::init_list, span_t{start_off, cur().offset}, alloc_ty);
            } else if (!alloc_ty->is_record() && args.size() == 1u) {
                init_ex = args[0];
            }
        } else if (kind() == tok_kind_t::l_brace) {
            is_braced = true;
            if (alloc_ty->is_record() && !is_array) {
                advance();
                parse_arg_list(args, tok_kind_t::r_brace);
                if (args.empty())
                    init_ex = m_sema.make_expr(expr_kind_t::init_list, span_t{start_off, cur().offset}, alloc_ty);
            } else {
                expr_t* il = parse_init_list(alloc_ty);
                init_ex    = (!is_array && il->aux == 1u) ? il->init_list.items[0] : il;
            }
        }
    }

    return m_sema.check_new(alloc_ty, arr_len, placement, args, init_ex,
                            is_array, global_scope, span_t{start_off, cur().offset}, is_braced);
}

expr_t* parser_t::parse_delete_expr(bool global_scope) {
    (void)global_scope;
    u32 start_off = cur().offset;
    advance(); // 'delete'

    bool is_array = false;
    if (match(tok_kind_t::l_bracket)) {
        is_array = true;
        expect(tok_kind_t::r_bracket, "']'");
    }

    expr_t* op = parse_cast_expr();

    return m_sema.check_delete(op, is_array, span_t{start_off, op->span.end});
}

expr_t* parser_t::parse_throw_expr() {
    u32 start_off = cur().offset;
    advance(); // 'throw'

    expr_t* op = nullptr;
    if (kind() != tok_kind_t::semi && kind() != tok_kind_t::r_paren && kind() != tok_kind_t::comma
        && kind() != tok_kind_t::colon && kind() != tok_kind_t::r_brace) {
        op = parse_assignment_expr();
    }

    return m_sema.check_throw(op, span_t{start_off, cur().offset});
}

expr_t* parser_t::parse_lambda_expr() {
    u32 start_off = cur().offset;
    advance(); // '['

    struct cap_spec_t {
        sym_id_t name    = sym_invalid;
        bool     by_ref  = false;
        bool     is_this = false;
        expr_t*  init    = nullptr;
        span_t   span{};
    };

    enum class cap_def_t : u8 { none, by_val, by_ref };
    cap_def_t               cap_default = cap_def_t::none;
    std::vector<cap_spec_t> caps;

    while (!at_eof() && kind() != tok_kind_t::r_bracket) {
        if (match(tok_kind_t::eq)) {
            cap_default = cap_def_t::by_val;
        } else if (kind() == tok_kind_t::amp && (peek().kind == tok_kind_t::comma || peek().kind == tok_kind_t::r_bracket)) {
            advance();
            cap_default = cap_def_t::by_ref;
        } else if (at_sym(sym_kw_this)) {
            cap_spec_t cs;
            cs.is_this = true;
            cs.name    = m_syms.s___this;
            cs.span    = span_t{cur().offset, cur().offset + cur().len};
            if (record_decl_t* enc_lam = m_sema.current_class();
                enc_lam != nullptr && enc_lam->is_lambda && m_sema.types().lookup_field(enc_lam, cs.name).found()) {
                cs.init = m_sema.check_member(m_sema.make_this_expr(cs.span), cs.name, true, cs.span);
            } else {
                cs.init = m_sema.make_this_expr(cs.span);
            }
            advance();
            caps.push_back(cs);
        } else {
            cap_spec_t cs;
            cs.by_ref = match(tok_kind_t::amp);
            if (kind() == tok_kind_t::ident) {
                cs.name = cur().sym;
                cs.span = span_t{cur().offset, cur().offset + cur().len};
                advance();
            }
            if (match(tok_kind_t::eq)) {
                cs.init = parse_assignment_expr();
            } else if (cs.name != sym_invalid) {
                cs.init = m_sema.make_decl_ref(cs.name, cs.span);
            }
            caps.push_back(cs);
        }
        if (!match(tok_kind_t::comma))
            break;
    }
    expect(tok_kind_t::r_bracket, "']'");

    // Check for C++20 explicit template lambda `[]<class T>(...)` or generic lambda `[](auto x)` / C++23 `[](this auto&& self, ...)`.
    bool                          has_lambda_tparams = (kind() == tok_kind_t::less);
    bool                          has_auto_param     = false;
    std::vector<template_param_t> lam_tparams;
    if (has_lambda_tparams) {
        parse_template_param_list(lam_tparams);
    } else if (kind() == tok_kind_t::l_paren) {
        std::size_t save_lp = m_pos;
        skip_balanced();
        std::size_t end_lp = m_pos;
        m_pos              = save_lp;
        for (std::size_t k = save_lp + 1u; k < end_lp; ++k) {
            if (m_toks[k].kind == tok_kind_t::ident && m_toks[k].sym == sym_kw_auto) {
                has_auto_param = true;
                break;
            }
        }
    }

    if (has_lambda_tparams || has_auto_param) {
        std::size_t sig_start      = m_pos;
        bool        is_static_lam  = false;
        bool        is_mutable_lam = false;
        if (kind() == tok_kind_t::l_paren)
            skip_balanced();
        std::size_t param_end     = m_pos;
        while (at_sym(sym_kw_mutable) || at_sym(sym_kw_constexpr) || at_sym(sym_kw_consteval)
               || at_sym(sym_kw_static) || at_sym(sym_kw_noexcept)) {
            if (at_sym(sym_kw_static))
                is_static_lam = true;
            if (at_sym(sym_kw_mutable))
                is_mutable_lam = true;
            advance();
            if (kind() == tok_kind_t::l_paren)
                skip_balanced();
        }
        if (match(tok_kind_t::arrow)) {
            while (!at_eof() && kind() != tok_kind_t::l_brace && !at_sym(sym_kw_requires))
                advance();
        }
        if (at_sym(sym_kw_requires)) {
            advance();
            while (!at_eof() && kind() != tok_kind_t::l_brace) {
                if (at_sym(sym_kw_requires)) {
                    advance();
                    if (kind() == tok_kind_t::l_paren)
                        skip_balanced();
                    if (kind() == tok_kind_t::l_brace)
                        skip_balanced();
                } else if (is_open_bracket(kind())) {
                    skip_balanced();
                } else {
                    advance();
                }
            }
        }
        std::size_t body_start = m_pos;
        if (kind() == tok_kind_t::l_brace)
            skip_balanced();
        std::size_t body_end = m_pos;

        // Implicit default captures (`[&]` / `[=]`) for generic/template lambdas!
        if (cap_default != cap_def_t::none) {
            std::unordered_set<sym_id_t> already;
            for (const auto& c : caps)
                already.insert(c.name);
            record_decl_t* enc_cls   = m_sema.current_class();
            record_decl_t* real_enc  = enc_cls;
            bool           via_outer = false;
            sym_id_t       sym_this  = m_syms.s___this;
            if (enc_cls != nullptr && enc_cls->is_lambda) {
                field_lookup_t tlk = m_sema.types().lookup_field(enc_cls, sym_this);
                if (tlk.found() && tlk.field != nullptr && tlk.field->type != nullptr
                    && tlk.field->type->non_ref()->unq->is_pointer()) {
                    type_t* pt = tlk.field->type->non_ref()->unq->pointee->unq;
                    if (pt->is_record() && pt->record != nullptr) {
                        real_enc  = pt->record;
                        via_outer = true;
                    }
                }
            }
            for (std::size_t k = body_start; k < body_end; ++k) {
                if (m_toks[k].kind != tok_kind_t::ident)
                    continue;
                sym_id_t s = m_toks[k].sym;
                decl_t*  ld = m_sema.lookup_local_ordinary(s);
                if (ld != nullptr && (ld->kind == decl_kind_t::var_decl || ld->kind == decl_kind_t::param_decl)
                    && (ld->storage & (sc_static | sc_extern | sc_thread_local)) == 0
                    && ld->parent_ns == nullptr && ld->parent_rec == nullptr) {
                    if (already.insert(s).second) {
                        cap_spec_t cs;
                        cs.name   = s;
                        cs.by_ref = (cap_default == cap_def_t::by_ref);
                        cs.span   = span_t{m_toks[k].offset, m_toks[k].offset + m_toks[k].len};
                        cs.init   = m_sema.make_decl_ref_direct(ld, cs.span);
                        caps.push_back(cs);
                    }
                    continue;
                }
                if (enc_cls != nullptr && enc_cls->is_lambda && s != sym_this
                    && m_sema.types().lookup_field(enc_cls, s).found()) {
                    if (already.insert(s).second) {
                        cap_spec_t cs;
                        cs.name   = s;
                        cs.by_ref = (cap_default == cap_def_t::by_ref);
                        cs.span   = span_t{m_toks[k].offset, m_toks[k].offset + m_toks[k].len};
                        cs.init   = m_sema.check_member(m_sema.make_this_expr(cs.span), s, true, cs.span);
                        caps.push_back(cs);
                    }
                    continue;
                }
                if (real_enc != nullptr
                    && (s == sym_kw_this || m_sema.types().lookup_field(real_enc, s).found()
                        || m_sema.lookup_in_record(real_enc, s) != nullptr
                        || m_sema.lookup_template_in_record(real_enc, s) != nullptr)) {
                    if (already.insert(sym_this).second) {
                        cap_spec_t cs;
                        cs.is_this = true;
                        cs.name    = sym_this;
                        cs.span    = span_t{m_toks[k].offset, m_toks[k].offset + m_toks[k].len};
                        cs.init    = via_outer ? m_sema.check_member(m_sema.make_this_expr(cs.span), sym_this, true, cs.span)
                                               : m_sema.make_this_expr(cs.span);
                        caps.push_back(cs);
                    }
                }
            }
        }

        std::vector<token_t> synth_op;
        if (is_static_lam)
            synth_op.push_back(token_t{tok_kind_t::ident, tf_space, 6u, start_off, sym_kw_static, 0u, 0});
        synth_op.push_back(token_t{tok_kind_t::ident, tf_space, 9u, start_off, sym_kw_constexpr, 0u, 0});
        synth_op.push_back(token_t{tok_kind_t::ident, tf_space, 4u, start_off, sym_kw_auto, 0u, 0});
        synth_op.push_back(token_t{tok_kind_t::ident, tf_space, 8u, start_off, sym_kw_operator, 0u, 0});
        synth_op.push_back(token_t{tok_kind_t::l_paren, tf_none, 1u, start_off, sym_invalid, 0u, 0});
        synth_op.push_back(token_t{tok_kind_t::r_paren, tf_none, 1u, start_off, sym_invalid, 0u, 0});

        u32 auto_idx = static_cast<u32>(lam_tparams.size());
        for (std::size_t k = sig_start; k < body_end; ++k) {
            if (k == param_end && !is_mutable_lam && !is_static_lam)
                synth_op.push_back(token_t{tok_kind_t::ident, tf_space, 5u, start_off, sym_kw_const, 0u, 0});
            if (k >= param_end && k < body_start && m_toks[k].kind == tok_kind_t::ident
                && (m_toks[k].sym == sym_kw_mutable || m_toks[k].sym == sym_kw_static
                    || m_toks[k].sym == sym_kw_constexpr || m_toks[k].sym == sym_kw_consteval)) {
                continue;
            }
            if (k < param_end && m_toks[k].kind == tok_kind_t::ident && m_toks[k].sym == sym_kw_auto) {
                sym_id_t         tnm = m_sema.interner().intern("__lam_T" + std::to_string(auto_idx));
                template_param_t tp;
                tp.kind  = tmpl_param_kind_t::type_param;
                tp.name  = tnm;
                tp.index = auto_idx++;
                if (k + 1u < body_start && m_toks[k + 1u].kind == tok_kind_t::ellipsis)
                    tp.is_pack = true;
                lam_tparams.push_back(tp);
                token_t nt = m_toks[k];
                nt.sym     = tnm;
                synth_op.push_back(nt);
            } else {
                synth_op.push_back(m_toks[k]);
            }
        }

        u32 synth_decl_end = static_cast<u32>(synth_op.size());
        for (auto& tp : lam_tparams) {
            if (tp.type_tok_end > tp.type_tok_start && tp.type_tok_end <= m_toks.size()) {
                u32 new_lo = static_cast<u32>(synth_op.size());
                for (u32 ci = tp.type_tok_start; ci < tp.type_tok_end; ++ci)
                    synth_op.push_back(m_toks[ci]);
                tp.type_tok_start = new_lo;
                tp.type_tok_end   = static_cast<u32>(synth_op.size());
            }
            if (tp.has_constraint && tp.constraint_tok_end > tp.constraint_tok_start
                && tp.constraint_tok_end <= m_toks.size()) {
                u32 new_lo = static_cast<u32>(synth_op.size());
                for (u32 ci = tp.constraint_tok_start; ci < tp.constraint_tok_end; ++ci)
                    synth_op.push_back(m_toks[ci]);
                tp.constraint_tok_start = new_lo;
                tp.constraint_tok_end   = static_cast<u32>(synth_op.size());
            }
            if (tp.has_default && tp.default_tok_end > tp.default_tok_start
                && tp.default_tok_end <= m_toks.size()) {
                u32 new_lo = static_cast<u32>(synth_op.size());
                for (u32 ci = tp.default_tok_start; ci < tp.default_tok_end; ++ci)
                    synth_op.push_back(m_toks[ci]);
                tp.default_tok_start = new_lo;
                tp.default_tok_end   = static_cast<u32>(synth_op.size());
            }
        }

        token_t* arena_toks = m_sema.tu().sema_arena.alloc_array<token_t>(synth_op.size());
        std::memcpy(arena_toks, synth_op.data(), synth_op.size() * sizeof(token_t));

        record_decl_t* crec = m_sema.types().make_record(sym_invalid, false, span_t{start_off, cur().offset}, true);
        crec->is_lambda     = true;
        crec->parent_ns     = m_sema.current_ns();
        crec->parent_rec    = m_sema.current_class();
        crec->parent_func   = m_sema.current_func();
        const void* sk      = crec->parent_func != nullptr
                                  ? static_cast<const void*>(crec->parent_func)
                                  : (crec->parent_rec != nullptr ? static_cast<const void*>(crec->parent_rec)
                                                                 : static_cast<const void*>(crec->parent_ns));
        crec->anon_id       = m_sema.next_scoped_anon_id(sk);

        std::vector<field_t> cfields;
        std::vector<expr_t*> cap_inits;
        for (const auto& c : caps) {
            if (c.init == nullptr)
                continue;
            field_t f;
            f.name   = c.name;
            f.span   = c.span;
            f.access = access_t::priv;
            f.type   = c.by_ref ? m_sema.types().lref_of(c.init->type->non_ref()) : c.init->type->non_ref()->unq;
            cfields.push_back(f);
            cap_inits.push_back(c.init);
        }

        auto* mtmpl             = m_sema.tu().sema_arena.make<template_decl_t>();
        mtmpl->kind             = tmpl_kind_t::func_tmpl;
        mtmpl->name             = m_syms.s_operator_call;
        mtmpl->decl_seq         = m_sema.current_decl_seq();
        mtmpl->span             = span_t{start_off, cur().offset};
        mtmpl->parent_ns        = m_sema.current_ns();
        mtmpl->parent_rec       = crec;
        mtmpl->access           = access_t::pub;
        mtmpl->is_member        = true;
        mtmpl->is_static_member = is_static_lam;
        mtmpl->op_kind          = cxx_op_t::call;
        mtmpl->tok_base         = arena_toks;
        mtmpl->tok_len          = static_cast<u32>(synth_op.size());
        mtmpl->decl_tok_start   = 0u;
        mtmpl->decl_tok_end     = synth_decl_end;
        if (!lam_tparams.empty()) {
            mtmpl->param_count = static_cast<u32>(lam_tparams.size());
            mtmpl->params      = m_sema.tu().sema_arena.alloc_array<template_param_t>(lam_tparams.size());
            std::memcpy(mtmpl->params, lam_tparams.data(), lam_tparams.size() * sizeof(template_param_t));
        }

        crec->member_template_count = 1u;
        crec->member_templates      = m_sema.tu().sema_arena.alloc_array<template_decl_t*>(1u);
        crec->member_templates[0]   = mtmpl;
        m_sema.mark_template_name(mtmpl->name);
        m_sema.finalize_class(crec, {}, cfields, {}, {}, {});

        auto* ld          = m_sema.tu().ast_arena.make<lambda_data_t>();
        ld->closure_rec   = crec;
        ld->capture_count = static_cast<u32>(cap_inits.size());
        if (!cap_inits.empty()) {
            ld->capture_inits = m_sema.tu().ast_arena.alloc_array<expr_t*>(cap_inits.size());
            std::memcpy(ld->capture_inits, cap_inits.data(), cap_inits.size() * sizeof(expr_t*));
        }
        expr_t* e    = m_sema.make_expr(expr_kind_t::lambda_ex, span_t{start_off, cur().offset}, crec->self_type);
        e->lambda_ex = ld;
        return e;
    }

    // Parameter list (optional).
    std::vector<param_info_t> params;
    bool                      is_variadic = false;
    if (match(tok_kind_t::l_paren)) {
        while (!at_eof() && kind() != tok_kind_t::r_paren) {
            if (match(tok_kind_t::ellipsis)) {
                is_variadic = true;
                break;
            }
            decl_spec_t      ps = parse_decl_specs();
            declarator_res_t pd = parse_declarator(ps.base_type, true);
            type_t*          pt = (pd.type->is_array() || pd.type->is_func()) ? m_sema.types().decay(pd.type) : pd.type;
            expr_t*          da = nullptr;
            if (match(tok_kind_t::eq))
                da = parse_initializer(pt);
            params.push_back(param_info_t{pd.name, pt, da, false, pd.name_span});
            if (!match(tok_kind_t::comma))
                break;
        }
        expect(tok_kind_t::r_paren, "')'");
    }

    // Specifiers: `mutable`, `static`, `constexpr`, `consteval`, `noexcept`.
    bool is_mutable    = false;
    bool is_static_lam = false;
    bool is_constexpr  = true; // C++17: lambdas are implicitly constexpr if eligible
    bool is_consteval  = false;
    bool is_noexcept   = false;
    for (;;) {
        if (at_sym(sym_kw_mutable))        { is_mutable = true; advance(); }
        else if (at_sym(sym_kw_static))    { is_static_lam = true; advance(); }
        else if (at_sym(sym_kw_constexpr)) { is_constexpr = true; advance(); }
        else if (at_sym(sym_kw_consteval)) { is_consteval = true; advance(); }
        else if (at_sym(sym_kw_noexcept)) {
            is_noexcept = true;
            advance();
            if (kind() == tok_kind_t::l_paren)
                skip_balanced();
        } else break;
    }

    type_t* ret_ty = nullptr;
    if (match(tok_kind_t::arrow))
        ret_ty = parse_type_name();

    // Scan body token range for implicit captures when `[=]` or `[&]` was specified!
    std::size_t body_start = m_pos;
    if (cap_default != cap_def_t::none && kind() == tok_kind_t::l_brace) {
        std::size_t scan_end = m_pos;
        skip_balanced();
        scan_end = m_pos;
        m_pos    = body_start;

        std::unordered_set<sym_id_t> param_syms;
        for (const auto& p : params) {
            if (p.name != sym_invalid)
                param_syms.insert(p.name);
        }
        std::unordered_set<sym_id_t> already;
        for (const auto& c : caps)
            already.insert(c.name);

        record_decl_t* enc_cls = m_sema.current_class();
        for (std::size_t k = body_start; k < scan_end; ++k) {
            if (m_toks[k].kind != tok_kind_t::ident)
                continue;
            sym_id_t s = m_toks[k].sym;
            if (param_syms.contains(s))
                continue;
            decl_t* ld = m_sema.lookup_local_ordinary(s);
            if (ld != nullptr && (ld->kind == decl_kind_t::var_decl || ld->kind == decl_kind_t::param_decl)
                && (ld->storage & (sc_static | sc_extern | sc_thread_local)) == 0
                && ld->parent_ns == nullptr && ld->parent_rec == nullptr) {
                if (already.insert(s).second) {
                    cap_spec_t cs;
                    cs.name   = s;
                    cs.by_ref = (cap_default == cap_def_t::by_ref);
                    cs.span   = span_t{m_toks[k].offset, m_toks[k].offset + m_toks[k].len};
                    cs.init   = m_sema.make_decl_ref_direct(ld, cs.span);
                    caps.push_back(cs);
                }
                continue;
            }
            record_decl_t* real_enc  = enc_cls;
            bool           via_outer = false;
            sym_id_t       sym_this  = m_syms.s___this;
            if (enc_cls != nullptr && enc_cls->is_lambda) {
                field_lookup_t tlk = m_sema.types().lookup_field(enc_cls, sym_this);
                if (tlk.found() && tlk.field != nullptr && tlk.field->type != nullptr
                    && tlk.field->type->non_ref()->unq->is_pointer()) {
                    type_t* pt = tlk.field->type->non_ref()->unq->pointee->unq;
                    if (pt->is_record() && pt->record != nullptr) {
                        real_enc  = pt->record;
                        via_outer = true;
                    }
                }
            }
            if (enc_cls != nullptr && enc_cls->is_lambda && s != sym_this
                && m_sema.types().lookup_field(enc_cls, s).found()) {
                if (already.insert(s).second) {
                    cap_spec_t cs;
                    cs.name   = s;
                    cs.by_ref = (cap_default == cap_def_t::by_ref);
                    cs.span   = span_t{m_toks[k].offset, m_toks[k].offset + m_toks[k].len};
                    cs.init   = m_sema.check_member(m_sema.make_this_expr(cs.span), s, true, cs.span);
                    caps.push_back(cs);
                }
                continue;
            }
            if (real_enc != nullptr
                && (s == sym_kw_this
                    || m_sema.types().lookup_field(real_enc, s).found()
                    || m_sema.lookup_in_record(real_enc, s) != nullptr
                    || m_sema.lookup_template_in_record(real_enc, s) != nullptr)) {
                if (already.insert(sym_this).second) {
                    cap_spec_t cs;
                    cs.is_this = true;
                    cs.name    = sym_this;
                    cs.span    = span_t{m_toks[k].offset, m_toks[k].offset + m_toks[k].len};
                    cs.init    = via_outer ? m_sema.check_member(m_sema.make_this_expr(cs.span), sym_this, true, cs.span)
                                           : m_sema.make_this_expr(cs.span);
                    caps.push_back(cs);
                }
            }
        }
    }

    // Build anonymous closure class!
    record_decl_t* crec = m_sema.types().make_record(sym_invalid, false, span_t{start_off, cur().offset}, true);
    crec->is_lambda     = true;
    crec->parent_ns     = m_sema.current_ns();
    crec->parent_rec    = m_sema.current_class();
    crec->parent_func   = m_sema.current_func();
    {
        const void* sk = crec->parent_func != nullptr
                             ? static_cast<const void*>(crec->parent_func)
                             : (crec->parent_rec != nullptr ? static_cast<const void*>(crec->parent_rec)
                                                            : static_cast<const void*>(crec->parent_ns));
        crec->anon_id  = m_sema.next_scoped_anon_id(sk);
    }

    std::vector<field_t> cfields;
    std::vector<expr_t*> cap_inits;
    cfields.reserve(caps.size());
    cap_inits.reserve(caps.size());

    for (const auto& c : caps) {
        if (c.init == nullptr)
            continue;
        field_t f;
        f.name   = c.name;
        f.span   = c.span;
        f.access = access_t::priv;
        if (c.by_ref)
            f.type = m_sema.types().lref_of(c.init->type->non_ref());
        else
            f.type = c.init->type->non_ref()->unq;
        cfields.push_back(f);
        cap_inits.push_back(c.init);
    }

    std::vector<type_t*> ptypes;
    ptypes.reserve(params.size());
    for (const auto& p : params)
        ptypes.push_back(p.type);

    u16 mflags = static_cast<u16>((!is_mutable ? tyf_const_method : tyf_none)
                                  | (is_noexcept ? tyf_noexcept : tyf_none));

    type_t* init_ret = ret_ty != nullptr ? ret_ty : m_sema.types().auto_ty();
    type_t* op_fty   = m_sema.types().func_of(init_ret, ptypes, is_variadic, false, mflags);

    sym_id_t op_name  = m_syms.s_operator_call;
    decl_t*  op_call  = m_sema.make_decl(decl_kind_t::func_decl, op_name, span_t{start_off, cur().offset}, op_fty);
    op_call->parent_rec = crec;
    op_call->parent_ns  = m_sema.current_ns();
    op_call->access     = access_t::pub;
    op_call->storage    = sc_inline;
    op_call->op_kind    = cxx_op_t::call;
    op_call->cxx_flags  = df_is_method | df_operator | df_in_class_defined
                        | (is_static_lam ? df_static_member : df_none)
                        | (is_constexpr ? df_constexpr : df_none)
                        | (is_consteval ? df_consteval : df_none);

    decl_t* methods[1] = {op_call};
    m_sema.finalize_class(crec, {}, cfields, methods, {}, {});

    // Parse lambda body inside closure class scope!
    m_sema.push_class(crec);
    m_sema.push_scope();
    decl_t* prev_fn       = m_sema.current_func();
    u32     prev_fn_depth = m_sema.func_scope_depth();
    m_sema.set_current_func(op_call);

    std::vector<decl_t*> pdecls;
    pdecls.reserve(params.size());
    bool any_def = false;
    for (const auto& p : params) {
        decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, p.name, p.span, p.type);
        m_sema.declare_ordinary(pd);
        pdecls.push_back(pd);
        if (p.default_arg != nullptr)
            any_def = true;
    }
    if (!pdecls.empty()) {
        op_call->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(pdecls.size());
        op_call->fn.param_count = static_cast<u32>(pdecls.size());
        std::memcpy(op_call->fn.params, pdecls.data(), pdecls.size() * sizeof(decl_t*));
        if (any_def) {
            op_call->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(params.size());
            for (u32 pi = 0u; pi < params.size(); ++pi)
                op_call->fn.default_args[pi] = params[pi].default_arg;
        }
    }

    op_call->fn.body = parse_compound_stmt(false);

    // Deduce return type from first return statement if trailing `-> Ret` was omitted or uses `auto` (`-> auto&&`, `-> decltype(auto)`)!
    if ((ret_ty == nullptr || ret_ty->contains_auto()) && op_call->fn.body != nullptr) {
        type_t* deduced = nullptr;
        auto find_ret = [&](auto&& self, const stmt_t* st) -> void {
            if (st == nullptr || deduced != nullptr)
                return;
            if (st->kind == stmt_kind_t::return_st && st->expr != nullptr) {
                deduced = (ret_ty != nullptr && ret_ty->contains_auto())
                              ? m_sema.deduce_auto_type(ret_ty, st->expr, st->span)
                              : m_sema.types().decay(st->expr->type);
                return;
            }
            if (st->kind == stmt_kind_t::compound_st) {
                for (u32 i = 0; i < st->count; ++i)
                    self(self, st->items[i]);
            } else if (st->kind == stmt_kind_t::if_st || st->kind == stmt_kind_t::if_consteval_st) {
                self(self, st->if_s.then_st);
                self(self, st->if_s.else_st);
            } else if (st->kind == stmt_kind_t::while_st || st->kind == stmt_kind_t::do_while_st
                       || st->kind == stmt_kind_t::switch_st) {
                self(self, st->loop_s.body);
            } else if (st->kind == stmt_kind_t::for_st) {
                self(self, st->for_s.body);
            } else if (st->kind == stmt_kind_t::label_st) {
                self(self, st->label_s.body);
            } else if (st->kind == stmt_kind_t::case_st || st->kind == stmt_kind_t::default_st) {
                self(self, st->case_s.body);
            } else if (st->kind == stmt_kind_t::try_st && st->try_s != nullptr) {
                self(self, st->try_s->try_body);
                for (u32 hi = 0u; hi < st->try_s->handler_count; ++hi)
                    self(self, st->try_s->handlers[hi].body);
            }
        };
        find_ret(find_ret, op_call->fn.body);
        if (deduced != nullptr)
            op_call->type = m_sema.types().func_of(deduced, ptypes, is_variadic, false, mflags);
        else
            op_call->type = m_sema.types().func_of(m_sema.types().void_ty(), ptypes, is_variadic, false, mflags);
    }

    m_sema.restore_current_func(prev_fn, prev_fn_depth);
    m_sema.pop_scope();
    m_sema.pop_class();

    // ISO C++ [expr.prim.lambda.closure]/7: a non-capturing non-generic lambda has an implicit
    // conversion function to a pointer to function with the same parameter/return types.
    if (caps.empty() && op_call->type != nullptr && op_call->type->is_func()
        && op_call->type->fn.ret != nullptr && !op_call->type->fn.ret->contains_auto()
        && !op_call->type->fn.ret->is_error()) {
        span_t  lsp       = span_t{start_off, cur().offset};
        type_t* final_ret = op_call->type->fn.ret;
        u16     fp_flags  = is_noexcept ? tyf_noexcept : tyf_none;
        type_t* inv_fty   = m_sema.types().func_of(final_ret, ptypes, is_variadic, false, fp_flags);
        type_t* fp_ty     = m_sema.types().ptr_of(inv_fty);

        // Static thunk `static Ret __invoke(Params...)` that forwards to `crec{}.operator()(Params...)`.
        sym_id_t inv_name  = m_sema.interner().intern("__invoke");
        decl_t*  inv_fn    = m_sema.make_decl(decl_kind_t::func_decl, inv_name, lsp, inv_fty);
        inv_fn->parent_rec = crec;
        inv_fn->parent_ns  = m_sema.current_ns();
        inv_fn->access     = access_t::pub;
        inv_fn->storage    = sc_inline | sc_static;
        inv_fn->cxx_flags  = df_is_method | df_static_member | df_in_class_defined
                           | (is_constexpr ? df_constexpr : df_none);

        std::vector<decl_t*> ipdecls;
        std::vector<expr_t*> call_args;
        ipdecls.reserve(params.size());
        call_args.reserve(params.size());
        for (std::size_t pi = 0u; pi < params.size(); ++pi) {
            decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, params[pi].name, params[pi].span, ptypes[pi]);
            ipdecls.push_back(pd);
            expr_t* pref = m_sema.make_decl_ref_direct(pd, lsp);
            if (ptypes[pi]->is_rvalue_ref())
                pref->flags = static_cast<u16>((pref->flags & ~ef_lvalue) | ef_xvalue);
            call_args.push_back(pref);
        }
        if (!ipdecls.empty()) {
            inv_fn->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(ipdecls.size());
            inv_fn->fn.param_count = static_cast<u32>(ipdecls.size());
            std::memcpy(inv_fn->fn.params, ipdecls.data(), ipdecls.size() * sizeof(decl_t*));
        }
        decl_t* tmp_d = m_sema.make_decl(decl_kind_t::var_decl, m_sema.interner().intern("__lam_tmp"), lsp, crec->self_type);
        stmt_t* decl_s = m_sema.make_stmt(stmt_kind_t::decl_st, lsp);
        decl_s->count  = 1u;
        decl_s->decls  = m_sema.tu().ast_arena.alloc_array<decl_t*>(1u);
        decl_s->decls[0] = tmp_d;

        expr_t* mc_res          = m_sema.make_expr(expr_kind_t::member_call, lsp,
                                                   final_ret->is_reference() ? final_ret->pointee : final_ret);
        mc_res->mcall.base      = m_sema.make_decl_ref_direct(tmp_d, lsp);
        mc_res->mcall.method    = op_call;
        mc_res->mcall.arg_count = static_cast<u32>(call_args.size());
        if (!call_args.empty()) {
            mc_res->mcall.args = m_sema.tu().ast_arena.alloc_array<expr_t*>(call_args.size());
            std::memcpy(mc_res->mcall.args, call_args.data(), call_args.size() * sizeof(expr_t*));
        }
        stmt_t* call_s = final_ret->is_void() ? m_sema.make_stmt(stmt_kind_t::expr_st, lsp)
                                              : m_sema.make_stmt(stmt_kind_t::return_st, lsp);
        call_s->expr   = mc_res;

        stmt_t* inv_body   = m_sema.make_stmt(stmt_kind_t::compound_st, lsp);
        inv_body->count    = 2u;
        inv_body->items    = m_sema.tu().ast_arena.alloc_array<stmt_t*>(2u);
        inv_body->items[0] = decl_s;
        inv_body->items[1] = call_s;
        inv_fn->fn.body    = inv_body;

        // Conversion operator `operator Ret(*)(Params...)() const noexcept { return &__invoke; }`.
        type_t*  conv_fty  = m_sema.types().func_of(fp_ty, {}, false, false,
                                                    static_cast<u16>(tyf_const_method | tyf_noexcept));
        sym_id_t conv_name = m_syms.s_operator_conv;
        decl_t*  conv_op   = m_sema.make_decl(decl_kind_t::func_decl, conv_name, lsp, conv_fty);
        conv_op->parent_rec = crec;
        conv_op->parent_ns  = m_sema.current_ns();
        conv_op->access     = access_t::pub;
        conv_op->storage    = sc_inline;
        conv_op->op_kind    = cxx_op_t::conv;
        conv_op->cxx_flags  = df_is_method | df_operator | df_conv_op | df_in_class_defined
                            | (is_constexpr ? df_constexpr : df_none);

        expr_t* inv_ref   = m_sema.make_decl_ref_direct(inv_fn, lsp);
        expr_t* inv_addr  = m_sema.make_expr(expr_kind_t::unary, lsp, fp_ty);
        inv_addr->op      = static_cast<u16>(unary_op_t::addr_of);
        inv_addr->unary.operand = inv_ref;
        stmt_t* ret_fp    = m_sema.make_stmt(stmt_kind_t::return_st, lsp);
        ret_fp->expr      = inv_addr;
        stmt_t* conv_body = m_sema.make_stmt(stmt_kind_t::compound_st, lsp);
        conv_body->count  = 1u;
        conv_body->items  = m_sema.tu().ast_arena.alloc_array<stmt_t*>(1u);
        conv_body->items[0] = ret_fp;
        conv_op->fn.body  = conv_body;

        u32      old_mc = crec->method_count;
        decl_t** all_m  = m_sema.tu().sema_arena.alloc_array<decl_t*>(old_mc + 2u);
        if (old_mc > 0u && crec->methods != nullptr)
            std::memcpy(all_m, crec->methods, old_mc * sizeof(decl_t*));
        all_m[old_mc]      = inv_fn;
        all_m[old_mc + 1u] = conv_op;
        crec->methods      = all_m;
        crec->method_count = old_mc + 2u;
        m_sema.types().build_method_index(crec);
        m_sema.types().rebuild_bloom_filters(crec);
    }

    auto* ld          = m_sema.tu().ast_arena.make<lambda_data_t>();
    ld->closure_rec   = crec;
    ld->capture_count = static_cast<u32>(cap_inits.size());
    if (!cap_inits.empty()) {
        ld->capture_inits = m_sema.tu().ast_arena.alloc_array<expr_t*>(cap_inits.size());
        std::memcpy(ld->capture_inits, cap_inits.data(), cap_inits.size() * sizeof(expr_t*));
    }

    expr_t* e    = m_sema.make_expr(expr_kind_t::lambda_ex, span_t{start_off, cur().offset}, crec->self_type);
    e->lambda_ex = ld;

    return e;
}

} // namespace xf
