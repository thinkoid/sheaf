#include "xf/front/sema.hh"

#include <cassert>
#include <cstring>
#include <string>

namespace xf {

sema_t::sema_t(tu_t&          tu,
               interner_t&    interner,
               diag_engine_t& diag,
               undo_log_t&    undo)
    : m_tu(tu),
      m_interner(interner),
      m_diag(diag),
      m_undo(undo) {
    m_scope_head.push_back(nullptr); // file scope (depth 0)
    m_ord_head.resize(std::max<std::size_t>(interner.size() + 64u, 1024u), nullptr);
    m_tag_head.resize(m_ord_head.size(), nullptr);

    // Predeclare core compiler builtins used by <stdarg.h> and system headers.
    auto add_builtin_fn = [this](std::string_view name, type_t* ret) {
        sym_id_t s   = m_interner.intern(name);
        type_t*  fty = m_tu.types.func_of(ret, {}, true, true);
        decl_t*  d   = make_decl(decl_kind_t::func_decl, s, span_t{}, fty);
        d->storage   = sc_extern;
        declare_ordinary(d);
    };

    type_t* vptr = m_tu.types.ptr_of(m_tu.types.void_ty());
    add_builtin_fn("__builtin_va_start", m_tu.types.void_ty());
    add_builtin_fn("__builtin_c23_va_start", m_tu.types.void_ty());
    add_builtin_fn("__builtin_va_end", m_tu.types.void_ty());
    add_builtin_fn("__builtin_va_copy", m_tu.types.void_ty());
    add_builtin_fn("__builtin_expect", m_tu.types.long_ty());
    add_builtin_fn("__builtin_unreachable", m_tu.types.void_ty());
    add_builtin_fn("__builtin_trap", m_tu.types.void_ty());
    add_builtin_fn("__builtin_alloca", vptr);
    add_builtin_fn("__builtin_memcpy", vptr);
    add_builtin_fn("__builtin_memmove", vptr);
    add_builtin_fn("__builtin_memset", vptr);
    add_builtin_fn("__builtin_strlen", m_tu.types.size_ty());
    add_builtin_fn("__builtin_clz", m_tu.types.int_ty());
    add_builtin_fn("__builtin_clzl", m_tu.types.int_ty());
    add_builtin_fn("__builtin_clzll", m_tu.types.int_ty());
    add_builtin_fn("__builtin_ctz", m_tu.types.int_ty());
    add_builtin_fn("__builtin_ctzl", m_tu.types.int_ty());
    add_builtin_fn("__builtin_ctzll", m_tu.types.int_ty());
    add_builtin_fn("__builtin_popcount", m_tu.types.int_ty());
    add_builtin_fn("__builtin_popcountl", m_tu.types.int_ty());
    add_builtin_fn("__builtin_popcountll", m_tu.types.int_ty());
    add_builtin_fn("__builtin_bswap16", m_tu.types.ushort_ty());
    add_builtin_fn("__builtin_bswap32", m_tu.types.uint_ty());
    add_builtin_fn("__builtin_bswap64", m_tu.types.ulong_ty());
}

void sema_t::error(span_t sp, std::string_view msg) {
    if (!m_speculating)
        m_diag.error(sp, msg);
}

void sema_t::ensure_sym_slot(sym_id_t sym) {
    if (sym >= m_ord_head.size()) {
        std::size_t n = std::max<std::size_t>(m_ord_head.size() * 2u, static_cast<std::size_t>(sym) + 64u);
        m_ord_head.resize(n, nullptr);
        m_tag_head.resize(n, nullptr);
    }
}

void sema_t::push_scope() {
    ++m_depth;
    if (m_depth >= m_scope_head.size())
        m_scope_head.resize(m_depth + 1u, nullptr);
    m_scope_head[m_depth] = nullptr;
}

void sema_t::pop_scope() noexcept {
    assert(m_depth > 0);

    binding_t* b = m_scope_head[m_depth];
    while (b != nullptr) {
        if (b->is_tag)
            m_tag_head[b->sym] = b->prev_sym;
        else
            m_ord_head[b->sym] = b->prev_sym;
        b = b->prev_in_scope;
    }

    m_scope_head[m_depth] = nullptr;
    --m_depth;
}

decl_t* sema_t::lookup_ordinary(sym_id_t name) const noexcept {
    decl_t* fast = (name != sym_invalid && name < m_ord_head.size() && m_ord_head[name] != nullptr)
                       ? m_ord_head[name]->decl
                       : nullptr;

#ifdef XF_VERIFY_MEMO
    decl_t* slow = nullptr;
    for (u32 d = m_depth + 1u; d > 0 && slow == nullptr; --d) {
        for (binding_t* b = m_scope_head[d - 1u]; b != nullptr; b = b->prev_in_scope) {
            if (!b->is_tag && b->sym == name) {
                slow = b->decl;
                break;
            }
        }
    }
    assert(fast == slow && "XF_VERIFY_MEMO: ordinary scope head mismatch");
#endif

    return fast;
}

decl_t* sema_t::lookup_ordinary_current(sym_id_t name) const noexcept {
    if (name == sym_invalid || name >= m_ord_head.size())
        return nullptr;

    binding_t* b = m_ord_head[name];
    if (b != nullptr && b->depth == m_depth)
        return b->decl;

    return nullptr;
}

decl_t* sema_t::lookup_tag(sym_id_t name) const noexcept {
    if (name == sym_invalid || name >= m_tag_head.size())
        return nullptr;

    return m_tag_head[name] != nullptr ? m_tag_head[name]->decl : nullptr;
}

decl_t* sema_t::lookup_tag_current(sym_id_t name) const noexcept {
    if (name == sym_invalid || name >= m_tag_head.size())
        return nullptr;

    binding_t* b = m_tag_head[name];
    if (b != nullptr && b->depth == m_depth)
        return b->decl;

    return nullptr;
}

bool sema_t::is_typedef(sym_id_t name) const noexcept {
    decl_t* d = lookup_ordinary(name);

    return d != nullptr && d->kind == decl_kind_t::typedef_decl;
}

decl_t* sema_t::declare_ordinary(decl_t* d) {
    if (d == nullptr || d->name == sym_invalid)
        return d;

    ensure_sym_slot(d->name);

    if (decl_t* prev = lookup_ordinary_current(d->name)) {
        // C permits compatible redeclarations of functions, externs, typedefs, and tentative file-scope vars.
        bool compatible = false;

        if (prev->kind == decl_kind_t::func_decl && d->kind == decl_kind_t::func_decl) {
            if (prev->fn.body != nullptr && d->fn.body != nullptr) {
                error(d->span, "redefinition of function '" + std::string(m_interner.view(d->name)) + "'");
                return prev;
            }
            if (d->fn.body != nullptr) {
                prev->fn.body        = d->fn.body;
                prev->fn.params      = d->fn.params;
                prev->fn.param_count = d->fn.param_count;
                prev->type           = d->type;
            }
            return prev;
        }

        if (prev->kind == decl_kind_t::typedef_decl && d->kind == decl_kind_t::typedef_decl) {
            compatible = m_tu.types.same_type(prev->type, d->type, false);
        } else if (prev->kind == decl_kind_t::var_decl && d->kind == decl_kind_t::var_decl) {
            bool file_or_ext = at_file_scope()
                            || (prev->storage & sc_extern) != 0
                            || (d->storage & sc_extern) != 0;
            if (file_or_ext && !(prev->init != nullptr && d->init != nullptr))
                compatible = m_tu.types.same_type(prev->type, d->type, false);
        }

        if (!compatible) {
            error(d->span, "redefinition of '" + std::string(m_interner.view(d->name)) + "'");
            return prev;
        }

        if (d->kind == decl_kind_t::var_decl) {
            if (d->init != nullptr)
                prev->init = d->init;
            if ((d->storage & sc_extern) == 0 || d->init != nullptr)
                prev->storage &= static_cast<u16>(~sc_extern);
            if ((d->storage & sc_static) != 0)
                prev->storage |= sc_static;
            if (prev->type->is_array() && (prev->type->flags & tyf_incomplete_array) != 0
                && d->type->is_array() && (d->type->flags & tyf_incomplete_array) == 0) {
                prev->type = d->type;
            }
            if (d->align_override > prev->align_override)
                prev->align_override = d->align_override;
        }

        return prev;
    }

    auto* b          = m_tu.sema_arena.make<binding_t>();
    b->sym           = d->name;
    b->depth         = m_depth;
    b->is_tag        = false;
    b->decl          = d;
    b->prev_sym      = m_ord_head[d->name];
    b->prev_in_scope = m_scope_head[m_depth];

    m_undo.save(m_ord_head[d->name]);
    m_undo.save(m_scope_head[m_depth]);

    m_ord_head[d->name]   = b;
    m_scope_head[m_depth] = b;

    return d;
}

decl_t* sema_t::declare_tag(decl_t* d) {
    if (d == nullptr || d->name == sym_invalid)
        return d;

    ensure_sym_slot(d->name);

    auto* b          = m_tu.sema_arena.make<binding_t>();
    b->sym           = d->name;
    b->depth         = m_depth;
    b->is_tag        = true;
    b->decl          = d;
    b->prev_sym      = m_tag_head[d->name];
    b->prev_in_scope = m_scope_head[m_depth];

    m_undo.save(m_tag_head[d->name]);
    m_undo.save(m_scope_head[m_depth]);

    m_tag_head[d->name]   = b;
    m_scope_head[m_depth] = b;

    return d;
}

expr_t* sema_t::make_expr(expr_kind_t k, span_t sp, type_t* ty) {
    auto* e = static_cast<expr_t*>(m_tu.ast_arena.alloc_zeroed(sizeof(expr_t), alignof(expr_t)));
    e->kind = k;
    e->span = sp;
    e->type = ty != nullptr ? ty : m_tu.types.error_ty();

    return e;
}

stmt_t* sema_t::make_stmt(stmt_kind_t k, span_t sp) {
    auto* s = static_cast<stmt_t*>(m_tu.ast_arena.alloc_zeroed(sizeof(stmt_t), alignof(stmt_t)));
    s->kind = k;
    s->span = sp;

    return s;
}

decl_t* sema_t::make_decl(decl_kind_t k, sym_id_t name, span_t sp, type_t* ty) {
    auto* d     = static_cast<decl_t*>(m_tu.sema_arena.alloc_zeroed(sizeof(decl_t), alignof(decl_t)));
    d->kind     = k;
    d->name     = name;
    d->span     = sp;
    d->type     = ty != nullptr ? ty : m_tu.types.error_ty();
    d->decl_seq = m_decl_seq++;

    return d;
}

expr_t* sema_t::make_int_lit(u64 val, bool is_unsigned, span_t sp, type_t* ty) {
    expr_t* e = make_expr(expr_kind_t::int_lit, sp, ty);
    e->uval   = val;
    if (is_unsigned)
        e->flags |= ef_unsigned;

    return e;
}

expr_t* sema_t::make_float_lit(double val, span_t sp, type_t* ty) {
    expr_t* e = make_expr(expr_kind_t::float_lit, sp, ty);
    e->fval   = val;

    return e;
}

expr_t* sema_t::make_str_lit(sym_id_t sym, u32 byte_len, span_t sp) {
    type_t* arr_ty = m_tu.types.array_of(m_tu.types.char_ty(), byte_len + 1u, true);
    expr_t* e      = make_expr(expr_kind_t::str_lit, sp, arr_ty);

    e->str_lit.sym      = sym;
    e->str_lit.byte_len = byte_len;
    e->flags           |= ef_lvalue;

    return e;
}

expr_t* sema_t::make_decl_ref(sym_id_t name, span_t sp) {
    decl_t* d = lookup_ordinary(name);
    if (d == nullptr) {
        std::string_view sv = m_interner.view(name);
        if (m_current_func != nullptr
            && (sv == "__func__" || sv == "__FUNCTION__" || sv == "__PRETTY_FUNCTION__")) {
            std::string_view fn_name = m_current_func->name != sym_invalid
                                           ? m_interner.view(m_current_func->name)
                                           : std::string_view("");
            std::string lit = "\"" + std::string(fn_name) + "\"";
            sym_id_t    ls  = m_interner.intern(lit);
            return make_str_lit(ls, static_cast<u32>(fn_name.size()), sp);
        }
        error(sp, "use of undeclared identifier '" + std::string(sv) + "'");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (d->kind == decl_kind_t::typedef_decl) {
        error(sp, "unexpected type name '" + std::string(m_interner.view(name)) + "' in expression");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    expr_t* e    = make_expr(expr_kind_t::decl_ref, sp, d->type);
    e->ref.decl  = d;
    e->ref.sym   = name;

    if (d->kind == decl_kind_t::var_decl || d->kind == decl_kind_t::param_decl)
        e->flags |= ef_lvalue;

    return e;
}

bool sema_t::is_null_ptr_const(const expr_t* e) const noexcept {
    if (e == nullptr)
        return false;

    if (e->kind == expr_kind_t::cast && e->type != nullptr && e->type->is_void_ptr()) {
        const_val_t cv = eval_const_int(e->cast.operand);
        return cv.valid && cv.val == 0;
    }

    if (e->type != nullptr && e->type->is_integer()) {
        const_val_t cv = eval_const_int(e);
        return cv.valid && cv.val == 0;
    }

    return false;
}

bool sema_t::check_assignable(type_t*          dst,
                              const expr_t*    src,
                              span_t           sp,
                              std::string_view context) {
    if (dst == nullptr || src == nullptr || dst->is_error() || src->type->is_error())
        return true;

    type_t* d = dst->unq;
    type_t* s = m_tu.types.decay(src->type);

    if (d->is_arithmetic() && s->is_arithmetic())
        return true;

    if (d->is_bool() && s->is_scalar())
        return true;

    if (d->is_pointer()) {
        if (is_null_ptr_const(src))
            return true;
        if (s->is_pointer() && m_tu.types.is_compatible_ptr(d, s))
            return true;
    }

    if (d->is_record() && s->is_record() && d->record == s->record)
        return true;

    if (d->kind == type_kind_t::va_list_ty && s->kind == type_kind_t::va_list_ty)
        return true;

    error(sp, "incompatible type in " + std::string(context));

    return false;
}

expr_t* sema_t::check_unary(unary_op_t op, expr_t* operand, span_t sp) {
    if (operand == nullptr || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* res_ty = m_tu.types.error_ty();
    u8      flags  = ef_none;

    switch (op) {
    case unary_op_t::plus:
    case unary_op_t::minus:
        if (!operand->type->is_arithmetic()) {
            error(sp, "unary +/- requires arithmetic operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = operand->type->is_integer() ? m_tu.types.integer_promote(operand->type) : operand->type->unq;
        break;

    case unary_op_t::bit_not:
        if (!operand->type->is_integer()) {
            error(sp, "bitwise '~' requires integer operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.integer_promote(operand->type);
        break;

    case unary_op_t::log_not:
        if (!m_tu.types.decay(operand->type)->is_scalar()) {
            error(sp, "logical '!' requires scalar operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.int_ty();
        break;

    case unary_op_t::deref: {
        type_t* d = m_tu.types.decay(operand->type);
        if (!d->is_pointer()) {
            error(sp, "indirection requires pointer operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = d->pointee;
        if (!res_ty->is_func())
            flags |= ef_lvalue;
        break;
    }

    case unary_op_t::addr_of:
        if (!operand->is_lvalue() && !operand->type->is_func() && !operand->type->is_array()) {
            error(sp, "cannot take the address of an rvalue");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.ptr_of(operand->type);
        break;

    case unary_op_t::pre_inc:
    case unary_op_t::pre_dec:
    case unary_op_t::post_inc:
    case unary_op_t::post_dec:
        if (!operand->is_lvalue() || operand->type->is_const()) {
            error(sp, "increment/decrement requires modifiable lvalue");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        if (!operand->type->is_scalar()) {
            error(sp, "increment/decrement requires scalar operand");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = operand->type->unq;
        break;
    }

    expr_t* e        = make_expr(expr_kind_t::unary, sp, res_ty);
    e->op            = static_cast<u8>(op);
    e->flags        |= flags;
    e->unary.operand = operand;

    return e;
}

expr_t* sema_t::check_binary(binary_op_t op, expr_t* lhs, expr_t* rhs, span_t sp) {
    if (lhs == nullptr || rhs == nullptr || lhs->type->is_error() || rhs->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* lt     = m_tu.types.decay(lhs->type);
    type_t* rt     = m_tu.types.decay(rhs->type);
    type_t* res_ty = m_tu.types.error_ty();

    switch (op) {
    case binary_op_t::mul:
    case binary_op_t::div:
        if (!lt->is_arithmetic() || !rt->is_arithmetic()) {
            error(sp, "invalid operands to arithmetic operator");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.usual_arithmetic(lt, rt);
        break;

    case binary_op_t::mod:
    case binary_op_t::bit_and:
    case binary_op_t::bit_xor:
    case binary_op_t::bit_or:
        if (!lt->is_integer() || !rt->is_integer()) {
            error(sp, "operator requires integer operands");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.usual_arithmetic(lt, rt);
        break;

    case binary_op_t::shl:
    case binary_op_t::shr:
        if (!lt->is_integer() || !rt->is_integer()) {
            error(sp, "shift requires integer operands");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.integer_promote(lt);
        break;

    case binary_op_t::add:
        if (lt->is_arithmetic() && rt->is_arithmetic()) {
            res_ty = m_tu.types.usual_arithmetic(lt, rt);
        } else if (lt->is_pointer() && rt->is_integer()) {
            res_ty = lt;
        } else if (lt->is_integer() && rt->is_pointer()) {
            res_ty = rt;
        } else {
            error(sp, "invalid operands to binary '+'");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        break;

    case binary_op_t::sub:
        if (lt->is_arithmetic() && rt->is_arithmetic()) {
            res_ty = m_tu.types.usual_arithmetic(lt, rt);
        } else if (lt->is_pointer() && rt->is_integer()) {
            res_ty = lt;
        } else if (lt->is_pointer() && rt->is_pointer()) {
            res_ty = m_tu.types.ptrdiff_ty();
        } else {
            error(sp, "invalid operands to binary '-'");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        break;

    case binary_op_t::lt:
    case binary_op_t::le:
    case binary_op_t::gt:
    case binary_op_t::ge:
    case binary_op_t::eq:
    case binary_op_t::ne:
        if ((lt->is_arithmetic() && rt->is_arithmetic())
            || (lt->is_pointer() && rt->is_pointer())
            || (lt->is_pointer() && is_null_ptr_const(rhs))
            || (rt->is_pointer() && is_null_ptr_const(lhs))) {
            res_ty = m_tu.types.int_ty();
        } else {
            error(sp, "invalid operands to comparison");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        break;

    case binary_op_t::log_and:
    case binary_op_t::log_or:
        if (!lt->is_scalar() || !rt->is_scalar()) {
            error(sp, "logical operator requires scalar operands");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        res_ty = m_tu.types.int_ty();
        break;

    case binary_op_t::comma:
        res_ty = rt;
        break;
    }

    expr_t* e     = make_expr(expr_kind_t::binary, sp, res_ty);
    e->op         = static_cast<u8>(op);
    e->binary.lhs = lhs;
    e->binary.rhs = rhs;

    return e;
}

expr_t* sema_t::check_assign(assign_op_t op, expr_t* lhs, expr_t* rhs, span_t sp) {
    if (lhs == nullptr || rhs == nullptr || lhs->type->is_error() || rhs->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (!lhs->is_lvalue()) {
        error(sp, "expression is not assignable");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (lhs->type->is_const() || lhs->type->is_array()) {
        error(sp, "cannot assign to non-modifiable lvalue");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    if (op == assign_op_t::simple) {
        if (!check_assignable(lhs->type, rhs, sp, "assignment"))
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    } else {
        type_t* lt = lhs->type->unq;
        type_t* rt = m_tu.types.decay(rhs->type);
        bool    ok = (lt->is_arithmetic() && rt->is_arithmetic())
                  || ((op == assign_op_t::add || op == assign_op_t::sub)
                      && lt->is_pointer() && rt->is_integer());
        if (!ok) {
            error(sp, "invalid operands to compound assignment");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
    }

    expr_t* e     = make_expr(expr_kind_t::assign, sp, lhs->type->unq);
    e->op         = static_cast<u8>(op);
    e->binary.lhs = lhs;
    e->binary.rhs = rhs;

    return e;
}

expr_t* sema_t::check_ternary(expr_t* cond, expr_t* then_ex, expr_t* else_ex, span_t sp) {
    if (cond == nullptr || then_ex == nullptr || else_ex == nullptr)
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (cond->type->is_error() || then_ex->type->is_error() || else_ex->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (!m_tu.types.decay(cond->type)->is_scalar()) {
        error(sp, "ternary condition must be scalar");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    type_t* tt  = m_tu.types.decay(then_ex->type);
    type_t* et  = m_tu.types.decay(else_ex->type);
    type_t* res = m_tu.types.error_ty();

    if (tt->is_void() && et->is_void()) {
        res = m_tu.types.void_ty();
    } else if (tt->is_arithmetic() && et->is_arithmetic()) {
        res = m_tu.types.usual_arithmetic(tt, et);
    } else if (tt->is_pointer() && is_null_ptr_const(else_ex)) {
        res = tt;
    } else if (et->is_pointer() && is_null_ptr_const(then_ex)) {
        res = et;
    } else if (tt->is_pointer() && et->is_pointer()) {
        res = (tt->is_void_ptr() || et->is_void_ptr())
                  ? m_tu.types.ptr_of(m_tu.types.void_ty())
                  : tt;
    } else if (tt->is_record() && et->is_record() && tt->record == et->record) {
        res = tt;
    } else {
        error(sp, "incompatible operand types in conditional expression");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    expr_t* e          = make_expr(expr_kind_t::ternary, sp, res);
    e->ternary.cond    = cond;
    e->ternary.then_ex = then_ex;
    e->ternary.else_ex = else_ex;

    return e;
}

expr_t* sema_t::check_call(expr_t* callee, std::span<expr_t* const> args, span_t sp) {
    if (callee == nullptr || callee->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* ct = m_tu.types.decay(callee->type);
    if (!ct->is_func_ptr()) {
        error(sp, "called object is not a function or function pointer");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    type_t* fn_ty = ct->pointee;
    bool    knr   = (fn_ty->flags & tyf_knr_func) != 0;
    bool    var   = (fn_ty->flags & tyf_variadic) != 0;

    if (!knr) {
        if (args.size() < fn_ty->fn.param_count) {
            error(sp, "too few arguments in function call");
        } else if (!var && args.size() > fn_ty->fn.param_count) {
            error(sp, "too many arguments in function call");
        }

        u32 check_n = std::min<u32>(static_cast<u32>(args.size()), fn_ty->fn.param_count);
        for (u32 i = 0; i < check_n; ++i)
            check_assignable(fn_ty->fn.params[i], args[i], args[i]->span, "function argument");
    }

    expr_t* e      = make_expr(expr_kind_t::call, sp, fn_ty->fn.ret->unq);
    e->aux         = static_cast<u32>(args.size());
    e->call.callee = callee;

    if (!args.empty()) {
        e->call.args = m_tu.ast_arena.alloc_array<expr_t*>(args.size());
        std::memcpy(e->call.args, args.data(), args.size() * sizeof(expr_t*));
    }

    return e;
}

expr_t* sema_t::check_subscript(expr_t* base, expr_t* index, span_t sp) {
    if (base == nullptr || index == nullptr || base->type->is_error() || index->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* bt = m_tu.types.decay(base->type);
    type_t* it = m_tu.types.decay(index->type);

    type_t* elem_ty = nullptr;
    if (bt->is_pointer() && it->is_integer()) {
        elem_ty = bt->pointee;
    } else if (it->is_pointer() && bt->is_integer()) {
        elem_ty = it->pointee;
    } else {
        error(sp, "subscripted value is neither array nor pointer");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    expr_t* e     = make_expr(expr_kind_t::subscript, sp, elem_ty);
    e->flags     |= ef_lvalue;
    e->binary.lhs = base;
    e->binary.rhs = index;

    return e;
}

expr_t* sema_t::check_member(expr_t* base, sym_id_t field_name, bool is_arrow, span_t sp) {
    if (base == nullptr || base->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    type_t* rec_ty = is_arrow ? m_tu.types.decay(base->type) : base->type;
    if (is_arrow) {
        if (!rec_ty->is_pointer()) {
            error(sp, "member reference type is not a pointer");
            return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
        }
        rec_ty = rec_ty->pointee;
    }

    if (!rec_ty->is_record()) {
        error(sp, "member reference base type is not a structure or union");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    record_decl_t* rec = rec_ty->record;
    if (!rec->is_complete) {
        error(sp, "incomplete definition of record type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    field_lookup_t lk = m_tu.types.lookup_field(rec, field_name);
    if (!lk.found()) {
        error(sp, "no member named '" + std::string(m_interner.view(field_name)) + "'");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    type_t* field_ty = m_tu.types.qual_of(lk.field->type, rec_ty->quals);
    expr_t* e        = make_expr(expr_kind_t::member, sp, field_ty);

    if (is_arrow || base->is_lvalue())
        e->flags |= ef_lvalue;
    if (is_arrow)
        e->flags |= ef_arrow;

    e->member.base        = base;
    e->member.field       = lk.field;
    e->member.name        = field_name;
    e->member.byte_offset = static_cast<u32>(lk.byte_offset);

    return e;
}

expr_t* sema_t::check_cast(type_t* target, expr_t* operand, span_t sp) {
    if (target == nullptr || operand == nullptr || target->is_error() || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());

    if (!target->is_void() && !target->is_scalar() && !m_tu.types.same_type(target, operand->type, true)) {
        error(sp, "cannot cast to non-scalar type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.error_ty());
    }

    expr_t* e       = make_expr(expr_kind_t::cast, sp, target->unq);
    e->cast.operand = operand;
    e->cast.target  = target;

    return e;
}

expr_t* sema_t::check_sizeof_type(type_t* target, span_t sp) {
    if (target == nullptr || target->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());

    if (!target->is_complete() && !target->is_void()) {
        error(sp, "invalid application of 'sizeof' to an incomplete type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());
    }

    expr_t* e      = make_expr(expr_kind_t::sizeof_type, sp, m_tu.types.size_ty());
    e->cast.target = target;

    return e;
}

expr_t* sema_t::check_sizeof_expr(expr_t* operand, span_t sp) {
    if (operand == nullptr || operand->type->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());

    expr_t* e       = make_expr(expr_kind_t::sizeof_expr, sp, m_tu.types.size_ty());
    e->cast.operand = operand;
    e->cast.target  = operand->type;

    return e;
}

expr_t* sema_t::check_alignof_type(type_t* target, span_t sp) {
    if (target == nullptr || target->is_error())
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());

    if (!target->is_complete() && !target->is_void()) {
        error(sp, "invalid application of '_Alignof' to an incomplete type");
        return make_expr(expr_kind_t::error_ex, sp, m_tu.types.size_ty());
    }

    expr_t* e      = make_expr(expr_kind_t::alignof_type, sp, m_tu.types.size_ty());
    e->cast.target = target;

    return e;
}

void sema_t::check_return(expr_t* value, span_t sp) {
    if (m_current_func == nullptr || m_current_func->type == nullptr || !m_current_func->type->is_func())
        return;

    type_t* ret_ty = m_current_func->type->fn.ret;
    if (ret_ty->is_void()) {
        if (value != nullptr && !value->type->is_void() && !value->type->is_error())
            error(sp, "void function should not return a value");
        return;
    }

    if (value != nullptr)
        check_assignable(ret_ty, value, sp, "return statement");
}

const_val_t sema_t::eval_const_int(const expr_t* e) const noexcept {
    if (e == nullptr)
        return {};

    switch (e->kind) {
    case expr_kind_t::int_lit:
    case expr_kind_t::char_lit:
    case expr_kind_t::offsetof_ex:
        return const_val_t{static_cast<i64>(e->uval), e->is_unsigned_lit(), true};

    case expr_kind_t::decl_ref:
        if (e->ref.decl != nullptr && e->ref.decl->kind == decl_kind_t::enum_const_decl)
            return const_val_t{e->ref.decl->enum_value, false, true};
        return {};

    case expr_kind_t::sizeof_type:
    case expr_kind_t::sizeof_expr: {
        type_t* t = e->cast.target;
        if (t == nullptr || (!t->is_complete() && !t->is_void()))
            return {};
        u64 sz = t->is_void() ? 1u : t->size;
        return const_val_t{static_cast<i64>(sz), true, true};
    }

    case expr_kind_t::alignof_type: {
        type_t* t = e->cast.target;
        if (t == nullptr || (!t->is_complete() && !t->is_void()))
            return {};
        return const_val_t{static_cast<i64>(t->align), true, true};
    }

    case expr_kind_t::cast: {
        const_val_t sub = eval_const_int(e->cast.operand);
        if (!sub.valid)
            return {};

        type_t* dst = e->cast.target;
        if (dst == nullptr || !dst->is_scalar())
            return {};

        if (dst->is_bool())
            return const_val_t{sub.val != 0 ? 1 : 0, false, true};

        u64 v = static_cast<u64>(sub.val);
        if (dst->size == 1u)
            v = dst->is_signed() ? static_cast<u64>(static_cast<i64>(static_cast<i8>(v))) : (v & 0xffu);
        else if (dst->size == 2u)
            v = dst->is_signed() ? static_cast<u64>(static_cast<i64>(static_cast<i16>(v))) : (v & 0xffffu);
        else if (dst->size == 4u)
            v = dst->is_signed() ? static_cast<u64>(static_cast<i64>(static_cast<i32>(v))) : (v & 0xffffffffu);

        return const_val_t{static_cast<i64>(v), !dst->is_signed(), true};
    }

    case expr_kind_t::unary: {
        const_val_t sub = eval_const_int(e->unary.operand);
        if (!sub.valid)
            return {};

        switch (static_cast<unary_op_t>(e->op)) {
        case unary_op_t::plus:    return sub;
        case unary_op_t::minus:   return const_val_t{static_cast<i64>(-static_cast<u64>(sub.val)), sub.is_unsigned, true};
        case unary_op_t::bit_not: return const_val_t{static_cast<i64>(~static_cast<u64>(sub.val)), sub.is_unsigned, true};
        case unary_op_t::log_not: return const_val_t{sub.val == 0 ? 1 : 0, false, true};
        default:                  return {};
        }
    }

    case expr_kind_t::ternary: {
        const_val_t c = eval_const_int(e->ternary.cond);
        if (!c.valid)
            return {};

        return eval_const_int(c.val != 0 ? e->ternary.then_ex : e->ternary.else_ex);
    }

    case expr_kind_t::binary: {
        auto        op = static_cast<binary_op_t>(e->op);
        const_val_t l  = eval_const_int(e->binary.lhs);
        if (!l.valid)
            return {};

        if (op == binary_op_t::log_and) {
            if (l.val == 0)
                return const_val_t{0, false, true};
            const_val_t r = eval_const_int(e->binary.rhs);
            return r.valid ? const_val_t{r.val != 0 ? 1 : 0, false, true} : const_val_t{};
        }

        if (op == binary_op_t::log_or) {
            if (l.val != 0)
                return const_val_t{1, false, true};
            const_val_t r = eval_const_int(e->binary.rhs);
            return r.valid ? const_val_t{r.val != 0 ? 1 : 0, false, true} : const_val_t{};
        }

        const_val_t r = eval_const_int(e->binary.rhs);
        if (!r.valid)
            return {};

        bool uns = l.is_unsigned || r.is_unsigned;
        u64  lu  = static_cast<u64>(l.val);
        u64  ru  = static_cast<u64>(r.val);

        switch (op) {
        case binary_op_t::mul:     return const_val_t{static_cast<i64>(lu * ru), uns, true};
        case binary_op_t::div:
            if (ru == 0)
                return {};
            if (uns)
                return const_val_t{static_cast<i64>(lu / ru), true, true};
            return const_val_t{(l.val == INT64_MIN && r.val == -1) ? INT64_MIN : l.val / r.val, false, true};
        case binary_op_t::mod:
            if (ru == 0)
                return {};
            if (uns)
                return const_val_t{static_cast<i64>(lu % ru), true, true};
            return const_val_t{(l.val == INT64_MIN && r.val == -1) ? 0 : l.val % r.val, false, true};
        case binary_op_t::add:     return const_val_t{static_cast<i64>(lu + ru), uns, true};
        case binary_op_t::sub:     return const_val_t{static_cast<i64>(lu - ru), uns, true};
        case binary_op_t::shl:     return const_val_t{static_cast<i64>(lu << (ru & 63u)), l.is_unsigned, true};
        case binary_op_t::shr:
            return const_val_t{
                l.is_unsigned ? static_cast<i64>(lu >> (ru & 63u)) : (l.val >> (ru & 63u)),
                l.is_unsigned,
                true,
            };
        case binary_op_t::bit_and: return const_val_t{static_cast<i64>(lu & ru), uns, true};
        case binary_op_t::bit_xor: return const_val_t{static_cast<i64>(lu ^ ru), uns, true};
        case binary_op_t::bit_or:  return const_val_t{static_cast<i64>(lu | ru), uns, true};
        case binary_op_t::lt:      return const_val_t{(uns ? (lu < ru) : (l.val < r.val)) ? 1 : 0, false, true};
        case binary_op_t::le:      return const_val_t{(uns ? (lu <= ru) : (l.val <= r.val)) ? 1 : 0, false, true};
        case binary_op_t::gt:      return const_val_t{(uns ? (lu > ru) : (l.val > r.val)) ? 1 : 0, false, true};
        case binary_op_t::ge:      return const_val_t{(uns ? (lu >= ru) : (l.val >= r.val)) ? 1 : 0, false, true};
        case binary_op_t::eq:      return const_val_t{(lu == ru) ? 1 : 0, false, true};
        case binary_op_t::ne:      return const_val_t{(lu != ru) ? 1 : 0, false, true};
        case binary_op_t::comma:   return r;
        default:                   return {};
        }
    }

    default:
        return {};
    }
}

} // namespace xf
