#pragma once

#include <span>
#include <string_view>
#include <vector>

#include "xf/front/ast.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/undo_log.hh"

namespace xf {

struct const_val_t {
    i64  val         = 0;
    bool is_unsigned = false;
    bool valid       = false;
};

class sema_t {
public:
    sema_t(tu_t&          tu,
           interner_t&    interner,
           diag_engine_t& diag,
           undo_log_t&    undo);

    tu_t&          tu() noexcept { return m_tu; }
    type_system_t& types() noexcept { return m_tu.types; }
    interner_t&    interner() noexcept { return m_interner; }
    diag_engine_t& diag() noexcept { return m_diag; }
    undo_log_t&    undo() noexcept { return m_undo; }

    void push_scope();
    void pop_scope() noexcept;
    u32  scope_depth() const noexcept { return m_depth; }
    bool at_file_scope() const noexcept { return m_depth == 0; }

    decl_t* declare_ordinary(decl_t* d);
    decl_t* declare_tag(decl_t* d);

    decl_t* lookup_ordinary(sym_id_t name) const noexcept;
    decl_t* lookup_ordinary_current(sym_id_t name) const noexcept;
    decl_t* lookup_tag(sym_id_t name) const noexcept;
    decl_t* lookup_tag_current(sym_id_t name) const noexcept;
    bool    is_typedef(sym_id_t name) const noexcept;

    void    set_current_func(decl_t* fn) noexcept { m_current_func = fn; }
    decl_t* current_func() const noexcept { return m_current_func; }

    void set_speculating(bool on) noexcept { m_speculating = on; }
    bool speculating() const noexcept { return m_speculating; }

    expr_t* make_expr(expr_kind_t k, span_t sp, type_t* ty);
    stmt_t* make_stmt(stmt_kind_t k, span_t sp);
    decl_t* make_decl(decl_kind_t k, sym_id_t name, span_t sp, type_t* ty);

    expr_t* make_int_lit(u64 val, bool is_unsigned, span_t sp, type_t* ty);
    expr_t* make_float_lit(double val, span_t sp, type_t* ty);
    expr_t* make_str_lit(sym_id_t sym, u32 byte_len, span_t sp);
    expr_t* make_decl_ref(sym_id_t name, span_t sp);

    expr_t* check_unary(unary_op_t op, expr_t* operand, span_t sp);
    expr_t* check_binary(binary_op_t op, expr_t* lhs, expr_t* rhs, span_t sp);
    expr_t* check_assign(assign_op_t op, expr_t* lhs, expr_t* rhs, span_t sp);
    expr_t* check_ternary(expr_t* cond, expr_t* then_ex, expr_t* else_ex, span_t sp);
    expr_t* check_call(expr_t* callee, std::span<expr_t* const> args, span_t sp);
    expr_t* check_subscript(expr_t* base, expr_t* index, span_t sp);
    expr_t* check_member(expr_t* base, sym_id_t field_name, bool is_arrow, span_t sp);
    expr_t* check_cast(type_t* target, expr_t* operand, span_t sp);
    expr_t* check_sizeof_type(type_t* target, span_t sp);
    expr_t* check_sizeof_expr(expr_t* operand, span_t sp);
    expr_t* check_alignof_type(type_t* target, span_t sp);

    void check_return(expr_t* value, span_t sp);
    bool check_assignable(type_t* dst, const expr_t* src, span_t sp, std::string_view context);
    bool is_null_ptr_const(const expr_t* e) const noexcept;

    const_val_t eval_const_int(const expr_t* e) const noexcept;

    void error(span_t sp, std::string_view msg);

private:
    struct binding_t {
        sym_id_t   sym           = sym_invalid;
        u32        depth         = 0;
        bool       is_tag        = false;
        decl_t*    decl          = nullptr;
        binding_t* prev_sym      = nullptr;
        binding_t* prev_in_scope = nullptr;
    };

    void ensure_sym_slot(sym_id_t sym);

    tu_t&                   m_tu;
    interner_t&             m_interner;
    diag_engine_t&          m_diag;
    undo_log_t&             m_undo;
    std::vector<binding_t*> m_ord_head;
    std::vector<binding_t*> m_tag_head;
    std::vector<binding_t*> m_scope_head;
    u32                     m_depth        = 0;
    u32                     m_decl_seq     = 1u;
    decl_t*                 m_current_func = nullptr;
    bool                    m_speculating  = false;
};

} // namespace xf
