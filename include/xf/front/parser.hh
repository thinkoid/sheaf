#pragma once

#include <span>
#include <vector>

#include "xf/front/sema.hh"
#include "xf/lex/token.hh"

namespace xf {

class parser_t {
public:
    parser_t(std::span<const token_t> tokens, sema_t& sema) noexcept
        : m_toks(tokens),
          m_tok_ptr(tokens.data()),
          m_tok_len(tokens.size()),
          m_sema(sema),
          m_syms(sema.parser_syms()),
          m_prev_active_parser(sema.active_parser()) {
        m_sema.set_active_parser(this);
        consume_pragmas();
    }

    ~parser_t() noexcept {
        if (m_sema.active_parser() == this)
            m_sema.set_active_parser(m_prev_active_parser);
    }

    void parse_translation_unit(bool run_finalize = true);

    expr_t* parse_expression();
    stmt_t* parse_statement();
    type_t* parse_type_name();

    // Demand-driven template instantiation & concept evaluation entry points (src/front/template.cc).
    type_t* instantiate_class_or_alias(template_decl_t*                tmpl,
                                       std::span<const template_arg_t> args,
                                       span_t                          sp,
                                       bool                            defer_body = false);
    decl_t* instantiate_var_template(template_decl_t* tmpl, std::span<const template_arg_t> args, span_t sp);
    decl_t* instantiate_func_template(template_decl_t*                tmpl,
                                      std::span<const template_arg_t> args,
                                      span_t                          sp,
                                      bool                            signature_only = false,
                                      decl_t*                         fill_existing  = nullptr);
    bool    evaluate_concept(template_decl_t* concept_d, std::span<const template_arg_t> args, span_t sp);
    bool    evaluate_requires_clause(const token_t* base, u32 tok_len, u32 start, u32 end);
    decl_t* resolve_func_template_call(template_decl_t*                tmpl_head,
                                       std::span<const template_arg_t> explicit_args,
                                       std::span<expr_t* const>        call_args,
                                       record_decl_t*                  obj_cls,
                                       type_t*                         obj_ty,
                                       bool                            obj_is_lval,
                                       span_t                          sp,
                                       std::vector<decl_t*>*           out_extra_cands = nullptr,
                                       std::span<decl_t* const>        competing_nt    = {},
                                       bool                            sig_only        = false);
    decl_t* resolve_conv_op_template(record_decl_t* src_rec, type_t* dst_ty, span_t sp);
    type_t* deduce_class_template_ctad(template_decl_t*         tmpl,
                                       std::span<expr_t* const> args,
                                       span_t                   sp,
                                       bool                     is_braced = false);
    bool    deduce_template_args_from_call(template_decl_t*                tmpl,
                                           std::span<const template_arg_t> explicit_args,
                                           std::span<expr_t* const>        call_args,
                                           std::vector<template_arg_t>&    out_args,
                                           u32*                            out_spec_score = nullptr);

    void    instantiate_lazy_method(decl_t* method);
    void    instantiate_ool_method(decl_t* method);
    void    finalize_lazy_special_members();

private:
    struct parse_tx_t {
        parser_t&              p;
        undo_log_t::tx_guard_t tx;
        std::size_t      saved_pos;
        u32              saved_gt;
        u16              saved_pack;
        std::size_t      saved_pack_depth;
        u64              saved_epoch;
        arena_t::mark_t  sema_mark;
        arena_t::mark_t  ast_mark;
        bool             committed = false;

        explicit parse_tx_t(parser_t& parser) noexcept
            : p(parser),
              tx(parser.m_sema.undo().begin()),
              saved_pos(parser.m_pos),
              saved_gt(parser.m_pending_gt),
              saved_pack(parser.m_cur_pack),
              saved_pack_depth(parser.m_pack_stack.size()),
              saved_epoch(parser.m_sema.persist_epoch()),
              sema_mark(parser.m_sema.tu().sema_arena.mark()),
              ast_mark(parser.m_sema.tu().ast_arena.mark()) {}
        ~parse_tx_t() {
            if (!committed) {
                tx.rollback();
                p.m_pos        = saved_pos;
                p.m_pending_gt = saved_gt;
                p.m_cur_pack   = saved_pack;
                if (p.m_pack_stack.size() > saved_pack_depth)
                    p.m_pack_stack.resize(saved_pack_depth);
                if (p.m_sema.persist_epoch() == saved_epoch) {
                    p.m_sema.tu().sema_arena.rewind(sema_mark);
                    p.m_sema.tu().ast_arena.rewind(ast_mark);
                }
            }
        }
        void commit() noexcept {
            committed = true;
            tx.commit();
        }
    };

    struct decl_spec_t {
        type_t* base_type            = nullptr;
        u16     storage              = sc_none;
        u32     cxx_flags            = df_none;
        u32     align_override       = 0;
        u32     vector_bytes         = 0;
        u32     neon_lanes           = 0;
        bool    is_packed            = false;
        bool    is_no_unique_address = false;
        bool    has_type_spec        = false;
    };

    struct param_info_t {
        sym_id_t name             = sym_invalid;
        type_t*  type             = nullptr;
        expr_t*  default_arg      = nullptr;
        bool     is_explicit_obj  = false; // C++23 deducing this (`this Self&& self`)
        span_t   span{};
        u32      def_tok_start    = 0u;    // deferred default argument token offset inside incomplete class body
        bool     is_tmpl_dep      = false; // declared using a template parameter during template replay
    };

    struct qual_scope_t {
        bool           global_root = false;
        ns_decl_t*     ns          = nullptr;
        record_decl_t* rec         = nullptr;
        enum_decl_t*   enm         = nullptr;
        sym_id_t       last_sym    = sym_invalid;
        bool           found       = false;
    };

    struct declarator_res_t {
        sym_id_t                  name        = sym_invalid;
        span_t                    name_span{};
        type_t*                   type        = nullptr;
        std::vector<param_info_t> fn_params;
        bool                      has_fn_decl = false;
        qual_scope_t              qual_scope;
        cxx_op_t                  op_kind     = cxx_op_t::none;
        bool                      is_dtor     = false;
        bool                      is_conv_op  = false;
        bool                      is_override             = false;
        bool                      is_final                = false;
        bool                      has_explicit_obj        = false;
        bool                      explicit_noexcept_false = false;
    };

    static inline constexpr token_t s_eof_tok{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0};

    const token_t& cur() const noexcept {
        return m_pos < m_tok_len ? m_tok_ptr[m_pos] : s_eof_tok;
    }
    const token_t& peek() const noexcept {
        std::size_t idx = m_pos + 1u;
        if (idx < m_tok_len) {
            if (m_tok_ptr[idx].kind != tok_kind_t::pragma) [[likely]]
                return m_tok_ptr[idx];
            return peek(1u);
        }
        return s_eof_tok;
    }
    const token_t& peek(std::size_t ahead) const noexcept {
        std::size_t idx = m_pos;
        while (ahead > 0u && idx < m_tok_len) {
            ++idx;
            while (idx < m_tok_len && m_tok_ptr[idx].kind == tok_kind_t::pragma)
                ++idx;
            --ahead;
        }
        return idx < m_tok_len ? m_tok_ptr[idx] : s_eof_tok;
    }
    tok_kind_t     kind() const noexcept { return cur().kind; }
    bool           at_eof() const noexcept { return cur().kind == tok_kind_t::eof; }
    bool           at_sym(sym_id_t s) const noexcept { return kind() == tok_kind_t::ident && cur().sym == s; }
    bool           peek_sym(sym_id_t s, std::size_t ahead = 1u) const noexcept {
        const token_t& t = peek(ahead);
        return t.kind == tok_kind_t::ident && t.sym == s;
    }
    bool           cpp_mode() const noexcept { return m_sema.cpp_mode(); }

    void apply_pragma_tok(const token_t& pt) noexcept {
        if (pt.sym == sym_invalid)
            return;
        std::string_view sv = m_sema.interner().view(pt.sym);
        if (sv == "__xf_pack_reset") {
            m_cur_pack = 0u;
        } else if (sv == "__xf_pack_push") {
            m_pack_stack.push_back(m_cur_pack);
        } else if (sv == "__xf_pack_pop") {
            if (!m_pack_stack.empty()) {
                m_cur_pack = m_pack_stack.back();
                m_pack_stack.pop_back();
            } else {
                m_cur_pack = 0u;
            }
        } else if (sv.starts_with("__xf_pack_push_")) {
            m_pack_stack.push_back(m_cur_pack);
            u16 v = 0u;
            for (char c : sv.substr(15u))
                v = static_cast<u16>(v * 10u + static_cast<u16>(c - '0'));
            m_cur_pack = v;
        } else if (sv.starts_with("__xf_pack_set_")) {
            u16 v = 0u;
            for (char c : sv.substr(14u))
                v = static_cast<u16>(v * 10u + static_cast<u16>(c - '0'));
            m_cur_pack = v;
        }
    }
    void consume_pragmas_slow() noexcept {
        while (m_pos < m_tok_len && m_tok_ptr[m_pos].kind == tok_kind_t::pragma) {
            apply_pragma_tok(m_tok_ptr[m_pos]);
            ++m_pos;
        }
    }
    void consume_pragmas() noexcept {
        if (m_pos < m_tok_len && m_tok_ptr[m_pos].kind == tok_kind_t::pragma) [[unlikely]]
            consume_pragmas_slow();
    }

    const token_t& advance() noexcept {
        if (m_pos < m_tok_len) [[likely]] {
            const token_t& t = m_tok_ptr[m_pos];
            if (t.kind != tok_kind_t::eof) [[likely]] {
                ++m_pos;
                if (m_pos < m_tok_len && m_tok_ptr[m_pos].kind == tok_kind_t::pragma) [[unlikely]]
                    consume_pragmas_slow();
            }
            return t;
        }
        return s_eof_tok;
    }
    bool           match(tok_kind_t k) noexcept {
        if (kind() == k) {
            advance();
            return true;
        }
        return false;
    }
    bool           expect(tok_kind_t k, std::string_view what);
    bool           match_template_gt() noexcept;
    bool           expect_template_gt(std::string_view what);
    void           skip_balanced() noexcept;
    void           skip_template_angle_bracket() noexcept;
    void           skip_attributes();
    void           parse_trailing_decl_attrs(type_t*& ty);
    sym_id_t       skip_asm_label();
    void           sync_to_stmt_or_semi() noexcept;

    bool is_decl_spec_start() const noexcept;
    bool is_type_qualifier(sym_id_t s) const noexcept {
        return (m_sema.kw_flags(s) & kwf_qual) != 0u;
    }
    bool is_storage_spec(sym_id_t s) const noexcept {
        return (m_sema.kw_flags(s) & kwf_storage) != 0u;
    }
    bool is_type_spec_start() const noexcept;
    bool is_cxx_decl_stmt_start();
    bool try_parse_paren_type_name(type_t*& out_ty);
    bool try_parse_qualified_scope(qual_scope_t& out);
    type_t* try_parse_qualified_type();
    bool tokens_have_dependent_name(std::size_t lo, std::size_t hi) const noexcept;

    decl_spec_t      parse_decl_specs(bool allow_ctor_no_type = false);
    type_t*          parse_record_spec(bool is_union, bool is_class = false);
    type_t*          parse_cxx_class_spec(bool is_union, bool is_class, lazy_method_env_t* lazy_env = nullptr);
    type_t*          parse_enum_spec();
    declarator_res_t parse_declarator(type_t* base_type, bool allow_abstract,
                                      bool require_abstract = false,
                                      bool allow_qual_id    = false);
    sym_id_t         parse_operator_name(cxx_op_t& out_op, type_t*& out_conv_ty);
    void             parse_top_level_decl(std::vector<decl_t*>& out);
    void             parse_local_decl(std::vector<decl_t*>& out);
    void             parse_static_assert();

    // C++ declarations, classes, templates, concepts, and statements (src/front/cxx_parser.cc, template.cc).
    void    parse_template_decl(std::vector<decl_t*>& out,
                                record_decl_t*        member_of   = nullptr,
                                access_t              member_acc  = access_t::pub,
                                std::vector<template_decl_t*>* out_member_tmpls = nullptr,
                                bool                  is_extern_tmpl = false);
    bool    parse_template_param_list(std::vector<template_param_t>& out_params);
    bool    parse_template_arg_list(std::vector<template_arg_t>& out_args);
    bool    check_param_constraints(const token_t*                    tok_base,
                                    std::span<const template_param_t> params,
                                    std::span<const template_arg_t>   args,
                                    span_t                            sp);
    expr_t* parse_requires_expr();
    void    parse_namespace_decl(std::vector<decl_t*>& out, bool is_inline = false);
    void    parse_using_decl(std::vector<decl_t*>& out,
                             std::vector<template_decl_t*>* out_member_tmpls = nullptr,
                             std::vector<decl_t*>*          out_methods      = nullptr,
                             access_t                       cur_acc          = access_t::pub);
    void    parse_extern_c(std::vector<decl_t*>& out);
    void    parse_structured_binding(const decl_spec_t& ds, std::vector<decl_t*>& out);
    bool    decompose_tuple_binding(decl_t* bvar, type_t* val_ty, bool is_ref, u32 cxx_flags,
                                    std::span<const std::pair<sym_id_t, span_t>> names,
                                    std::vector<decl_t*>& out_bindings, span_t sp);
    void    parse_ctor_init_list(decl_t* ctor, record_decl_t* rec);
    void    parse_deferred_method_body(decl_t* method, record_decl_t* rec);
    void    parse_out_of_line_member_def(const decl_spec_t& ds, const declarator_res_t& d,
                                         std::vector<decl_t*>& out);

    expr_t* parse_initializer(type_t* target_ty);
    expr_t* parse_init_list(type_t* target_ty);
    void    parse_arg_list(std::vector<expr_t*>& args, tok_kind_t close_tok = tok_kind_t::r_paren);

    stmt_t* parse_compound_stmt(bool push_new_scope = true);
    stmt_t* parse_if_stmt();
    stmt_t* parse_while_stmt();
    stmt_t* parse_do_stmt();
    stmt_t* parse_for_stmt();
    stmt_t* parse_range_for_stmt(u32 start_off);
    stmt_t* parse_switch_stmt();
    stmt_t* parse_try_stmt();
    stmt_t* parse_asm_stmt();

    expr_t* parse_assignment_expr();
    expr_t* parse_ternary_expr();
    expr_t* parse_binary_expr(int min_prec);
    expr_t* parse_pm_expr();
    expr_t* parse_pm_tail(expr_t* lhs);
    expr_t* parse_cast_expr();
    expr_t* parse_unary_expr();
    expr_t* parse_postfix_expr();
    expr_t* parse_primary_expr();
    expr_t* parse_cxx_cast_expr(cxx_cast_kind_t k);
    expr_t* parse_typeid_expr();
    expr_t* parse_noexcept_expr();
    expr_t* parse_builtin_bit_cast();
    expr_t* parse_new_expr(bool global_scope);
    expr_t* parse_delete_expr(bool global_scope);
    expr_t* parse_throw_expr();
    expr_t* parse_lambda_expr();
    expr_t* parse_generic_expr();
    expr_t* parse_offsetof_expr();
    expr_t* parse_va_arg_expr();
    expr_t* parse_number_lit();
    expr_t* parse_char_lit();
    expr_t* parse_string_lits();

    std::span<const token_t> m_toks;
    const token_t*           m_tok_ptr            = nullptr;
    std::size_t              m_tok_len            = 0;
    sema_t&                  m_sema;
    const parser_syms_t&     m_syms;
    parser_t*                m_prev_active_parser = nullptr;
    std::size_t              m_pos                = 0;
    u32                      m_pending_gt         = 0; // split `>>` into two `>` in template arg lists
    lazy_method_env_t*       m_cur_lazy_env       = nullptr;
    struct pending_nested_method_t {
        decl_t*            dm       = nullptr;
        record_decl_t*     rec      = nullptr;
        lazy_method_env_t* lazy_env = nullptr;
    };
    std::vector<pending_nested_method_t> m_pending_nested_methods;
    bool                     m_stop_at_gt            = false; // stop relational parsing at `>` inside `<...>`
    bool                     m_defer_member_def_args = false;
    u16                      m_cur_pack              = 0u;
    std::vector<u16>         m_pack_stack;
    static constexpr u32     max_inst_depth          = 128u;
};

} // namespace xf
