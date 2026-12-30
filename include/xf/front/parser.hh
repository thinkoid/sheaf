#pragma once

#include <span>
#include <vector>

#include "xf/front/sema.hh"
#include "xf/lex/token.hh"

namespace xf {

class parser_t {
public:
    parser_t(std::span<const token_t> tokens, sema_t& sema);
    ~parser_t();

    void parse_translation_unit();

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
                                      bool                            signature_only = false);
    bool    evaluate_concept(template_decl_t* concept_d, std::span<const template_arg_t> args, span_t sp);
    bool    evaluate_requires_clause(const token_t* base, u32 tok_len, u32 start, u32 end);
    decl_t* resolve_func_template_call(template_decl_t*                tmpl_head,
                                       std::span<const template_arg_t> explicit_args,
                                       std::span<expr_t* const>        call_args,
                                       record_decl_t*                  obj_cls,
                                       type_t*                         obj_ty,
                                       bool                            obj_is_lval,
                                       span_t                          sp,
                                       std::vector<decl_t*>*           out_extra_cands = nullptr);
    type_t* deduce_class_template_ctad(template_decl_t*         tmpl,
                                       std::span<expr_t* const> args,
                                       span_t                   sp);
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
        bool             committed = false;

        explicit parse_tx_t(parser_t& parser) noexcept
            : p(parser),
              tx(parser.m_sema.undo().begin()),
              saved_pos(parser.m_pos),
              saved_gt(parser.m_pending_gt) {}
        ~parse_tx_t() {
            if (!committed) {
                p.m_pos        = saved_pos;
                p.m_pending_gt = saved_gt;
            }
        }
        void commit() noexcept {
            committed = true;
            tx.commit();
        }
    };

    struct decl_spec_t {
        type_t* base_type      = nullptr;
        u16     storage        = sc_none;
        u32     cxx_flags      = df_none;
        u32     align_override = 0;
        bool    is_packed            = false;
        bool    is_no_unique_address = false;
        bool    has_type_spec  = false;
    };

    struct param_info_t {
        sym_id_t name             = sym_invalid;
        type_t*  type             = nullptr;
        expr_t*  default_arg      = nullptr;
        bool     is_explicit_obj  = false; // C++23 deducing this (`this Self&& self`)
        span_t   span{};
    };

    struct qual_scope_t {
        bool           global_root = false;
        ns_decl_t*     ns          = nullptr;
        record_decl_t* rec         = nullptr;
        enum_decl_t*   enm         = nullptr;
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
        bool                      is_override = false;
        bool                      is_final    = false;
        bool                      has_explicit_obj = false;
    };

    void cache_extension_syms();

    const token_t& cur() const noexcept;
    const token_t& peek(std::size_t ahead = 1u) const noexcept;
    tok_kind_t     kind() const noexcept { return cur().kind; }
    bool           at_eof() const noexcept { return cur().kind == tok_kind_t::eof; }
    bool           at_sym(sym_id_t s) const noexcept { return kind() == tok_kind_t::ident && cur().sym == s; }
    bool           peek_sym(sym_id_t s, std::size_t ahead = 1u) const noexcept {
        const token_t& t = peek(ahead);
        return t.kind == tok_kind_t::ident && t.sym == s;
    }
    bool           cpp_mode() const noexcept { return m_sema.cpp_mode(); }

    const token_t& advance() noexcept;
    bool           match(tok_kind_t k) noexcept;
    bool           expect(tok_kind_t k, std::string_view what);
    bool           match_template_gt() noexcept;
    bool           expect_template_gt(std::string_view what);
    void           skip_balanced() noexcept;
    void           skip_template_angle_bracket() noexcept;
    void           skip_attributes();
    void           skip_asm_label();
    void           sync_to_stmt_or_semi() noexcept;

    bool is_decl_spec_start() const noexcept;
    bool is_type_qualifier(sym_id_t s) const noexcept;
    bool is_storage_spec(sym_id_t s) const noexcept;
    bool is_type_spec_start() const noexcept;
    bool is_cxx_decl_stmt_start();
    bool try_parse_paren_type_name(type_t*& out_ty);
    bool try_parse_qualified_scope(qual_scope_t& out);
    type_t* try_parse_qualified_type();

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
                                std::vector<template_decl_t*>* out_member_tmpls = nullptr);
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
                             std::vector<decl_t*>*          out_methods      = nullptr);
    void    parse_extern_c(std::vector<decl_t*>& out);
    void    parse_structured_binding(const decl_spec_t& ds, std::vector<decl_t*>& out);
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
    sema_t&                  m_sema;
    parser_t*                m_prev_active_parser = nullptr;
    std::size_t              m_pos                = 0;
    u32                      m_pending_gt         = 0; // split `>>` into two `>` in template arg lists
    lazy_method_env_t*       m_cur_lazy_env       = nullptr;
    bool                     m_stop_at_gt         = false; // stop relational parsing at `>` inside `<...>`
    static constexpr u32     max_inst_depth       = 128u;

    // Cached C11/C23/C++23/GNU extension symbol IDs.
    sym_id_t m_s_Bool            = sym_invalid;
    sym_id_t m_s_Alignas         = sym_invalid;
    sym_id_t m_s_Alignof         = sym_invalid;
    sym_id_t m_s___alignof       = sym_invalid;
    sym_id_t m_s___alignof__     = sym_invalid;
    sym_id_t m_s_Static_assert   = sym_invalid;
    sym_id_t m_s_Thread_local    = sym_invalid;
    sym_id_t m_s_Noreturn        = sym_invalid;
    sym_id_t m_s_Atomic          = sym_invalid;
    sym_id_t m_s_Generic         = sym_invalid;
    sym_id_t m_s_Complex         = sym_invalid;
    sym_id_t m_s_Float32         = sym_invalid;
    sym_id_t m_s_Float64         = sym_invalid;
    sym_id_t m_s_Float128        = sym_invalid;
    sym_id_t m_s_Float32x        = sym_invalid;
    sym_id_t m_s_Float64x        = sym_invalid;
    sym_id_t m_s_typeof          = sym_invalid;
    sym_id_t m_s___typeof        = sym_invalid;
    sym_id_t m_s___typeof__      = sym_invalid;
    sym_id_t m_s___extension__   = sym_invalid;
    sym_id_t m_s___attribute     = sym_invalid;
    sym_id_t m_s___attribute__   = sym_invalid;
    sym_id_t m_s___restrict      = sym_invalid;
    sym_id_t m_s___restrict__    = sym_invalid;
    sym_id_t m_s___inline        = sym_invalid;
    sym_id_t m_s___inline__      = sym_invalid;
    sym_id_t m_s___const         = sym_invalid;
    sym_id_t m_s___const__       = sym_invalid;
    sym_id_t m_s___volatile      = sym_invalid;
    sym_id_t m_s___volatile__    = sym_invalid;
    sym_id_t m_s___signed        = sym_invalid;
    sym_id_t m_s___signed__      = sym_invalid;
    sym_id_t m_s___asm           = sym_invalid;
    sym_id_t m_s___asm__         = sym_invalid;
    sym_id_t m_s___int128        = sym_invalid;
    sym_id_t m_s___int128_t      = sym_invalid;
    sym_id_t m_s___uint128_t     = sym_invalid;
    sym_id_t m_s___builtin_va_list  = sym_invalid;
    sym_id_t m_s___builtin_va_arg   = sym_invalid;
    sym_id_t m_s___builtin_offsetof = sym_invalid;
    sym_id_t m_s_packed          = sym_invalid;
    sym_id_t m_s___packed__      = sym_invalid;
    sym_id_t m_s_aligned         = sym_invalid;
    sym_id_t m_s___aligned__     = sym_invalid;
    sym_id_t m_s_override        = sym_invalid;
    sym_id_t m_s_final           = sym_invalid;
};

} // namespace xf
