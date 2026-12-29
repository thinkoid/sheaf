#pragma once

#include <span>
#include <vector>

#include "xf/front/sema.hh"
#include "xf/lex/token.hh"

namespace xf {

class parser_t {
public:
    parser_t(std::span<const token_t> tokens, sema_t& sema);

    void parse_translation_unit();

    expr_t* parse_expression();
    stmt_t* parse_statement();
    type_t* parse_type_name();

private:
    struct decl_spec_t {
        type_t* base_type      = nullptr;
        u16     storage        = sc_none;
        u32     align_override = 0;
        bool    is_packed      = false;
    };

    struct param_info_t {
        sym_id_t name = sym_invalid;
        type_t*  type = nullptr;
        span_t   span{};
    };

    struct declarator_res_t {
        sym_id_t                  name = sym_invalid;
        span_t                    name_span{};
        type_t*                   type = nullptr;
        std::vector<param_info_t> fn_params;
        bool                      has_fn_decl = false;
    };

    void cache_extension_syms();

    const token_t& cur() const noexcept;
    const token_t& peek(std::size_t ahead = 1u) const noexcept;
    tok_kind_t     kind() const noexcept { return cur().kind; }
    bool           at_eof() const noexcept { return cur().kind == tok_kind_t::eof; }
    bool           at_sym(sym_id_t s) const noexcept { return kind() == tok_kind_t::ident && cur().sym == s; }

    const token_t& advance() noexcept;
    bool           match(tok_kind_t k) noexcept;
    bool           expect(tok_kind_t k, std::string_view what);
    void           skip_balanced() noexcept;
    void           skip_attributes();
    void           skip_asm_label();
    void           sync_to_stmt_or_semi() noexcept;

    bool is_decl_spec_start() const noexcept;
    bool is_type_qualifier(sym_id_t s) const noexcept;
    bool is_storage_spec(sym_id_t s) const noexcept;
    bool is_type_spec_start() const noexcept;
    bool try_parse_paren_type_name(type_t*& out_ty);

    decl_spec_t      parse_decl_specs();
    type_t*          parse_record_spec(bool is_union);
    type_t*          parse_enum_spec();
    declarator_res_t parse_declarator(type_t* base_type, bool allow_abstract, bool require_abstract = false);
    void             parse_top_level_decl(std::vector<decl_t*>& out);
    void             parse_local_decl(std::vector<decl_t*>& out);
    void             parse_static_assert();

    expr_t* parse_initializer(type_t* target_ty);
    expr_t* parse_init_list(type_t* target_ty);

    stmt_t* parse_compound_stmt(bool push_new_scope = true);
    stmt_t* parse_if_stmt();
    stmt_t* parse_while_stmt();
    stmt_t* parse_do_stmt();
    stmt_t* parse_for_stmt();
    stmt_t* parse_switch_stmt();
    stmt_t* parse_asm_stmt();

    expr_t* parse_assignment_expr();
    expr_t* parse_ternary_expr();
    expr_t* parse_binary_expr(int min_prec);
    expr_t* parse_cast_expr();
    expr_t* parse_unary_expr();
    expr_t* parse_postfix_expr();
    expr_t* parse_primary_expr();
    expr_t* parse_generic_expr();
    expr_t* parse_offsetof_expr();
    expr_t* parse_va_arg_expr();
    expr_t* parse_number_lit();
    expr_t* parse_char_lit();
    expr_t* parse_string_lits();

    std::span<const token_t> m_toks;
    sema_t&                  m_sema;
    std::size_t              m_pos = 0;

    // Cached C11/C23/GNU extension symbol IDs.
    sym_id_t m_s_Bool            = sym_invalid;
    sym_id_t m_s_Alignas         = sym_invalid;
    sym_id_t m_s_Alignof         = sym_invalid;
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
};

} // namespace xf
