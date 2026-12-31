#pragma once

#include <cstddef>
#include <string_view>
#include <type_traits>

#include "xf/support/interner.hh"
#include "xf/support/types.hh"

namespace xf {

enum class tok_kind_t : u8 {
    eof = 0,
    ident,
    pp_number,
    char_lit,
    str_lit,
    header_name,
    lazy_body,

    // Paired brackets: close == open + 1 for O(1) bracket matching.
    l_paren,
    r_paren,
    l_brace,
    r_brace,
    l_bracket,
    r_bracket,

    // Punctuators (C23 + C++23).
    semi,
    comma,
    colon,
    colon_colon,
    question,
    dot,
    dot_star,
    ellipsis,
    arrow,
    arrow_star,
    tilde,
    bang,
    bang_eq,
    eq,
    eq_eq,
    plus,
    plus_plus,
    plus_eq,
    minus,
    minus_minus,
    minus_eq,
    star,
    star_eq,
    slash,
    slash_eq,
    percent,
    percent_eq,
    amp,
    amp_amp,
    amp_eq,
    pipe,
    pipe_pipe,
    pipe_eq,
    caret,
    caret_eq,
    less,
    less_eq,
    less_less,
    less_less_eq,
    spaceship,
    greater,
    greater_eq,
    greater_greater,
    greater_greater_eq,
    hash,
    hash_hash,
    other,
    pragma,

    count,
};

static_assert(static_cast<u32>(tok_kind_t::count) <= 128u,
              "tok_kind_t must fit in 7 bits");

inline constexpr bool is_open_bracket(tok_kind_t k) noexcept {
    return k == tok_kind_t::l_paren
        || k == tok_kind_t::l_brace
        || k == tok_kind_t::l_bracket;
}

inline constexpr bool is_close_bracket(tok_kind_t k) noexcept {
    return k == tok_kind_t::r_paren
        || k == tok_kind_t::r_brace
        || k == tok_kind_t::r_bracket;
}

inline constexpr tok_kind_t matching_close(tok_kind_t open) noexcept {
    return static_cast<tok_kind_t>(static_cast<u8>(open) + 1u);
}

enum tok_flag_t : u8 {
    tf_none      = 0,
    tf_bol       = 1u << 0,
    tf_space     = 1u << 1,
    tf_no_expand = 1u << 2,
    tf_pasted    = 1u << 3,
};

struct token_t {
    tok_kind_t kind;   // offset 0
    u8         flags;  // offset 1
    u16        len;    // offset 2  (source byte length; clamped at 65535)
    u32        offset; // offset 4  (source_map_t byte offset; 0 if synthetic)
    sym_id_t   sym;    // offset 8  (interned spelling for ident/lit/number/other)
    u32        aux;    // offset 12 (aux tag / macro origin)
    i64        ival;   // offset 16 (bracket jump delta or lazy_body byte len)

    bool at_bol() const noexcept { return (flags & tf_bol) != 0; }
    bool has_space() const noexcept { return (flags & tf_space) != 0; }
    bool no_expand() const noexcept { return (flags & tf_no_expand) != 0; }
};

static_assert(sizeof(token_t) == 24, "token_t must be exactly 24 bytes");
static_assert(offsetof(token_t, offset) == 4);
static_assert(offsetof(token_t, sym) == 8);
static_assert(offsetof(token_t, ival) == 16);
static_assert(std::is_trivially_copyable_v<token_t>);

// Fixed symbol IDs seeded at interner startup (1-based; 0 = sym_invalid).
enum known_sym_t : sym_id_t {
    sym_kw_alignas = 1,
    sym_kw_alignof,
    sym_kw_asm,
    sym_kw_auto,
    sym_kw_bool,
    sym_kw_break,
    sym_kw_case,
    sym_kw_catch,
    sym_kw_char,
    sym_kw_char8_t,
    sym_kw_char16_t,
    sym_kw_char32_t,
    sym_kw_class,
    sym_kw_co_await,
    sym_kw_co_return,
    sym_kw_co_yield,
    sym_kw_concept,
    sym_kw_const,
    sym_kw_const_cast,
    sym_kw_consteval,
    sym_kw_constexpr,
    sym_kw_constinit,
    sym_kw_continue,
    sym_kw_decltype,
    sym_kw_default,
    sym_kw_delete,
    sym_kw_do,
    sym_kw_double,
    sym_kw_dynamic_cast,
    sym_kw_else,
    sym_kw_enum,
    sym_kw_explicit,
    sym_kw_export,
    sym_kw_extern,
    sym_kw_false,
    sym_kw_float,
    sym_kw_for,
    sym_kw_friend,
    sym_kw_goto,
    sym_kw_if,
    sym_kw_inline,
    sym_kw_int,
    sym_kw_long,
    sym_kw_mutable,
    sym_kw_namespace,
    sym_kw_new,
    sym_kw_noexcept,
    sym_kw_nullptr,
    sym_kw_operator,
    sym_kw_private,
    sym_kw_protected,
    sym_kw_public,
    sym_kw_register,
    sym_kw_reinterpret_cast,
    sym_kw_requires,
    sym_kw_return,
    sym_kw_short,
    sym_kw_signed,
    sym_kw_sizeof,
    sym_kw_static,
    sym_kw_static_assert,
    sym_kw_static_cast,
    sym_kw_struct,
    sym_kw_switch,
    sym_kw_template,
    sym_kw_this,
    sym_kw_thread_local,
    sym_kw_throw,
    sym_kw_true,
    sym_kw_try,
    sym_kw_typedef,
    sym_kw_typeid,
    sym_kw_typename,
    sym_kw_union,
    sym_kw_unsigned,
    sym_kw_using,
    sym_kw_virtual,
    sym_kw_void,
    sym_kw_volatile,
    sym_kw_wchar_t,
    sym_kw_while,
    sym_kw_restrict,
    sym_kw_end,

    // Preprocessor directive & builtin names.
    sym_pp_define = sym_kw_end,
    sym_pp_undef,
    sym_pp_include,
    sym_pp_include_next,
    sym_pp_embed,
    sym_pp_ifdef,
    sym_pp_ifndef,
    sym_pp_elif,
    sym_pp_elifdef,
    sym_pp_elifndef,
    sym_pp_endif,
    sym_pp_line,
    sym_pp_error,
    sym_pp_warning,
    sym_pp_pragma,
    sym_pp_once,
    sym_pp_defined,
    sym_pp_has_include,
    sym_pp_has_include_next,
    sym_pp_has_embed,
    sym_pp_has_builtin,
    sym_pp_has_attribute,
    sym_pp_has_cpp_attribute,
    sym_pp_has_feature,
    sym_pp_has_extension,
    sym_pp_va_args,
    sym_pp_va_opt,
    sym_pp_pragma_op,
    sym_pp_file,
    sym_pp_base_file,
    sym_pp_line_macro,
    sym_pp_date,
    sym_pp_time,
    sym_pp_counter,
    sym_pp_include_level,
    sym_pp_limit,
    sym_pp_prefix,
    sym_pp_suffix,
    sym_pp_if_empty,
    sym_known_end,
};

enum name_class_t : u8 {
    nc_ident      = 0,
    nc_keyword    = 1,
    nc_pp_special = 2,
};

inline constexpr name_class_t known_name_class(sym_id_t id) noexcept {
    if (id >= sym_kw_alignas && id < sym_kw_end)
        return nc_keyword;
    if (id >= sym_kw_end && id < sym_known_end)
        return nc_pp_special;

    return nc_ident;
}

void             seed_known_symbols(interner_t& interner);
std::string_view punct_spelling(tok_kind_t k) noexcept;
std::string_view token_spelling(const token_t& tok, const interner_t& interner) noexcept;

} // namespace xf
