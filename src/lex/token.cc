#include "xf/lex/token.hh"

#include <cassert>

namespace xf {

namespace {

constexpr std::string_view known_names[] = {
    // Keywords (matching known_sym_t order from sym_kw_alignas == 1).
    "alignas",
    "alignof",
    "asm",
    "auto",
    "bool",
    "break",
    "case",
    "catch",
    "char",
    "char8_t",
    "char16_t",
    "char32_t",
    "class",
    "co_await",
    "co_return",
    "co_yield",
    "concept",
    "const",
    "const_cast",
    "consteval",
    "constexpr",
    "constinit",
    "continue",
    "decltype",
    "default",
    "delete",
    "do",
    "double",
    "dynamic_cast",
    "else",
    "enum",
    "explicit",
    "export",
    "extern",
    "false",
    "float",
    "for",
    "friend",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "mutable",
    "namespace",
    "new",
    "noexcept",
    "nullptr",
    "operator",
    "private",
    "protected",
    "public",
    "register",
    "reinterpret_cast",
    "requires",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "static_assert",
    "static_cast",
    "struct",
    "switch",
    "template",
    "this",
    "thread_local",
    "throw",
    "true",
    "try",
    "typedef",
    "typeid",
    "typename",
    "union",
    "unsigned",
    "using",
    "virtual",
    "void",
    "volatile",
    "wchar_t",
    "while",
    "restrict",

    // Preprocessor specials.
    "define",
    "undef",
    "include",
    "include_next",
    "embed",
    "ifdef",
    "ifndef",
    "elif",
    "elifdef",
    "elifndef",
    "endif",
    "line",
    "error",
    "warning",
    "pragma",
    "once",
    "defined",
    "__has_include",
    "__has_include_next",
    "__has_embed",
    "__has_builtin",
    "__has_attribute",
    "__has_cpp_attribute",
    "__has_feature",
    "__has_extension",
    "__VA_ARGS__",
    "__VA_OPT__",
    "_Pragma",
    "__FILE__",
    "__BASE_FILE__",
    "__LINE__",
    "__DATE__",
    "__TIME__",
    "__COUNTER__",
    "__INCLUDE_LEVEL__",
    "limit",
    "prefix",
    "suffix",
    "if_empty",
};

static_assert(sizeof(known_names) / sizeof(known_names[0]) == sym_known_end - 1u,
              "known_names table must match known_sym_t exactly");

} // namespace

void seed_known_symbols(interner_t& interner) {
    if (interner.size() >= sym_known_end - 1u) {
        assert(interner.find("alignas") == sym_kw_alignas);
        assert(interner.find("if_empty") == sym_pp_if_empty);
        return;
    }

    assert(interner.size() == 0 && "seed_known_symbols requires an empty interner");

    for (u32 i = 0; i < sym_known_end - 1u; ++i) {
        sym_id_t id = interner.intern(known_names[i]);
        assert(id == i + 1u);
    }
}

std::string_view punct_spelling(tok_kind_t k) noexcept {
    switch (k) {
    case tok_kind_t::l_paren:            return "(";
    case tok_kind_t::r_paren:            return ")";
    case tok_kind_t::l_brace:            return "{";
    case tok_kind_t::r_brace:            return "}";
    case tok_kind_t::l_bracket:          return "[";
    case tok_kind_t::r_bracket:          return "]";
    case tok_kind_t::semi:               return ";";
    case tok_kind_t::comma:              return ",";
    case tok_kind_t::colon:              return ":";
    case tok_kind_t::colon_colon:        return "::";
    case tok_kind_t::question:           return "?";
    case tok_kind_t::dot:                return ".";
    case tok_kind_t::dot_star:           return ".*";
    case tok_kind_t::ellipsis:           return "...";
    case tok_kind_t::arrow:              return "->";
    case tok_kind_t::arrow_star:         return "->*";
    case tok_kind_t::tilde:              return "~";
    case tok_kind_t::bang:               return "!";
    case tok_kind_t::bang_eq:            return "!=";
    case tok_kind_t::eq:                 return "=";
    case tok_kind_t::eq_eq:              return "==";
    case tok_kind_t::plus:               return "+";
    case tok_kind_t::plus_plus:          return "++";
    case tok_kind_t::plus_eq:            return "+=";
    case tok_kind_t::minus:              return "-";
    case tok_kind_t::minus_minus:        return "--";
    case tok_kind_t::minus_eq:           return "-=";
    case tok_kind_t::star:               return "*";
    case tok_kind_t::star_eq:            return "*=";
    case tok_kind_t::slash:              return "/";
    case tok_kind_t::slash_eq:           return "/=";
    case tok_kind_t::percent:            return "%";
    case tok_kind_t::percent_eq:         return "%=";
    case tok_kind_t::amp:                return "&";
    case tok_kind_t::amp_amp:            return "&&";
    case tok_kind_t::amp_eq:             return "&=";
    case tok_kind_t::pipe:               return "|";
    case tok_kind_t::pipe_pipe:          return "||";
    case tok_kind_t::pipe_eq:            return "|=";
    case tok_kind_t::caret:              return "^";
    case tok_kind_t::caret_eq:           return "^=";
    case tok_kind_t::less:               return "<";
    case tok_kind_t::less_eq:            return "<=";
    case tok_kind_t::less_less:          return "<<";
    case tok_kind_t::less_less_eq:       return "<<=";
    case tok_kind_t::spaceship:          return "<=>";
    case tok_kind_t::greater:            return ">";
    case tok_kind_t::greater_eq:         return ">=";
    case tok_kind_t::greater_greater:    return ">>";
    case tok_kind_t::greater_greater_eq: return ">>=";
    case tok_kind_t::hash:               return "#";
    case tok_kind_t::hash_hash:          return "##";
    default:                             return {};
    }
}

std::string_view token_spelling(const token_t& tok, const interner_t& interner) noexcept {
    if (tok.sym != sym_invalid)
        return interner.view(tok.sym);

    return punct_spelling(tok.kind);
}

} // namespace xf
