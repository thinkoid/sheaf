#include "xf/front/parser.hh"

#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstring>
#include <string>

namespace xf {

namespace {

int binary_precedence(tok_kind_t k, binary_op_t& out_op) noexcept {
    switch (k) {
    case tok_kind_t::pipe_pipe:       out_op = binary_op_t::log_or;  return 2;
    case tok_kind_t::amp_amp:         out_op = binary_op_t::log_and; return 3;
    case tok_kind_t::pipe:            out_op = binary_op_t::bit_or;  return 4;
    case tok_kind_t::caret:           out_op = binary_op_t::bit_xor; return 5;
    case tok_kind_t::amp:             out_op = binary_op_t::bit_and; return 6;
    case tok_kind_t::eq_eq:           out_op = binary_op_t::eq;      return 7;
    case tok_kind_t::bang_eq:         out_op = binary_op_t::ne;      return 7;
    case tok_kind_t::less:            out_op = binary_op_t::lt;      return 8;
    case tok_kind_t::less_eq:         out_op = binary_op_t::le;      return 8;
    case tok_kind_t::greater:         out_op = binary_op_t::gt;      return 8;
    case tok_kind_t::greater_eq:      out_op = binary_op_t::ge;      return 8;
    case tok_kind_t::less_less:       out_op = binary_op_t::shl;     return 9;
    case tok_kind_t::greater_greater: out_op = binary_op_t::shr;     return 9;
    case tok_kind_t::plus:            out_op = binary_op_t::add;     return 10;
    case tok_kind_t::minus:           out_op = binary_op_t::sub;     return 10;
    case tok_kind_t::star:            out_op = binary_op_t::mul;     return 11;
    case tok_kind_t::slash:           out_op = binary_op_t::div;     return 11;
    case tok_kind_t::percent:         out_op = binary_op_t::mod;     return 11;
    default:                          return -1;
    }
}

bool match_assign_op(tok_kind_t k, assign_op_t& out_op) noexcept {
    switch (k) {
    case tok_kind_t::eq:                 out_op = assign_op_t::simple;  return true;
    case tok_kind_t::star_eq:            out_op = assign_op_t::mul;     return true;
    case tok_kind_t::slash_eq:           out_op = assign_op_t::div;     return true;
    case tok_kind_t::percent_eq:         out_op = assign_op_t::mod;     return true;
    case tok_kind_t::plus_eq:            out_op = assign_op_t::add;     return true;
    case tok_kind_t::minus_eq:           out_op = assign_op_t::sub;     return true;
    case tok_kind_t::less_less_eq:       out_op = assign_op_t::shl;     return true;
    case tok_kind_t::greater_greater_eq: out_op = assign_op_t::shr;     return true;
    case tok_kind_t::amp_eq:             out_op = assign_op_t::bit_and; return true;
    case tok_kind_t::caret_eq:           out_op = assign_op_t::bit_xor; return true;
    case tok_kind_t::pipe_eq:            out_op = assign_op_t::bit_or;  return true;
    default:                             return false;
    }
}

u32 unescaped_string_len(std::string_view lit) noexcept {
    std::size_t q0 = lit.find('"');
    std::size_t q1 = lit.rfind('"');
    if (q0 == std::string_view::npos || q1 <= q0)
        return 0u;

    u32 count = 0u;
    for (std::size_t i = q0 + 1u; i < q1; ++i) {
        if (lit[i] == '\\' && i + 1u < q1) {
            ++i;
            if (lit[i] == 'x') {
                while (i + 1u < q1 && std::isxdigit(static_cast<unsigned char>(lit[i + 1u])))
                    ++i;
            } else if (lit[i] >= '0' && lit[i] <= '7') {
                for (int k = 0; k < 2 && i + 1u < q1 && lit[i + 1u] >= '0' && lit[i + 1u] <= '7'; ++k)
                    ++i;
            }
        }
        ++count;
    }

    return count;
}

u64 decode_char_literal(std::string_view s) noexcept {
    std::size_t q = s.find('\'');
    if (q == std::string_view::npos || q + 1u >= s.size())
        return 0u;

    std::size_t i = q + 1u;
    if (s[i] == '\\' && i + 1u < s.size()) {
        ++i;
        char e = s[i++];
        switch (e) {
        case 'n':  return '\n';
        case 'r':  return '\r';
        case 't':  return '\t';
        case 'v':  return '\v';
        case 'f':  return '\f';
        case 'a':  return '\a';
        case 'b':  return '\b';
        case '\\': return '\\';
        case '\'': return '\'';
        case '"':  return '"';
        case '?':  return '?';
        case 'x': {
            u64 v = 0u;
            while (i < s.size() && s[i] != '\'') {
                char c = s[i++];
                if (c >= '0' && c <= '9')
                    v = (v << 4) | static_cast<u64>(c - '0');
                else if (c >= 'a' && c <= 'f')
                    v = (v << 4) | static_cast<u64>(10 + (c - 'a'));
                else if (c >= 'A' && c <= 'F')
                    v = (v << 4) | static_cast<u64>(10 + (c - 'A'));
                else
                    break;
            }
            return v;
        }
        default:
            if (e >= '0' && e <= '7') {
                u64 v = static_cast<u64>(e - '0');
                for (int k = 0; k < 2 && i < s.size() && s[i] >= '0' && s[i] <= '7'; ++k, ++i)
                    v = (v << 3) | static_cast<u64>(s[i] - '0');
                return v;
            }
            return static_cast<u8>(e);
        }
    }

    return static_cast<u8>(s[i]);
}

} // namespace

parser_t::parser_t(std::span<const token_t> tokens, sema_t& sema)
    : m_toks(tokens),
      m_sema(sema) {
    cache_extension_syms();
}

void parser_t::cache_extension_syms() {
    interner_t& in = m_sema.interner();

    m_s_Bool               = in.intern("_Bool");
    m_s_Alignas            = in.intern("_Alignas");
    m_s_Alignof            = in.intern("_Alignof");
    m_s_Static_assert      = in.intern("_Static_assert");
    m_s_Thread_local       = in.intern("_Thread_local");
    m_s_Noreturn           = in.intern("_Noreturn");
    m_s_Atomic             = in.intern("_Atomic");
    m_s_Generic            = in.intern("_Generic");
    m_s_Complex            = in.intern("_Complex");
    m_s_Float32            = in.intern("_Float32");
    m_s_Float64            = in.intern("_Float64");
    m_s_Float128           = in.intern("_Float128");
    m_s_Float32x           = in.intern("_Float32x");
    m_s_Float64x           = in.intern("_Float64x");
    m_s_typeof             = in.intern("typeof");
    m_s___typeof           = in.intern("__typeof");
    m_s___typeof__         = in.intern("__typeof__");
    m_s___extension__      = in.intern("__extension__");
    m_s___attribute        = in.intern("__attribute");
    m_s___attribute__      = in.intern("__attribute__");
    m_s___restrict         = in.intern("__restrict");
    m_s___restrict__       = in.intern("__restrict__");
    m_s___inline           = in.intern("__inline");
    m_s___inline__         = in.intern("__inline__");
    m_s___const            = in.intern("__const");
    m_s___const__          = in.intern("__const__");
    m_s___volatile         = in.intern("__volatile");
    m_s___volatile__       = in.intern("__volatile__");
    m_s___signed           = in.intern("__signed");
    m_s___signed__         = in.intern("__signed__");
    m_s___asm              = in.intern("__asm");
    m_s___asm__            = in.intern("__asm__");
    m_s___int128           = in.intern("__int128");
    m_s___int128_t         = in.intern("__int128_t");
    m_s___uint128_t        = in.intern("__uint128_t");
    m_s___builtin_va_list  = in.intern("__builtin_va_list");
    m_s___builtin_va_arg   = in.intern("__builtin_va_arg");
    m_s___builtin_offsetof = in.intern("__builtin_offsetof");
    m_s_packed             = in.intern("packed");
    m_s___packed__         = in.intern("__packed__");
    m_s_aligned            = in.intern("aligned");
    m_s___aligned__        = in.intern("__aligned__");
}

const token_t& parser_t::cur() const noexcept {
    static constexpr token_t eof_tok{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0};
    if (m_pos < m_toks.size())
        return m_toks[m_pos];

    return eof_tok;
}

const token_t& parser_t::peek(std::size_t ahead) const noexcept {
    static constexpr token_t eof_tok{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0};
    if (m_pos + ahead < m_toks.size())
        return m_toks[m_pos + ahead];

    return eof_tok;
}

const token_t& parser_t::advance() noexcept {
    const token_t& t = cur();
    if (m_pos < m_toks.size() && t.kind != tok_kind_t::eof)
        ++m_pos;

    return t;
}

bool parser_t::match(tok_kind_t k) noexcept {
    if (kind() == k) {
        advance();
        return true;
    }

    return false;
}

bool parser_t::expect(tok_kind_t k, std::string_view what) {
    if (kind() == k) {
        advance();
        return true;
    }

    span_t sp{cur().offset, cur().offset + cur().len};
    m_sema.error(sp, "expected " + std::string(what));

    return false;
}

void parser_t::skip_balanced() noexcept {
    if (!is_open_bracket(kind()))
        return;

    // O(1) skip using pre-linked bracket distance in token_t::ival.
    i64 delta = cur().ival;
    if (delta > 0 && m_pos + static_cast<std::size_t>(delta) < m_toks.size()) {
        m_pos += static_cast<std::size_t>(delta) + 1u;
        return;
    }

    tok_kind_t open  = kind();
    tok_kind_t close = matching_close(open);
    u32        depth = 1u;
    advance();

    while (!at_eof() && depth > 0) {
        if (kind() == open)
            ++depth;
        else if (kind() == close)
            --depth;
        advance();
    }
}

void parser_t::skip_attributes() {
    for (;;) {
        if (at_sym(m_s___extension__)) {
            advance();
            continue;
        }

        if (at_sym(m_s___attribute) || at_sym(m_s___attribute__)) {
            advance();
            if (kind() == tok_kind_t::l_paren)
                skip_balanced();
            continue;
        }

        // C23 [[...]] attribute specifier sequence.
        if (kind() == tok_kind_t::l_bracket && peek().kind == tok_kind_t::l_bracket) {
            skip_balanced();
            continue;
        }

        break;
    }
}

void parser_t::skip_asm_label() {
    if (at_sym(sym_kw_asm) || at_sym(m_s___asm) || at_sym(m_s___asm__)) {
        advance();
        if (kind() == tok_kind_t::l_paren)
            skip_balanced();
    }
}

void parser_t::sync_to_stmt_or_semi() noexcept {
    while (!at_eof() && kind() != tok_kind_t::semi && kind() != tok_kind_t::r_brace) {
        if (is_open_bracket(kind()))
            skip_balanced();
        else
            advance();
    }

    if (kind() == tok_kind_t::semi)
        advance();
}

bool parser_t::is_type_qualifier(sym_id_t s) const noexcept {
    return s == sym_kw_const || s == m_s___const || s == m_s___const__
        || s == sym_kw_volatile || s == m_s___volatile || s == m_s___volatile__
        || s == sym_kw_restrict || s == m_s___restrict || s == m_s___restrict__
        || s == m_s_Atomic;
}

bool parser_t::is_storage_spec(sym_id_t s) const noexcept {
    return s == sym_kw_typedef || s == sym_kw_extern || s == sym_kw_static
        || s == sym_kw_auto || s == sym_kw_register
        || s == sym_kw_inline || s == m_s___inline || s == m_s___inline__
        || s == sym_kw_thread_local || s == m_s_Thread_local
        || s == m_s_Noreturn;
}

bool parser_t::is_type_spec_start() const noexcept {
    if (kind() != tok_kind_t::ident)
        return false;

    sym_id_t s = cur().sym;

    if (s == sym_kw_void || s == sym_kw_char || s == sym_kw_short || s == sym_kw_int
        || s == sym_kw_long || s == sym_kw_signed || s == m_s___signed || s == m_s___signed__
        || s == sym_kw_unsigned || s == sym_kw_float || s == sym_kw_double
        || s == sym_kw_bool || s == m_s_Bool || s == sym_kw_struct || s == sym_kw_union
        || s == sym_kw_enum || s == m_s_Float32 || s == m_s_Float64 || s == m_s_Float128
        || s == m_s_Float32x || s == m_s_Float64x || s == m_s___int128
        || s == m_s___int128_t || s == m_s___uint128_t || s == m_s___builtin_va_list
        || s == m_s_typeof || s == m_s___typeof || s == m_s___typeof__ || s == m_s_Complex) {
        return true;
    }

    return m_sema.is_typedef(s);
}

bool parser_t::is_decl_spec_start() const noexcept {
    if (kind() == tok_kind_t::l_bracket && peek().kind == tok_kind_t::l_bracket)
        return true;

    if (kind() != tok_kind_t::ident)
        return false;

    sym_id_t s = cur().sym;
    if (s == m_s___extension__ || s == m_s___attribute || s == m_s___attribute__
        || s == sym_kw_alignas || s == m_s_Alignas
        || s == sym_kw_static_assert || s == m_s_Static_assert) {
        return true;
    }

    return is_storage_spec(s) || is_type_qualifier(s) || is_type_spec_start();
}

bool parser_t::try_parse_paren_type_name(type_t*& out_ty) {
    if (kind() != tok_kind_t::l_paren)
        return false;

    auto tx = m_sema.undo().begin();
    m_sema.undo().save(m_pos);

    bool prev_spec = m_sema.speculating();
    m_sema.set_speculating(true);

    advance(); // '('
    if (!is_decl_spec_start()) {
        m_sema.set_speculating(prev_spec);
        return false; // tx rolls back m_pos
    }

    type_t* ty = parse_type_name();
    bool    ok = (ty != nullptr && !ty->is_error() && kind() == tok_kind_t::r_paren);
    if (ok) {
        advance(); // ')'
        out_ty = ty;
        m_sema.set_speculating(prev_spec);
        tx.commit();
        return true;
    }

    m_sema.set_speculating(prev_spec);

    return false; // tx rolls back m_pos and any tentative scope tags
}

parser_t::decl_spec_t parser_t::parse_decl_specs() {
    decl_spec_t ds;
    u8          quals      = qual_none;
    type_t*     explicit_t = nullptr;

    bool saw_void     = false;
    bool saw_bool     = false;
    bool saw_char     = false;
    bool saw_short    = false;
    bool saw_int      = false;
    int  long_count   = 0;
    bool saw_signed   = false;
    bool saw_unsigned = false;
    bool saw_float    = false;
    bool saw_double   = false;
    bool saw_int128   = false;
    bool saw_f128     = false;

    auto parse_gnu_attrs = [&]() {
        while (at_sym(m_s___attribute) || at_sym(m_s___attribute__)) {
            advance();
            if (kind() != tok_kind_t::l_paren)
                continue;

            std::size_t start_p = m_pos;
            skip_balanced();
            std::size_t end_p = m_pos;

            // Inspect attribute token span for packed / aligned.
            for (std::size_t k = start_p; k < end_p; ++k) {
                if (m_toks[k].kind != tok_kind_t::ident)
                    continue;
                sym_id_t asym = m_toks[k].sym;
                if (asym == m_s_packed || asym == m_s___packed__) {
                    ds.is_packed = true;
                } else if ((asym == m_s_aligned || asym == m_s___aligned__)
                           && k + 2u < end_p && m_toks[k + 1u].kind == tok_kind_t::l_paren
                           && m_toks[k + 2u].kind == tok_kind_t::pp_number) {
                    u32 aln = static_cast<u32>(std::strtoull(
                        std::string(m_sema.interner().view(m_toks[k + 2u].sym)).c_str(), nullptr, 0));
                    if (aln > ds.align_override)
                        ds.align_override = aln;
                }
            }
        }
    };

    for (;;) {
        if (kind() == tok_kind_t::l_bracket && peek().kind == tok_kind_t::l_bracket) {
            skip_balanced();
            continue;
        }

        if (kind() != tok_kind_t::ident)
            break;

        sym_id_t s = cur().sym;

        if (s == m_s___extension__) {
            advance();
            continue;
        }

        if (s == m_s___attribute || s == m_s___attribute__) {
            parse_gnu_attrs();
            continue;
        }

        if (s == sym_kw_alignas || s == m_s_Alignas) {
            advance();
            if (kind() == tok_kind_t::l_paren) {
                type_t* aln_ty = nullptr;
                if (try_parse_paren_type_name(aln_ty)) {
                    ds.align_override = std::max(ds.align_override, aln_ty->align);
                } else {
                    advance(); // '('
                    expr_t*     e  = parse_assignment_expr();
                    const_val_t cv = m_sema.eval_const_int(e);
                    if (cv.valid && cv.val > 0)
                        ds.align_override = std::max(ds.align_override, static_cast<u32>(cv.val));
                    expect(tok_kind_t::r_paren, "')'");
                }
            }
            continue;
        }

        // Storage class specifiers.
        if (s == sym_kw_typedef) { ds.storage |= sc_typedef; advance(); continue; }
        if (s == sym_kw_extern)  { ds.storage |= sc_extern;  advance(); continue; }
        if (s == sym_kw_static)  { ds.storage |= sc_static;  advance(); continue; }
        if (s == sym_kw_auto)    { ds.storage |= sc_auto;    advance(); continue; }
        if (s == sym_kw_register){ ds.storage |= sc_register;advance(); continue; }
        if (s == sym_kw_inline || s == m_s___inline || s == m_s___inline__) {
            ds.storage |= sc_inline;
            advance();
            continue;
        }
        if (s == sym_kw_thread_local || s == m_s_Thread_local) {
            ds.storage |= sc_thread_local;
            advance();
            continue;
        }
        if (s == m_s_Noreturn) {
            ds.storage |= sc_noreturn;
            advance();
            continue;
        }

        // Type qualifiers.
        if (s == sym_kw_const || s == m_s___const || s == m_s___const__) {
            quals |= qual_const;
            advance();
            continue;
        }
        if (s == sym_kw_volatile || s == m_s___volatile || s == m_s___volatile__) {
            quals |= qual_volatile;
            advance();
            continue;
        }
        if (s == sym_kw_restrict || s == m_s___restrict || s == m_s___restrict__) {
            quals |= qual_restrict;
            advance();
            continue;
        }
        if (s == m_s_Atomic) {
            advance();
            if (kind() == tok_kind_t::l_paren) {
                type_t* inner = nullptr;
                if (try_parse_paren_type_name(inner)) {
                    explicit_t = m_sema.types().qual_of(inner, qual_atomic);
                    continue;
                }
            }
            quals |= qual_atomic;
            continue;
        }

        // Primitive type specifiers.
        if (s == sym_kw_void)    { saw_void = true; advance(); continue; }
        if (s == sym_kw_bool || s == m_s_Bool) { saw_bool = true; advance(); continue; }
        if (s == sym_kw_char)    { saw_char = true; advance(); continue; }
        if (s == sym_kw_short)   { saw_short = true; advance(); continue; }
        if (s == sym_kw_int)     { saw_int = true; advance(); continue; }
        if (s == sym_kw_long)    { ++long_count; advance(); continue; }
        if (s == sym_kw_signed || s == m_s___signed || s == m_s___signed__) {
            saw_signed = true;
            advance();
            continue;
        }
        if (s == sym_kw_unsigned){ saw_unsigned = true; advance(); continue; }
        if (s == sym_kw_float || s == m_s_Float32) { saw_float = true; advance(); continue; }
        if (s == sym_kw_double || s == m_s_Float64 || s == m_s_Float32x) {
            saw_double = true;
            advance();
            continue;
        }
        if (s == m_s_Float128 || s == m_s_Float64x) { saw_f128 = true; advance(); continue; }
        if (s == m_s___int128 || s == m_s___int128_t) { saw_int128 = true; advance(); continue; }
        if (s == m_s___uint128_t) { saw_int128 = true; saw_unsigned = true; advance(); continue; }
        if (s == m_s_Complex) { advance(); continue; }
        if (s == m_s___builtin_va_list) {
            explicit_t = m_sema.types().va_list_ty();
            advance();
            continue;
        }

        if (s == sym_kw_struct || s == sym_kw_union) {
            explicit_t = parse_record_spec(s == sym_kw_union);
            continue;
        }

        if (s == sym_kw_enum) {
            explicit_t = parse_enum_spec();
            continue;
        }

        if (s == m_s_typeof || s == m_s___typeof || s == m_s___typeof__) {
            advance();
            type_t* inner = nullptr;
            if (try_parse_paren_type_name(inner)) {
                explicit_t = inner;
            } else if (match(tok_kind_t::l_paren)) {
                expr_t* e  = parse_expression();
                explicit_t = e->type;
                expect(tok_kind_t::r_paren, "')'");
            }
            continue;
        }

        // Typedef name only if no other type specifier has been seen yet.
        bool any_ts = explicit_t != nullptr || saw_void || saw_bool || saw_char || saw_short
                   || saw_int || long_count > 0 || saw_signed || saw_unsigned || saw_float
                   || saw_double || saw_int128 || saw_f128;

        if (!any_ts && m_sema.is_typedef(s)) {
            decl_t* td = m_sema.lookup_ordinary(s);
            explicit_t = td->type;
            advance();
            continue;
        }

        break;
    }

    type_system_t& ts = m_sema.types();
    type_t*        ty = explicit_t;

    if (ty == nullptr) {
        if (saw_void) {
            ty = ts.void_ty();
        } else if (saw_bool) {
            ty = ts.bool_ty();
        } else if (saw_f128) {
            ty = ts.float128_ty();
        } else if (saw_double) {
            ty = long_count > 0 ? ts.ldouble_ty() : ts.double_ty();
        } else if (saw_float) {
            ty = ts.float_ty();
        } else if (saw_int128) {
            ty = saw_unsigned ? ts.uint128_ty() : ts.int128_ty();
        } else if (saw_char) {
            if (saw_signed)
                ty = ts.schar_ty();
            else if (saw_unsigned)
                ty = ts.uchar_ty();
            else
                ty = ts.char_ty();
        } else if (saw_short) {
            ty = saw_unsigned ? ts.ushort_ty() : ts.short_ty();
        } else if (long_count >= 2) {
            ty = saw_unsigned ? ts.ullong_ty() : ts.llong_ty();
        } else if (long_count == 1) {
            ty = saw_unsigned ? ts.ulong_ty() : ts.long_ty();
        } else if (saw_unsigned) {
            ty = ts.uint_ty();
        } else {
            ty = ts.int_ty();
        }
    }

    ds.base_type = quals != qual_none ? ts.qual_of(ty, quals) : ty;

    return ds;
}

type_t* parser_t::parse_record_spec(bool is_union) {
    u32 kw_off = cur().offset;
    advance(); // 'struct' or 'union'

    bool packed_attr = false;
    u32  min_align   = 1u;

    auto scan_record_attrs = [&]() {
        while (at_sym(m_s___attribute) || at_sym(m_s___attribute__)) {
            advance();
            if (kind() != tok_kind_t::l_paren)
                continue;
            std::size_t s0 = m_pos;
            skip_balanced();
            for (std::size_t k = s0; k < m_pos; ++k) {
                if (m_toks[k].kind != tok_kind_t::ident)
                    continue;
                if (m_toks[k].sym == m_s_packed || m_toks[k].sym == m_s___packed__) {
                    packed_attr = true;
                } else if ((m_toks[k].sym == m_s_aligned || m_toks[k].sym == m_s___aligned__)
                           && k + 2u < m_pos && m_toks[k + 1u].kind == tok_kind_t::l_paren
                           && m_toks[k + 2u].kind == tok_kind_t::pp_number) {
                    u32 aln = static_cast<u32>(std::strtoull(
                        std::string(m_sema.interner().view(m_toks[k + 2u].sym)).c_str(), nullptr, 0));
                    if (aln > min_align)
                        min_align = aln;
                }
            }
        }
    };

    scan_record_attrs();

    sym_id_t tag_name = sym_invalid;
    if (kind() == tok_kind_t::ident) {
        tag_name = cur().sym;
        advance();
    }

    scan_record_attrs();

    bool           has_body = (kind() == tok_kind_t::l_brace);
    record_decl_t* rec      = nullptr;

    if (tag_name != sym_invalid) {
        decl_t* existing = has_body ? m_sema.lookup_tag_current(tag_name) : m_sema.lookup_tag(tag_name);
        if (existing != nullptr && existing->kind == decl_kind_t::record_decl) {
            rec = existing->record;
        } else {
            rec          = m_sema.types().make_record(tag_name, is_union, span_t{kw_off, kw_off + 6u});
            decl_t* tagd = m_sema.make_decl(decl_kind_t::record_decl, tag_name,
                                            span_t{kw_off, kw_off + 6u}, rec->self_type);
            tagd->record = rec;
            m_sema.declare_tag(tagd);
        }
    } else {
        rec = m_sema.types().make_record(sym_invalid, is_union, span_t{kw_off, kw_off + 6u});
    }

    if (!has_body)
        return rec->self_type;

    advance(); // '{'
    std::vector<field_t> fields;

    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (match(tok_kind_t::semi))
            continue;

        if (at_sym(sym_kw_static_assert) || at_sym(m_s_Static_assert)) {
            parse_static_assert();
            continue;
        }

        decl_spec_t mspec = parse_decl_specs();
        if (mspec.align_override > min_align)
            min_align = mspec.align_override;

        // Anonymous struct/union member (`struct { int x; };`).
        if (kind() == tok_kind_t::semi) {
            advance();
            if (mspec.base_type != nullptr && mspec.base_type->is_record()) {
                field_t f;
                f.name           = sym_invalid;
                f.type           = mspec.base_type;
                f.is_anon_record = true;
                fields.push_back(f);
            }
            continue;
        }

        for (;;) {
            field_t f;
            f.span = span_t{cur().offset, cur().offset + cur().len};

            if (kind() == tok_kind_t::colon) {
                // Unnamed bitfield (`int : 0;` or `unsigned : 3;`).
                advance();
                f.name        = sym_invalid;
                f.type        = mspec.base_type;
                f.is_bitfield = true;
                expr_t*     w = parse_ternary_expr();
                const_val_t c = m_sema.eval_const_int(w);
                if (!c.valid || c.val < 0 || static_cast<u64>(c.val) > f.type->size * 8u) {
                    m_sema.error(f.span, "invalid bit-field width");
                } else {
                    f.bit_width = static_cast<u16>(c.val);
                }
                fields.push_back(f);
            } else {
                declarator_res_t d = parse_declarator(mspec.base_type, false);
                f.name             = d.name;
                f.type             = d.type;
                f.span             = d.name_span;

                if (match(tok_kind_t::colon)) {
                    f.is_bitfield = true;
                    expr_t*     w = parse_ternary_expr();
                    const_val_t c = m_sema.eval_const_int(w);
                    if (!c.valid || c.val < 0
                        || (f.name != sym_invalid && c.val == 0)
                        || static_cast<u64>(c.val) > f.type->size * 8u) {
                        m_sema.error(f.span, "invalid bit-field width");
                    } else {
                        f.bit_width = static_cast<u16>(c.val);
                    }
                }

                skip_attributes();
                fields.push_back(f);
            }

            if (!match(tok_kind_t::comma))
                break;
        }

        expect(tok_kind_t::semi, "';' after member declaration");
    }

    expect(tok_kind_t::r_brace, "'}' after record body");
    scan_record_attrs();

    if (packed_attr)
        rec->is_packed = true;

    m_sema.types().layout_record(rec, fields, min_align);

    return rec->self_type;
}

type_t* parser_t::parse_enum_spec() {
    u32 kw_off = cur().offset;
    advance(); // 'enum'
    skip_attributes();

    sym_id_t tag_name = sym_invalid;
    if (kind() == tok_kind_t::ident) {
        tag_name = cur().sym;
        advance();
    }

    // Optional C23 fixed underlying type: `enum E : unsigned short { ... }`.
    type_t* fixed_underlying = nullptr;
    if (match(tok_kind_t::colon))
        fixed_underlying = parse_decl_specs().base_type;

    bool         has_body = (kind() == tok_kind_t::l_brace);
    enum_decl_t* enm      = nullptr;

    if (tag_name != sym_invalid) {
        decl_t* existing = has_body ? m_sema.lookup_tag_current(tag_name) : m_sema.lookup_tag(tag_name);
        if (existing != nullptr && existing->kind == decl_kind_t::enum_decl) {
            enm = existing->enm;
        } else {
            enm          = m_sema.types().make_enum(tag_name, span_t{kw_off, kw_off + 4u});
            decl_t* tagd = m_sema.make_decl(decl_kind_t::enum_decl, tag_name,
                                            span_t{kw_off, kw_off + 4u}, enm->self_type);
            tagd->enm = enm;
            m_sema.declare_tag(tagd);
        }
    } else {
        enm = m_sema.types().make_enum(sym_invalid, span_t{kw_off, kw_off + 4u});
    }

    if (fixed_underlying != nullptr) {
        enm->underlying       = fixed_underlying;
        enm->self_type->size  = fixed_underlying->size;
        enm->self_type->align = fixed_underlying->align;
    }

    if (!has_body)
        return enm->self_type;

    advance(); // '{'
    std::vector<enum_const_t> items;
    i64                       next_val = 0;

    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (kind() != tok_kind_t::ident) {
            m_sema.error(span_t{cur().offset, cur().offset + cur().len}, "expected enumerator name");
            break;
        }

        sym_id_t ename = cur().sym;
        span_t   esp{cur().offset, cur().offset + cur().len};
        advance();
        skip_attributes();

        if (match(tok_kind_t::eq)) {
            expr_t*     e  = parse_assignment_expr();
            const_val_t cv = m_sema.eval_const_int(e);
            if (cv.valid)
                next_val = cv.val;
            else
                m_sema.error(esp, "enumerator value is not an integer constant expression");
        }

        items.push_back(enum_const_t{ename, next_val, esp});

        decl_t* cd     = m_sema.make_decl(decl_kind_t::enum_const_decl, ename, esp, m_sema.types().int_ty());
        cd->enum_value = next_val;
        m_sema.declare_ordinary(cd);

        ++next_val;
        if (!match(tok_kind_t::comma))
            break;
    }

    expect(tok_kind_t::r_brace, "'}' after enum body");

    enm->item_count  = static_cast<u32>(items.size());
    enm->is_complete = true;
    if (!items.empty()) {
        enm->items = m_sema.tu().sema_arena.alloc_array<enum_const_t>(items.size());
        std::memcpy(enm->items, items.data(), items.size() * sizeof(enum_const_t));
    }

    return enm->self_type;
}

parser_t::declarator_res_t parser_t::parse_declarator(type_t* base_type,
                                                      bool    allow_abstract,
                                                      bool    require_abstract) {
    struct postfix_t {
        bool                      is_func     = false;
        bool                      has_size    = false;
        bool                      is_vla      = false;
        u64                       array_count = 0;
        bool                      is_variadic = false;
        bool                      is_knr      = false;
        std::vector<param_info_t> params;
    };

    struct frame_t {
        std::vector<u8>        ptrs;
        std::vector<postfix_t> postfixes;
    };

    sym_id_t                  found_name = sym_invalid;
    span_t                    found_span{};
    std::vector<param_info_t> outer_fn_params;
    bool                      outer_has_fn = false;

    auto parse_frame = [&](auto&& self, std::vector<frame_t>& frames) -> void {
        frame_t fr;

        // Leading pointer chain (`* const restrict *`).
        while (match(tok_kind_t::star)) {
            u8 pq = qual_none;
            for (;;) {
                skip_attributes();
                if (kind() == tok_kind_t::ident && is_type_qualifier(cur().sym)) {
                    sym_id_t s = cur().sym;
                    if (s == sym_kw_const || s == m_s___const || s == m_s___const__)
                        pq |= qual_const;
                    else if (s == sym_kw_volatile || s == m_s___volatile || s == m_s___volatile__)
                        pq |= qual_volatile;
                    else if (s == sym_kw_restrict || s == m_s___restrict || s == m_s___restrict__)
                        pq |= qual_restrict;
                    else if (s == m_s_Atomic)
                        pq |= qual_atomic;
                    advance();
                    continue;
                }
                break;
            }
            fr.ptrs.push_back(pq);
        }

        skip_attributes();

        // Direct declarator: nested `(...)` or identifier.
        bool is_grouped_decl = false;
        if (kind() == tok_kind_t::l_paren) {
            // Distinguish grouped nested declarator from abstract function parameter list.
            const token_t& nxt = peek();
            if (nxt.kind == tok_kind_t::star || nxt.kind == tok_kind_t::l_paren
                || nxt.kind == tok_kind_t::l_bracket) {
                is_grouped_decl = true;
            } else if (nxt.kind == tok_kind_t::ident && !require_abstract) {
                std::size_t saved = m_pos;
                ++m_pos;
                bool looks_like_param = is_decl_spec_start();
                m_pos                 = saved;
                if (!looks_like_param)
                    is_grouped_decl = true;
            }
        }

        std::size_t inner_idx = frames.size();
        if (is_grouped_decl) {
            advance(); // '('
            self(self, frames);
            expect(tok_kind_t::r_paren, "')' in declarator");
        } else if (!require_abstract && kind() == tok_kind_t::ident) {
            found_name = cur().sym;
            found_span = span_t{cur().offset, cur().offset + cur().len};
            advance();
        } else if (!allow_abstract && !require_abstract) {
            // Permit empty declarator for standalone tag decls handled by caller.
        }

        // Trailing postfix array `[...]` and function `(...)` suffixes.
        for (;;) {
            if (match(tok_kind_t::l_bracket)) {
                postfix_t pf;
                pf.is_func = false;

                // Optional C99 `[static const N]` qualifiers.
                while (kind() == tok_kind_t::ident
                       && (cur().sym == sym_kw_static || is_type_qualifier(cur().sym))) {
                    advance();
                }

                if (match(tok_kind_t::star)) {
                    pf.is_vla = true;
                } else if (kind() != tok_kind_t::r_bracket) {
                    expr_t*     len_ex = parse_assignment_expr();
                    const_val_t cv     = m_sema.eval_const_int(len_ex);
                    if (cv.valid && cv.val >= 0) {
                        pf.has_size    = true;
                        pf.array_count = static_cast<u64>(cv.val);
                    } else {
                        pf.is_vla = true;
                    }
                }

                expect(tok_kind_t::r_bracket, "']'");
                fr.postfixes.push_back(std::move(pf));
                continue;
            }

            if (match(tok_kind_t::l_paren)) {
                postfix_t pf;
                pf.is_func = true;

                if (kind() == tok_kind_t::r_paren) {
                    pf.is_knr = true;
                    advance();
                } else if (at_sym(sym_kw_void) && peek().kind == tok_kind_t::r_paren) {
                    advance(); // 'void'
                    advance(); // ')'
                } else if (!is_decl_spec_start() && kind() != tok_kind_t::ellipsis) {
                    // K&R identifier-only parameter list: `int f(a, b) int a; int b; { ... }`
                    pf.is_knr = true;
                    while (!at_eof() && kind() != tok_kind_t::r_paren) {
                        if (kind() == tok_kind_t::ident) {
                            pf.params.push_back(param_info_t{
                                cur().sym,
                                m_sema.types().int_ty(),
                                span_t{cur().offset, cur().offset + cur().len},
                            });
                            advance();
                        }
                        if (!match(tok_kind_t::comma))
                            break;
                    }
                    expect(tok_kind_t::r_paren, "')'");
                } else {
                    while (!at_eof() && kind() != tok_kind_t::r_paren) {
                        if (match(tok_kind_t::ellipsis)) {
                            pf.is_variadic = true;
                            break;
                        }

                        decl_spec_t      pspec = parse_decl_specs();
                        declarator_res_t pdecl = parse_declarator(pspec.base_type, true);
                        type_t*          pty   = pdecl.type;

                        // C parameter adjustment: array -> ptr, func -> func ptr.
                        if (pty->is_array() || pty->is_func())
                            pty = m_sema.types().decay(pty);

                        pf.params.push_back(param_info_t{pdecl.name, pty, pdecl.name_span});
                        skip_attributes();

                        if (!match(tok_kind_t::comma))
                            break;
                    }
                    expect(tok_kind_t::r_paren, "')'");
                }

                fr.postfixes.push_back(std::move(pf));
                continue;
            }

            break;
        }

        // Insert outer frame BEFORE its inner frames so applying frames[0..n-1]
        // builds the exact outside-in C spiral type.
        frames.insert(frames.begin() + static_cast<std::ptrdiff_t>(inner_idx), std::move(fr));
    };

    std::vector<frame_t> frames;
    parse_frame(parse_frame, frames);

    type_t* cur_ty = base_type;
    for (std::size_t fi = 0; fi < frames.size(); ++fi) {
        const frame_t& fr = frames[fi];

        for (u8 pq : fr.ptrs)
            cur_ty = m_sema.types().qual_of(m_sema.types().ptr_of(cur_ty), pq);

        for (std::size_t pi = fr.postfixes.size(); pi > 0; --pi) {
            const postfix_t& pf = fr.postfixes[pi - 1u];
            if (pf.is_func) {
                std::vector<type_t*> ptypes;
                ptypes.reserve(pf.params.size());
                for (const auto& p : pf.params)
                    ptypes.push_back(p.type);

                cur_ty = m_sema.types().func_of(cur_ty, ptypes, pf.is_variadic, pf.is_knr);
                if (fi + 1u == frames.size() && pi == 1u) {
                    outer_fn_params = pf.params;
                    outer_has_fn    = true;
                }
            } else {
                cur_ty = m_sema.types().array_of(cur_ty, pf.array_count, pf.has_size, pf.is_vla);
            }
        }
    }

    declarator_res_t res;
    res.name        = found_name;
    res.name_span   = found_span;
    res.type        = cur_ty;
    res.fn_params   = std::move(outer_fn_params);
    res.has_fn_decl = outer_has_fn;

    return res;
}

type_t* parser_t::parse_type_name() {
    decl_spec_t      ds = parse_decl_specs();
    declarator_res_t d  = parse_declarator(ds.base_type, true, true);

    return d.type;
}

void parser_t::parse_static_assert() {
    span_t sp{cur().offset, cur().offset + cur().len};
    advance(); // '_Static_assert' / 'static_assert'

    expect(tok_kind_t::l_paren, "'('");
    expr_t*     cond = parse_assignment_expr();
    std::string msg  = "static assertion failed";

    if (match(tok_kind_t::comma) && kind() == tok_kind_t::str_lit) {
        expr_t* s = parse_string_lits();
        msg       = std::string(m_sema.interner().view(s->str_lit.sym));
    }

    expect(tok_kind_t::r_paren, "')'");
    expect(tok_kind_t::semi, "';'");

    const_val_t cv = m_sema.eval_const_int(cond);
    if (!cv.valid) {
        m_sema.error(sp, "static assertion expression is not an integer constant expression");
    } else if (cv.val == 0) {
        m_sema.error(sp, "static assertion failed: " + msg);
    }
}

expr_t* parser_t::parse_init_list(type_t* target_ty) {
    u32 start_off = cur().offset;
    advance(); // '{'

    std::vector<expr_t*> items;

    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (kind() == tok_kind_t::dot || kind() == tok_kind_t::l_bracket) {
            // Designated initializer (`.field = val`, `[idx] = val`, nested `.a[0].b = val`).
            u32      des_off  = cur().offset;
            sym_id_t field_s  = sym_invalid;
            u64      idx_val  = 0u;
            bool     is_index = false;

            while (kind() == tok_kind_t::dot || kind() == tok_kind_t::l_bracket) {
                if (match(tok_kind_t::dot)) {
                    if (kind() == tok_kind_t::ident) {
                        field_s  = cur().sym;
                        is_index = false;
                        advance();
                    }
                } else if (match(tok_kind_t::l_bracket)) {
                    expr_t*     ie = parse_ternary_expr();
                    const_val_t cv = m_sema.eval_const_int(ie);
                    idx_val        = cv.valid ? static_cast<u64>(cv.val) : 0u;
                    is_index       = true;
                    if (match(tok_kind_t::ellipsis)) {
                        // GNU range designator `[lo ... hi]`.
                        parse_ternary_expr();
                    }
                    expect(tok_kind_t::r_bracket, "']'");
                }
            }

            match(tok_kind_t::eq);
            expr_t* val = parse_initializer(nullptr);

            expr_t* de            = m_sema.make_expr(expr_kind_t::designated_init,
                                                     span_t{des_off, cur().offset}, val->type);
            de->designated.value  = val;
            de->designated.field  = field_s;
            de->designated.index  = idx_val;
            if (is_index)
                de->flags |= ef_idx_des;
            items.push_back(de);
        } else {
            items.push_back(parse_initializer(nullptr));
        }

        if (!match(tok_kind_t::comma))
            break;
    }

    u32 end_off = cur().offset + cur().len;
    expect(tok_kind_t::r_brace, "'}'");

    expr_t* e           = m_sema.make_expr(expr_kind_t::init_list, span_t{start_off, end_off},
                                           target_ty != nullptr ? target_ty : m_sema.types().void_ty());
    e->aux              = static_cast<u32>(items.size());
    e->init_list.target = target_ty;

    if (!items.empty()) {
        e->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(items.size());
        std::memcpy(e->init_list.items, items.data(), items.size() * sizeof(expr_t*));
    }

    return e;
}

expr_t* parser_t::parse_initializer(type_t* target_ty) {
    if (kind() == tok_kind_t::l_brace)
        return parse_init_list(target_ty);

    expr_t* e = parse_assignment_expr();
    if (target_ty != nullptr && !target_ty->is_array())
        m_sema.check_assignable(target_ty, e, e->span, "initialization");

    return e;
}

void parser_t::parse_top_level_decl(std::vector<decl_t*>& out) {
    if (match(tok_kind_t::semi))
        return;

    if (at_sym(sym_kw_static_assert) || at_sym(m_s_Static_assert)) {
        parse_static_assert();
        return;
    }

    decl_spec_t ds = parse_decl_specs();
    if (match(tok_kind_t::semi))
        return;

    for (bool first = true; ; first = false) {
        declarator_res_t d = parse_declarator(ds.base_type, false);
        skip_asm_label();
        skip_attributes();

        bool is_typedef = (ds.storage & sc_typedef) != 0;
        bool is_func    = !is_typedef && d.type != nullptr && d.type->is_func();

        // Check for function definition (normal `{` or K&R parameter decls before `{`).
        bool is_knr_def = false;
        if (first && is_func && d.has_fn_decl && kind() != tok_kind_t::semi
            && kind() != tok_kind_t::comma && kind() != tok_kind_t::l_brace
            && is_decl_spec_start()) {
            is_knr_def = true;
        }

        if (first && is_func && (kind() == tok_kind_t::l_brace || is_knr_def)) {
            decl_t* fnd         = m_sema.make_decl(decl_kind_t::func_decl, d.name, d.name_span, d.type);
            fnd->storage        = ds.storage;
            fnd->align_override = ds.align_override;
            decl_t* reg         = m_sema.declare_ordinary(fnd);

            m_sema.push_scope();
            decl_t* prev_fn = m_sema.current_func();
            m_sema.set_current_func(reg);

            // Handle K&R parameter type declarations before `{`.
            if (is_knr_def) {
                while (!at_eof() && kind() != tok_kind_t::l_brace) {
                    decl_spec_t kp_spec = parse_decl_specs();
                    for (;;) {
                        declarator_res_t kd = parse_declarator(kp_spec.base_type, false);
                        type_t*          kt = (kd.type->is_array() || kd.type->is_func())
                                                  ? m_sema.types().decay(kd.type)
                                                  : kd.type;
                        for (auto& p : d.fn_params) {
                            if (p.name == kd.name)
                                p.type = kt;
                        }
                        if (!match(tok_kind_t::comma))
                            break;
                    }
                    expect(tok_kind_t::semi, "';'");
                }
            }

            // Bind parameters into function scope.
            std::vector<decl_t*> pdecls;
            pdecls.reserve(d.fn_params.size());
            for (const auto& pi : d.fn_params) {
                decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
                m_sema.declare_ordinary(pd);
                pdecls.push_back(pd);
            }

            if (!pdecls.empty()) {
                reg->fn.params      = m_sema.tu().sema_arena.alloc_array<decl_t*>(pdecls.size());
                reg->fn.param_count = static_cast<u32>(pdecls.size());
                std::memcpy(reg->fn.params, pdecls.data(), pdecls.size() * sizeof(decl_t*));
            }

            reg->fn.body = parse_compound_stmt(false);

            m_sema.set_current_func(prev_fn);
            m_sema.pop_scope();
            out.push_back(reg);
            return;
        }

        decl_kind_t dk = is_typedef ? decl_kind_t::typedef_decl
                                    : (is_func ? decl_kind_t::func_decl : decl_kind_t::var_decl);
        decl_t*     nd = m_sema.make_decl(dk, d.name, d.name_span, d.type);
        nd->storage    = ds.storage;
        nd->align_override = ds.align_override;

        if (!is_typedef && !is_func && match(tok_kind_t::eq)) {
            nd->init = parse_initializer(nd->type);

            // Deduce incomplete array size from initializer list or string literal.
            if (nd->type->is_array() && (nd->type->flags & tyf_incomplete_array) != 0) {
                if (nd->init->kind == expr_kind_t::init_list) {
                    nd->type = m_sema.types().array_of(nd->type->arr.elem, nd->init->aux, true);
                } else if (nd->init->kind == expr_kind_t::str_lit) {
                    nd->type = m_sema.types().array_of(nd->type->arr.elem,
                                                       nd->init->str_lit.byte_len + 1u, true);
                }
            }
        }

        decl_t* reg = m_sema.declare_ordinary(nd);
        out.push_back(reg);

        if (!match(tok_kind_t::comma))
            break;
    }

    expect(tok_kind_t::semi, "';' after declaration");
}

void parser_t::parse_local_decl(std::vector<decl_t*>& out) {
    if (at_sym(sym_kw_static_assert) || at_sym(m_s_Static_assert)) {
        parse_static_assert();
        return;
    }

    decl_spec_t ds = parse_decl_specs();
    if (match(tok_kind_t::semi))
        return;

    for (;;) {
        declarator_res_t d = parse_declarator(ds.base_type, false);
        skip_asm_label();
        skip_attributes();

        bool        is_typedef = (ds.storage & sc_typedef) != 0;
        bool        is_func    = !is_typedef && d.type != nullptr && d.type->is_func();
        decl_kind_t dk         = is_typedef ? decl_kind_t::typedef_decl
                                            : (is_func ? decl_kind_t::func_decl : decl_kind_t::var_decl);

        decl_t* nd         = m_sema.make_decl(dk, d.name, d.name_span, d.type);
        nd->storage        = ds.storage;
        nd->align_override = ds.align_override;

        // Register before initializer so `int x = sizeof(x);` resolves cleanly.
        decl_t* reg = m_sema.declare_ordinary(nd);

        if (!is_typedef && !is_func && match(tok_kind_t::eq)) {
            reg->init = parse_initializer(reg->type);
            if (reg->type->is_array() && (reg->type->flags & tyf_incomplete_array) != 0) {
                if (reg->init->kind == expr_kind_t::init_list) {
                    reg->type = m_sema.types().array_of(reg->type->arr.elem, reg->init->aux, true);
                } else if (reg->init->kind == expr_kind_t::str_lit) {
                    reg->type = m_sema.types().array_of(reg->type->arr.elem,
                                                        reg->init->str_lit.byte_len + 1u, true);
                }
            }
        }

        out.push_back(reg);

        if (!match(tok_kind_t::comma))
            break;
    }

    expect(tok_kind_t::semi, "';' after local declaration");
}

void parser_t::parse_translation_unit() {
    while (!at_eof()) {
        std::size_t before = m_pos;
        parse_top_level_decl(m_sema.tu().decls);
        if (m_pos == before && !at_eof()) {
            m_sema.error(span_t{cur().offset, cur().offset + cur().len}, "unexpected token at file scope");
            sync_to_stmt_or_semi();
        }
    }
}

stmt_t* parser_t::parse_compound_stmt(bool push_new_scope) {
    u32 start_off = cur().offset;
    expect(tok_kind_t::l_brace, "'{'");

    if (push_new_scope)
        m_sema.push_scope();

    std::vector<stmt_t*> items;

    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (at_sym(sym_kw_static_assert) || at_sym(m_s_Static_assert)) {
            parse_static_assert();
            continue;
        }

        // Distinguish label (`ident :`) from declaration starting with typedef name.
        bool is_label = (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon);
        if (!is_label && is_decl_spec_start()) {
            u32                  doff = cur().offset;
            std::vector<decl_t*> ldecls;
            parse_local_decl(ldecls);

            if (!ldecls.empty()) {
                stmt_t* ds = m_sema.make_stmt(stmt_kind_t::decl_st, span_t{doff, cur().offset});
                ds->count  = static_cast<u32>(ldecls.size());
                ds->decls  = m_sema.tu().ast_arena.alloc_array<decl_t*>(ldecls.size());
                std::memcpy(ds->decls, ldecls.data(), ldecls.size() * sizeof(decl_t*));
                items.push_back(ds);
            }
            continue;
        }

        std::size_t before = m_pos;
        stmt_t*     st     = parse_statement();
        if (st != nullptr)
            items.push_back(st);
        if (m_pos == before && !at_eof() && kind() != tok_kind_t::r_brace)
            sync_to_stmt_or_semi();
    }

    u32 end_off = cur().offset + cur().len;
    expect(tok_kind_t::r_brace, "'}'");

    if (push_new_scope)
        m_sema.pop_scope();

    stmt_t* cs = m_sema.make_stmt(stmt_kind_t::compound_st, span_t{start_off, end_off});
    cs->count  = static_cast<u32>(items.size());
    if (!items.empty()) {
        cs->items = m_sema.tu().ast_arena.alloc_array<stmt_t*>(items.size());
        std::memcpy(cs->items, items.data(), items.size() * sizeof(stmt_t*));
    }

    return cs;
}

stmt_t* parser_t::parse_if_stmt() {
    u32 start_off = cur().offset;
    advance(); // 'if'
    expect(tok_kind_t::l_paren, "'('");
    expr_t* cond = parse_expression();
    expect(tok_kind_t::r_paren, "')'");

    stmt_t* then_st = parse_statement();
    stmt_t* else_st = nullptr;
    if (at_sym(sym_kw_else)) {
        advance();
        else_st = parse_statement();
    }

    stmt_t* s        = m_sema.make_stmt(stmt_kind_t::if_st, span_t{start_off, cur().offset});
    s->if_s.cond     = cond;
    s->if_s.then_st  = then_st;
    s->if_s.else_st  = else_st;

    return s;
}

stmt_t* parser_t::parse_while_stmt() {
    u32 start_off = cur().offset;
    advance(); // 'while'
    expect(tok_kind_t::l_paren, "'('");
    expr_t* cond = parse_expression();
    expect(tok_kind_t::r_paren, "')'");

    stmt_t* body   = parse_statement();
    stmt_t* s      = m_sema.make_stmt(stmt_kind_t::while_st, span_t{start_off, cur().offset});
    s->loop_s.cond = cond;
    s->loop_s.body = body;

    return s;
}

stmt_t* parser_t::parse_do_stmt() {
    u32 start_off = cur().offset;
    advance(); // 'do'
    stmt_t* body = parse_statement();

    if (at_sym(sym_kw_while))
        advance();
    else
        m_sema.error(span_t{cur().offset, cur().offset + cur().len}, "expected 'while'");

    expect(tok_kind_t::l_paren, "'('");
    expr_t* cond = parse_expression();
    expect(tok_kind_t::r_paren, "')'");
    expect(tok_kind_t::semi, "';'");

    stmt_t* s      = m_sema.make_stmt(stmt_kind_t::do_while_st, span_t{start_off, cur().offset});
    s->loop_s.cond = cond;
    s->loop_s.body = body;

    return s;
}

stmt_t* parser_t::parse_for_stmt() {
    u32 start_off = cur().offset;
    advance(); // 'for'
    expect(tok_kind_t::l_paren, "'('");

    m_sema.push_scope();

    stmt_t* init_st = nullptr;
    if (match(tok_kind_t::semi)) {
        // empty init
    } else if (is_decl_spec_start()) {
        u32                  doff = cur().offset;
        std::vector<decl_t*> ldecls;
        parse_local_decl(ldecls);
        if (!ldecls.empty()) {
            init_st        = m_sema.make_stmt(stmt_kind_t::decl_st, span_t{doff, cur().offset});
            init_st->count = static_cast<u32>(ldecls.size());
            init_st->decls = m_sema.tu().ast_arena.alloc_array<decl_t*>(ldecls.size());
            std::memcpy(init_st->decls, ldecls.data(), ldecls.size() * sizeof(decl_t*));
        }
    } else {
        expr_t* ie    = parse_expression();
        init_st       = m_sema.make_stmt(stmt_kind_t::expr_st, ie->span);
        init_st->expr = ie;
        expect(tok_kind_t::semi, "';'");
    }

    expr_t* cond_ex = nullptr;
    if (kind() != tok_kind_t::semi)
        cond_ex = parse_expression();
    expect(tok_kind_t::semi, "';'");

    expr_t* step_ex = nullptr;
    if (kind() != tok_kind_t::r_paren)
        step_ex = parse_expression();
    expect(tok_kind_t::r_paren, "')'");

    stmt_t* body = parse_statement();
    m_sema.pop_scope();

    stmt_t* s      = m_sema.make_stmt(stmt_kind_t::for_st, span_t{start_off, cur().offset});
    s->for_s.init  = init_st;
    s->for_s.cond  = cond_ex;
    s->for_s.step  = step_ex;
    s->for_s.body  = body;

    return s;
}

stmt_t* parser_t::parse_switch_stmt() {
    u32 start_off = cur().offset;
    advance(); // 'switch'
    expect(tok_kind_t::l_paren, "'('");
    expr_t* cond = parse_expression();
    expect(tok_kind_t::r_paren, "')'");

    stmt_t* body   = parse_statement();
    stmt_t* s      = m_sema.make_stmt(stmt_kind_t::switch_st, span_t{start_off, cur().offset});
    s->loop_s.cond = cond;
    s->loop_s.body = body;

    return s;
}

stmt_t* parser_t::parse_asm_stmt() {
    u32 start_off = cur().offset;
    advance(); // asm / __asm / __asm__

    while (kind() == tok_kind_t::ident
           && (cur().sym == sym_kw_volatile || cur().sym == m_s___volatile
               || cur().sym == m_s___volatile__ || cur().sym == sym_kw_inline
               || cur().sym == sym_kw_goto)) {
        advance();
    }

    if (kind() == tok_kind_t::l_paren)
        skip_balanced();

    expect(tok_kind_t::semi, "';'");

    return m_sema.make_stmt(stmt_kind_t::asm_st, span_t{start_off, cur().offset});
}

stmt_t* parser_t::parse_statement() {
    skip_attributes();

    if (kind() == tok_kind_t::l_brace)
        return parse_compound_stmt(true);

    if (match(tok_kind_t::semi))
        return m_sema.make_stmt(stmt_kind_t::empty_st, span_t{cur().offset, cur().offset});

    if (kind() == tok_kind_t::ident) {
        sym_id_t s = cur().sym;
        u32      o = cur().offset;

        if (s == sym_kw_if)      return parse_if_stmt();
        if (s == sym_kw_while)   return parse_while_stmt();
        if (s == sym_kw_do)      return parse_do_stmt();
        if (s == sym_kw_for)     return parse_for_stmt();
        if (s == sym_kw_switch)  return parse_switch_stmt();
        if (s == sym_kw_asm || s == m_s___asm || s == m_s___asm__)
            return parse_asm_stmt();

        if (s == sym_kw_break) {
            advance();
            expect(tok_kind_t::semi, "';'");
            return m_sema.make_stmt(stmt_kind_t::break_st, span_t{o, cur().offset});
        }

        if (s == sym_kw_continue) {
            advance();
            expect(tok_kind_t::semi, "';'");
            return m_sema.make_stmt(stmt_kind_t::continue_st, span_t{o, cur().offset});
        }

        if (s == sym_kw_return) {
            advance();
            expr_t* val = nullptr;
            if (kind() != tok_kind_t::semi)
                val = parse_expression();
            expect(tok_kind_t::semi, "';'");

            m_sema.check_return(val, span_t{o, cur().offset});
            stmt_t* st = m_sema.make_stmt(stmt_kind_t::return_st, span_t{o, cur().offset});
            st->expr   = val;
            return st;
        }

        if (s == sym_kw_goto) {
            advance();
            sym_id_t lbl = sym_invalid;
            if (match(tok_kind_t::star)) {
                // GNU computed goto: `goto *expr;`
                parse_expression();
            } else if (kind() == tok_kind_t::ident) {
                lbl = cur().sym;
                advance();
            }
            expect(tok_kind_t::semi, "';'");
            stmt_t* st      = m_sema.make_stmt(stmt_kind_t::goto_st, span_t{o, cur().offset});
            st->label_s.label = lbl;
            return st;
        }

        if (s == sym_kw_case) {
            advance();
            expr_t*     lo_ex = parse_ternary_expr();
            const_val_t lo_cv = m_sema.eval_const_int(lo_ex);
            i64         lo    = lo_cv.valid ? lo_cv.val : 0;
            i64         hi    = lo;

            if (match(tok_kind_t::ellipsis)) {
                expr_t*     hi_ex = parse_ternary_expr();
                const_val_t hi_cv = m_sema.eval_const_int(hi_ex);
                if (hi_cv.valid)
                    hi = hi_cv.val;
            }

            expect(tok_kind_t::colon, "':'");
            stmt_t* body   = (kind() == tok_kind_t::r_brace) ? nullptr : parse_statement();
            stmt_t* st     = m_sema.make_stmt(stmt_kind_t::case_st, span_t{o, cur().offset});
            st->case_s.lo   = lo;
            st->case_s.hi   = hi;
            st->case_s.body = body;
            return st;
        }

        if (s == sym_kw_default) {
            advance();
            expect(tok_kind_t::colon, "':'");
            stmt_t* body    = (kind() == tok_kind_t::r_brace) ? nullptr : parse_statement();
            stmt_t* st      = m_sema.make_stmt(stmt_kind_t::default_st, span_t{o, cur().offset});
            st->case_s.body = body;
            return st;
        }

        // Labeled statement (`label: stmt`).
        if (peek().kind == tok_kind_t::colon) {
            sym_id_t lbl = s;
            advance(); // ident
            advance(); // ':'
            stmt_t* body      = (kind() == tok_kind_t::r_brace) ? nullptr : parse_statement();
            stmt_t* st        = m_sema.make_stmt(stmt_kind_t::label_st, span_t{o, cur().offset});
            st->label_s.label = lbl;
            st->label_s.body  = body;
            return st;
        }
    }

    expr_t* e  = parse_expression();
    expect(tok_kind_t::semi, "';'");
    stmt_t* st = m_sema.make_stmt(stmt_kind_t::expr_st, e->span);
    st->expr   = e;

    return st;
}

expr_t* parser_t::parse_expression() {
    expr_t* lhs = parse_assignment_expr();

    while (match(tok_kind_t::comma)) {
        expr_t* rhs = parse_assignment_expr();
        lhs         = m_sema.check_binary(binary_op_t::comma, lhs, rhs,
                                          span_t{lhs->span.begin, rhs->span.end});
    }

    return lhs;
}

expr_t* parser_t::parse_assignment_expr() {
    expr_t* lhs = parse_ternary_expr();

    assign_op_t aop{};
    if (match_assign_op(kind(), aop)) {
        advance();
        expr_t* rhs = parse_assignment_expr();
        return m_sema.check_assign(aop, lhs, rhs, span_t{lhs->span.begin, rhs->span.end});
    }

    return lhs;
}

expr_t* parser_t::parse_ternary_expr() {
    expr_t* cond = parse_binary_expr(2);

    if (match(tok_kind_t::question)) {
        expr_t* then_ex = (kind() == tok_kind_t::colon) ? cond : parse_expression();
        expect(tok_kind_t::colon, "':'");
        expr_t* else_ex = parse_ternary_expr();
        return m_sema.check_ternary(cond, then_ex, else_ex,
                                    span_t{cond->span.begin, else_ex->span.end});
    }

    return cond;
}

expr_t* parser_t::parse_binary_expr(int min_prec) {
    expr_t* lhs = parse_cast_expr();

    for (;;) {
        binary_op_t bop{};
        int         prec = binary_precedence(kind(), bop);
        if (prec < min_prec)
            break;

        advance();
        expr_t* rhs = parse_binary_expr(prec + 1);
        lhs         = m_sema.check_binary(bop, lhs, rhs, span_t{lhs->span.begin, rhs->span.end});
    }

    return lhs;
}

expr_t* parser_t::parse_cast_expr() {
    if (kind() == tok_kind_t::l_paren) {
        u32     start_off = cur().offset;
        type_t* cast_ty   = nullptr;

        if (try_parse_paren_type_name(cast_ty)) {
            // Compound literal: `(type-name){ init-list }` (C99).
            if (kind() == tok_kind_t::l_brace) {
                expr_t* il = parse_init_list(cast_ty);
                il->kind   = expr_kind_t::compound_lit;
                il->flags |= ef_lvalue;
                il->span.begin = start_off;

                // Postfix ops can chain directly onto a compound literal (`(struct S){1}.x`).
                expr_t* res = il;
                for (;;) {
                    if (match(tok_kind_t::dot) || match(tok_kind_t::arrow)) {
                        bool     arr = m_toks[m_pos - 1u].kind == tok_kind_t::arrow;
                        sym_id_t fn  = kind() == tok_kind_t::ident ? cur().sym : sym_invalid;
                        u32      end = cur().offset + cur().len;
                        if (fn != sym_invalid)
                            advance();
                        res = m_sema.check_member(res, fn, arr, span_t{start_off, end});
                        continue;
                    }
                    if (match(tok_kind_t::l_bracket)) {
                        expr_t* idx = parse_expression();
                        u32     end = cur().offset + cur().len;
                        expect(tok_kind_t::r_bracket, "']'");
                        res = m_sema.check_subscript(res, idx, span_t{start_off, end});
                        continue;
                    }
                    break;
                }
                return res;
            }

            expr_t* op = parse_cast_expr();
            return m_sema.check_cast(cast_ty, op, span_t{start_off, op->span.end});
        }
    }

    return parse_unary_expr();
}

expr_t* parser_t::parse_unary_expr() {
    skip_attributes();
    u32 start_off = cur().offset;

    if (at_sym(sym_kw_sizeof)) {
        advance();
        type_t* ty = nullptr;
        if (try_parse_paren_type_name(ty))
            return m_sema.check_sizeof_type(ty, span_t{start_off, cur().offset});

        expr_t* op = parse_unary_expr();
        return m_sema.check_sizeof_expr(op, span_t{start_off, op->span.end});
    }

    if (at_sym(sym_kw_alignof) || at_sym(m_s_Alignof)) {
        advance();
        type_t* ty = nullptr;
        if (try_parse_paren_type_name(ty))
            return m_sema.check_alignof_type(ty, span_t{start_off, cur().offset});

        expr_t* op = parse_unary_expr();
        return m_sema.check_alignof_type(op->type, span_t{start_off, op->span.end});
    }

    switch (kind()) {
    case tok_kind_t::plus_plus:
        advance();
        return m_sema.check_unary(unary_op_t::pre_inc, parse_unary_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::minus_minus:
        advance();
        return m_sema.check_unary(unary_op_t::pre_dec, parse_unary_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::amp:
        advance();
        return m_sema.check_unary(unary_op_t::addr_of, parse_cast_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::amp_amp:
        // GNU address-of-label (`&&label`).
        advance();
        if (kind() == tok_kind_t::ident)
            advance();
        return m_sema.make_expr(expr_kind_t::int_lit, span_t{start_off, cur().offset},
                                m_sema.types().ptr_of(m_sema.types().void_ty()));
    case tok_kind_t::star:
        advance();
        return m_sema.check_unary(unary_op_t::deref, parse_cast_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::plus:
        advance();
        return m_sema.check_unary(unary_op_t::plus, parse_cast_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::minus:
        advance();
        return m_sema.check_unary(unary_op_t::minus, parse_cast_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::tilde:
        advance();
        return m_sema.check_unary(unary_op_t::bit_not, parse_cast_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::bang:
        advance();
        return m_sema.check_unary(unary_op_t::log_not, parse_cast_expr(), span_t{start_off, cur().offset});
    default:
        return parse_postfix_expr();
    }
}

expr_t* parser_t::parse_postfix_expr() {
    expr_t* base = parse_primary_expr();

    for (;;) {
        if (match(tok_kind_t::l_bracket)) {
            expr_t* idx = parse_expression();
            u32     end = cur().offset + cur().len;
            expect(tok_kind_t::r_bracket, "']'");
            base = m_sema.check_subscript(base, idx, span_t{base->span.begin, end});
            continue;
        }

        if (match(tok_kind_t::l_paren)) {
            std::vector<expr_t*> args;
            if (kind() != tok_kind_t::r_paren) {
                for (;;) {
                    args.push_back(parse_assignment_expr());
                    if (!match(tok_kind_t::comma))
                        break;
                }
            }
            u32 end = cur().offset + cur().len;
            expect(tok_kind_t::r_paren, "')'");
            base = m_sema.check_call(base, args, span_t{base->span.begin, end});
            continue;
        }

        if (kind() == tok_kind_t::dot || kind() == tok_kind_t::arrow) {
            bool is_arrow = (kind() == tok_kind_t::arrow);
            advance();
            sym_id_t fname = sym_invalid;
            u32      end   = cur().offset + cur().len;
            if (kind() == tok_kind_t::ident) {
                fname = cur().sym;
                advance();
            } else {
                m_sema.error(span_t{cur().offset, end}, "expected member name");
            }
            base = m_sema.check_member(base, fname, is_arrow, span_t{base->span.begin, end});
            continue;
        }

        if (match(tok_kind_t::plus_plus)) {
            base = m_sema.check_unary(unary_op_t::post_inc, base, span_t{base->span.begin, cur().offset});
            continue;
        }

        if (match(tok_kind_t::minus_minus)) {
            base = m_sema.check_unary(unary_op_t::post_dec, base, span_t{base->span.begin, cur().offset});
            continue;
        }

        break;
    }

    return base;
}

expr_t* parser_t::parse_generic_expr() {
    u32 start_off = cur().offset;
    advance(); // '_Generic'
    expect(tok_kind_t::l_paren, "'('");

    expr_t* ctrl    = parse_assignment_expr();
    type_t* ctrl_ty = m_sema.types().decay(ctrl->type);
    expect(tok_kind_t::comma, "','");

    expr_t* matched = nullptr;
    expr_t* def_ex  = nullptr;

    while (!at_eof() && kind() != tok_kind_t::r_paren) {
        if (at_sym(sym_kw_default)) {
            advance();
            expect(tok_kind_t::colon, "':'");
            def_ex = parse_assignment_expr();
        } else {
            type_t* assoc_ty = parse_type_name();
            expect(tok_kind_t::colon, "':'");
            expr_t* assoc_ex = parse_assignment_expr();
            if (matched == nullptr && m_sema.types().same_type(ctrl_ty, assoc_ty, true))
                matched = assoc_ex;
        }
        if (!match(tok_kind_t::comma))
            break;
    }

    expect(tok_kind_t::r_paren, "')'");

    if (matched != nullptr)
        return matched;
    if (def_ex != nullptr)
        return def_ex;

    m_sema.error(span_t{start_off, cur().offset}, "no matching type in _Generic");

    return m_sema.make_expr(expr_kind_t::error_ex, span_t{start_off, cur().offset}, m_sema.types().error_ty());
}

expr_t* parser_t::parse_offsetof_expr() {
    u32 start_off = cur().offset;
    advance(); // '__builtin_offsetof'
    expect(tok_kind_t::l_paren, "'('");

    type_t* ty = parse_type_name();
    expect(tok_kind_t::comma, "','");

    u64     total_off = 0u;
    type_t* cur_ty    = ty;

    while (!at_eof() && kind() != tok_kind_t::r_paren) {
        if (kind() == tok_kind_t::ident) {
            sym_id_t fname = cur().sym;
            advance();
            if (cur_ty != nullptr && cur_ty->is_record()) {
                field_lookup_t lk = m_sema.types().lookup_field(cur_ty->record, fname);
                if (lk.found()) {
                    total_off += lk.byte_offset;
                    cur_ty     = lk.field->type;
                } else {
                    m_sema.error(span_t{start_off, cur().offset}, "unknown member in offsetof");
                }
            }
        } else if (match(tok_kind_t::dot)) {
            continue;
        } else if (match(tok_kind_t::l_bracket)) {
            expr_t*     ie = parse_expression();
            const_val_t cv = m_sema.eval_const_int(ie);
            if (cv.valid && cur_ty != nullptr && cur_ty->is_array()) {
                total_off += static_cast<u64>(cv.val) * cur_ty->arr.elem->size;
                cur_ty     = cur_ty->arr.elem;
            }
            expect(tok_kind_t::r_bracket, "']'");
        } else {
            break;
        }
    }

    u32 end_off = cur().offset + cur().len;
    expect(tok_kind_t::r_paren, "')'");

    expr_t* e = m_sema.make_expr(expr_kind_t::offsetof_ex, span_t{start_off, end_off}, m_sema.types().size_ty());
    e->uval   = total_off;
    e->flags |= ef_unsigned;

    return e;
}

expr_t* parser_t::parse_va_arg_expr() {
    u32 start_off = cur().offset;
    advance(); // '__builtin_va_arg'
    expect(tok_kind_t::l_paren, "'('");
    expr_t* ap = parse_assignment_expr();
    expect(tok_kind_t::comma, "','");
    type_t* ty = parse_type_name();
    u32     eo = cur().offset + cur().len;
    expect(tok_kind_t::r_paren, "')'");

    expr_t* e       = m_sema.make_expr(expr_kind_t::va_arg, span_t{start_off, eo}, ty);
    e->cast.operand = ap;
    e->cast.target  = ty;

    return e;
}

expr_t* parser_t::parse_number_lit() {
    const token_t&   tok = advance();
    span_t           sp{tok.offset, tok.offset + tok.len};
    std::string_view sv  = m_sema.interner().view(tok.sym);

    bool is_hex   = sv.size() > 2u && sv[0] == '0' && (sv[1] == 'x' || sv[1] == 'X');
    bool is_float = sv.find('.') != std::string_view::npos
                 || (!is_hex && (sv.find('e') != std::string_view::npos || sv.find('E') != std::string_view::npos))
                 || (is_hex && (sv.find('p') != std::string_view::npos || sv.find('P') != std::string_view::npos));

    if (is_float) {
        std::string clean;
        clean.reserve(sv.size());
        for (char c : sv) {
            if (c != '\'')
                clean.push_back(c);
        }

        double  val = std::strtod(clean.c_str(), nullptr);
        char    end = clean.empty() ? '\0' : clean.back();
        type_t* ty  = (end == 'f' || end == 'F')
                          ? m_sema.types().float_ty()
                          : ((end == 'l' || end == 'L') ? m_sema.types().ldouble_ty() : m_sema.types().double_ty());

        return m_sema.make_float_lit(val, sp, ty);
    }

    u64         base = 10u;
    std::size_t i    = 0u;
    if (sv.size() > 1u && sv[0] == '0') {
        if (sv[1] == 'x' || sv[1] == 'X') {
            base = 16u;
            i    = 2u;
        } else if (sv[1] == 'b' || sv[1] == 'B') {
            base = 2u;
            i    = 2u;
        } else if (sv[1] >= '0' && sv[1] <= '7') {
            base = 8u;
            i    = 1u;
        }
    }

    u64 val = 0u;
    for (; i < sv.size(); ++i) {
        char c = sv[i];
        if (c == '\'')
            continue;

        u64 d = 0u;
        if (c >= '0' && c <= '9')
            d = static_cast<u64>(c - '0');
        else if (base == 16u && c >= 'a' && c <= 'f')
            d = static_cast<u64>(10 + (c - 'a'));
        else if (base == 16u && c >= 'A' && c <= 'F')
            d = static_cast<u64>(10 + (c - 'A'));
        else
            break;

        if (d >= base)
            break;
        val = val * base + d;
    }

    bool suf_u = false;
    int  suf_l = 0;
    for (; i < sv.size(); ++i) {
        if (sv[i] == 'u' || sv[i] == 'U')
            suf_u = true;
        else if (sv[i] == 'l' || sv[i] == 'L')
            ++suf_l;
    }

    type_system_t& ts = m_sema.types();
    type_t*        ty = ts.int_ty();

    if (suf_u) {
        if (suf_l >= 2)
            ty = ts.ullong_ty();
        else if (suf_l == 1 || val > UINT32_MAX)
            ty = ts.ulong_ty();
        else
            ty = ts.uint_ty();
    } else if (suf_l >= 2) {
        ty = (val > static_cast<u64>(INT64_MAX)) ? ts.ullong_ty() : ts.llong_ty();
    } else if (suf_l == 1) {
        ty = (val > static_cast<u64>(INT64_MAX)) ? ts.ulong_ty() : ts.long_ty();
    } else {
        if (val <= static_cast<u64>(INT32_MAX))
            ty = ts.int_ty();
        else if (base != 10u && val <= UINT32_MAX)
            ty = ts.uint_ty();
        else if (val <= static_cast<u64>(INT64_MAX))
            ty = ts.long_ty();
        else
            ty = ts.ulong_ty();
    }

    return m_sema.make_int_lit(val, !ty->is_signed(), sp, ty);
}

expr_t* parser_t::parse_char_lit() {
    const token_t& tok = advance();
    span_t         sp{tok.offset, tok.offset + tok.len};
    u64            val = decode_char_literal(m_sema.interner().view(tok.sym));

    expr_t* e = m_sema.make_expr(expr_kind_t::char_lit, sp, m_sema.types().int_ty());
    e->uval   = val;

    return e;
}

expr_t* parser_t::parse_string_lits() {
    u32      start_off = cur().offset;
    u32      end_off   = start_off + cur().len;
    sym_id_t first_sym = cur().sym;
    u32      total_len = unescaped_string_len(m_sema.interner().view(first_sym));
    advance();

    if (kind() != tok_kind_t::str_lit)
        return m_sema.make_str_lit(first_sym, total_len, span_t{start_off, end_off});

    // Adjacent string literal concatenation.
    std::string combined;
    auto        append_unquoted = [&](std::string_view lit) {
        std::size_t q0 = lit.find('"');
        std::size_t q1 = lit.rfind('"');
        if (q0 != std::string_view::npos && q1 > q0)
            combined.append(lit.substr(q0 + 1u, q1 - q0 - 1u));
    };

    combined.push_back('"');
    append_unquoted(m_sema.interner().view(first_sym));

    while (kind() == tok_kind_t::str_lit) {
        end_off    = cur().offset + cur().len;
        total_len += unescaped_string_len(m_sema.interner().view(cur().sym));
        append_unquoted(m_sema.interner().view(cur().sym));
        advance();
    }
    combined.push_back('"');

    sym_id_t sym = m_sema.interner().intern(combined);

    return m_sema.make_str_lit(sym, total_len, span_t{start_off, end_off});
}

expr_t* parser_t::parse_primary_expr() {
    u32 start_off = cur().offset;

    if (kind() == tok_kind_t::pp_number)
        return parse_number_lit();

    if (kind() == tok_kind_t::char_lit)
        return parse_char_lit();

    if (kind() == tok_kind_t::str_lit)
        return parse_string_lits();

    if (kind() == tok_kind_t::ident) {
        sym_id_t s = cur().sym;

        if (s == sym_kw_true || s == sym_kw_false) {
            advance();
            return m_sema.make_int_lit(s == sym_kw_true ? 1u : 0u, false,
                                       span_t{start_off, cur().offset}, m_sema.types().bool_ty());
        }

        if (s == sym_kw_nullptr) {
            advance();
            return m_sema.make_int_lit(0u, true, span_t{start_off, cur().offset},
                                       m_sema.types().ptr_of(m_sema.types().void_ty()));
        }

        if (s == m_s_Generic)
            return parse_generic_expr();

        if (s == m_s___builtin_offsetof)
            return parse_offsetof_expr();

        if (s == m_s___builtin_va_arg)
            return parse_va_arg_expr();

        if (s == m_s___extension__) {
            advance();
            return parse_cast_expr();
        }

        span_t sp{cur().offset, cur().offset + cur().len};
        advance();
        return m_sema.make_decl_ref(s, sp);
    }

    if (match(tok_kind_t::l_paren)) {
        // GNU statement expression: `({ stmt; ... expr; })`.
        if (kind() == tok_kind_t::l_brace) {
            stmt_t* body = parse_compound_stmt(true);
            u32     end  = cur().offset + cur().len;
            expect(tok_kind_t::r_paren, "')'");

            type_t* res_ty = m_sema.types().void_ty();
            if (body->count > 0 && body->items[body->count - 1u]->kind == stmt_kind_t::expr_st)
                res_ty = body->items[body->count - 1u]->expr->type;

            expr_t* e       = m_sema.make_expr(expr_kind_t::stmt_expr, span_t{start_off, end}, res_ty);
            e->stmt_ex.body = body;
            return e;
        }

        expr_t* inner = parse_expression();
        expect(tok_kind_t::r_paren, "')'");
        inner->flags |= ef_paren;
        return inner;
    }

    span_t sp{cur().offset, cur().offset + cur().len};
    m_sema.error(sp, "expected expression");
    if (!at_eof())
        advance();

    return m_sema.make_expr(expr_kind_t::error_ex, sp, m_sema.types().error_ty());
}

} // namespace xf
