#include "xf/front/parser.hh"

#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstring>
#include <string>

#include "xf/front/builtins.hh"
#include "xf/support/small_vec.hh"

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
    case tok_kind_t::less:            out_op = binary_op_t::lt;        return 8;
    case tok_kind_t::less_eq:         out_op = binary_op_t::le;        return 8;
    case tok_kind_t::greater:         out_op = binary_op_t::gt;        return 8;
    case tok_kind_t::greater_eq:      out_op = binary_op_t::ge;        return 8;
    case tok_kind_t::spaceship:       out_op = binary_op_t::spaceship; return 9;
    case tok_kind_t::less_less:       out_op = binary_op_t::shl;       return 10;
    case tok_kind_t::greater_greater: out_op = binary_op_t::shr;       return 10;
    case tok_kind_t::plus:            out_op = binary_op_t::add;       return 11;
    case tok_kind_t::minus:           out_op = binary_op_t::sub;       return 11;
    case tok_kind_t::star:            out_op = binary_op_t::mul;       return 12;
    case tok_kind_t::slash:           out_op = binary_op_t::div;       return 12;
    case tok_kind_t::percent:         out_op = binary_op_t::mod;       return 12;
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

u32 unescaped_string_len(std::string_view lit, u32 unit_bytes = 0u) noexcept {
    if (unit_bytes == 0u) {
        if (lit.starts_with("U\"") || lit.starts_with("UR\"")
            || lit.starts_with("L\"") || lit.starts_with("LR\""))
            unit_bytes = 4u;
        else if (lit.starts_with("u\"") || lit.starts_with("uR\""))
            unit_bytes = 2u;
        else
            unit_bytes = 1u;
    }

    std::size_t q0 = lit.find('"');
    std::size_t q1 = lit.rfind('"');
    if (q0 == std::string_view::npos || q1 <= q0)
        return 0u;

    auto count_utf8_units = [&](std::size_t& idx, std::size_t end) -> u32 {
        u8 b0 = static_cast<u8>(lit[idx]);
        if (unit_bytes == 1u || b0 < 0x80u)
            return 1u;
        if ((b0 & 0xe0u) == 0xc0u && idx + 1u < end) {
            idx += 1u;
            return 1u;
        }
        if ((b0 & 0xf0u) == 0xe0u && idx + 2u < end) {
            idx += 2u;
            return 1u;
        }
        if ((b0 & 0xf8u) == 0xf0u && idx + 3u < end) {
            idx += 3u;
            return (unit_bytes == 2u) ? 2u : 1u;
        }
        return 1u;
    };

    // C++11 raw string literal: `[u8|u|U|L]R"delim(content)delim"`.
    if (q0 > 0u && lit[q0 - 1u] == 'R') {
        std::size_t lp = lit.find('(', q0 + 1u);
        if (lp != std::string_view::npos && lp < q1) {
            std::size_t delim_len = lp - (q0 + 1u);
            if (q1 >= lp + 1u + delim_len + 1u && lit[q1 - delim_len - 1u] == ')') {
                std::size_t start = lp + 1u;
                std::size_t end   = q1 - delim_len - 1u;
                if (unit_bytes == 1u)
                    return static_cast<u32>(end - start);
                u32 count = 0u;
                for (std::size_t i = start; i < end; ++i)
                    count += count_utf8_units(i, end);
                return count;
            }
        }
    }

    u32 count = 0u;
    for (std::size_t i = q0 + 1u; i < q1; ++i) {
        if (lit[i] == '\\' && i + 1u < q1) {
            ++i;
            if (lit[i] == 'x') {
                while (i + 1u < q1 && std::isxdigit(static_cast<unsigned char>(lit[i + 1u])))
                    ++i;
            } else if (lit[i] == 'u' || lit[i] == 'U') {
                u32 nhex = (lit[i] == 'u') ? 4u : 8u;
                u32 cp   = 0u;
                for (u32 k = 0; k < nhex && i + 1u < q1 && std::isxdigit(static_cast<unsigned char>(lit[i + 1u])); ++k) {
                    char c = lit[++i];
                    u32  d = (c >= '0' && c <= '9')
                                 ? static_cast<u32>(c - '0')
                                 : static_cast<u32>(10 + std::tolower(static_cast<unsigned char>(c)) - 'a');
                    cp     = (cp << 4) | d;
                }
                if (unit_bytes == 4u)
                    count += 1u;
                else if (unit_bytes == 2u)
                    count += (cp <= 0xffffu) ? 1u : 2u;
                else if (cp < 0x80u)
                    count += 1u;
                else if (cp < 0x800u)
                    count += 2u;
                else if (cp < 0x10000u)
                    count += 3u;
                else
                    count += 4u;
                continue;
            } else if (lit[i] >= '0' && lit[i] <= '7') {
                for (int k = 0; k < 2 && i + 1u < q1 && lit[i + 1u] >= '0' && lit[i + 1u] <= '7'; ++k)
                    ++i;
            }
            ++count;
        } else {
            count += count_utf8_units(i, q1);
        }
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
        case 'u':
        case 'U': {
            u32 max_hex = (e == 'u') ? 4u : 8u;
            u64 v       = 0u;
            for (u32 k = 0u; k < max_hex && i < s.size() && s[i] != '\''; ++k) {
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
        if (at_sym(m_syms.s___extension__)) {
            advance();
            continue;
        }

        if (at_sym(m_syms.s___attribute) || at_sym(m_syms.s___attribute__)) {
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

void parser_t::parse_trailing_decl_attrs(type_t*& ty) {
    u32 vec_bytes  = 0u;
    u32 neon_lanes = 0u;
    for (;;) {
        if (at_sym(m_syms.s___extension__)) {
            advance();
            continue;
        }
        if (at_sym(m_syms.s___attribute) || at_sym(m_syms.s___attribute__)) {
            advance();
            if (kind() != tok_kind_t::l_paren)
                continue;
            std::size_t start_p = m_pos;
            skip_balanced();
            std::size_t end_p = m_pos;
            for (std::size_t k = start_p; k < end_p; ++k) {
                if (m_toks[k].kind != tok_kind_t::ident)
                    continue;
                sym_id_t asym = m_toks[k].sym;
                if ((asym == m_syms.s_vector_size || asym == m_syms.s___vector_size__)
                    && k + 2u < end_p && m_toks[k + 1u].kind == tok_kind_t::l_paren
                    && m_toks[k + 2u].kind == tok_kind_t::pp_number) {
                    vec_bytes = static_cast<u32>(std::strtoull(
                        std::string(m_sema.interner().view(m_toks[k + 2u].sym)).c_str(), nullptr, 0));
                } else if ((asym == m_syms.s_neon_vector_type || asym == m_syms.s___neon_vector_type__)
                           && k + 2u < end_p && m_toks[k + 1u].kind == tok_kind_t::l_paren
                           && m_toks[k + 2u].kind == tok_kind_t::pp_number) {
                    neon_lanes = static_cast<u32>(std::strtoull(
                        std::string(m_sema.interner().view(m_toks[k + 2u].sym)).c_str(), nullptr, 0));
                }
            }
            continue;
        }
        if (kind() == tok_kind_t::l_bracket && peek().kind == tok_kind_t::l_bracket) {
            skip_balanced();
            continue;
        }
        break;
    }

    if (ty != nullptr && !ty->is_error() && ty->size > 0u) {
        if (neon_lanes > 0u) {
            u8 qs = ty->quals;
            ty    = m_sema.types().vector_of(ty->unq, neon_lanes, true);
            if (qs != qual_none)
                ty = m_sema.types().qual_of(ty, qs);
        } else if (vec_bytes > 0u && (vec_bytes % ty->size) == 0u) {
            u8 qs = ty->quals;
            ty    = m_sema.types().vector_of(ty->unq, static_cast<u32>(vec_bytes / ty->size), false);
            if (qs != qual_none)
                ty = m_sema.types().qual_of(ty, qs);
        }
    }
}

sym_id_t parser_t::skip_asm_label() {
    sym_id_t lbl = sym_invalid;
    if (at_sym(sym_kw_asm) || at_sym(m_syms.s___asm) || at_sym(m_syms.s___asm__)) {
        advance();
        if (kind() == tok_kind_t::l_paren) {
            std::size_t lp = m_pos;
            skip_balanced();
            std::size_t rp = m_pos;
            std::string acc;
            for (std::size_t k = lp + 1u; k + 1u < rp; ++k) {
                if (m_toks[k].kind == tok_kind_t::str_lit && m_toks[k].sym != sym_invalid) {
                    std::string_view sv = m_sema.interner().view(m_toks[k].sym);
                    if (sv.size() >= 2u && sv.front() == '"' && sv.back() == '"')
                        acc.append(sv.substr(1u, sv.size() - 2u));
                    else
                        acc.append(sv);
                }
            }
            if (!acc.empty())
                lbl = m_sema.interner().intern(acc);
        }
    }
    return lbl;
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

bool parser_t::is_type_spec_start() const noexcept {
    if (kind() != tok_kind_t::ident)
        return false;

    sym_id_t s = cur().sym;

    if ((m_sema.kw_flags(s) & kwf_type_spec) != 0u)
        return true;

    if (cpp_mode() && m_sema.builtin_type_xform(s) != builtin_type_xform_t::none)
        return true;

    if (cpp_mode()) {
        // Local variable/parameter shadows enclosing class templates and types (`while (value >= 100)`).
        if (m_sema.is_local_value_name(s))
            return false;
        if (m_sema.maybe_template_name(s)) {
            if (template_decl_t* td = m_sema.lookup_template(s)) {
                if (td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)
                    return true;
                if (td->kind == tmpl_kind_t::concept_decl
                    && (peek_sym(sym_kw_auto) || peek().kind == tok_kind_t::less)) {
                    return true;
                }
            }
        }
    }

    return m_sema.is_type_name(s);
}

bool parser_t::is_decl_spec_start() const noexcept {
    tok_kind_t k = kind();
    if (k == tok_kind_t::ident) {
        sym_id_t s  = cur().sym;
        u8       kf = m_sema.kw_flags(s);
        if ((kf & (kwf_storage | kwf_qual | kwf_type_spec | kwf_decl_extra)) != 0u)
            return true;
        if (cpp_mode() && peek().kind == tok_kind_t::colon_colon && m_sema.is_namespace_name(s))
            return true;
        return is_type_spec_start();
    }

    if (k == tok_kind_t::l_bracket && peek().kind == tok_kind_t::l_bracket)
        return true;

    if (cpp_mode() && k == tok_kind_t::colon_colon)
        return true;

    return false;
}

bool parser_t::try_parse_paren_type_name(type_t*& out_ty) {
    if (kind() != tok_kind_t::l_paren)
        return false;

    parse_tx_t tx(*this);

    bool prev_spec = m_sema.speculating();
    bool prev_serr = m_sema.spec_had_error();
    m_sema.set_speculating(true);
    m_sema.clear_spec_error();

    advance(); // '('
    if (!is_decl_spec_start()) {
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        return false; // tx rolls back m_pos
    }

    type_t* ty = parse_type_name();
    bool    ok = (ty != nullptr && !ty->is_error() && !m_sema.spec_had_error() && kind() == tok_kind_t::r_paren);
    if (ok) {
        advance(); // ')'
        out_ty = ty;
        m_sema.set_speculating(prev_spec);
        if (!prev_serr)
            m_sema.clear_spec_error();
        tx.commit();
        return true;
    }

    m_sema.set_speculating(prev_spec);
    if (!prev_serr)
        m_sema.clear_spec_error();

    return false; // tx rolls back m_pos and any tentative scope tags
}

parser_t::decl_spec_t parser_t::parse_decl_specs(bool allow_ctor_no_type) {
    (void)allow_ctor_no_type;
    decl_spec_t ds;
    u8          quals      = qual_none;
    type_t*     explicit_t = nullptr;

    bool saw_void     = false;
    bool saw_bool     = false;
    bool saw_char     = false;
    bool saw_wchar    = false;
    bool saw_char8    = false;
    bool saw_char16   = false;
    bool saw_char32   = false;
    bool saw_short    = false;
    bool saw_int      = false;
    int  long_count   = 0;
    bool saw_signed   = false;
    bool saw_unsigned = false;
    bool saw_float    = false;
    bool saw_double   = false;
    bool saw_int128   = false;
    bool saw_f128     = false;
    bool saw_auto     = false;

    auto parse_gnu_attrs = [&]() {
        while (at_sym(m_syms.s___attribute) || at_sym(m_syms.s___attribute__)) {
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
                if (asym == m_syms.s_packed || asym == m_syms.s___packed__) {
                    ds.is_packed = true;
                } else if ((asym == m_syms.s_aligned || asym == m_syms.s___aligned__)
                           && k + 2u < end_p && m_toks[k + 1u].kind == tok_kind_t::l_paren
                           && m_toks[k + 2u].kind == tok_kind_t::pp_number) {
                    u32 aln = static_cast<u32>(std::strtoull(
                        std::string(m_sema.interner().view(m_toks[k + 2u].sym)).c_str(), nullptr, 0));
                    if (aln > ds.align_override)
                        ds.align_override = aln;
                } else if ((asym == m_syms.s_vector_size || asym == m_syms.s___vector_size__)
                           && k + 2u < end_p && m_toks[k + 1u].kind == tok_kind_t::l_paren
                           && m_toks[k + 2u].kind == tok_kind_t::pp_number) {
                    ds.vector_bytes = static_cast<u32>(std::strtoull(
                        std::string(m_sema.interner().view(m_toks[k + 2u].sym)).c_str(), nullptr, 0));
                } else if ((asym == m_syms.s_neon_vector_type || asym == m_syms.s___neon_vector_type__)
                           && k + 2u < end_p && m_toks[k + 1u].kind == tok_kind_t::l_paren
                           && m_toks[k + 2u].kind == tok_kind_t::pp_number) {
                    ds.neon_lanes = static_cast<u32>(std::strtoull(
                        std::string(m_sema.interner().view(m_toks[k + 2u].sym)).c_str(), nullptr, 0));
                }
            }
        }
    };

    for (;;) {
        if (kind() == tok_kind_t::l_bracket && peek().kind == tok_kind_t::l_bracket) {
            std::size_t a0 = m_pos;
            skip_balanced();
            std::size_t a1 = m_pos;
            for (std::size_t k = a0; k < a1; ++k) {
                if (m_toks[k].kind == tok_kind_t::ident) {
                    std::string_view av = m_sema.interner().view(m_toks[k].sym);
                    if (av == "no_unique_address" || av == "__no_unique_address__")
                        ds.is_no_unique_address = true;
                }
            }
            continue;
        }

        if (m_pending_gt > 0u)
            break;

        // Qualified C++ type specifier (`::ns::Cls`, `ns::Cls`, `Outer::Inner`).
        if (cpp_mode() && explicit_t == nullptr && !saw_void && !saw_bool && !saw_char && !saw_short
            && !saw_int && long_count == 0 && !saw_signed && !saw_unsigned && !saw_float
            && !saw_double && !saw_int128 && !saw_f128 && !saw_auto
            && (kind() == tok_kind_t::colon_colon
                || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon))) {
            if (type_t* qty = try_parse_qualified_type()) {
                explicit_t = qty;
                continue;
            }
        }

        if (kind() != tok_kind_t::ident)
            break;

        sym_id_t s = cur().sym;

        // Fast bypass: 99% of user typedefs/records/identifiers have kw_flags(s) == kwf_none,
        // skipping all ~55 keyword/storage/qualifier/builtin-type branches in a single load!
        if (m_sema.kw_flags(s) != kwf_none) {
        if (s == m_syms.s___extension__) {
            advance();
            continue;
        }

        if (s == m_syms.s___attribute || s == m_syms.s___attribute__) {
            parse_gnu_attrs();
            continue;
        }

        if (s == sym_kw_alignas || s == m_syms.s_Alignas) {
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
        if (s == sym_kw_auto) {
            if (cpp_mode())
                saw_auto = true;
            else
                ds.storage |= sc_auto;
            advance();
            continue;
        }
        if (s == sym_kw_register){ ds.storage |= sc_register;advance(); continue; }
        if (s == sym_kw_mutable && cpp_mode())   { ds.storage |= sc_mutable;       advance(); continue; }
        if (s == sym_kw_virtual && cpp_mode())   { ds.cxx_flags |= df_virtual;     advance(); continue; }
        if (s == sym_kw_explicit && cpp_mode())  {
            advance();
            if (match(tok_kind_t::l_paren)) {
                expr_t*     ce = parse_expression();
                expect(tok_kind_t::r_paren, "')'");
                const_val_t cv = m_sema.eval_const_int(ce);
                if (!cv.valid || cv.val != 0)
                    ds.cxx_flags |= df_explicit;
            } else {
                ds.cxx_flags |= df_explicit;
            }
            continue;
        }
        if (s == sym_kw_constexpr && cpp_mode()) { ds.cxx_flags |= df_constexpr;   advance(); continue; }
        if (s == sym_kw_consteval && cpp_mode()) { ds.cxx_flags |= df_consteval;   advance(); continue; }
        if (s == sym_kw_constinit && cpp_mode()) { ds.cxx_flags |= df_constinit;   advance(); continue; }
        if (s == sym_kw_friend && cpp_mode())    { advance(); continue; }
        if (s == sym_kw_inline || s == m_syms.s___inline || s == m_syms.s___inline__) {
            ds.storage |= sc_inline;
            advance();
            continue;
        }
        if (s == sym_kw_thread_local || s == m_syms.s_Thread_local) {
            ds.storage |= sc_thread_local;
            advance();
            continue;
        }
        if (s == m_syms.s_Noreturn) {
            ds.storage |= sc_noreturn;
            advance();
            continue;
        }

        // Type qualifiers.
        if (s == sym_kw_const || s == m_syms.s___const || s == m_syms.s___const__) {
            quals |= qual_const;
            advance();
            continue;
        }
        if (s == sym_kw_volatile || s == m_syms.s___volatile || s == m_syms.s___volatile__) {
            quals |= qual_volatile;
            advance();
            continue;
        }
        if (s == sym_kw_restrict || s == m_syms.s___restrict || s == m_syms.s___restrict__) {
            quals |= qual_restrict;
            advance();
            continue;
        }
        if (s == m_syms.s_Atomic) {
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
        if (s == sym_kw_bool || s == m_syms.s_Bool) { saw_bool = true; advance(); continue; }
        if (s == sym_kw_char)    { saw_char = true; advance(); continue; }
        if (s == sym_kw_wchar_t && cpp_mode())  { saw_wchar = true; advance(); continue; }
        if (s == sym_kw_char8_t && cpp_mode())  { saw_char8 = true; advance(); continue; }
        if (s == sym_kw_char16_t && cpp_mode()) { saw_char16 = true; advance(); continue; }
        if (s == sym_kw_char32_t && cpp_mode()) { saw_char32 = true; advance(); continue; }
        if (s == sym_kw_short)   { saw_short = true; advance(); continue; }
        if (s == sym_kw_int)     { saw_int = true; advance(); continue; }
        if (s == sym_kw_long)    { ++long_count; advance(); continue; }
        if (s == sym_kw_signed || s == m_syms.s___signed || s == m_syms.s___signed__) {
            saw_signed = true;
            advance();
            continue;
        }
        if (s == sym_kw_unsigned){ saw_unsigned = true; advance(); continue; }
        if (s == sym_kw_float || s == m_syms.s_Float32) { saw_float = true; advance(); continue; }
        if (s == sym_kw_double || s == m_syms.s_Float64 || s == m_syms.s_Float32x) {
            saw_double = true;
            advance();
            continue;
        }
        if (s == m_syms.s_Float128 || s == m_syms.s_Float64x) { saw_f128 = true; advance(); continue; }
        if (s == m_syms.s___int128 || s == m_syms.s___int128_t) { saw_int128 = true; advance(); continue; }
        if (s == m_syms.s___uint128_t) { saw_int128 = true; saw_unsigned = true; advance(); continue; }
        if (s == m_syms.s_Complex) { advance(); continue; }
        if (s == m_syms.s___builtin_va_list) {
            explicit_t = m_sema.types().va_list_ty();
            advance();
            continue;
        }

        if (s == sym_kw_struct || s == sym_kw_union || (cpp_mode() && s == sym_kw_class)) {
            explicit_t = parse_record_spec(s == sym_kw_union, s == sym_kw_class);
            continue;
        }

        if (s == sym_kw_enum) {
            explicit_t = parse_enum_spec();
            continue;
        }

        if (cpp_mode() && s == sym_kw_decltype) {
            advance();
            if (match(tok_kind_t::l_paren)) {
                if (at_sym(sym_kw_auto)) {
                    advance();
                    explicit_t = m_sema.types().decltype_auto_ty();
                } else {
                    bool prev_unev = m_sema.in_unevaluated();
                    bool prev_stop = m_stop_at_gt;
                    m_sema.set_in_unevaluated(true);
                    m_stop_at_gt = false;
                    expr_t* e = parse_expression();
                    m_stop_at_gt = prev_stop;
                    m_sema.set_in_unevaluated(prev_unev);
                    bool is_unparen_id = ((e->flags & ef_paren) == 0)
                                      && (e->kind == expr_kind_t::decl_ref || e->kind == expr_kind_t::member);
                    if (is_unparen_id) {
                        explicit_t = e->kind == expr_kind_t::decl_ref && e->ref.decl != nullptr
                                         ? e->ref.decl->type
                                         : e->type;
                    } else if (e->is_xvalue()) {
                        explicit_t = m_sema.types().rref_of(e->type->non_ref());
                    } else if (e->is_lvalue()) {
                        explicit_t = m_sema.types().lref_of(e->type->non_ref());
                    } else {
                        explicit_t = e->type;
                    }
                }
                expect(tok_kind_t::r_paren, "')'");
            }
            // C++11 `decltype(expr)::MemberType` (e.g. `using Iterator = decltype(span)::iterator;`).
            while (explicit_t != nullptr && kind() == tok_kind_t::colon_colon) {
                type_t* base_nr = explicit_t->non_ref()->unq;
                if (!base_nr->is_record() || base_nr->record == nullptr)
                    break;
                m_sema.ensure_record_complete(base_nr->record);
                std::size_t save_cc = m_pos;
                advance(); // '::'
                if (at_sym(sym_kw_template))
                    advance();
                if (kind() != tok_kind_t::ident) {
                    m_pos = save_cc;
                    break;
                }
                sym_id_t mn = cur().sym;
                span_t   msp{cur().offset, cur().offset + cur().len};
                if (peek().kind == tok_kind_t::less) {
                    if (template_decl_t* mtd = m_sema.lookup_template_in_record(base_nr->record, mn);
                        mtd != nullptr && (mtd->kind == tmpl_kind_t::class_tmpl || mtd->kind == tmpl_kind_t::alias_tmpl)) {
                        advance();
                        std::vector<template_arg_t> margs;
                        parse_template_arg_list(margs);
                        explicit_t = instantiate_class_or_alias(mtd, margs, msp);
                        continue;
                    }
                }
                if (decl_t* md = m_sema.lookup_in_record(base_nr->record, mn);
                    md != nullptr && (md->kind == decl_kind_t::typedef_decl || md->kind == decl_kind_t::record_decl
                                      || md->kind == decl_kind_t::enum_decl)) {
                    advance();
                    explicit_t = md->type;
                    continue;
                }
                m_pos = save_cc;
                break;
            }
            continue;
        }

        if (s == m_syms.s_typeof || s == m_syms.s___typeof || s == m_syms.s___typeof__) {
            advance();
            type_t* inner = nullptr;
            if (try_parse_paren_type_name(inner)) {
                explicit_t = inner;
            } else if (match(tok_kind_t::l_paren)) {
                bool prev_unev = m_sema.in_unevaluated();
                bool prev_stop = m_stop_at_gt;
                m_sema.set_in_unevaluated(true);
                m_stop_at_gt = false;
                expr_t* e = parse_expression();
                m_stop_at_gt = prev_stop;
                m_sema.set_in_unevaluated(prev_unev);
                explicit_t = e->type;
                expect(tok_kind_t::r_paren, "')'");
            }
            // C++11 `decltype(expr)::MemberType` (e.g. `using Iterator = decltype(span)::iterator;`).
            while (explicit_t != nullptr && kind() == tok_kind_t::colon_colon) {
                type_t* base_nr = explicit_t->non_ref()->unq;
                if (!base_nr->is_record() || base_nr->record == nullptr)
                    break;
                m_sema.ensure_record_complete(base_nr->record);
                std::size_t save_cc = m_pos;
                advance(); // '::'
                if (at_sym(sym_kw_template))
                    advance();
                if (kind() != tok_kind_t::ident) {
                    m_pos = save_cc;
                    break;
                }
                sym_id_t mn = cur().sym;
                span_t   msp{cur().offset, cur().offset + cur().len};
                if (peek().kind == tok_kind_t::less) {
                    if (template_decl_t* mtd = m_sema.lookup_template_in_record(base_nr->record, mn);
                        mtd != nullptr && (mtd->kind == tmpl_kind_t::class_tmpl || mtd->kind == tmpl_kind_t::alias_tmpl)) {
                        advance();
                        std::vector<template_arg_t> margs;
                        parse_template_arg_list(margs);
                        explicit_t = instantiate_class_or_alias(mtd, margs, msp);
                        continue;
                    }
                }
                if (decl_t* md = m_sema.lookup_in_record(base_nr->record, mn);
                    md != nullptr && (md->kind == decl_kind_t::typedef_decl || md->kind == decl_kind_t::record_decl
                                      || md->kind == decl_kind_t::enum_decl)) {
                    advance();
                    explicit_t = md->type;
                    continue;
                }
                m_pos = save_cc;
                break;
            }
            continue;
        }
        } // end kw_flags(s) != kwf_none

        // Typedef / class / enum / template-id / builtin-type-xform only if no other type specifier has been seen yet.
        bool any_ts = explicit_t != nullptr || saw_void || saw_bool || saw_char || saw_wchar
                   || saw_char8 || saw_char16 || saw_char32 || saw_short || saw_auto
                   || saw_int || long_count > 0 || saw_signed || saw_unsigned || saw_float
                   || saw_double || saw_int128 || saw_f128;

        // `typename` disambiguator before dependent qualified types (`typename Foo<T>::type`).
        if (cpp_mode() && !any_ts && s == sym_kw_typename) {
            span_t tsp{cur().offset, cur().offset + cur().len};
            advance();
            if (type_t* qty = try_parse_qualified_type()) {
                explicit_t = qty;
                continue;
            }
            // If followed by a qualified name (`_Tp::pointer`) that failed to resolve to a type,
            // consume the qualified name tokens and report an error (SFINAE-friendly!) instead of
            // falling through to implicit `int` or mis-parsing as an expression in template args!
            if (kind() == tok_kind_t::colon_colon
                || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
                match(tok_kind_t::colon_colon);
                while (kind() == tok_kind_t::ident) {
                    advance();
                    if (kind() == tok_kind_t::less)
                        skip_template_angle_bracket();
                    if (!match(tok_kind_t::colon_colon))
                        break;
                    if (at_sym(sym_kw_template))
                        advance();
                }
                m_sema.error(tsp, "no type named after 'typename'");
                explicit_t = m_sema.types().error_ty();
                break;
            }
            continue;
        }

        // Compiler type-transforming builtins: `__remove_cv(T)`, `__decay(T)`, `__underlying_type(E)`, `__type_pack_element<I, Ts...>`.
        if (cpp_mode() && !any_ts) {
            builtin_type_xform_t xk = m_sema.builtin_type_xform(s);
            if (xk != builtin_type_xform_t::none) {
                advance();
                std::vector<type_t*> targs;
                u64                  extra_idx = 0u;
                if (xk == builtin_type_xform_t::type_pack_element && match(tok_kind_t::less)) {
                    bool prev_st = m_stop_at_gt;
                    m_stop_at_gt = true;
                    expr_t*     ie = parse_assignment_expr();
                    const_val_t cv = m_sema.eval_const_int(ie);
                    extra_idx      = cv.valid && cv.val >= 0 ? static_cast<u64>(cv.val) : 0u;
                    while (match(tok_kind_t::comma))
                        targs.push_back(parse_type_name());
                    expect_template_gt("'>'");
                    m_stop_at_gt = prev_st;
                } else if (match(tok_kind_t::l_paren)) {
                    while (!at_eof() && kind() != tok_kind_t::r_paren) {
                        targs.push_back(parse_type_name());
                        if (!match(tok_kind_t::comma))
                            break;
                    }
                    expect(tok_kind_t::r_paren, "')'");
                }
                explicit_t = eval_builtin_type_xform(xk, targs, extra_idx, m_sema);
                continue;
            }
        }

        // Constrained `auto`: `Concept auto x = ...` or `Concept<Args> auto x = ...`.
        if (cpp_mode() && !any_ts && m_sema.is_concept_name(s)) {
            std::size_t saved = m_pos;
            advance();
            if (kind() == tok_kind_t::less)
                skip_template_angle_bracket();
            if (at_sym(sym_kw_auto)) {
                advance();
                saw_auto = true;
                continue;
            }
            m_pos = saved;
        }

        // Unqualified class/alias template-id: `Box<int>` or `Box<int>::Inner`!
        if (cpp_mode() && !any_ts && peek().kind == tok_kind_t::less) {
            template_decl_t* td = nullptr;
            // ISO C++ [temp.local]/1: inside a class template `C<T>`, the injected-class-name `C`
            // followed by `<` names the primary class template `C` (hiding any inherited member `Base::C`).
            if (record_decl_t* cur_r = m_sema.current_class();
                cur_r != nullptr && cur_r->name == s && cur_r->tmpl_info != nullptr
                && cur_r->tmpl_info->primary != nullptr) {
                td = cur_r->tmpl_info->primary;
            }
            if (td == nullptr)
                td = m_sema.lookup_template(s);
            if (td != nullptr && (td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)) {
                // If `allow_ctor_dtor` and this is an out-of-line ctor/dtor of a specialization
                // (`__bitset<0, 0>::__bitset(...)` or `Box<int>::~Box()`), leave it for `parse_declarator`!
                if (allow_ctor_no_type && td->kind == tmpl_kind_t::class_tmpl) {
                    std::size_t save_c = m_pos;
                    advance(); // name
                    skip_template_angle_bracket();
                    bool is_ool_cdtor = false;
                    if (kind() == tok_kind_t::colon_colon) {
                        advance();
                        if (kind() == tok_kind_t::tilde && peek().kind == tok_kind_t::ident && peek().sym == s)
                            is_ool_cdtor = true;
                        else if (kind() == tok_kind_t::ident && cur().sym == s && peek().kind == tok_kind_t::l_paren)
                            is_ool_cdtor = true;
                    }
                    m_pos = save_c;
                    if (is_ool_cdtor)
                        break;
                }
                span_t tsp{cur().offset, cur().offset + cur().len};
                advance();
                std::vector<template_arg_t> targs;
                parse_template_arg_list(targs);
                // ISO C++ [temp.inst]/2: inside a class definition currently being parsed, do not eagerly
                // instantiate a class template specialization that takes the incomplete enclosing class as
                // a type argument (e.g. `static result_t<money_t> from_dollars(...)` inside `class money_t`),
                // unless followed by `::` (which requires a complete type for member lookup).
                bool defer_self = (td->kind == tmpl_kind_t::class_tmpl
                                   && (m_pending_gt > 0u || kind() != tok_kind_t::colon_colon));
                type_t* inst = instantiate_class_or_alias(td, targs, tsp, defer_self);
                // Follow optional `::NestedType` chain after template-id (never across a pending split `>>`!).
                while (m_pending_gt == 0u && match(tok_kind_t::colon_colon)) {
                    if (at_sym(sym_kw_template))
                        advance();
                    if (kind() != tok_kind_t::ident)
                        break;
                    sym_id_t mem = cur().sym;
                    span_t   msp{cur().offset, cur().offset + cur().len};
                    advance();
                    if (inst != nullptr && inst->is_record() && inst->record != nullptr) {
                        if (kind() == tok_kind_t::less) {
                            if (template_decl_t* mt = m_sema.lookup_template_in_record(inst->record, mem)) {
                                if (mt->kind == tmpl_kind_t::class_tmpl || mt->kind == tmpl_kind_t::alias_tmpl) {
                                    std::vector<template_arg_t> margs;
                                    parse_template_arg_list(margs);
                                    inst = instantiate_class_or_alias(mt, margs, msp);
                                    continue;
                                }
                            }
                        }
                        if (decl_t* nd = m_sema.lookup_in_record(inst->record, mem)) {
                            if (nd->kind == decl_kind_t::record_decl || nd->kind == decl_kind_t::enum_decl
                                || nd->kind == decl_kind_t::typedef_decl) {
                                inst = nd->type;
                                continue;
                            }
                            // Known non-type member (e.g. `::__has_algorithm`, `::value`, `::max`):
                            // rewind before `mem` so speculative `parse_template_arg_list` rolls back
                            // and parses this argument as an expression instead of a failed type-id!
                            --m_pos;
                            return ds;
                        }
                    }
                    m_sema.error(msp, "no nested type named '" + std::string(m_sema.interner().view(mem)) + "'");
                    inst = m_sema.types().error_ty();
                    break;
                }
                explicit_t = inst;
                continue;
            }
        }

        if (!any_ts && m_sema.is_type_name(s)) {
            // In C++ mode, if `Cls::` appears (e.g. `Cls::Cls()` or `int Cls::foo()`), don't consume `Cls` as type!
            if (cpp_mode() && peek().kind == tok_kind_t::colon_colon)
                break;
            if (decl_t* td = m_sema.lookup_type(s)) {
                explicit_t = td->type;
                advance();
                continue;
            }
        }

        break;
    }

    type_system_t& ts = m_sema.types();
    type_t*        ty = explicit_t;

    ds.has_type_spec = explicit_t != nullptr || saw_void || saw_bool || saw_char || saw_wchar
                    || saw_char8 || saw_char16 || saw_char32 || saw_short || saw_int
                    || long_count > 0 || saw_signed || saw_unsigned || saw_float
                    || saw_double || saw_int128 || saw_f128 || saw_auto;

    if (ty == nullptr) {
        if (saw_auto) {
            ty = ts.auto_ty();
        } else if (saw_void) {
            ty = ts.void_ty();
        } else if (saw_bool) {
            ty = ts.bool_ty();
        } else if (saw_wchar) {
            ty = ts.wchar_ty();
        } else if (saw_char8) {
            ty = ts.char8_ty();
        } else if (saw_char16) {
            ty = ts.char16_ty();
        } else if (saw_char32) {
            ty = ts.char32_ty();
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

    if (ty != nullptr && !ty->is_error() && ty->size > 0u) {
        if (ds.neon_lanes > 0u)
            ty = ts.vector_of(ty->unq, ds.neon_lanes, true);
        else if (ds.vector_bytes > 0u && (ds.vector_bytes % ty->size) == 0u)
            ty = ts.vector_of(ty->unq, static_cast<u32>(ds.vector_bytes / ty->size), false);
    }

    ds.base_type = quals != qual_none ? ts.qual_of(ty, quals) : ty;

    return ds;
}

type_t* parser_t::parse_record_spec(bool is_union, bool is_class) {
    if (cpp_mode())
        return parse_cxx_class_spec(is_union, is_class);
    u32 kw_off = cur().offset;
    u16 rec_pack = m_cur_pack;
    advance(); // 'struct' or 'union'

    bool packed_attr = false;
    u32  min_align   = 1u;

    auto scan_record_attrs = [&]() {
        while (at_sym(m_syms.s___attribute) || at_sym(m_syms.s___attribute__)) {
            advance();
            if (kind() != tok_kind_t::l_paren)
                continue;
            std::size_t s0 = m_pos;
            skip_balanced();
            for (std::size_t k = s0; k < m_pos; ++k) {
                if (m_toks[k].kind != tok_kind_t::ident)
                    continue;
                if (m_toks[k].sym == m_syms.s_packed || m_toks[k].sym == m_syms.s___packed__) {
                    packed_attr = true;
                } else if ((m_toks[k].sym == m_syms.s_aligned || m_toks[k].sym == m_syms.s___aligned__)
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
        rec              = m_sema.types().make_record(sym_invalid, is_union, span_t{kw_off, kw_off + 6u});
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
        return rec->self_type;

    advance(); // '{'
    std::vector<field_t> fields;

    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (match(tok_kind_t::semi))
            continue;

        if (at_sym(sym_kw_static_assert) || at_sym(m_syms.s_Static_assert)) {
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
    if (rec_pack > 0u)
        rec->pack_align = rec_pack;

    m_sema.types().layout_record(rec, fields, min_align);

    return rec->self_type;
}

type_t* parser_t::parse_enum_spec() {
    u32 kw_off = cur().offset;
    advance(); // 'enum'
    skip_attributes();

    bool is_scoped = false;
    if (cpp_mode() && (at_sym(sym_kw_class) || at_sym(sym_kw_struct))) {
        is_scoped = true;
        advance();
    }

    sym_id_t tag_name = sym_invalid;
    if (kind() == tok_kind_t::ident) {
        tag_name = cur().sym;
        advance();
    }

    // Optional C23/C++ fixed underlying type: `enum E : unsigned short { ... }`.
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
            enm             = m_sema.types().make_enum(tag_name, span_t{kw_off, kw_off + 4u}, is_scoped, fixed_underlying);
            enm->parent_ns  = m_sema.current_ns();
            enm->parent_rec = m_sema.current_class();
            decl_t* tagd    = m_sema.make_decl(decl_kind_t::enum_decl, tag_name,
                                               span_t{kw_off, kw_off + 4u}, enm->self_type);
            tagd->enm       = enm;
            m_sema.declare_tag(tagd);
        }
    } else {
        enm = m_sema.types().make_enum(sym_invalid, span_t{kw_off, kw_off + 4u}, is_scoped, fixed_underlying);
    }

    if (fixed_underlying != nullptr && !enm->is_frozen) {
        enm->underlying       = fixed_underlying;
        enm->self_type->size  = fixed_underlying->size;
        enm->self_type->align = fixed_underlying->align;
    }

    if (!has_body)
        return m_sema.types().resolve_enum(enm)->self_type;

    if (enm->is_frozen) {
        if (enm->is_complete) {
            m_sema.trigger_snapshot_bailout();
            return enm->self_type;
        }
        enum_decl_t* frozen_enm = enm;
        type_t*      u_ty       = fixed_underlying != nullptr ? fixed_underlying : frozen_enm->underlying;
        enm                     = m_sema.types().make_enum(tag_name, span_t{kw_off, kw_off + 4u}, is_scoped, u_ty);
        enm->parent_ns          = frozen_enm->parent_ns;
        enm->parent_rec         = frozen_enm->parent_rec;
        m_sema.types().bind_frozen_enum_def(frozen_enm, enm);
        if (tag_name != sym_invalid) {
            decl_t* tagd    = m_sema.make_decl(decl_kind_t::enum_decl, tag_name,
                                               span_t{kw_off, kw_off + 4u}, enm->self_type);
            tagd->enm       = enm;
            tagd->parent_ns = m_sema.current_ns();
            m_sema.declare_tag(tagd);
        }
    }

    advance(); // '{'
    bool prev_tb = false;
    if (is_scoped) {
        m_sema.push_scope();
        m_sema.set_in_tmpl_bind_scope(true);
        prev_tb = true;
    }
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

        {
            type_t* ety    = cpp_mode() ? enm->self_type : m_sema.types().int_ty();
            decl_t* cd     = m_sema.make_decl(decl_kind_t::enum_const_decl, ename, esp, ety);
            cd->enum_value = next_val;
            m_sema.declare_ordinary(cd);
        }

        ++next_val;
        if (!match(tok_kind_t::comma))
            break;
    }

    if (prev_tb) {
        m_sema.set_in_tmpl_bind_scope(false);
        m_sema.pop_scope();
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
                                                      bool    require_abstract,
                                                      bool    allow_qual_id) {
    // Fast path for the 90%+ simple declarators (`const T&`, `T*`, `int x`, `const char* p`, `T&& v`)
    // with no grouped `(...)`, array `[...]`, function `(...)`, qualified-id, operator, or attributes:
    // avoids heap-allocating frame/postfix vectors on every parameter, cast, and template argument!
    {
        std::size_t save_pos = m_pos;
        type_t*     cur_ty   = base_type;
        bool        fast_ok  = true;

        for (;;) {
            tok_kind_t k = kind();
            if (k == tok_kind_t::star) {
                advance();
                u8 pq = qual_none;
                for (;;) {
                    if (kind() == tok_kind_t::ident && is_type_qualifier(cur().sym)) {
                        sym_id_t qs = cur().sym;
                        if (qs == sym_kw_const || qs == m_syms.s___const || qs == m_syms.s___const__)
                            pq |= qual_const;
                        else if (qs == sym_kw_volatile || qs == m_syms.s___volatile || qs == m_syms.s___volatile__)
                            pq |= qual_volatile;
                        else if (qs == sym_kw_restrict || qs == m_syms.s___restrict || qs == m_syms.s___restrict__)
                            pq |= qual_restrict;
                        else if (qs == m_syms.s_Atomic)
                            pq |= qual_atomic;
                        advance();
                        continue;
                    }
                    break;
                }
                cur_ty = m_sema.types().ptr_of(cur_ty);
                if (pq != qual_none)
                    cur_ty = m_sema.types().qual_of(cur_ty, pq);
                continue;
            }
            if (cpp_mode() && k == tok_kind_t::amp) {
                advance();
                cur_ty = m_sema.types().lref_of(cur_ty);
                continue;
            }
            if (cpp_mode() && k == tok_kind_t::amp_amp) {
                advance();
                cur_ty = m_sema.types().rref_of(cur_ty);
                continue;
            }
            break;
        }

        sym_id_t fast_name = sym_invalid;
        span_t   fast_span{};
        if (!require_abstract && kind() == tok_kind_t::ident) {
            sym_id_t s = cur().sym;
            if (s == sym_kw_operator || s == m_syms.s___attribute || s == m_syms.s___attribute__
                || s == m_syms.s___extension__ || s == sym_kw_asm || s == m_syms.s___asm
                || s == m_syms.s___asm__ || s == m_syms.s_override || s == m_syms.s_final) {
                fast_ok = false;
            } else {
                tok_kind_t nk = peek().kind;
                if (nk == tok_kind_t::colon_colon || nk == tok_kind_t::less) {
                    fast_ok = false;
                } else {
                    fast_name = s;
                    fast_span = span_t{cur().offset, cur().offset + cur().len};
                    advance();
                }
            }
        }

        if (fast_ok) {
            tok_kind_t end_k = kind();
            if (end_k == tok_kind_t::comma || end_k == tok_kind_t::r_paren || end_k == tok_kind_t::greater
                || end_k == tok_kind_t::greater_greater || end_k == tok_kind_t::semi || end_k == tok_kind_t::eq
                || end_k == tok_kind_t::colon || end_k == tok_kind_t::eof) {
                declarator_res_t res;
                res.name      = fast_name;
                res.name_span = fast_span;
                res.type      = cur_ty;
                return res;
            }
        }

        m_pos = save_pos;
    }

    enum class ptr_kind_t : u8 { ptr = 0, lref, rref, mptr };

    struct ptr_op_t {
        ptr_kind_t     kind  = ptr_kind_t::ptr;
        u8             quals = qual_none;
        record_decl_t* cls   = nullptr;
    };

    struct postfix_t {
        bool                      is_func       = false;
        bool                      has_size      = false;
        bool                      is_vla        = false;
        u64                       array_count   = 0;
        bool                      is_variadic   = false;
        bool                      is_knr        = false;
        u16                       method_flags  = tyf_none;
        type_t*                   trailing_ret  = nullptr;
        std::vector<param_info_t> params;
    };

    struct frame_t {
        small_vec_t<ptr_op_t, 4> ptrs;
        std::vector<postfix_t>   postfixes;
    };

    sym_id_t                  found_name  = sym_invalid;
    span_t                    found_span{};
    qual_scope_t              found_qual{};
    cxx_op_t                  found_op    = cxx_op_t::none;
    bool                      found_dtor  = false;
    bool                      found_conv  = false;
    bool                      found_ov    = false;
    bool                      found_fin   = false;
    bool                      found_ne_false = false;
    std::vector<param_info_t> outer_fn_params;
    bool                      outer_has_fn = false;

    auto parse_ptr_quals = [&]() -> u8 {
        u8 pq = qual_none;
        for (;;) {
            skip_attributes();
            if (kind() == tok_kind_t::ident && is_type_qualifier(cur().sym)) {
                sym_id_t s = cur().sym;
                if (s == sym_kw_const || s == m_syms.s___const || s == m_syms.s___const__)
                    pq |= qual_const;
                else if (s == sym_kw_volatile || s == m_syms.s___volatile || s == m_syms.s___volatile__)
                    pq |= qual_volatile;
                else if (s == sym_kw_restrict || s == m_syms.s___restrict || s == m_syms.s___restrict__)
                    pq |= qual_restrict;
                else if (s == m_syms.s_Atomic)
                    pq |= qual_atomic;
                advance();
                continue;
            }
            break;
        }
        return pq;
    };

    auto parse_frame = [&](auto&& self, std::vector<frame_t>& frames) -> void {
        frame_t fr;

        // Leading pointer / reference / pointer-to-member chain (`*`, `&`, `&&`, `Cls::*`).
        for (;;) {
            if (match(tok_kind_t::star)) {
                fr.ptrs.push_back(ptr_op_t{ptr_kind_t::ptr, parse_ptr_quals(), nullptr});
                continue;
            }
            if (cpp_mode() && match(tok_kind_t::amp)) {
                fr.ptrs.push_back(ptr_op_t{ptr_kind_t::lref, qual_none, nullptr});
                continue;
            }
            if (cpp_mode() && match(tok_kind_t::amp_amp)) {
                fr.ptrs.push_back(ptr_op_t{ptr_kind_t::rref, qual_none, nullptr});
                continue;
            }
            if (cpp_mode() && (kind() == tok_kind_t::colon_colon
                               || (kind() == tok_kind_t::ident
                                   && (peek().kind == tok_kind_t::colon_colon
                                       || (peek().kind == tok_kind_t::less && m_sema.is_template_name(cur().sym)))))) {
                parse_tx_t tx(*this);
                qual_scope_t mqs;
                if (try_parse_qualified_scope(mqs) && mqs.rec != nullptr && match(tok_kind_t::star)) {
                    fr.ptrs.push_back(ptr_op_t{ptr_kind_t::mptr, parse_ptr_quals(), mqs.rec});
                    tx.commit();
                    continue;
                }
            }
            break;
        }

        skip_attributes();

        // Direct declarator: nested `(...)` or identifier / qualified-id / operator-name.
        bool is_grouped_decl = false;
        if (kind() == tok_kind_t::l_paren) {
            const token_t& nxt = peek();
            if (nxt.kind == tok_kind_t::star || nxt.kind == tok_kind_t::l_paren
                || nxt.kind == tok_kind_t::l_bracket
                || (cpp_mode() && (nxt.kind == tok_kind_t::amp || nxt.kind == tok_kind_t::amp_amp))) {
                is_grouped_decl = true;
            } else if (cpp_mode() && nxt.kind == tok_kind_t::ident && peek(2u).kind == tok_kind_t::colon_colon) {
                // Member-function pointer declarator: `int (Cls::*fp)(int)` — must have `*` after `Cls::`,
                // NOT a constructor/function parameter starting with a qualified type like `money_t(std::int64_t)`!
                std::size_t scan = m_pos + 1u;
                while (scan + 1u < m_toks.size() && m_toks[scan].kind == tok_kind_t::ident
                       && m_toks[scan + 1u].kind == tok_kind_t::colon_colon) {
                    scan += 2u;
                }
                if (scan < m_toks.size() && m_toks[scan].kind == tok_kind_t::star)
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
        } else if (!require_abstract) {
            if (cpp_mode() && allow_qual_id
                && (kind() == tok_kind_t::colon_colon
                    || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)
                    || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less
                        && m_sema.is_template_name(cur().sym)))) {
                try_parse_qualified_scope(found_qual);
            }

            if (cpp_mode() && match(tok_kind_t::tilde) && kind() == tok_kind_t::ident) {
                found_dtor = true;
                found_span = span_t{cur().offset, cur().offset + cur().len};
                found_name = m_sema.interner().intern("~" + std::string(m_sema.interner().view(cur().sym)));
                advance();
            } else if (cpp_mode() && at_sym(sym_kw_operator)) {
                found_span      = span_t{cur().offset, cur().offset + cur().len};
                type_t* conv_ty = nullptr;
                found_name      = parse_operator_name(found_op, conv_ty);
                if (conv_ty != nullptr) {
                    found_conv = true;
                    base_type  = conv_ty;
                }
            } else if (kind() == tok_kind_t::ident) {
                found_name = cur().sym;
                found_span = span_t{cur().offset, cur().offset + cur().len};
                advance();
                // Friend function template specialization declarator: `friend Ret fn<>(Args...);`
                if (cpp_mode() && kind() == tok_kind_t::less) {
                    std::size_t save_lt = m_pos;
                    skip_template_angle_bracket();
                    if (kind() != tok_kind_t::l_paren)
                        m_pos = save_lt;
                }
            }
        }

        // Trailing postfix array `[...]` and function `(...)` suffixes.
        for (;;) {
            if (match(tok_kind_t::l_bracket)) {
                postfix_t pf;
                pf.is_func = false;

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

            if (kind() == tok_kind_t::l_paren) {
                // Out-of-line member definition `Ret Outer::Inner::fn(Params...)` sees enclosing classes' nested types!
                bool pushed_qual_cls = (cpp_mode() && found_qual.rec != nullptr
                                        && m_sema.current_class() != found_qual.rec);
                sema_t::class_stack_t saved_qual_cls;
                if (pushed_qual_cls)
                    saved_qual_cls = m_sema.swap_class_stack(found_qual.rec);

                // In C++ mode, abstract function declarator `(T(__node_alloc_))` cannot have a non-type parameter!
                if (cpp_mode() && require_abstract) {
                    const token_t& nxt = peek();
                    if (nxt.kind != tok_kind_t::r_paren && nxt.kind != tok_kind_t::ellipsis) {
                        std::size_t saved = m_pos;
                        ++m_pos;
                        bool looks_param = at_sym(sym_kw_this) || is_decl_spec_start();
                        m_pos = saved;
                        if (!looks_param) {
                            if (pushed_qual_cls)
                                m_sema.restore_class_stack(std::move(saved_qual_cls));
                            break;
                        }
                    }
                }

                // In C++ mode, distinguish variable direct-init `Foo x(1, 2)` from function declarator `Foo f(int)`.
                if (cpp_mode() && !require_abstract && found_name != sym_invalid && fr.postfixes.empty()) {
                    const token_t& nxt = peek();
                    if (nxt.kind != tok_kind_t::r_paren && nxt.kind != tok_kind_t::ellipsis) {
                        std::size_t saved = m_pos;
                        ++m_pos;
                        bool looks_param = (at_sym(sym_kw_this) && peek().kind != tok_kind_t::comma
                                            && peek().kind != tok_kind_t::r_paren
                                            && peek().kind != tok_kind_t::arrow
                                            && peek().kind != tok_kind_t::dot)
                                        || is_decl_spec_start();
                        if (looks_param && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::l_brace) {
                            // `std::vector<T> old(size_t{ 1 } << bits);` -> expression, not parameter!
                            looks_param = false;
                        } else if (looks_param && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::l_paren) {
                            // `Foo x(Bar(1))` or `EvalContext ctx(ASTContext(*parent, loc), flags)` -> expression, not parameter!
                            const token_t& t2 = peek(2u);
                            if (t2.kind != tok_kind_t::star && t2.kind != tok_kind_t::amp
                                && t2.kind != tok_kind_t::amp_amp) {
                                looks_param = false;
                            } else {
                                // A parenthesized declarator `T (*name)` cannot contain a top-level comma inside `(...)`!
                                u32 dep = 1u;
                                for (std::size_t k = m_pos + 2u; k < m_toks.size() && dep > 0u; ++k) {
                                    tok_kind_t tk = m_toks[k].kind;
                                    if (tk == tok_kind_t::l_paren) ++dep;
                                    else if (tk == tok_kind_t::r_paren) --dep;
                                    else if (dep == 1u && tk == tok_kind_t::comma) {
                                        looks_param = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if (looks_param) {
                            // `[qual::]Tmpl<A>(...)` or `[qual::]Tmpl<A>::fn(...)` -> expression, not parameter!
                            std::size_t ts = m_pos;
                            match(tok_kind_t::colon_colon);
                            while (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon) {
                                advance();
                                advance();
                            }
                            if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less
                                && m_sema.maybe_template_name(cur().sym)) {
                                advance();
                                skip_template_angle_bracket();
                                if (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace) {
                                    looks_param = false;
                                } else if (match(tok_kind_t::colon_colon) && kind() == tok_kind_t::ident) {
                                    if (peek().kind == tok_kind_t::l_paren) {
                                        const token_t& t2 = peek(2u);
                                        if (t2.kind != tok_kind_t::star && t2.kind != tok_kind_t::amp
                                            && t2.kind != tok_kind_t::amp_amp) {
                                            looks_param = false;
                                        }
                                    } else if (peek().kind == tok_kind_t::less) {
                                        advance();
                                        skip_template_angle_bracket();
                                        if (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)
                                            looks_param = false;
                                    }
                                }
                            }
                            m_pos = ts;
                        }
                        if (looks_param && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon) {
                            // `Enum::Enumerator`, `Cls::static_val`, `AliasToCls::static_fn(...)`, or `ns::fn(...)`
                            // -> expression, not parameter type!
                            if (decl_t* td = m_sema.lookup_type(cur().sym)) {
                                if (td->kind == decl_kind_t::enum_decl) {
                                    looks_param = false;
                                } else {
                                    record_decl_t* trec = (td->kind == decl_kind_t::record_decl && td->record != nullptr)
                                                              ? td->record
                                                              : ((td->type != nullptr && td->type->non_ref()->is_record())
                                                                     ? td->type->non_ref()->record
                                                                     : nullptr);
                                    if (trec != nullptr && peek(2u).kind == tok_kind_t::ident) {
                                        sym_id_t m2  = peek(2u).sym;
                                        decl_t*  mem = m_sema.lookup_in_record(trec, m2);
                                        if (mem != nullptr && mem->kind != decl_kind_t::typedef_decl
                                            && mem->kind != decl_kind_t::record_decl
                                            && mem->kind != decl_kind_t::enum_decl) {
                                            looks_param = false;
                                        } else if (mem == nullptr) {
                                            template_decl_t* mt = m_sema.lookup_template_in_record(trec, m2);
                                            if (mt != nullptr && mt->kind != tmpl_kind_t::class_tmpl
                                                && mt->kind != tmpl_kind_t::alias_tmpl) {
                                                looks_param = false;
                                            }
                                        }
                                    }
                                }
                            } else {
                                ns_decl_t* ns = nullptr;
                                for (ns_decl_t* pns = m_sema.current_ns(); pns != nullptr && ns == nullptr; pns = pns->parent)
                                    ns = m_sema.lookup_sub_namespace(pns, cur().sym);
                                if (ns != nullptr && peek(2u).kind == tok_kind_t::ident) {
                                    sym_id_t         m2 = peek(2u).sym;
                                    decl_t*          md = m_sema.lookup_in_namespace(ns, m2, true);
                                    template_decl_t* mt = m_sema.lookup_template_in_namespace(ns, m2, true);
                                    bool is_ty = (md != nullptr && (md->kind == decl_kind_t::typedef_decl
                                                                    || md->kind == decl_kind_t::record_decl
                                                                    || md->kind == decl_kind_t::enum_decl))
                                              || (mt != nullptr && (mt->kind == tmpl_kind_t::class_tmpl
                                                                    || mt->kind == tmpl_kind_t::alias_tmpl))
                                              || m_sema.lookup_sub_namespace(ns, m2) != nullptr;
                                    if (!is_ty)
                                        looks_param = false;
                                }
                            }
                        }
                        m_pos = saved;
                        if (!looks_param) {
                            if (pushed_qual_cls)
                                m_sema.restore_class_stack(std::move(saved_qual_cls));
                            break;
                        }
                    }
                }

                advance(); // '('
                postfix_t pf;
                pf.is_func = true;

                if (kind() == tok_kind_t::r_paren) {
                    pf.is_knr = !cpp_mode();
                    advance();
                } else if (at_sym(sym_kw_void) && peek().kind == tok_kind_t::r_paren) {
                    advance(); // 'void'
                    advance(); // ')'
                } else if (!cpp_mode() && !is_decl_spec_start() && kind() != tok_kind_t::ellipsis) {
                    pf.is_knr = true;
                    while (!at_eof() && kind() != tok_kind_t::r_paren) {
                        if (kind() == tok_kind_t::ident) {
                            pf.params.push_back(param_info_t{
                                cur().sym,
                                m_sema.types().int_ty(),
                                nullptr,
                                false,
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

                        // C++23 `deducing this`: explicit object parameter (`this Self&& self`).
                        bool is_exp_obj = false;
                        if (cpp_mode() && pf.params.empty() && at_sym(sym_kw_this)) {
                            is_exp_obj = true;
                            advance();
                        }

                        std::size_t      p_lo  = m_pos;
                        decl_spec_t      pspec = parse_decl_specs();
                        declarator_res_t pdecl = parse_declarator(pspec.base_type, true);
                        bool             p_dep = (m_sema.phase1_max_seq() != 0u)
                                              && tokens_have_dependent_name(p_lo, m_pos);
                        type_t*          pty   = pdecl.type;

                        // C++20 abbreviated parameter pack: `auto&&...` (e.g. `dangling(auto&&...)`)!
                        if (cpp_mode() && match(tok_kind_t::ellipsis)) {
                            if (kind() == tok_kind_t::ident)
                                advance();
                            pf.is_variadic = true;
                            if (!match(tok_kind_t::comma))
                                break;
                            continue;
                        }

                        if (pty->is_array() || pty->is_func())
                            pty = m_sema.types().decay(pty);

                        expr_t* def_arg     = nullptr;
                        u32     def_tok_pos = 0u;
                        if (cpp_mode() && match(tok_kind_t::eq)) {
                            // ISO C++ [class.mem.general]/7: member function default arguments are
                            // complete-class contexts (can reference static members declared later in the class).
                            if (m_defer_member_def_args && m_sema.current_class() != nullptr
                                && !m_sema.current_class()->is_complete && m_sema.current_func() == nullptr) {
                                def_tok_pos = static_cast<u32>(m_pos);
                                while (!at_eof() && kind() != tok_kind_t::comma && kind() != tok_kind_t::r_paren) {
                                    if (is_open_bracket(kind())) {
                                        skip_balanced();
                                    } else if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::less
                                               && m_sema.maybe_template_name(cur().sym)) {
                                        advance();
                                        skip_template_angle_bracket();
                                    } else {
                                        advance();
                                    }
                                }
                            } else {
                                def_arg = parse_initializer(pty);
                            }
                        }

                        pf.params.push_back(param_info_t{pdecl.name, pty, def_arg, is_exp_obj, pdecl.name_span, def_tok_pos, p_dep});
                        skip_attributes();

                        if (!match(tok_kind_t::comma))
                            break;
                    }
                    expect(tok_kind_t::r_paren, "')'");
                }

                // Trailing C++ method cv/ref/noexcept/override/final/trailing-return qualifiers.
                // Lazily bind parameter names ONLY when `noexcept(...)` or `->` actually appears!
                if (cpp_mode()) {
                    bool    pushed_pscope = false;
                    sema_t& sema_ref      = m_sema;
                    auto    ensure_pscope = [&]() {
                        if (pushed_pscope || pf.params.empty())
                            return;
                        sema_ref.push_scope();
                        pushed_pscope = true;
                        bool prev_tbs = sema_ref.in_tmpl_bind_scope();
                        sema_ref.set_in_tmpl_bind_scope(true);
                        for (const auto& pi : pf.params) {
                            if (pi.name != sym_invalid && pi.type != nullptr) {
                                decl_t* pd = sema_ref.make_transient_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
                                sema_ref.declare_ordinary(pd);
                            }
                        }
                        sema_ref.set_in_tmpl_bind_scope(prev_tbs);
                    };
                    for (;;) {
                        if (at_sym(sym_kw_const))         { pf.method_flags |= tyf_const_method;    advance(); }
                        else if (at_sym(sym_kw_volatile)) { pf.method_flags |= tyf_volatile_method; advance(); }
                        else if (match(tok_kind_t::amp))  { pf.method_flags |= tyf_lref_method; }
                        else if (match(tok_kind_t::amp_amp)) { pf.method_flags |= tyf_rref_method; }
                        else if (at_sym(sym_kw_noexcept)) {
                            advance();
                            if (match(tok_kind_t::l_paren)) {
                                ensure_pscope();
                                bool prev_unev    = m_sema.in_unevaluated();
                                bool defer_in_cls = (m_sema.current_class() != nullptr
                                                     && !m_sema.current_class()->is_complete);
                                bool prev_spec    = m_sema.speculating();
                                bool prev_serr    = m_sema.spec_had_error();
                                m_sema.set_in_unevaluated(true);
                                if (defer_in_cls) {
                                    m_sema.set_speculating(true);
                                    m_sema.clear_spec_error();
                                }
                                expr_t*     ne = parse_expression();
                                const_val_t cv = m_sema.eval_const_int(ne);
                                if (defer_in_cls) {
                                    m_sema.set_speculating(prev_spec);
                                    if (!prev_serr)
                                        m_sema.clear_spec_error();
                                }
                                m_sema.set_in_unevaluated(prev_unev);
                                expect(tok_kind_t::r_paren, "')'");
                                if (!cv.valid || cv.val != 0)
                                    pf.method_flags |= tyf_noexcept;
                                else
                                    found_ne_false = true;
                            } else {
                                pf.method_flags |= tyf_noexcept;
                            }
                        } else if (at_sym(sym_kw_throw) && peek().kind == tok_kind_t::l_paren) {
                            advance(); // 'throw'
                            if (peek().kind == tok_kind_t::r_paren)
                                pf.method_flags |= tyf_noexcept;
                            else
                                found_ne_false = true;
                            skip_balanced();
                        } else if (at_sym(m_syms.s_override)) { found_ov = true; advance(); }
                        else if (at_sym(m_syms.s_final))      { found_fin = true; advance(); }
                        else break;
                    }
                    if (match(tok_kind_t::arrow)) {
                        ensure_pscope();
                        pf.trailing_ret = parse_type_name();
                    }
                    if (pushed_pscope)
                        m_sema.pop_scope();
                }

                if (pushed_qual_cls)
                    m_sema.restore_class_stack(std::move(saved_qual_cls));

                fr.postfixes.push_back(std::move(pf));
                continue;
            }

            break;
        }

        frames.insert(frames.begin() + static_cast<std::ptrdiff_t>(inner_idx), std::move(fr));
    };

    std::vector<frame_t> frames;
    parse_frame(parse_frame, frames);

    type_t* cur_ty = base_type;
    for (std::size_t fi = 0; fi < frames.size(); ++fi) {
        const frame_t& fr = frames[fi];

        for (const ptr_op_t& po : fr.ptrs) {
            if (po.kind == ptr_kind_t::ptr)
                cur_ty = m_sema.types().qual_of(m_sema.types().ptr_of(cur_ty), po.quals);
            else if (po.kind == ptr_kind_t::lref)
                cur_ty = m_sema.types().lref_of(cur_ty);
            else if (po.kind == ptr_kind_t::rref)
                cur_ty = m_sema.types().rref_of(cur_ty);
            else if (po.kind == ptr_kind_t::mptr)
                cur_ty = m_sema.types().qual_of(m_sema.types().member_ptr_of(po.cls, cur_ty), po.quals);
        }

        for (std::size_t pi = fr.postfixes.size(); pi > 0; --pi) {
            const postfix_t& pf = fr.postfixes[pi - 1u];
            if (pf.is_func) {
                std::vector<type_t*> ptypes;
                ptypes.reserve(pf.params.size());
                for (const auto& p : pf.params)
                    ptypes.push_back(p.type);

                type_t* ret_t  = pf.trailing_ret != nullptr ? pf.trailing_ret : cur_ty;
                u16     mflags = pf.method_flags;
                if (found_dtor && !found_ne_false && fi + 1u == frames.size() && pi == 1u)
                    mflags |= tyf_noexcept;
                cur_ty = m_sema.types().func_of(ret_t, ptypes, pf.is_variadic, pf.is_knr, mflags);
                if (fi + 1u == frames.size() && pi == 1u) {
                    outer_fn_params = pf.params;
                    outer_has_fn    = true;
                }
            } else {
                cur_ty = m_sema.types().array_of(cur_ty, pf.array_count, pf.has_size, pf.is_vla);
            }
        }
    }

    // Patch member-function pointer `R (Cls::*)(Args...)` where frame[1] was `mptr` and frame[0] was `func`!
    // Wait: in `int (Cls::*fp)(int) const`, inner frame has `mptr` (applied AFTER outer frame `func`), so
    // `frames[0]` (outer) turns `int` into `int(int) const`, then `frames[1]` (inner) wraps it in `mptr(Cls, int(int) const)`!
    // That already produces the exact right `member_ptr_ty`!

    declarator_res_t res;
    res.name        = found_name;
    res.name_span   = found_span;
    res.type        = cur_ty;
    res.fn_params   = std::move(outer_fn_params);
    res.has_fn_decl = outer_has_fn;
    res.qual_scope  = found_qual;
    res.op_kind     = found_op;
    res.is_dtor     = found_dtor;
    res.is_conv_op  = found_conv;
    res.is_override             = found_ov;
    res.is_final                = found_fin;
    res.explicit_noexcept_false = found_ne_false;

        for (const auto& p : res.fn_params) {
            if (p.is_explicit_obj)
                res.has_explicit_obj = true;
        }
    return res;
}

type_t* parser_t::parse_type_name() {
    decl_spec_t ds = parse_decl_specs();
    if (m_pending_gt > 0u)
        return ds.base_type;
    declarator_res_t d = parse_declarator(ds.base_type, true, true);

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

    if (target_ty != nullptr && target_ty->is_record() && target_ty->record != nullptr) {
        record_decl_t* trec = m_sema.ensure_record_complete(target_ty->record);
        target_ty           = m_sema.types().qual_of(trec->self_type, target_ty->quals);
    }

    // Determine per-element target type for C++ aggregate / array / initializer_list initialization.
    type_t*        init_list_elem_ty = nullptr;
    record_decl_t* agg_rec           = nullptr;
    u32            agg_fi            = 0u;
    if (cpp_mode() && target_ty != nullptr) {
        if (target_ty->is_array()) {
            init_list_elem_ty = target_ty->arr.elem;
        } else if (target_ty->is_record() && target_ty->record != nullptr) {
            record_decl_t* r = target_ty->record;
            if (r->name != sym_invalid && m_sema.interner().view(r->name) == "initializer_list"
                && r->tmpl_info != nullptr && r->tmpl_info->arg_count == 1u
                && r->tmpl_info->args[0].kind == tmpl_arg_kind_t::type_arg) {
                init_list_elem_ty = r->tmpl_info->args[0].type;
            } else if (!r->has_user_ctor) {
                agg_rec = r;
            }
        }
    }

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
            type_t* item_ty = init_list_elem_ty;
            if (!is_index && agg_rec != nullptr && field_s != sym_invalid) {
                field_lookup_t lk = m_sema.types().lookup_field(agg_rec, field_s);
                if (lk.found()) {
                    item_ty = lk.field->type;
                    for (u32 k = 0; k < agg_rec->field_count; ++k) {
                        if (&agg_rec->fields[k] == lk.field) {
                            agg_fi = k + 1u;
                            break;
                        }
                    }
                }
            }
            expr_t* val = (kind() == tok_kind_t::l_brace) ? parse_init_list(item_ty)
                                                          : parse_initializer(nullptr);
            if (cpp_mode() && item_ty != nullptr && val != nullptr)
                val = m_sema.implicit_convert(val, item_ty, val->span);

            expr_t* de            = m_sema.make_expr(expr_kind_t::designated_init,
                                                     span_t{des_off, cur().offset}, val->type);
            de->designated.value  = val;
            de->designated.field  = field_s;
            de->designated.index  = idx_val;
            if (is_index)
                de->flags |= ef_idx_des;
            items.push_back(de);
        } else {
            type_t* item_ty = init_list_elem_ty;
            if (agg_rec != nullptr) {
                while (agg_fi < agg_rec->field_count && agg_rec->fields[agg_fi].is_bitfield
                       && agg_rec->fields[agg_fi].name == sym_invalid) {
                    ++agg_fi;
                }
                if (agg_fi < agg_rec->field_count)
                    item_ty = agg_rec->fields[agg_fi++].type;
            }
            expr_t* val = (kind() == tok_kind_t::l_brace) ? parse_init_list(item_ty)
                                                          : parse_initializer(nullptr);
            if (cpp_mode() && item_ty != nullptr && val != nullptr)
                val = m_sema.implicit_convert(val, item_ty, val->span);
            items.push_back(val);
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

    while (at_sym(m_syms.s___extension__))
        advance();

    if (at_sym(sym_kw_static_assert) || at_sym(m_syms.s_Static_assert)) {
        parse_static_assert();
        return;
    }

    if (at_sym(sym_kw_asm) || at_sym(m_syms.s___asm) || at_sym(m_syms.s___asm__)) {
        skip_asm_label();
        match(tok_kind_t::semi);
        return;
    }

    if (cpp_mode()) {
        if (at_sym(sym_kw_extern) && peek().kind == tok_kind_t::str_lit) {
            parse_extern_c(out);
            return;
        }
        if (at_sym(sym_kw_namespace)) {
            parse_namespace_decl(out, false);
            return;
        }
        if (at_sym(sym_kw_inline) && peek_sym(sym_kw_namespace)) {
            advance();
            parse_namespace_decl(out, true);
            return;
        }
        if (at_sym(sym_kw_using)) {
            parse_using_decl(out);
            return;
        }
        if (at_sym(sym_kw_template)) {
            parse_template_decl(out);
            return;
        }
        // `extern template ...;` explicit instantiation declaration (suppression).
        if (at_sym(sym_kw_extern) && peek_sym(sym_kw_template)) {
            advance();
            parse_template_decl(out, nullptr, access_t::pub, nullptr, true);
            return;
        }
        // C++20 abbreviated function template (free or out-of-line member):
        // `bool ParameterSymbolBase::allMatching(std::ranges::range auto&& a, std::ranges::range auto&& b) { ... }`
        {
            std::size_t ab_start = m_pos;
            std::size_t lp_pos   = m_toks.size();
            std::size_t rp_pos   = m_toks.size();
            {
                u32 ad = 0u;
                for (std::size_t k = ab_start; k < m_toks.size(); ++k) {
                    tok_kind_t tk = m_toks[k].kind;
                    if (tk == tok_kind_t::semi || tk == tok_kind_t::l_brace || tk == tok_kind_t::eof)
                        break;
                    if (tk == tok_kind_t::less) { ++ad; continue; }
                    if (tk == tok_kind_t::greater) { if (ad > 0u) --ad; continue; }
                    if (tk == tok_kind_t::greater_greater) { ad = ad >= 2u ? ad - 2u : 0u; continue; }
                    if (tk == tok_kind_t::l_bracket) {
                        if (m_toks[k].ival > 0) k += static_cast<std::size_t>(m_toks[k].ival);
                        continue;
                    }
                    if (ad == 0u && tk == tok_kind_t::l_paren) {
                        sym_id_t ps = (k > ab_start && m_toks[k - 1u].kind == tok_kind_t::ident)
                                          ? m_toks[k - 1u].sym
                                          : sym_invalid;
                        if (ps == m_syms.s___attribute || ps == m_syms.s___attribute__
                            || ps == sym_kw_decltype || ps == sym_kw_alignas
                            || ps == sym_kw_noexcept || ps == sym_kw_explicit || ps == sym_kw_operator) {
                            if (m_toks[k].ival > 0) k += static_cast<std::size_t>(m_toks[k].ival);
                            continue;
                        }
                        if (k > ab_start && m_toks[k - 1u].kind == tok_kind_t::ident) {
                            lp_pos = k;
                            u32 dp = 0u;
                            for (std::size_t j = lp_pos; j < m_toks.size(); ++j) {
                                if (m_toks[j].kind == tok_kind_t::l_paren) ++dp;
                                else if (m_toks[j].kind == tok_kind_t::r_paren) {
                                    if (--dp == 0u) { rp_pos = j; break; }
                                }
                            }
                        }
                        break;
                    }
                }
            }
            bool has_auto_param = false;
            if (lp_pos < rp_pos && rp_pos < m_toks.size()) {
                u32 pdep = 0u;
                for (std::size_t k = lp_pos + 1u; k < rp_pos; ++k) {
                    tok_kind_t tk = m_toks[k].kind;
                    if (tk == tok_kind_t::l_paren || tk == tok_kind_t::l_bracket || tk == tok_kind_t::l_brace)
                        ++pdep;
                    else if ((tk == tok_kind_t::r_paren || tk == tok_kind_t::r_bracket || tk == tok_kind_t::r_brace) && pdep > 0u)
                        --pdep;
                    else if (pdep == 0u && tk == tok_kind_t::ident && m_toks[k].sym == sym_kw_auto) {
                        has_auto_param = true;
                        break;
                    }
                }
            }
            if (has_auto_param) {
                sym_id_t       fname      = m_toks[lp_pos - 1u].sym;
                span_t         fsp{m_toks[lp_pos - 1u].offset, m_toks[lp_pos - 1u].offset + m_toks[lp_pos - 1u].len};
                record_decl_t* owner_rec  = nullptr;
                std::size_t    qual_lo    = lp_pos - 1u;
                std::size_t    qual_hi    = lp_pos - 1u;
                if (lp_pos >= ab_start + 3u && m_toks[lp_pos - 2u].kind == tok_kind_t::colon_colon
                    && m_toks[lp_pos - 3u].kind == tok_kind_t::ident) {
                    if (decl_t* td = m_sema.lookup_type(m_toks[lp_pos - 3u].sym);
                        td != nullptr && td->type != nullptr && td->type->non_ref()->is_record()) {
                        owner_rec = td->type->non_ref()->record;
                        qual_lo   = lp_pos - 3u;
                        qual_hi   = lp_pos - 1u;
                    }
                }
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
                ftoks.reserve(fn_end - ab_start + 2u);
                u32         pdep2     = 0u;
                u32         auto_idx  = 0u;
                std::size_t seg_start = lp_pos + 1u;
                for (std::size_t k = ab_start; k < fn_end; ++k) {
                    if (owner_rec != nullptr && k >= qual_lo && k < qual_hi)
                        continue;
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

                if (owner_rec != nullptr) {
                    if (template_decl_t* existing = m_sema.lookup_template_in_record(owner_rec, fname)) {
                        for (template_decl_t* cur_t = existing; cur_t != nullptr; cur_t = cur_t->next_overload) {
                            if (cur_t->param_count == fparams.size()) {
                                cur_t->decl_tok_start = 0u;
                                cur_t->decl_tok_end   = tok_base_len - 1u;
                                cur_t->tok_base       = arena_toks;
                                cur_t->tok_len        = static_cast<u32>(combined.size());
                                cur_t->params         = m_sema.tu().sema_arena.alloc_array<template_param_t>(fparams.size());
                                std::memcpy(cur_t->params, fparams.data(), fparams.size() * sizeof(template_param_t));
                                break;
                            }
                        }
                    }
                    return;
                }

                auto* td           = m_sema.tu().sema_arena.make<template_decl_t>();
                td->kind           = tmpl_kind_t::func_tmpl;
                td->name           = fname;
                td->decl_seq       = m_sema.current_decl_seq();
                td->span           = fsp;
                td->parent_ns      = m_sema.current_ns();
                td->decl_tok_start = 0u;
                td->decl_tok_end   = tok_base_len - 1u;
                td->tok_base       = arena_toks;
                td->tok_len        = static_cast<u32>(combined.size());
                td->param_count    = static_cast<u32>(fparams.size());
                td->params         = m_sema.tu().sema_arena.alloc_array<template_param_t>(fparams.size());
                std::memcpy(td->params, fparams.data(), fparams.size() * sizeof(template_param_t));
                m_sema.declare_template(td);
                return;
            }
        }
        // Non-template explicit CTAD deduction guide: `[explicit] ClsName(Params...) -> ClsName<Args...>;`
        {
            std::size_t save_g = m_pos;
            if (at_sym(sym_kw_explicit))
                advance();
            if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::l_paren) {
                if (template_decl_t* target_cls = m_sema.lookup_template(cur().sym);
                    target_cls != nullptr && target_cls->kind == tmpl_kind_t::class_tmpl) {
                    advance(); // ClsName
                    skip_balanced(); // (Params...)
                    if (kind() == tok_kind_t::arrow) {
                        advance(); // ->
                        while (!at_eof() && kind() != tok_kind_t::semi) {
                            if (is_open_bracket(kind()))
                                skip_balanced();
                            else
                                advance();
                        }
                        u32 guide_end = static_cast<u32>(m_pos);
                        expect(tok_kind_t::semi, "';'");
                        auto* gd           = m_sema.tu().sema_arena.make<template_decl_t>();
                        gd->kind           = tmpl_kind_t::deduction_guide;
                        gd->name           = target_cls->name;
                        gd->decl_seq       = m_sema.current_decl_seq();
                        gd->parent_ns      = m_sema.current_ns();
                        gd->decl_tok_start = static_cast<u32>(save_g);
                        gd->decl_tok_end   = guide_end;
                        gd->tok_base       = m_toks.data();
                        gd->tok_len        = static_cast<u32>(m_toks.size());
                        m_sema.prepend_tmpl_guide(target_cls, gd);
                        return;
                    }
                }
            }
            m_pos = save_g;
        }
        // CTAD variable declaration at file/namespace scope: `static constexpr std::array a = {1, 2};` or `Box b(42);`
        {
            std::size_t save_ct = m_pos;
            u8          ct_q    = qual_none;
            u16         ct_stor = sc_none;
            u32         ct_cf   = df_none;
            while (at_sym(sym_kw_static) || at_sym(sym_kw_inline) || at_sym(sym_kw_const)
                   || at_sym(sym_kw_constexpr) || at_sym(sym_kw_constinit) || at_sym(sym_kw_volatile)) {
                if (at_sym(sym_kw_static))         ct_stor |= sc_static;
                else if (at_sym(sym_kw_inline))    ct_stor |= sc_inline;
                else if (at_sym(sym_kw_const))     ct_q    |= qual_const;
                else if (at_sym(sym_kw_volatile))  ct_q    |= qual_volatile;
                else if (at_sym(sym_kw_constexpr)) ct_cf   |= df_constexpr;
                else if (at_sym(sym_kw_constinit)) ct_cf   |= df_constinit;
                advance();
            }
            qual_scope_t ct_qs;
            bool         has_ct_qs = false;
            if (kind() == tok_kind_t::colon_colon
                || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
                has_ct_qs = try_parse_qualified_scope(ct_qs);
            }
            if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::ident
                && (has_ct_qs
                    || ((m_sema.current_class() == nullptr || m_sema.current_class()->name != cur().sym)
                        && m_sema.lookup_type(cur().sym) == nullptr))) {
                template_decl_t* ct = has_ct_qs
                                          ? (ct_qs.rec ? m_sema.lookup_template_in_record(ct_qs.rec, cur().sym)
                                                       : m_sema.lookup_template_in_namespace(ct_qs.ns, cur().sym, true))
                                          : m_sema.lookup_template(cur().sym);
                while (ct != nullptr && ct->alias_target != nullptr)
                    ct = ct->alias_target;
                if (ct != nullptr && ct->kind == tmpl_kind_t::class_tmpl) {
                    span_t tsp{cur().offset, cur().offset + cur().len};
                    advance();
                    sym_id_t vname = cur().sym;
                    span_t   vsp{cur().offset, cur().offset + cur().len};
                    advance();
                    std::vector<expr_t*> args;
                    bool                 is_br = false;
                    if (match(tok_kind_t::l_paren)) {
                        parse_arg_list(args, tok_kind_t::r_paren);
                    } else if (match(tok_kind_t::l_brace)) {
                        is_br = true;
                        parse_arg_list(args, tok_kind_t::r_brace);
                    } else if (match(tok_kind_t::eq)) {
                        if (match(tok_kind_t::l_brace)) {
                            is_br = true;
                            parse_arg_list(args, tok_kind_t::r_brace);
                        } else {
                            args.push_back(parse_assignment_expr());
                        }
                    }
                    expect(tok_kind_t::semi, "';'");
                    type_t* deduced_ty = deduce_class_template_ctad(ct, args, tsp, is_br);
                    if (ct_q != qual_none)
                        deduced_ty = m_sema.types().qual_of(deduced_ty, ct_q);
                    decl_t* vd         = m_sema.make_decl(decl_kind_t::var_decl, vname, vsp, deduced_ty);
                    vd->parent_ns      = m_sema.current_ns();
                    vd->storage        = ct_stor;
                    vd->cxx_flags      = ct_cf;
                    if (deduced_ty->is_record() && deduced_ty->record != nullptr) {
                        record_decl_t* drec = m_sema.ensure_record_complete(deduced_ty->record, vsp);
                        deduced_ty          = m_sema.types().qual_of(drec->self_type, deduced_ty->quals);
                        if (is_br && !drec->has_user_ctor) {
                            expr_t* il           = m_sema.make_expr(expr_kind_t::init_list, vsp, deduced_ty);
                            il->aux              = static_cast<u32>(args.size());
                            il->init_list.target = deduced_ty;
                            if (!args.empty()) {
                                il->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(args.size());
                                std::memcpy(il->init_list.items, args.data(), args.size() * sizeof(expr_t*));
                            }
                            vd->init = il;
                        } else {
                            vd->init = m_sema.make_construct_expr(deduced_ty->record, args, vsp, true, is_br);
                        }
                    }
                    m_sema.declare_ordinary(vd);
                    out.push_back(vd);
                    return;
                }
            }
            m_pos = save_ct;
        }
    }

    decl_spec_t ds = parse_decl_specs(cpp_mode());
    if (match(tok_kind_t::semi))
        return;

    for (bool first = true; ; first = false) {
        declarator_res_t d = parse_declarator(ds.base_type, false, false, cpp_mode());
        sym_id_t asm_lbl   = skip_asm_label();
        parse_trailing_decl_attrs(d.type);

        if (cpp_mode() && first && d.qual_scope.found && d.qual_scope.rec != nullptr) {
            parse_out_of_line_member_def(ds, d, out);
            return;
        }

        bool is_typedef = (ds.storage & sc_typedef) != 0;
        bool is_func    = !is_typedef && d.type != nullptr && d.type->is_func();

        // Check for function definition (normal `{` or K&R parameter decls before `{`).
        bool is_knr_def = false;
        if (!cpp_mode() && first && is_func && d.has_fn_decl && kind() != tok_kind_t::semi
            && kind() != tok_kind_t::comma && kind() != tok_kind_t::l_brace
            && is_decl_spec_start()) {
            is_knr_def = true;
        }

        if (first && is_func && (kind() == tok_kind_t::l_brace || is_knr_def)) {
            decl_t* fnd         = m_sema.make_decl(decl_kind_t::func_decl, d.name, d.name_span, d.type);
            fnd->asm_name       = asm_lbl;
            fnd->storage        = ds.storage;
            fnd->align_override = ds.align_override;
            fnd->op_kind        = d.op_kind;
            fnd->parent_ns      = m_sema.current_ns();
            fnd->cxx_flags      = ds.cxx_flags | df_is_defined
                                | (m_sema.in_extern_c() ? df_extern_c : df_none)
                                | (d.op_kind != cxx_op_t::none ? df_operator : df_none);
            if (!d.fn_params.empty()) {
                bool any_def = false;
                for (const auto& pi : d.fn_params) {
                    if (pi.default_arg != nullptr)
                        any_def = true;
                }
                if (any_def) {
                    fnd->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                    for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                        fnd->fn.default_args[pi] = d.fn_params[pi].default_arg;
                }
            }
            decl_t* reg = m_sema.declare_ordinary(fnd);
            if (reg != fnd && m_sema.is_func_defined(reg))
                m_sema.error(fnd->span, "redefinition of function '" + std::string(m_sema.interner().view(fnd->name)) + "'");

            m_sema.push_scope();
            decl_t* prev_fn       = m_sema.current_func();
            u32     prev_fn_depth = m_sema.func_scope_depth();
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

            std::vector<decl_t*> pdecls;
            pdecls.reserve(d.fn_params.size());
            for (const auto& pi : d.fn_params) {
                decl_t* pd = m_sema.make_decl(decl_kind_t::param_decl, pi.name, pi.span, pi.type);
                if (pi.is_tmpl_dep)
                    pd->flags |= decl_flag_tmpl_dep;
                m_sema.declare_ordinary(pd);
                pdecls.push_back(pd);
            }

            if (!pdecls.empty()) {
                decl_t** parr = m_sema.tu().sema_arena.alloc_array<decl_t*>(pdecls.size());
                std::memcpy(parr, pdecls.data(), pdecls.size() * sizeof(decl_t*));
                m_sema.tu().set_fn_params(reg, parr, static_cast<u32>(pdecls.size()));
            }

            // Defer non-constexpr, non-auto-return inline functions in `namespace std` until ODR-used!
            bool defer_std_inline = false;
            if (cpp_mode() && (reg->flags & decl_flag_frozen) == 0
                && (reg->storage & sc_inline) != 0 && !reg->is_constexpr()
                && (reg->cxx_flags & df_consteval) == 0 && prev_fn == nullptr && !m_sema.speculating()
                && kind() == tok_kind_t::l_brace && reg->type != nullptr && reg->type->is_func()
                && !reg->type->fn.ret->contains_auto()) {
                for (ns_decl_t* ns = m_sema.current_ns(); ns != nullptr; ns = ns->parent) {
                    if (ns->name == m_syms.s_std) {
                        defer_std_inline = true;
                        break;
                    }
                }
            }

            if (defer_std_inline) {
                reg->fn.body_tok_start = static_cast<u32>(m_pos);
                skip_balanced();
                reg->fn.body_tok_end   = static_cast<u32>(m_pos);
                auto* lenv             = m_sema.tu().sema_arena.make<lazy_method_env_t>();
                lenv->tok_base         = m_toks.data();
                lenv->tok_len          = static_cast<u32>(m_toks.size());
                lenv->decl_seq         = m_sema.current_decl_seq();
                lenv->rec              = nullptr;
                lenv->ns               = m_sema.current_ns();
                reg->fn.lazy_env       = lenv;
                reg->cxx_flags        &= ~df_is_defined;
            } else {
                if (cpp_mode() && reg->type != nullptr && reg->type->is_func()) {
                    type_t* rt = reg->type->fn.ret;
                    if (rt != nullptr && !rt->is_reference() && rt->is_record() && rt->record != nullptr)
                        m_sema.ensure_record_complete(rt->record, reg->span);
                    for (decl_t* pd : pdecls) {
                        if (pd != nullptr && pd->type != nullptr && !pd->type->is_reference()
                            && pd->type->is_record() && pd->type->record != nullptr) {
                            m_sema.ensure_record_complete(pd->type->record, pd->span);
                        }
                    }
                }
                stmt_t* fbody = parse_compound_stmt(false);
                m_sema.tu().set_fn_body(reg, fbody);
                type_t* reg_fn_ty = m_sema.tu().fn_type(reg);
                if (cpp_mode() && reg_fn_ty != nullptr && reg_fn_ty->is_func()
                    && reg_fn_ty->fn.ret->contains_auto()) {
                    type_t* deduced_ret = nullptr;
                    type_t* pat_ret     = reg_fn_ty->fn.ret;
                    auto    find_ret    = [&](auto&& self, const stmt_t* st) -> void {
                        if (st == nullptr || deduced_ret != nullptr)
                            return;
                        if (st->kind == stmt_kind_t::return_st && st->expr != nullptr
                            && !st->expr->type->is_error()) {
                            deduced_ret = m_sema.deduce_auto_type(pat_ret, st->expr, st->span);
                            return;
                        }
                        if (st->kind == stmt_kind_t::compound_st) {
                            for (u32 si = 0; si < st->count; ++si)
                                self(self, st->items[si]);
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
                            for (u32 hi = 0; hi < st->try_s->handler_count; ++hi)
                                self(self, st->try_s->handlers[hi].body);
                        }
                    };
                    find_ret(find_ret, fbody);
                    if (deduced_ret == nullptr)
                        deduced_ret = m_sema.types().void_ty();
                    std::vector<type_t*> ptypes(reg_fn_ty->fn.params,
                                                reg_fn_ty->fn.params + reg_fn_ty->fn.param_count);
                    m_sema.tu().set_fn_type(reg, m_sema.types().func_of(deduced_ret, ptypes,
                                                                        (reg_fn_ty->flags & tyf_variadic) != 0,
                                                                        false, reg_fn_ty->flags));
                }
            }

            m_sema.restore_current_func(prev_fn, prev_fn_depth);
            m_sema.pop_scope();
            out.push_back(reg);
            return;
        }

        decl_kind_t dk = is_typedef ? decl_kind_t::typedef_decl
                                    : (is_func ? decl_kind_t::func_decl : decl_kind_t::var_decl);
        // Itanium C++ ABI §5.1.5.2 / ISO C++ [dcl.typedef]/9: typedef name for linkage purposes
        // on unnamed struct/union/enum (`typedef struct { ... } __mbstate_t;`).
        if (is_typedef && d.name != sym_invalid && d.type != nullptr) {
            if (d.type->is_record() && d.type->record != nullptr && d.type->record->name == sym_invalid)
                d.type->record->name = d.name;
            else if (d.type->is_enum() && d.type->enm != nullptr && d.type->enm->name == sym_invalid)
                d.type->enm->name = d.name;
        }
        decl_t*     nd = m_sema.make_decl(dk, d.name, d.name_span, d.type);
        nd->asm_name   = asm_lbl;
        nd->storage    = ds.storage;
        nd->align_override = ds.align_override;
        nd->op_kind    = d.op_kind;
        nd->parent_ns  = m_sema.current_ns();
        nd->cxx_flags  = ds.cxx_flags
                       | (m_sema.in_extern_c() ? df_extern_c : df_none)
                       | (d.op_kind != cxx_op_t::none ? df_operator : df_none);

        if (is_func) {
            if (!d.fn_params.empty()) {
                bool any_def = false;
                for (const auto& pi : d.fn_params) {
                    if (pi.default_arg != nullptr)
                        any_def = true;
                }
                if (any_def) {
                    nd->fn.default_args = m_sema.tu().sema_arena.alloc_zeroed_array<expr_t*>(d.fn_params.size());
                    for (u32 pi = 0; pi < d.fn_params.size(); ++pi)
                        nd->fn.default_args[pi] = d.fn_params[pi].default_arg;
                }
            }
            if (cpp_mode() && match(tok_kind_t::eq)) {
                if (at_sym(sym_kw_delete)) {
                    nd->cxx_flags |= df_deleted;
                    advance();
                } else if (at_sym(sym_kw_default)) {
                    nd->cxx_flags |= df_defaulted;
                    advance();
                }
            }
        } else if (!is_typedef) {
            if (cpp_mode() && (nd->storage & sc_extern) == 0 && nd->type != nullptr
                && nd->type->is_record() && nd->type->record != nullptr) {
                record_decl_t* nrec = m_sema.ensure_record_complete(nd->type->record, d.name_span);
                nd->type            = m_sema.types().qual_of(nrec->self_type, nd->type->quals);
            }
            if (match(tok_kind_t::eq)) {
                nd->init = parse_initializer(nd->type);
                if (cpp_mode() && nd->init != nullptr && nd->type != nullptr && !nd->type->contains_auto())
                    nd->init = m_sema.implicit_convert(nd->init, nd->type, nd->init->span);
            } else if (cpp_mode() && match(tok_kind_t::l_paren)) {
                std::vector<expr_t*> args;
                parse_arg_list(args, tok_kind_t::r_paren);
                if (nd->type->is_record())
                    nd->init = m_sema.make_construct_expr(nd->type->record, args, d.name_span, true);
                else if (!args.empty())
                    nd->init = args[0];
            } else if (cpp_mode() && kind() == tok_kind_t::l_brace) {
                if (nd->type->is_record() && nd->type->record != nullptr && nd->type->record->has_user_ctor) {
                    advance();
                    std::vector<expr_t*> args;
                    parse_arg_list(args, tok_kind_t::r_brace);
                    nd->init = m_sema.make_construct_expr(nd->type->record, args, d.name_span, true, true);
                } else {
                    nd->init = parse_init_list(nd->type);
                }
            } else if (cpp_mode() && (nd->storage & sc_extern) == 0 && nd->type->is_record()
                       && nd->type->record != nullptr && !nd->type->record->is_trivial
                       && (nd->type->record->default_ctor != nullptr
                           || nd->type->record->member_template_count > 0u)) {
                nd->init = m_sema.make_construct_expr(nd->type->record, {}, d.name_span, true);
            }

            if (cpp_mode() && nd->init != nullptr
                && (nd->type->is_auto() || (nd->type->is_reference() && nd->type->pointee->is_auto())
                    || (nd->type->is_pointer() && nd->type->pointee->is_auto()))) {
                nd->type = m_sema.deduce_auto_type(nd->type, nd->init, d.name_span);
            }

            if (nd->init != nullptr && nd->type->is_array() && (nd->type->flags & tyf_incomplete_array) != 0) {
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
    if (at_sym(sym_kw_static_assert) || at_sym(m_syms.s_Static_assert)) {
        parse_static_assert();
        return;
    }

    if (at_sym(sym_kw_asm) || at_sym(m_syms.s___asm) || at_sym(m_syms.s___asm__)) {
        skip_asm_label();
        match(tok_kind_t::semi);
        return;
    }

    if (cpp_mode() && at_sym(sym_kw_using)) {
        parse_using_decl(out);
        return;
    }

    if (cpp_mode() && at_sym(sym_kw_namespace)) {
        parse_namespace_decl(out, false);
        return;
    }

    // CTAD local variable declaration: `[const] [qual::]Box b(42);` or `std::shared_lock lk(m);`
    if (cpp_mode()) {
        std::size_t save_p = m_pos;
        u8          ct_q   = qual_none;
        u32         ct_cf  = df_none;
        while (at_sym(sym_kw_const) || at_sym(sym_kw_constexpr) || at_sym(sym_kw_volatile)) {
            if (at_sym(sym_kw_const)) ct_q |= qual_const;
            else if (at_sym(sym_kw_volatile)) ct_q |= qual_volatile;
            else if (at_sym(sym_kw_constexpr)) ct_cf |= df_constexpr;
            advance();
        }
        qual_scope_t ct_qs;
        bool         has_ct_qs = false;
        if (kind() == tok_kind_t::colon_colon
            || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon)) {
            has_ct_qs = try_parse_qualified_scope(ct_qs);
        }
        if (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::ident
            && (has_ct_qs
                || ((m_sema.current_class() == nullptr || m_sema.current_class()->name != cur().sym)
                    && m_sema.lookup_type(cur().sym) == nullptr))) {
            template_decl_t* ct = has_ct_qs
                                      ? (ct_qs.rec ? m_sema.lookup_template_in_record(ct_qs.rec, cur().sym)
                                                   : m_sema.lookup_template_in_namespace(ct_qs.ns, cur().sym, true))
                                      : m_sema.lookup_template(cur().sym);
            while (ct != nullptr && ct->alias_target != nullptr)
                ct = ct->alias_target;
            // C++20 [over.match.class.deduct]/3: CTAD for simple alias templates
            // (e.g. `template<class R> using __exception_guard = __exception_guard_exceptions<R>;`).
            if (ct != nullptr && ct->kind == tmpl_kind_t::alias_tmpl && ct->tok_base != nullptr
                && ct->decl_tok_end > ct->decl_tok_start) {
                u32 ti = ct->decl_tok_start;
                ns_decl_t* ans = ct->parent_ns != nullptr ? ct->parent_ns : m_sema.current_ns();
                while (ti < ct->decl_tok_end && ct->tok_base[ti].kind == tok_kind_t::ident) {
                    if (ti + 1u < ct->decl_tok_end && ct->tok_base[ti + 1u].kind == tok_kind_t::colon_colon) {
                        if (ns_decl_t* sub = m_sema.lookup_sub_namespace(ans, ct->tok_base[ti].sym))
                            ans = sub;
                        ti += 2u;
                        continue;
                    }
                    if (ti + 1u < ct->decl_tok_end && ct->tok_base[ti + 1u].kind == tok_kind_t::less) {
                        if (template_decl_t* tgt = m_sema.lookup_template_in_namespace(ans, ct->tok_base[ti].sym, true)) {
                            while (tgt != nullptr && tgt->alias_target != nullptr)
                                tgt = tgt->alias_target;
                            if (tgt != nullptr && tgt->kind == tmpl_kind_t::class_tmpl)
                                ct = tgt;
                        }
                    }
                    break;
                }
            }
            if (ct != nullptr && ct->kind == tmpl_kind_t::class_tmpl) {
                span_t tsp{cur().offset, cur().offset + cur().len};
                advance();
                sym_id_t vname = cur().sym;
                span_t   vsp{cur().offset, cur().offset + cur().len};
                advance();
                std::vector<expr_t*> args;
                bool                 is_br = false;
                if (match(tok_kind_t::l_paren)) {
                    parse_arg_list(args, tok_kind_t::r_paren);
                } else if (match(tok_kind_t::l_brace)) {
                    is_br = true;
                    parse_arg_list(args, tok_kind_t::r_brace);
                } else if (match(tok_kind_t::eq)) {
                    if (match(tok_kind_t::l_brace)) {
                        is_br = true;
                        parse_arg_list(args, tok_kind_t::r_brace);
                    } else {
                        args.push_back(parse_assignment_expr());
                    }
                }
                expect(tok_kind_t::semi, "';'");
                type_t* dty = deduce_class_template_ctad(ct, args, tsp, is_br);
                if (ct_q != qual_none)
                    dty = m_sema.types().qual_of(dty, ct_q);
                decl_t* vd    = m_sema.make_decl(decl_kind_t::var_decl, vname, vsp, dty);
                vd->cxx_flags = ct_cf;
                if (dty->is_record() && dty->record != nullptr) {
                    record_decl_t* drec = m_sema.ensure_record_complete(dty->record, vsp);
                    dty                 = m_sema.types().qual_of(drec->self_type, dty->quals);
                    if (is_br && !drec->has_user_ctor) {
                        expr_t* il           = m_sema.make_expr(expr_kind_t::init_list, vsp, dty);
                        il->aux              = static_cast<u32>(args.size());
                        il->init_list.target = dty;
                        if (!args.empty()) {
                            il->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(args.size());
                            std::memcpy(il->init_list.items, args.data(), args.size() * sizeof(expr_t*));
                        }
                        vd->init = il;
                    } else {
                        vd->init = m_sema.make_construct_expr(dty->record, args, vsp, true, is_br);
                    }
                }
                m_sema.declare_ordinary(vd);
                out.push_back(vd);
                return;
            }
        }
        m_pos = save_p;
    }

    std::size_t decl_lo = m_pos;
    decl_spec_t ds      = parse_decl_specs();
    if (match(tok_kind_t::semi))
        return;

    // C++17 structured binding: `[const] auto [&|&&] [a, b, ...] = expr;`
    if (cpp_mode() && ds.base_type != nullptr && ds.base_type->unq->is_auto()
        && (kind() == tok_kind_t::l_bracket
            || ((kind() == tok_kind_t::amp || kind() == tok_kind_t::amp_amp)
                && peek().kind == tok_kind_t::l_bracket))) {
        parse_structured_binding(ds, out);
        expect(tok_kind_t::semi, "';' after structured binding");
        return;
    }

    for (;;) {
        declarator_res_t d = parse_declarator(ds.base_type, false);
        sym_id_t asm_lbl   = skip_asm_label();
        parse_trailing_decl_attrs(d.type);

        bool        is_typedef = (ds.storage & sc_typedef) != 0;
        bool        is_func    = !is_typedef && d.type != nullptr && d.type->is_func();
        decl_kind_t dk         = is_typedef ? decl_kind_t::typedef_decl
                                            : (is_func ? decl_kind_t::func_decl : decl_kind_t::var_decl);

        decl_t* nd         = m_sema.make_decl(dk, d.name, d.name_span, d.type);
        nd->asm_name       = asm_lbl;
        nd->storage        = ds.storage;
        nd->align_override = ds.align_override;
        nd->cxx_flags      = ds.cxx_flags;
        if (cpp_mode() && is_func)
            nd->parent_ns = m_sema.current_ns();
        if (cpp_mode() && dk == decl_kind_t::var_decl
            && (ds.storage & (sc_static | sc_thread_local)) != 0) {
            nd->cxx_flags  |= df_is_local_static;
            nd->parent_func = m_sema.current_func();
        }

        // Register before initializer (unless `auto`, which needs type deduced first!).
        bool    is_auto_ty = cpp_mode() && nd->type != nullptr
                          && (nd->type->is_auto()
                              || (nd->type->is_reference() && nd->type->pointee->is_auto())
                              || (nd->type->is_pointer() && nd->type->pointee->is_auto()));
        decl_t* reg = is_auto_ty ? nd : m_sema.declare_ordinary(nd);

        if (!is_typedef && !is_func) {
            if (cpp_mode() && (reg->storage & sc_extern) == 0 && reg->type != nullptr
                && reg->type->is_record() && reg->type->record != nullptr) {
                record_decl_t* rrec = m_sema.ensure_record_complete(reg->type->record, d.name_span);
                if ((reg->flags & decl_flag_frozen) == 0)
                    reg->type = m_sema.types().qual_of(rrec->self_type, reg->type->quals);
            }
            if (match(tok_kind_t::eq)) {
                reg->init = parse_initializer(is_auto_ty ? nullptr : reg->type);
                if (!is_auto_ty && cpp_mode() && reg->init != nullptr)
                    reg->init = m_sema.implicit_convert(reg->init, reg->type, reg->init->span);
            } else if (cpp_mode() && match(tok_kind_t::l_paren)) {
                std::vector<expr_t*> args;
                parse_arg_list(args, tok_kind_t::r_paren);
                if (reg->type->is_record())
                    reg->init = m_sema.make_construct_expr(reg->type->record, args, d.name_span, true);
                else if (!args.empty())
                    reg->init = m_sema.implicit_convert(args[0], reg->type, d.name_span);
            } else if (cpp_mode() && kind() == tok_kind_t::l_brace) {
                if (reg->type->is_record() && reg->type->record != nullptr && reg->type->record->has_user_ctor) {
                    advance();
                    std::vector<expr_t*> args;
                    parse_arg_list(args, tok_kind_t::r_brace);
                    reg->init = m_sema.make_construct_expr(reg->type->record, args, d.name_span, true, true);
                } else {
                    reg->init = parse_init_list(is_auto_ty ? nullptr : reg->type);
                }
            } else if (cpp_mode() && (reg->storage & sc_extern) == 0 && reg->type->is_record()
                       && reg->type->record != nullptr && !reg->type->record->is_trivial
                       && (reg->type->record->default_ctor != nullptr
                           || reg->type->record->member_template_count > 0u)) {
                reg->init = m_sema.make_construct_expr(reg->type->record, {}, d.name_span, true);
            }

            if (is_auto_ty) {
                reg->type = m_sema.deduce_auto_type(reg->type, reg->init, d.name_span);
                reg       = m_sema.declare_ordinary(reg);
            }
            if (m_sema.phase1_max_seq() != 0u && (reg->flags & decl_flag_frozen) == 0u
                && tokens_have_dependent_name(decl_lo, m_pos)) {
                reg->flags |= decl_flag_tmpl_dep;
            }

            if (reg->init != nullptr && reg->type->is_array() && (reg->type->flags & tyf_incomplete_array) != 0) {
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

void parser_t::parse_translation_unit(bool run_finalize) {
    while (!at_eof()) {
        if (m_sema.snapshot_bailout())
            return;
        std::size_t before = m_pos;
        parse_top_level_decl(m_sema.tu().decls);
        if (m_sema.snapshot_bailout())
            return;
        if (m_pos == before && !at_eof()) {
            m_sema.error(span_t{cur().offset, cur().offset + cur().len}, "unexpected token at file scope");
            sync_to_stmt_or_semi();
            if (m_pos == before && !at_eof())
                advance();
        }
    }
    if (run_finalize && cpp_mode() && !m_sema.snapshot_bailout())
        finalize_lazy_special_members();
}

stmt_t* parser_t::parse_compound_stmt(bool push_new_scope) {
    u32 start_off = cur().offset;
    expect(tok_kind_t::l_brace, "'{'");

    if (push_new_scope)
        m_sema.push_scope();

    std::vector<stmt_t*> items;

    while (!at_eof() && kind() != tok_kind_t::r_brace) {
        if (at_sym(sym_kw_static_assert) || at_sym(m_syms.s_Static_assert)) {
            parse_static_assert();
            continue;
        }

        // Skip leading C++11/GNU attributes before checking label vs declaration (`[[unlikely]] default:`, `[[maybe_unused]] int x;`).
        if (kind() == tok_kind_t::l_bracket && peek().kind == tok_kind_t::l_bracket)
            skip_attributes();

        // Distinguish label (`ident :`) from declaration starting with typedef/type name.
        bool is_label = (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon);
        if (!is_label && (cpp_mode() ? is_cxx_decl_stmt_start() : is_decl_spec_start())) {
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

    // C++23 `if consteval { ... } [else { ... }]` and `if ! consteval { ... } [else { ... }]`!
    if (cpp_mode() && (at_sym(sym_kw_consteval)
                       || (kind() == tok_kind_t::bang && peek_sym(sym_kw_consteval)))) {
        bool is_neg = match(tok_kind_t::bang);
        advance(); // 'consteval'
        stmt_t* then_st = parse_compound_stmt(true);
        stmt_t* else_st = nullptr;
        if (at_sym(sym_kw_else)) {
            advance();
            else_st = parse_statement();
        }
        stmt_t* s       = m_sema.make_stmt(stmt_kind_t::if_consteval_st, span_t{start_off, cur().offset});
        s->flags        = is_neg ? 1u : 0u;
        s->if_s.cond    = nullptr;
        s->if_s.then_st = then_st;
        s->if_s.else_st = else_st;
        return s;
    }

    bool is_constexpr_if = cpp_mode() && at_sym(sym_kw_constexpr);
    if (is_constexpr_if)
        advance();

    expect(tok_kind_t::l_paren, "'('");

    // Optional C++17 init-statement: `if (init; cond)`
    stmt_t* init_st = nullptr;
    bool    pushed  = false;
    if (cpp_mode()) {
        // Scan ahead inside `(...)` for a top-level `;`.
        std::size_t scan = m_pos;
        u32         dep  = 0u;
        bool        has_semi = false;
        while (scan < m_toks.size()) {
            tok_kind_t k = m_toks[scan].kind;
            if (k == tok_kind_t::eof) break;
            if (k == tok_kind_t::l_paren || k == tok_kind_t::l_bracket || k == tok_kind_t::l_brace) ++dep;
            else if (k == tok_kind_t::r_paren) { if (dep == 0u) break; --dep; }
            else if (k == tok_kind_t::r_bracket || k == tok_kind_t::r_brace) { if (dep > 0u) --dep; }
            else if (k == tok_kind_t::semi && dep == 0u) { has_semi = true; break; }
            ++scan;
        }
        if (has_semi) {
            m_sema.push_scope();
            pushed = true;
            if (is_cxx_decl_stmt_start()) {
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
        }
    }

    expr_t* cond = nullptr;
    bool    is_cond_decl = false;
    if (cpp_mode() && is_cxx_decl_stmt_start()) {
        // C++ condition declaration `if (auto x = init)` / `if (T x = init)` must have a top-level `=` before `)`
        // and no top-level `&&`/`||` (so `if constexpr (same_as<A, B> && ...)` is NOT misparsed as a declaration!).
        std::size_t sc  = m_pos;
        u32         dep = 0u;
        u32         ad  = 0u;
        while (sc < m_toks.size()) {
            tok_kind_t tk = m_toks[sc].kind;
            if (tk == tok_kind_t::eof) break;
            if (is_open_bracket(tk)) { ++dep; ++sc; continue; }
            if (tk == tok_kind_t::r_paren) { if (dep == 0u) break; --dep; ++sc; continue; }
            if (is_close_bracket(tk)) { if (dep > 0u) --dep; ++sc; continue; }
            if (dep == 0u) {
                if (tk == tok_kind_t::less) ++ad;
                else if (tk == tok_kind_t::greater && ad > 0u) --ad;
                else if (tk == tok_kind_t::greater_greater && ad > 0u) ad = ad >= 2u ? ad - 2u : 0u;
                else if (ad == 0u && (tk == tok_kind_t::amp_amp || tk == tok_kind_t::pipe_pipe)) {
                    is_cond_decl = false;
                    break;
                } else if (ad == 0u && tk == tok_kind_t::eq) {
                    is_cond_decl = true;
                    break;
                }
            }
            ++sc;
        }
    }
    if (is_cond_decl) {
        if (!pushed) {
            m_sema.push_scope();
            pushed = true;
        }
        u32              doff = cur().offset;
        decl_spec_t      ds   = parse_decl_specs();
        declarator_res_t d    = parse_declarator(ds.base_type, false, false, false);
        expr_t*          init = nullptr;
        if (match(tok_kind_t::eq))
            init = parse_assignment_expr();
        else if (kind() == tok_kind_t::l_brace)
            init = parse_init_list(d.type);
        type_t* var_ty = d.type;
        if (var_ty != nullptr && var_ty->contains_auto() && init != nullptr)
            var_ty = m_sema.deduce_auto_type(var_ty, init, d.name_span);
        decl_t* vd  = m_sema.make_decl(decl_kind_t::var_decl, d.name, d.name_span, var_ty);
        vd->storage = ds.storage;
        vd->init    = init != nullptr ? m_sema.implicit_convert(init, var_ty, d.name_span) : nullptr;
        m_sema.declare_ordinary(vd);
        stmt_t* cdecl_st    = m_sema.make_stmt(stmt_kind_t::decl_st, span_t{doff, cur().offset});
        cdecl_st->count     = 1u;
        cdecl_st->decls     = m_sema.tu().ast_arena.alloc_array<decl_t*>(1u);
        cdecl_st->decls[0]  = vd;
        if (init_st == nullptr) {
            init_st = cdecl_st;
        } else {
            stmt_t* blk   = m_sema.make_stmt(stmt_kind_t::compound_st, init_st->span);
            blk->count    = 2u;
            blk->items    = m_sema.tu().ast_arena.alloc_array<stmt_t*>(2u);
            blk->items[0] = init_st;
            blk->items[1] = cdecl_st;
            init_st       = blk;
        }
        cond = m_sema.make_decl_ref_direct(vd, d.name_span);
    } else {
        cond = parse_expression();
    }
    if (cpp_mode() && cond != nullptr)
        cond = m_sema.contextual_to_bool(cond, cond->span);
    expect(tok_kind_t::r_paren, "')'");

    if (is_constexpr_if) {
        auto skip_discarded_stmt = [&](auto&& self) -> void {
            if (at_eof())
                return;
            if (kind() == tok_kind_t::l_brace) {
                skip_balanced();
                return;
            }
            if (at_sym(sym_kw_if)) {
                advance();
                if (cpp_mode() && at_sym(sym_kw_constexpr))
                    advance();
                if (kind() == tok_kind_t::l_paren)
                    skip_balanced();
                self(self);
                if (at_sym(sym_kw_else)) {
                    advance();
                    self(self);
                }
                return;
            }
            if (at_sym(sym_kw_for) || at_sym(sym_kw_while) || at_sym(sym_kw_switch)) {
                advance();
                if (kind() == tok_kind_t::l_paren)
                    skip_balanced();
                self(self);
                return;
            }
            if (at_sym(sym_kw_do)) {
                advance();
                self(self);
                if (at_sym(sym_kw_while)) {
                    advance();
                    if (kind() == tok_kind_t::l_paren)
                        skip_balanced();
                }
                match(tok_kind_t::semi);
                return;
            }
            sync_to_stmt_or_semi();
        };

        const_val_t cv = m_sema.eval_const_int(cond);
        bool        tk = cv.valid && cv.val != 0;
        stmt_t*     res = nullptr;
        if (tk) {
            res = parse_statement();
            if (at_sym(sym_kw_else)) {
                advance();
                skip_discarded_stmt(skip_discarded_stmt);
            }
        } else {
            skip_discarded_stmt(skip_discarded_stmt);
            if (at_sym(sym_kw_else)) {
                advance();
                res = parse_statement();
            } else {
                res = m_sema.make_stmt(stmt_kind_t::empty_st, span_t{start_off, cur().offset});
            }
        }
        if (pushed)
            m_sema.pop_scope();
        return res;
    }

    stmt_t* then_st = parse_statement();
    stmt_t* else_st = nullptr;
    if (at_sym(sym_kw_else)) {
        advance();
        else_st = parse_statement();
    }

    if (pushed)
        m_sema.pop_scope();

    stmt_t* s       = m_sema.make_stmt(stmt_kind_t::if_st, span_t{start_off, cur().offset});
    s->if_s.cond    = cond;
    s->if_s.then_st = then_st;
    s->if_s.else_st = else_st;

    if (init_st != nullptr) {
        stmt_t* wrap   = m_sema.make_stmt(stmt_kind_t::compound_st, s->span);
        wrap->count    = 2u;
        wrap->items    = m_sema.tu().ast_arena.alloc_array<stmt_t*>(2u);
        wrap->items[0] = init_st;
        wrap->items[1] = s;
        return wrap;
    }

    return s;
}

stmt_t* parser_t::parse_while_stmt() {
    u32 start_off = cur().offset;
    advance(); // 'while'
    expect(tok_kind_t::l_paren, "'('");

    bool    pushed = false;
    decl_t* cond_d = nullptr;
    expr_t* cond   = nullptr;
    if (cpp_mode() && is_cxx_decl_stmt_start()) {
        m_sema.push_scope();
        pushed               = true;
        decl_spec_t      cds = parse_decl_specs();
        declarator_res_t cd  = parse_declarator(cds.base_type, false);
        cond_d               = m_sema.make_decl(decl_kind_t::var_decl, cd.name, cd.name_span, cd.type);
        cond_d->storage      = cds.storage;
        cond_d->cxx_flags    = cds.cxx_flags;
        if (match(tok_kind_t::eq))
            cond_d->init = parse_initializer(cond_d->type);
        else if (kind() == tok_kind_t::l_brace)
            cond_d->init = parse_init_list(cond_d->type);
        if (cond_d->type->contains_auto() && cond_d->init != nullptr)
            cond_d->type = m_sema.deduce_auto_type(cond_d->type, cond_d->init, cd.name_span);
        cond_d = m_sema.declare_ordinary(cond_d);
        cond   = m_sema.make_decl_ref_direct(cond_d, cd.name_span);
    } else {
        cond = parse_expression();
    }
    if (cpp_mode() && cond != nullptr)
        cond = m_sema.contextual_to_bool(cond, cond->span);
    expect(tok_kind_t::r_paren, "')'");

    stmt_t* body = parse_statement();
    if (pushed)
        m_sema.pop_scope();

    if (cond_d != nullptr) {
        // Lower `while (T x = init) body` -> `while (true) { T x = init; if (!x) break; body }`
        span_t  sp(start_off, cur().offset);
        stmt_t* ds   = m_sema.make_stmt(stmt_kind_t::decl_st, sp);
        ds->count    = 1u;
        ds->decls    = m_sema.tu().ast_arena.alloc_array<decl_t*>(1u);
        ds->decls[0] = cond_d;

        stmt_t* brk       = m_sema.make_stmt(stmt_kind_t::break_st, sp);
        stmt_t* guard     = m_sema.make_stmt(stmt_kind_t::if_st, sp);
        guard->if_s.cond  = m_sema.check_unary(unary_op_t::log_not, cond, sp);
        guard->if_s.then_st = brk;

        stmt_t* wrap   = m_sema.make_stmt(stmt_kind_t::compound_st, sp);
        wrap->count    = 3u;
        wrap->items    = m_sema.tu().ast_arena.alloc_array<stmt_t*>(3u);
        wrap->items[0] = ds;
        wrap->items[1] = guard;
        wrap->items[2] = body;

        stmt_t* s      = m_sema.make_stmt(stmt_kind_t::while_st, sp);
        s->loop_s.cond = m_sema.make_bool_lit(true, sp);
        s->loop_s.body = wrap;
        return s;
    }

    stmt_t* s      = m_sema.make_stmt(stmt_kind_t::while_st, span_t{start_off, cur().offset});
    s->loop_s.cond = cpp_mode() && cond != nullptr ? m_sema.contextual_to_bool(cond, cond->span) : cond;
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
    if (cpp_mode() && cond != nullptr)
        cond = m_sema.contextual_to_bool(cond, cond->span);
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

    // Detect C++ range-based `for (decl : range)` by scanning for top-level `:` before `;`.
    if (cpp_mode()) {
        std::size_t scan = m_pos;
        u32         dep  = 0u;
        bool        is_range = false;
        while (scan < m_toks.size()) {
            tok_kind_t k = m_toks[scan].kind;
            if (k == tok_kind_t::eof) break;
            if (k == tok_kind_t::l_paren || k == tok_kind_t::l_bracket || k == tok_kind_t::l_brace) ++dep;
            else if (k == tok_kind_t::r_paren) { if (dep == 0u) break; --dep; }
            else if (k == tok_kind_t::r_bracket || k == tok_kind_t::r_brace) { if (dep > 0u) --dep; }
            else if (dep == 0u && (k == tok_kind_t::semi || k == tok_kind_t::eq || k == tok_kind_t::question)) break;
            else if (dep == 0u && k == tok_kind_t::colon) { is_range = true; break; }
            ++scan;
        }
        if (is_range)
            return parse_range_for_stmt(start_off);
    }

    stmt_t* init_st = nullptr;
    if (match(tok_kind_t::semi)) {
        // empty init
    } else if (cpp_mode() ? is_cxx_decl_stmt_start() : is_decl_spec_start()) {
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
    if (kind() != tok_kind_t::semi) {
        cond_ex = parse_expression();
        if (cpp_mode() && cond_ex != nullptr)
            cond_ex = m_sema.contextual_to_bool(cond_ex, cond_ex->span);
    }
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
    if (cpp_mode() && cond != nullptr)
        cond = m_sema.contextual_to_bool(cond, cond->span);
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
           && (cur().sym == sym_kw_volatile || cur().sym == m_syms.s___volatile
               || cur().sym == m_syms.s___volatile__ || cur().sym == sym_kw_inline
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
        if (cpp_mode() && s == sym_kw_try) return parse_try_stmt();
        if (s == sym_kw_asm || s == m_syms.s___asm || s == m_syms.s___asm__)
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
            if (cpp_mode() && kind() == tok_kind_t::l_brace) {
                type_t* rty = (m_sema.current_func() != nullptr && m_sema.current_func()->type != nullptr
                               && m_sema.current_func()->type->is_func())
                                  ? m_sema.current_func()->type->fn.ret
                                  : nullptr;
                val = parse_init_list(rty);
                if (rty != nullptr && !rty->is_void() && !rty->is_record() && !rty->is_scalar() && !rty->is_enum())
                    val->kind = expr_kind_t::compound_lit;
            } else if (kind() != tok_kind_t::semi) {
                val = parse_expression();
            }
            expect(tok_kind_t::semi, "';'");

            val        = m_sema.check_return(val, span_t{o, cur().offset});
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

        auto parse_labeled_body = [&]() -> stmt_t* {
            if (kind() == tok_kind_t::r_brace)
                return nullptr;
            if (cpp_mode() && is_cxx_decl_stmt_start()) {
                u32                  doff = cur().offset;
                std::vector<decl_t*> decls;
                parse_local_decl(decls);
                stmt_t* ds = m_sema.make_stmt(stmt_kind_t::decl_st, span_t{doff, cur().offset});
                ds->count  = static_cast<u32>(decls.size());
                if (!decls.empty()) {
                    ds->decls = m_sema.tu().ast_arena.alloc_array<decl_t*>(decls.size());
                    std::memcpy(ds->decls, decls.data(), decls.size() * sizeof(decl_t*));
                }
                return ds;
            }
            return parse_statement();
        };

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
            stmt_t* body   = parse_labeled_body();
            stmt_t* st     = m_sema.make_stmt(stmt_kind_t::case_st, span_t{o, cur().offset});
            st->case_s.lo   = lo;
            st->case_s.hi   = hi;
            st->case_s.body = body;
            return st;
        }

        if (s == sym_kw_default) {
            advance();
            expect(tok_kind_t::colon, "':'");
            stmt_t* body    = parse_labeled_body();
            stmt_t* st      = m_sema.make_stmt(stmt_kind_t::default_st, span_t{o, cur().offset});
            st->case_s.body = body;
            return st;
        }

        // Labeled statement (`label: stmt`).
        if (peek().kind == tok_kind_t::colon) {
            sym_id_t lbl = s;
            advance(); // ident
            advance(); // ':'
            stmt_t* body      = parse_labeled_body();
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
    if (cpp_mode() && at_sym(sym_kw_throw))
        return parse_throw_expr();

    expr_t* lhs = parse_ternary_expr();

    assign_op_t aop{};
    if (match_assign_op(kind(), aop)) {
        advance();
        expr_t* rhs = (cpp_mode() && aop == assign_op_t::simple && kind() == tok_kind_t::l_brace)
                          ? parse_init_list(nullptr)
                          : parse_assignment_expr();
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
    expr_t* lhs = (kind() == tok_kind_t::l_paren) ? parse_cast_expr() : parse_unary_expr();
    if (cpp_mode() && (kind() == tok_kind_t::dot_star || kind() == tok_kind_t::arrow_star))
        lhs = parse_pm_tail(lhs);

    for (;;) {
        if (m_stop_at_gt && (kind() == tok_kind_t::greater || kind() == tok_kind_t::greater_greater))
            break;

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
        u32        start_off = cur().offset;
        type_t*    cast_ty   = nullptr;
        parse_tx_t ctx(*this);

        if (try_parse_paren_type_name(cast_ty) && cast_ty != nullptr && !cast_ty->is_func()) {
            ctx.commit();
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

        bool prev_unev = m_sema.in_unevaluated();
        m_sema.set_in_unevaluated(true);
        expr_t* op = parse_unary_expr();
        m_sema.set_in_unevaluated(prev_unev);
        return m_sema.check_sizeof_expr(op, span_t{start_off, op->span.end});
    }

    if (at_sym(sym_kw_alignof) || at_sym(m_syms.s_Alignof)
        || at_sym(m_syms.s___alignof) || at_sym(m_syms.s___alignof__)) {
        advance();
        type_t* ty = nullptr;
        if (try_parse_paren_type_name(ty))
            return m_sema.check_alignof_type(ty, span_t{start_off, cur().offset});

        bool prev_unev = m_sema.in_unevaluated();
        m_sema.set_in_unevaluated(true);
        expr_t* op = parse_unary_expr();
        m_sema.set_in_unevaluated(prev_unev);
        return m_sema.check_alignof_type(op->type, span_t{start_off, op->span.end});
    }

    if (cpp_mode()) {
        if (at_sym(sym_kw_new))
            return parse_new_expr(false);
        if (at_sym(sym_kw_delete))
            return parse_delete_expr(false);
        if (kind() == tok_kind_t::colon_colon && peek_sym(sym_kw_new)) {
            advance();
            return parse_new_expr(true);
        }
        if (kind() == tok_kind_t::colon_colon && peek_sym(sym_kw_delete)) {
            advance();
            return parse_delete_expr(true);
        }
    }

    switch (kind()) {
    case tok_kind_t::plus_plus:
        advance();
        return m_sema.check_unary(unary_op_t::pre_inc, parse_unary_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::minus_minus:
        advance();
        return m_sema.check_unary(unary_op_t::pre_dec, parse_unary_expr(), span_t{start_off, cur().offset});
    case tok_kind_t::amp: {
        advance();
        // Pointer-to-member address: `&Cls::member` or `&Cls<Args>::member` (never when followed by postfix `(`, `<`, `[`, `.`, `->`,
        // which is the address of a call/subscript/member result like `&Cls::fromSyntax(...)`!).
        if (cpp_mode() && (kind() == tok_kind_t::colon_colon
                           || (kind() == tok_kind_t::ident
                               && (peek().kind == tok_kind_t::colon_colon
                                   || (peek().kind == tok_kind_t::less && m_sema.is_template_name(cur().sym)))))) {
            parse_tx_t tx(*this);
            qual_scope_t qs;
            if (try_parse_qualified_scope(qs) && qs.rec != nullptr && kind() == tok_kind_t::ident
                && peek().kind != tok_kind_t::l_paren && peek().kind != tok_kind_t::less
                && peek().kind != tok_kind_t::l_bracket && peek().kind != tok_kind_t::dot
                && peek().kind != tok_kind_t::arrow) {
                sym_id_t mem_sym = cur().sym;
                u32      end_off = cur().offset + cur().len;
                advance();
                tx.commit();
                return m_sema.check_member_addr(qs.rec, mem_sym, span_t{start_off, end_off});
            }
        }
        return m_sema.check_unary(unary_op_t::addr_of, parse_cast_expr(), span_t{start_off, cur().offset});
    }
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
            std::vector<expr_t*> idx_args;
            if (kind() != tok_kind_t::r_bracket) {
                for (;;) {
                    if (cpp_mode() && kind() == tok_kind_t::l_brace)
                        idx_args.push_back(parse_init_list(nullptr));
                    else
                        idx_args.push_back(parse_assignment_expr());
                    if (!match(tok_kind_t::comma))
                        break;
                }
            }
            u32 end = cur().offset + cur().len;
            expect(tok_kind_t::r_bracket, "']'");
            if (cpp_mode() && base->type->non_ref()->is_record() && idx_args.size() != 1u) {
                sym_id_t osym = m_syms.s_operator_sub;
                base = m_sema.resolve_member_call(base, osym, false, false, nullptr,
                                                  idx_args, span_t{base->span.begin, end});
            } else {
                expr_t* idx = idx_args.empty()
                                  ? m_sema.make_int_lit(0u, false, span_t{base->span.begin, end}, m_sema.types().int_ty())
                                  : idx_args[0];
                base = m_sema.check_subscript(base, idx, span_t{base->span.begin, end});
            }
            continue;
        }

        if (match(tok_kind_t::l_paren)) {
            std::size_t          arg_lo = m_pos;
            std::vector<expr_t*> args;
            if (kind() != tok_kind_t::r_paren) {
                for (;;) {
                    if (cpp_mode() && kind() == tok_kind_t::l_brace)
                        args.push_back(parse_init_list(nullptr));
                    else
                        args.push_back(parse_assignment_expr());
                    if (!match(tok_kind_t::comma))
                        break;
                }
            }
            std::size_t arg_hi          = m_pos;
            u32         end             = cur().offset + cur().len;
            expect(tok_kind_t::r_paren, "')'");
            bool        phase1_adl_only = (m_sema.phase1_max_seq() != 0u)
                                       && !tokens_have_dependent_name(arg_lo, arg_hi);
            base = m_sema.check_call(base, args, span_t{base->span.begin, end}, phase1_adl_only);
            continue;
        }

        if (kind() == tok_kind_t::dot || kind() == tok_kind_t::arrow) {
            bool is_arrow = (kind() == tok_kind_t::arrow);
            advance();

            qual_scope_t qs;
            bool         is_qual = false;
            if (cpp_mode() && (kind() == tok_kind_t::colon_colon
                               || (kind() == tok_kind_t::ident && peek().kind == tok_kind_t::colon_colon))) {
                is_qual = try_parse_qualified_scope(qs);
            }

            if (cpp_mode() && at_sym(sym_kw_template))
                advance();

            sym_id_t fname   = sym_invalid;
            u32      end     = cur().offset + cur().len;
            bool     is_dtor = false;

            if (cpp_mode() && match(tok_kind_t::tilde) && kind() == tok_kind_t::ident) {
                is_dtor = true;
                sym_id_t dsym = cur().sym;
                if (decl_t* td = m_sema.lookup_type(dsym); td != nullptr && td->type != nullptr
                    && td->type->non_ref()->unq->is_record() && td->type->non_ref()->unq->record != nullptr
                    && td->type->non_ref()->unq->record->name != sym_invalid) {
                    dsym = td->type->non_ref()->unq->record->name;
                }
                fname   = m_sema.interner().intern("~" + std::string(m_sema.interner().view(dsym)));
                end     = cur().offset + cur().len;
                advance();
            } else if (cpp_mode() && at_sym(sym_kw_operator)) {
                cxx_op_t opk{};
                type_t*  cty = nullptr;
                fname        = parse_operator_name(opk, cty);
                end          = cur().offset;
            } else if (kind() == tok_kind_t::ident) {
                fname = cur().sym;
                advance();
            } else {
                m_sema.error(span_t{cur().offset, end}, "expected member name");
            }

            // Explicit member function template call: `obj.foo<int>(args)` or `ptr->as<T>(args)`!
            // If `is_arrow` and `base` has class type with overloaded `operator->()` (e.g. `not_null<T*>`),
            // unwrap `operator->()` first so `lookup_template_in_record` inspects the pointee record!
            std::vector<template_arg_t> explicit_margs;
            bool                        has_margs = false;
            if (cpp_mode() && kind() == tok_kind_t::less) {
                expr_t* arrow_base = base;
                if (is_arrow && arrow_base != nullptr && arrow_base->type != nullptr
                    && arrow_base->type->non_ref()->is_record()) {
                    sym_id_t op_arrow = m_syms.s_operator_arrow;
                    u32      hops     = 0u;
                    while (hops++ < 8u && arrow_base != nullptr && arrow_base->type != nullptr
                           && arrow_base->type->non_ref()->is_record()) {
                        expr_t* next = m_sema.resolve_member_call(arrow_base, op_arrow, false, false,
                                                                  nullptr, {}, span_t{base->span.begin, end});
                        if (next == nullptr || next->kind == expr_kind_t::error_ex)
                            break;
                        arrow_base = next;
                    }
                }
                type_t* rty = is_arrow ? m_sema.types().decay(arrow_base->type) : arrow_base->type->non_ref();
                if (is_arrow && rty->is_pointer())
                    rty = rty->pointee;
                record_decl_t* lrec = qs.rec != nullptr ? qs.rec : (rty->is_record() ? rty->record : nullptr);
                if (lrec != nullptr && m_sema.lookup_template_in_record(lrec, fname) != nullptr) {
                    has_margs = parse_template_arg_list(explicit_margs);
                    if (has_margs && arrow_base != base)
                        base = arrow_base;
                }
            }

            if (cpp_mode() && (kind() == tok_kind_t::l_paren || is_dtor)) {
                std::vector<expr_t*> args;
                if (match(tok_kind_t::l_paren))
                    parse_arg_list(args, tok_kind_t::r_paren);
                if (has_margs) {
                    type_t* rty = is_arrow ? m_sema.types().decay(base->type) : base->type->non_ref();
                    if (is_arrow && rty->is_pointer())
                        rty = rty->pointee;
                    record_decl_t*   lrec = qs.rec != nullptr ? qs.rec : (rty->is_record() ? rty->record : nullptr);
                    template_decl_t* mt   = lrec ? m_sema.lookup_template_in_record(lrec, fname) : nullptr;
                    decl_t*          inst = mt ? resolve_func_template_call(mt, explicit_margs, args, lrec, rty,
                                                                            is_arrow || base->is_lvalue(),
                                                                            span_t{base->span.begin, cur().offset})
                                               : nullptr;
                    if (inst != nullptr) {
                        m_sema.ensure_lazy_defined(inst);
                        span_t  csp   = span_t{base->span.begin, cur().offset};
                        type_t* fn_ty = inst->type;
                        if (inst->has_explicit_obj()) {
                            std::vector<expr_t*> full_args;
                            full_args.reserve(args.size() + 1u);
                            full_args.push_back(is_arrow ? m_sema.check_unary(unary_op_t::deref, base, csp) : base);
                            full_args.insert(full_args.end(), args.begin(), args.end());
                            while (full_args.size() < fn_ty->fn.param_count && inst->fn.default_args != nullptr) {
                                expr_t* def = inst->fn.default_args[full_args.size()];
                                if (def == nullptr)
                                    break;
                                full_args.push_back(def);
                            }
                            u32 cn = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
                            for (u32 i = 0; i < cn; ++i)
                                full_args[i] = m_sema.implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);
                            type_t* ret_ty = fn_ty->fn.ret;
                            expr_t* ce     = m_sema.make_expr(expr_kind_t::call, csp,
                                                              ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
                            if (ret_ty->is_lvalue_ref()) ce->flags |= ef_lvalue;
                            else if (ret_ty->is_rvalue_ref()) ce->flags |= ef_xvalue;
                            ce->aux         = static_cast<u32>(full_args.size());
                            ce->call.callee = m_sema.make_decl_ref_direct(inst, csp);
                            ce->call.args   = m_sema.tu().ast_arena.alloc_array<expr_t*>(full_args.size());
                            std::memcpy(ce->call.args, full_args.data(), full_args.size() * sizeof(expr_t*));
                            base = m_sema.make_bind_temp(ce);
                            continue;
                        }
                        std::vector<expr_t*> full_args(args.begin(), args.end());
                        while (full_args.size() < fn_ty->fn.param_count && inst->fn.default_args != nullptr) {
                            expr_t* def = inst->fn.default_args[full_args.size()];
                            if (def == nullptr)
                                break;
                            full_args.push_back(def);
                        }
                        u32 conv_n = std::min<u32>(static_cast<u32>(full_args.size()), fn_ty->fn.param_count);
                        for (u32 i = 0; i < conv_n; ++i)
                            full_args[i] = m_sema.implicit_convert(full_args[i], fn_ty->fn.params[i], full_args[i]->span);
                        record_decl_t* target_cls = inst->parent_rec;
                        if ((inst->cxx_flags & df_static_member) == 0 && target_cls != nullptr
                            && rty->is_record() && rty->record != nullptr && target_cls != rty->record) {
                            base = m_sema.make_derived_to_base(base, rty->record, target_cls, csp);
                            if (is_arrow)
                                base->type = m_sema.types().ptr_of(m_sema.types().qual_of(target_cls->self_type, rty->quals));
                            else
                                base->type = m_sema.types().qual_of(target_cls->self_type, rty->quals);
                        }
                        type_t* ret_ty = fn_ty->fn.ret;
                        expr_t* mc     = m_sema.make_expr(expr_kind_t::member_call, csp,
                                                          ret_ty->is_reference() ? ret_ty->pointee : ret_ty->unq);
                        if (ret_ty->is_lvalue_ref()) mc->flags |= ef_lvalue;
                        else if (ret_ty->is_rvalue_ref()) mc->flags |= ef_xvalue;
                        if (is_arrow) mc->flags |= ef_arrow;
                        if (is_qual) mc->flags |= ef_qualified;
                        mc->mcall.base      = base;
                        mc->mcall.method    = inst;
                        mc->mcall.arg_count = static_cast<u32>(full_args.size());
                        if (!full_args.empty()) {
                            mc->mcall.args = m_sema.tu().ast_arena.alloc_array<expr_t*>(full_args.size());
                            std::memcpy(mc->mcall.args, full_args.data(), full_args.size() * sizeof(expr_t*));
                        }
                        base = m_sema.make_bind_temp(mc);
                        continue;
                    }
                }
                if (is_dtor) {
                    type_t* rty = is_arrow ? m_sema.types().decay(base->type) : base->type->non_ref();
                    if (is_arrow && rty->is_pointer())
                        rty = rty->pointee;
                    if (rty->is_record() && rty->record != nullptr) {
                        record_decl_t* drec = m_sema.ensure_record_complete(rty->record, span_t{base->span.begin, cur().offset});
                        if (drec->dtor == nullptr) {
                            // ISO C++ [expr.call]/5: trivial destructor call still evaluates the object expression.
                            expr_t* noop       = m_sema.make_expr(expr_kind_t::cast, span_t{base->span.begin, cur().offset},
                                                                  m_sema.types().void_ty());
                            noop->cast.operand = base;
                            noop->cast.target  = m_sema.types().void_ty();
                            base               = noop;
                            continue;
                        }
                    }
                }
                base = m_sema.resolve_member_call(base, fname, is_arrow, is_qual, qs.rec,
                                                  args, span_t{base->span.begin, cur().offset});
            } else {
                base = m_sema.check_member(base, fname, is_arrow, span_t{base->span.begin, end});
            }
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
                record_decl_t* orec = m_sema.ensure_record_complete(cur_ty->record, span_t{start_off, cur().offset});
                field_lookup_t lk   = m_sema.types().lookup_field(orec, fname);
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
    const token_t&   tok = advance();
    span_t           sp{tok.offset, tok.offset + tok.len};
    std::string_view sv  = m_sema.interner().view(tok.sym);
    u64              val = decode_char_literal(sv);

    type_t* ty = cpp_mode() ? m_sema.types().char_ty() : m_sema.types().int_ty();
    if (sv.starts_with("u8'"))
        ty = m_sema.types().char8_ty();
    else if (sv.starts_with("u'"))
        ty = m_sema.types().char16_ty();
    else if (sv.starts_with("U'"))
        ty = m_sema.types().char32_ty();
    else if (sv.starts_with("L'"))
        ty = m_sema.types().wchar_ty();

    expr_t* e = m_sema.make_expr(expr_kind_t::char_lit, sp, ty);
    e->uval   = val;

    return e;
}

expr_t* parser_t::parse_string_lits() {
    u32      start_off = cur().offset;
    u32      end_off   = start_off + cur().len;
    sym_id_t first_sym = cur().sym;
    u32      total_len = unescaped_string_len(m_sema.interner().view(first_sym));
    advance();

    auto extract_udl_suffix = [](std::string_view lit) noexcept -> std::string_view {
        std::size_t q1 = lit.rfind('"');
        if (q1 != std::string_view::npos && q1 + 1u < lit.size())
            return lit.substr(q1 + 1u);
        return {};
    };

    std::string udl_suf(extract_udl_suffix(m_sema.interner().view(first_sym)));
    sym_id_t    lit_sym = first_sym;

    if (kind() != tok_kind_t::str_lit) {
        if (!udl_suf.empty()) {
            std::string_view fv = m_sema.interner().view(first_sym);
            std::size_t      q1 = fv.rfind('"');
            if (q1 != std::string_view::npos)
                lit_sym = m_sema.interner().intern(fv.substr(0u, q1 + 1u));
        }
    } else {
        // Adjacent string literal concatenation (preserving encoding prefix: U/L/u/u8).
        auto extract_enc_prefix = [](std::string_view sv) noexcept -> std::string_view {
            if (sv.starts_with("u8\"") || sv.starts_with("u8R\"")) return "u8";
            if (sv.starts_with("U\"") || sv.starts_with("UR\"")) return "U";
            if (sv.starts_with("u\"") || sv.starts_with("uR\"")) return "u";
            if (sv.starts_with("L\"") || sv.starts_with("LR\"")) return "L";
            return {};
        };
        std::string enc_prefix(extract_enc_prefix(m_sema.interner().view(first_sym)));
        std::string combined;
        auto        append_unquoted = [&](std::string_view lit) {
            std::size_t q0 = lit.find('"');
            std::size_t q1 = lit.rfind('"');
            if (q0 == std::string_view::npos || q1 <= q0)
                return;
            if (q0 > 0u && lit[q0 - 1u] == 'R') {
                std::size_t lp = lit.find('(', q0 + 1u);
                if (lp != std::string_view::npos && lp < q1) {
                    std::size_t delim_len = lp - (q0 + 1u);
                    if (q1 >= lp + 1u + delim_len + 1u && lit[q1 - delim_len - 1u] == ')') {
                        std::string_view body = lit.substr(lp + 1u, (q1 - delim_len - 1u) - (lp + 1u));
                        for (char c : body) {
                            if (c == '\\' || c == '"')
                                combined.push_back('\\');
                            combined.push_back(c);
                        }
                        return;
                    }
                }
            }
            combined.append(lit.substr(q0 + 1u, q1 - q0 - 1u));
        };

        std::string body_acc;
        combined.clear();
        append_unquoted(m_sema.interner().view(first_sym));

        while (kind() == tok_kind_t::str_lit) {
            std::string_view sv = m_sema.interner().view(cur().sym);
            if (enc_prefix.empty()) {
                std::string_view ep = extract_enc_prefix(sv);
                if (!ep.empty())
                    enc_prefix = std::string(ep);
            }
            if (udl_suf.empty()) {
                std::string_view s2 = extract_udl_suffix(sv);
                if (!s2.empty())
                    udl_suf = std::string(s2);
            }
            end_off    = cur().offset + cur().len;
            append_unquoted(sv);
            advance();
        }
        std::string full_lit = enc_prefix + "\"" + combined + "\"";
        total_len            = unescaped_string_len(full_lit);
        lit_sym              = m_sema.interner().intern(full_lit);
    }

    span_t  sp    = span_t{start_off, end_off};
    expr_t* str_e = m_sema.make_str_lit(lit_sym, total_len, sp);

    // ISO C++11 [lex.ext]/5: user-defined string literal `"foo"sv` -> `operator""sv("foo", len)`.
    if (cpp_mode() && !udl_suf.empty()) {
        sym_id_t op_sym  = m_sema.interner().intern("operator\"\"" + udl_suf);
        expr_t*  len_e   = m_sema.make_int_lit(total_len, true, sp, m_sema.types().size_ty());
        expr_t*  args[2] = {str_e, len_e};
        std::vector<decl_t*> all_decls;
        m_sema.collect_unqualified_decls(op_sym, all_decls);
        std::vector<decl_t*> cands;
        for (decl_t* c : all_decls) {
            if (c != nullptr && c->kind == decl_kind_t::func_decl)
                cands.push_back(c);
        }
        if (!cands.empty()) {
            overload_res_t r = m_sema.resolve_overload(cands, {args, 2u});
            if (r.best != nullptr) {
                m_sema.ensure_lazy_defined(r.best);
                expr_t* callee = m_sema.make_decl_ref_direct(r.best, sp);
                return m_sema.check_call(callee, {args, 2u}, sp);
            }
        }
    }

    return str_e;
}

expr_t* parser_t::parse_primary_expr() {
    u32 start_off = cur().offset;

    if (kind() == tok_kind_t::pp_number)
        return parse_number_lit();

    if (kind() == tok_kind_t::char_lit)
        return parse_char_lit();

    if (kind() == tok_kind_t::str_lit)
        return parse_string_lits();

    if (cpp_mode() && kind() == tok_kind_t::l_bracket)
        return parse_lambda_expr();

    // C++ functional cast / temporary with `typename` prefix: `typename Trait<T>::type(args...)`!
    if (cpp_mode() && at_sym(sym_kw_typename)) {
        advance();
        decl_spec_t ds = parse_decl_specs();
        type_t*     ty = ds.base_type;
        if (ty != nullptr && !ty->is_error() && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
            bool is_br = (kind() == tok_kind_t::l_brace);
            if (ty->is_record() && ty->record != nullptr) {
                record_decl_t* trec = m_sema.ensure_record_complete(ty->record, span_t{start_off, cur().offset});
                ty                  = m_sema.types().qual_of(trec->self_type, ty->quals);
                if (is_br && !trec->has_user_ctor) {
                    expr_t* il = parse_init_list(ty);
                    il->kind   = expr_kind_t::compound_lit;
                    return il;
                }
                tok_kind_t close_k = is_br ? (advance(), tok_kind_t::r_brace) : (advance(), tok_kind_t::r_paren);
                std::vector<expr_t*> args;
                parse_arg_list(args, close_k);
                return m_sema.make_bind_temp(
                    m_sema.make_construct_expr(ty->record, args, span_t{start_off, cur().offset}, true, is_br));
            }
            tok_kind_t close_k = is_br ? (advance(), tok_kind_t::r_brace) : (advance(), tok_kind_t::r_paren);
            std::vector<expr_t*> args;
            parse_arg_list(args, close_k);
            if (args.empty())
                return m_sema.make_int_lit(0u, !ty->is_signed(), span_t{start_off, cur().offset}, ty);
            expr_t* c       = m_sema.make_expr(expr_kind_t::cast, span_t{start_off, cur().offset}, ty);
            c->cast.operand = args[0];
            c->cast.target  = ty;
            return c;
        }
        return m_sema.make_expr(expr_kind_t::error_ex, span_t{start_off, cur().offset}, m_sema.types().error_ty());
    }

    // Qualified C++ primary expression (`::x`, `ns::fn`, `Cls::s`, `Tmpl<Args>::member`, `decltype(e)::member`, `Enum::Val`, `ns::Cls(args)`).
    if (cpp_mode() && (kind() == tok_kind_t::colon_colon
                       || (at_sym(sym_kw_decltype) && peek().kind == tok_kind_t::l_paren)
                       || (kind() == tok_kind_t::ident
                           && (peek().kind == tok_kind_t::colon_colon
                               || (peek().kind == tok_kind_t::less && !m_sema.is_local_value_name(cur().sym)
                                   && m_sema.is_template_name(cur().sym)))))) {
        qual_scope_t qs;
        if (try_parse_qualified_scope(qs)) {
            if (at_sym(sym_kw_template))
                advance();
            sym_id_t leaf = sym_invalid;
            span_t   lsp{cur().offset, cur().offset + cur().len};
            if (at_sym(sym_kw_operator)) {
                cxx_op_t opk{};
                type_t*  cty = nullptr;
                leaf         = parse_operator_name(opk, cty);
            } else if (kind() == tok_kind_t::ident) {
                leaf = cur().sym;
                advance();
            }

            if (qs.enm != nullptr) {
                for (u32 i = 0; i < qs.enm->item_count; ++i) {
                    if (qs.enm->items[i].name == leaf) {
                        return m_sema.make_int_lit(static_cast<u64>(qs.enm->items[i].value),
                                                   !qs.enm->underlying->is_signed(),
                                                   span_t{start_off, lsp.end}, qs.enm->self_type);
                    }
                }
                m_sema.error(lsp, "unknown enumerator in scoped enum");
                return m_sema.make_expr(expr_kind_t::error_ex, lsp, m_sema.types().error_ty());
            }

            if (qs.rec != nullptr) {
                // Qualified base call inside member function: `Base::foo(args)`!
                if (kind() == tok_kind_t::l_paren && m_sema.current_class() != nullptr
                    && (m_sema.current_class() == qs.rec
                        || m_sema.types().is_derived_from(m_sema.current_class(), qs.rec))) {
                    std::vector<decl_t*> mcands;
                    m_sema.types().lookup_methods(qs.rec, leaf, mcands);
                    if (!mcands.empty() && (mcands[0]->cxx_flags & df_static_member) == 0) {
                        advance(); // '('
                        std::vector<expr_t*> args;
                        parse_arg_list(args, tok_kind_t::r_paren);
                        expr_t* te = m_sema.make_this_expr(lsp);
                        return m_sema.resolve_member_call(te, leaf, true, true, qs.rec, args,
                                                          span_t{start_off, cur().offset});
                    }
                }
                if (decl_t* d = m_sema.lookup_in_record(qs.rec, leaf)) {
                    if (d->kind == decl_kind_t::record_decl && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                        tok_kind_t close_k = match(tok_kind_t::l_paren) ? tok_kind_t::r_paren
                                                                        : (advance(), tok_kind_t::r_brace);
                        std::vector<expr_t*> args;
                        parse_arg_list(args, close_k);
                        return m_sema.make_bind_temp(m_sema.make_construct_expr(
                            d->record, args, span_t{start_off, cur().offset}, true, close_k == tok_kind_t::r_brace));
                    }
                    if ((d->kind == decl_kind_t::typedef_decl || d->kind == decl_kind_t::enum_decl) && d->type != nullptr
                        && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                        tok_kind_t close_k = match(tok_kind_t::l_paren) ? tok_kind_t::r_paren
                                                                        : (advance(), tok_kind_t::r_brace);
                        std::vector<expr_t*> args;
                        parse_arg_list(args, close_k);
                        if (d->type->non_ref()->unq->is_record()) {
                            return m_sema.make_bind_temp(m_sema.make_construct_expr(
                                d->type->non_ref()->unq->record, args, span_t{start_off, cur().offset}, true,
                                close_k == tok_kind_t::r_brace));
                        }
                        if (args.empty())
                            return m_sema.make_int_lit(0u, !d->type->is_signed(), span_t{start_off, cur().offset}, d->type);
                        return m_sema.check_cast(d->type, args[0], span_t{start_off, cur().offset});
                    }
                    // If a function overload set coexists with a static member function template of the same name,
                    // handle explicit template args (`Cls::f<T>(...)`) via the template branch, and for calls
                    // (`Cls::f(...)`) resolve across both non-template methods and deduced template overloads!
                    template_decl_t* mt = (d->kind == decl_kind_t::func_decl)
                                              ? m_sema.lookup_template_in_record(qs.rec, leaf)
                                              : nullptr;
                    if (mt != nullptr && mt->kind == tmpl_kind_t::func_tmpl && kind() == tok_kind_t::less) {
                        // Fall through to the member template branch below.
                    } else if (mt != nullptr && mt->kind == tmpl_kind_t::func_tmpl && kind() == tok_kind_t::l_paren) {
                        advance(); // '('
                        std::vector<expr_t*> args;
                        parse_arg_list(args, tok_kind_t::r_paren);
                        std::vector<decl_t*> cands;
                        m_sema.types().lookup_methods(qs.rec, leaf, cands);
                        std::vector<decl_t*> insts;
                        resolve_func_template_call(mt, {}, args, qs.rec, qs.rec->self_type, true,
                                                   span_t{start_off, cur().offset}, &insts);
                        for (decl_t* id : insts) {
                            if (id != nullptr && std::find(cands.begin(), cands.end(), id) == cands.end())
                                cands.push_back(id);
                        }
                        overload_res_t r = m_sema.resolve_overload(cands, args);
                        if (r.best != nullptr) {
                            expr_t* ref = m_sema.make_decl_ref_direct(r.best, lsp);
                            ref->flags |= ef_qualified;
                            return m_sema.check_call(ref, args, span_t{start_off, cur().offset});
                        }
                        m_sema.error(span_t{start_off, cur().offset},
                                     "no matching static member function '" + std::string(m_sema.interner().view(leaf)) + "'");
                        return m_sema.make_expr(expr_kind_t::error_ex, span_t{start_off, cur().offset},
                                                m_sema.types().error_ty());
                    } else if (d->kind == decl_kind_t::func_decl && kind() == tok_kind_t::l_paren) {
                        std::vector<decl_t*> cands;
                        m_sema.types().lookup_methods(qs.rec, leaf, cands);
                        if (cands.size() > 1u) {
                            advance(); // '('
                            std::vector<expr_t*> args;
                            parse_arg_list(args, tok_kind_t::r_paren);
                            bool is_base_of_cur = (m_sema.current_class() != nullptr
                                                   && (m_sema.current_class() == qs.rec
                                                       || m_sema.types().find_base_path(m_sema.current_class(), qs.rec).found));
                            std::vector<decl_t*> filt;
                            if (!is_base_of_cur) {
                                for (decl_t* c : cands) {
                                    if ((c->cxx_flags & df_static_member) != 0)
                                        filt.push_back(c);
                                }
                            }
                            const std::vector<decl_t*>& use_cands = filt.empty() ? cands : filt;
                            overload_res_t r = m_sema.resolve_overload(
                                use_cands, args, is_base_of_cur ? qs.rec->self_type : nullptr, true);
                            if (r.best != nullptr) {
                                expr_t* ref = m_sema.make_decl_ref_direct(r.best, lsp);
                                ref->flags |= ef_qualified;
                                return m_sema.check_call(ref, args, span_t{start_off, cur().offset});
                            }
                            m_sema.error(span_t{start_off, cur().offset},
                                         "no matching member function '" + std::string(m_sema.interner().view(leaf)) + "'");
                            return m_sema.make_expr(expr_kind_t::error_ex, span_t{start_off, cur().offset},
                                                    m_sema.types().error_ty());
                        }
                        expr_t* ref = m_sema.make_decl_ref_direct(d, span_t{start_off, lsp.end});
                        ref->flags |= ef_qualified;
                        return ref;
                    } else {
                        if (d->kind == decl_kind_t::typedef_decl || d->kind == decl_kind_t::record_decl
                            || d->kind == decl_kind_t::enum_decl) {
                            m_sema.error(lsp, "unexpected type name '" + std::string(m_sema.interner().view(leaf))
                                                  + "' in expression");
                            return m_sema.make_expr(expr_kind_t::error_ex, lsp, m_sema.types().error_ty());
                        }
                        expr_t* ref = m_sema.make_decl_ref_direct(d, span_t{start_off, lsp.end});
                        ref->flags |= ef_qualified;
                        return ref;
                    }
                }
                if (template_decl_t* mt = m_sema.lookup_template_in_record(qs.rec, leaf)) {
                    if (mt->kind == tmpl_kind_t::var_tmpl && kind() == tok_kind_t::less) {
                        std::vector<template_arg_t> vargs;
                        parse_template_arg_list(vargs);
                        if (decl_t* vd = instantiate_var_template(mt, vargs, span_t{start_off, cur().offset}))
                            return m_sema.make_decl_ref_direct(vd, span_t{start_off, cur().offset});
                    }
                    if (mt->kind == tmpl_kind_t::func_tmpl && (kind() == tok_kind_t::less || kind() == tok_kind_t::l_paren)) {
                        std::vector<template_arg_t> eargs;
                        if (kind() == tok_kind_t::less)
                            parse_template_arg_list(eargs);
                        if (match(tok_kind_t::l_paren)) {
                            std::vector<expr_t*> args;
                            parse_arg_list(args, tok_kind_t::r_paren);
                            decl_t* fn = resolve_func_template_call(mt, eargs, args, qs.rec, qs.rec->self_type, true,
                                                                    span_t{start_off, cur().offset});
                            if (fn != nullptr) {
                                expr_t* ref = m_sema.make_decl_ref_direct(fn, lsp);
                                ref->flags |= ef_qualified;
                                return m_sema.check_call(ref, args, span_t{start_off, cur().offset});
                            }
                        } else if (!eargs.empty()) {
                            // Address/reference to an explicit specialization of a static member function template
                            // (e.g. `__dispatcher<_Is...>::template __dispatch<_Fp, _Vs...>` in `std::visit`!).
                            for (template_decl_t* cand = mt; cand != nullptr; cand = cand->next_overload) {
                                if (decl_t* fn = instantiate_func_template(cand, eargs, lsp, false)) {
                                    expr_t* ref = m_sema.make_decl_ref_direct(fn, lsp);
                                    ref->flags |= ef_qualified;
                                    return ref;
                                }
                            }
                        }
                    }
                    if ((mt->kind == tmpl_kind_t::class_tmpl || mt->kind == tmpl_kind_t::alias_tmpl)
                        && kind() == tok_kind_t::less) {
                        std::vector<template_arg_t> targs;
                        parse_template_arg_list(targs);
                        type_t* inst = instantiate_class_or_alias(mt, targs, span_t{start_off, cur().offset});
                        if (inst != nullptr && inst->is_record()
                            && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                            bool       is_br   = (kind() == tok_kind_t::l_brace);
                            tok_kind_t close_k = is_br ? (advance(), tok_kind_t::r_brace)
                                                       : (advance(), tok_kind_t::r_paren);
                            std::vector<expr_t*> args;
                            parse_arg_list(args, close_k);
                            return m_sema.make_bind_temp(
                                m_sema.make_construct_expr(inst->record, args, span_t{start_off, cur().offset}, true, is_br));
                        }
                    }
                }
                if (m_sema.current_class() != nullptr && m_sema.current_func() != nullptr
                    && (m_sema.current_func()->cxx_flags & df_static_member) == 0u
                    && (qs.rec == m_sema.current_class()
                        || m_sema.types().find_base_path(m_sema.current_class(), qs.rec).found)) {
                    field_lookup_t flk = m_sema.types().lookup_field(qs.rec, leaf);
                    if (flk.found() && flk.field != nullptr) {
                        expr_t* th = m_sema.make_this_expr(lsp);
                        if (qs.rec != m_sema.current_class()) {
                            type_t* qptr = m_sema.types().ptr_of(
                                (th->type->pointee->quals & qual_const) != 0u
                                    ? m_sema.types().qual_of(qs.rec->self_type, qual_const)
                                    : qs.rec->self_type);
                            th = m_sema.implicit_convert(th, qptr, lsp);
                        }
                        return m_sema.check_member(th, leaf, true, span_t{start_off, lsp.end});
                    }
                }
                if (m_sema.in_unevaluated()) {
                    field_lookup_t flk = m_sema.types().lookup_field(qs.rec, leaf);
                    const field_t* fld = (flk.found() && flk.field != nullptr)
                                             ? flk.field
                                             : m_sema.lookup_live_field(qs.rec, leaf);
                    if (fld != nullptr && fld->type != nullptr) {
                        expr_t* fe = m_sema.make_expr(expr_kind_t::member, span_t{start_off, lsp.end}, fld->type);
                        fe->flags |= ef_lvalue;
                        return fe;
                    }
                }
            }

            if (qs.ns != nullptr) {
                // Qualified template (concept, variable template, function template, class template temporary):
                if (template_decl_t* td = m_sema.lookup_template_in_namespace(qs.ns, leaf, true)) {
                    if (td->kind == tmpl_kind_t::concept_decl && kind() == tok_kind_t::less) {
                        std::vector<template_arg_t> cargs;
                        parse_template_arg_list(cargs);
                        bool sat = evaluate_concept(td, cargs, span_t{start_off, cur().offset});
                        return m_sema.make_bool_lit(sat, span_t{start_off, cur().offset});
                    }
                    if (td->kind == tmpl_kind_t::var_tmpl && kind() == tok_kind_t::less) {
                        std::vector<template_arg_t> vargs;
                        parse_template_arg_list(vargs);
                        if (decl_t* vd = instantiate_var_template(td, vargs, span_t{start_off, cur().offset}))
                            return m_sema.make_decl_ref_direct(vd, span_t{start_off, cur().offset});
                    }
                    if (td->kind == tmpl_kind_t::func_tmpl && (kind() == tok_kind_t::less || kind() == tok_kind_t::l_paren)) {
                        std::vector<template_arg_t> eargs;
                        bool has_explicit = false;
                        if (kind() == tok_kind_t::less) {
                            has_explicit = true;
                            parse_template_arg_list(eargs);
                        }
                        if (match(tok_kind_t::l_paren)) {
                            std::vector<expr_t*> args;
                            parse_arg_list(args, tok_kind_t::r_paren);
                            std::vector<decl_t*> nt_cands;
                            if (!has_explicit) {
                                std::vector<decl_t*> ns_decls;
                                m_sema.collect_in_namespace(qs.ns, leaf, ns_decls);
                                for (decl_t* c : ns_decls) {
                                    if (c != nullptr && c->kind == decl_kind_t::func_decl)
                                        nt_cands.push_back(c);
                                }
                            }
                            // Collect function template overloads from both `qs.ns` and its inline/using namespaces
                            // (e.g. `std::begin(initializer_list)` in `std` + `std::__1::begin(T(&)[N])` in `std::__1`)!
                            std::vector<template_decl_t*> tmpl_heads;
                            m_sema.collect_templates_in_namespace(qs.ns, leaf, tmpl_heads);
                            std::vector<decl_t*> tmpl_wins;
                            for (template_decl_t* th : tmpl_heads) {
                                if (decl_t* f = resolve_func_template_call(th, eargs, args, nullptr, nullptr, true,
                                                                           span_t{start_off, cur().offset}, nullptr, nt_cands)) {
                                    tmpl_wins.push_back(f);
                                }
                            }
                            decl_t* fn = nullptr;
                            if (tmpl_wins.size() == 1u) {
                                fn = tmpl_wins[0];
                            } else if (tmpl_wins.size() > 1u) {
                                overload_res_t tr = m_sema.resolve_overload(tmpl_wins, args);
                                fn = tr.best;
                            }
                            if (!nt_cands.empty()) {
                                std::vector<decl_t*> combined = nt_cands;
                                for (decl_t* tw : tmpl_wins)
                                    combined.push_back(tw);
                                overload_res_t r = m_sema.resolve_overload(combined, args);
                                decl_t* win = r.best;
                                if (win == nullptr && r.ambiguous) {
                                    overload_res_t rnt = m_sema.resolve_overload(nt_cands, args);
                                    win = rnt.best;
                                }
                                if (win != nullptr) {
                                    expr_t* ref = m_sema.make_decl_ref_direct(win, lsp);
                                    ref->flags |= ef_qualified;
                                    return m_sema.check_call(ref, args, span_t{start_off, cur().offset});
                                }
                            }
                            if (fn != nullptr) {
                                expr_t* ref = m_sema.make_decl_ref_direct(fn, lsp);
                                ref->flags |= ef_qualified;
                                return m_sema.check_call(ref, args, span_t{start_off, cur().offset});
                            }
                            m_sema.error(lsp, "no matching function for call to '"
                                                  + std::string(m_sema.interner().view(leaf)) + "'");
                            return m_sema.make_expr(expr_kind_t::error_ex, lsp, m_sema.types().error_ty());
                        } else if (has_explicit) {
                            std::vector<template_decl_t*> tmpl_heads;
                            m_sema.collect_templates_in_namespace(qs.ns, leaf, tmpl_heads);
                            for (template_decl_t* th : tmpl_heads) {
                                for (template_decl_t* cand = th; cand != nullptr; cand = cand->next_overload) {
                                    bool prev_spec = m_sema.speculating();
                                    bool prev_serr = m_sema.spec_had_error();
                                    auto tx        = m_sema.undo().begin();
                                    m_sema.set_speculating(true);
                                    m_sema.clear_spec_error();
                                    decl_t* sig = instantiate_func_template(cand, eargs, lsp, true);
                                    bool    ok  = (sig != nullptr && !m_sema.spec_had_error());
                                    m_sema.set_speculating(prev_spec);
                                    if (!prev_serr)
                                        m_sema.clear_spec_error();
                                    tx.rollback();
                                    m_sema.recycle_transient_decl(sig);
                                    if (ok) {
                                        if (decl_t* fn = instantiate_func_template(cand, eargs, lsp, false)) {
                                            expr_t* ref = m_sema.make_decl_ref_direct(fn, lsp);
                                            ref->flags |= ef_qualified;
                                            return ref;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if ((td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)
                        && kind() == tok_kind_t::less) {
                        std::vector<template_arg_t> targs;
                        parse_template_arg_list(targs);
                        type_t* inst = instantiate_class_or_alias(td, targs, span_t{start_off, cur().offset});
                        if (inst != nullptr && !inst->is_error()
                            && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                            bool       is_br   = (kind() == tok_kind_t::l_brace);
                            tok_kind_t close_k = is_br ? (advance(), tok_kind_t::r_brace)
                                                       : (advance(), tok_kind_t::r_paren);
                            std::vector<expr_t*> args;
                            parse_arg_list(args, close_k);
                            if (inst->is_record() && inst->record != nullptr) {
                                return m_sema.make_bind_temp(
                                    m_sema.make_construct_expr(inst->record, args, span_t{start_off, cur().offset}, true, is_br));
                            }
                            if (args.empty()) {
                                return m_sema.make_int_lit(0u, !inst->is_signed(),
                                                           span_t{start_off, cur().offset}, inst);
                            }
                            expr_t* c       = m_sema.make_expr(expr_kind_t::cast, span_t{start_off, cur().offset}, inst);
                            c->cast.operand = args[0];
                            c->cast.target  = inst;
                            return c;
                        }
                    }
                    if (td->kind == tmpl_kind_t::class_tmpl
                        && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                        // Qualified CTAD temporary: `std::pair{a, b}` or `std::pair(a, b)`!
                        tok_kind_t close_k = match(tok_kind_t::l_paren) ? tok_kind_t::r_paren
                                                                        : (advance(), tok_kind_t::r_brace);
                        std::vector<expr_t*> args;
                        parse_arg_list(args, close_k);
                        type_t* inst = deduce_class_template_ctad(td, args, span_t{start_off, cur().offset}, close_k == tok_kind_t::r_brace);
                        if (inst != nullptr && inst->is_record()) {
                            record_decl_t* irec = m_sema.ensure_record_complete(inst->record);
                            inst                = irec->self_type;
                            if (close_k == tok_kind_t::r_brace && !irec->has_user_ctor) {
                                expr_t* il           = m_sema.make_expr(expr_kind_t::compound_lit,
                                                                        span_t{start_off, cur().offset},
                                                                        inst->record->self_type);
                                il->aux              = static_cast<u32>(args.size());
                                il->init_list.target = inst->record->self_type;
                                if (!args.empty()) {
                                    il->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(args.size());
                                    std::memcpy(il->init_list.items, args.data(), args.size() * sizeof(expr_t*));
                                }
                                return m_sema.make_bind_temp(il);
                            }
                            return m_sema.make_bind_temp(m_sema.make_construct_expr(
                                inst->record, args, span_t{start_off, cur().offset}, true,
                                close_k == tok_kind_t::r_brace));
                        }
                    }
                }
                if (decl_t* d = m_sema.lookup_in_namespace(qs.ns, leaf, true)) {
                    record_decl_t* ctor_rec = nullptr;
                    if (d->kind == decl_kind_t::record_decl)
                        ctor_rec = d->record;
                    else if (d->kind == decl_kind_t::typedef_decl && d->type != nullptr
                             && d->type->non_ref()->unq->is_record())
                        ctor_rec = d->type->non_ref()->unq->record;
                    if (ctor_rec != nullptr && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                        ctor_rec = m_sema.ensure_record_complete(ctor_rec, lsp);
                        if (kind() == tok_kind_t::l_brace && !ctor_rec->has_user_ctor) {
                            expr_t* il = parse_init_list(ctor_rec->self_type);
                            il->kind   = expr_kind_t::compound_lit;
                            return m_sema.make_bind_temp(il);
                        }
                        tok_kind_t close_k = match(tok_kind_t::l_paren) ? tok_kind_t::r_paren
                                                                        : (advance(), tok_kind_t::r_brace);
                        std::vector<expr_t*> args;
                        parse_arg_list(args, close_k);
                        return m_sema.make_bind_temp(m_sema.make_construct_expr(
                            ctor_rec, args, span_t{start_off, cur().offset}, true, close_k == tok_kind_t::r_brace));
                    }
                    if ((d->kind == decl_kind_t::typedef_decl || d->kind == decl_kind_t::enum_decl) && d->type != nullptr
                        && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                        tok_kind_t close_k = match(tok_kind_t::l_paren) ? tok_kind_t::r_paren
                                                                        : (advance(), tok_kind_t::r_brace);
                        std::vector<expr_t*> args;
                        parse_arg_list(args, close_k);
                        if (args.empty())
                            return m_sema.make_int_lit(0u, !d->type->is_signed(), span_t{start_off, cur().offset}, d->type);
                        return m_sema.check_cast(d->type, args[0], span_t{start_off, cur().offset});
                    }
                    expr_t* ref = m_sema.make_decl_ref_direct(d, span_t{start_off, lsp.end});
                    ref->flags |= ef_qualified;
                    return ref;
                }
            }

            std::string lname = leaf != sym_invalid ? std::string(m_sema.interner().view(leaf)) : "<invalid>";
            m_sema.error(lsp, "cannot resolve qualified name '" + lname + "'");
            return m_sema.make_expr(expr_kind_t::error_ex, lsp, m_sema.types().error_ty());
        }
    }

    if (kind() == tok_kind_t::ident) {
        sym_id_t s = cur().sym;

        if (s == sym_kw_true || s == sym_kw_false) {
            advance();
            if (cpp_mode())
                return m_sema.make_bool_lit(s == sym_kw_true, span_t{start_off, cur().offset});
            return m_sema.make_int_lit(s == sym_kw_true ? 1u : 0u, false,
                                       span_t{start_off, cur().offset}, m_sema.types().bool_ty());
        }

        if (s == sym_kw_nullptr) {
            advance();
            if (cpp_mode())
                return m_sema.make_nullptr_lit(span_t{start_off, cur().offset});
            return m_sema.make_int_lit(0u, true, span_t{start_off, cur().offset},
                                       m_sema.types().ptr_of(m_sema.types().void_ty()));
        }

        if (cpp_mode() && m_sema.interner().view(s) == "__null") {
            advance();
            return m_sema.make_int_lit(0u, false, span_t{start_off, cur().offset}, m_sema.types().long_ty());
        }

        if (s == m_syms.s_Generic)
            return parse_generic_expr();

        if (s == m_syms.s___builtin_offsetof)
            return parse_offsetof_expr();

        if (s == m_syms.s___builtin_va_arg)
            return parse_va_arg_expr();

        if (s == m_syms.s___extension__) {
            advance();
            return parse_cast_expr();
        }

        if (cpp_mode()) {
            if (s == sym_kw_this) {
                advance();
                span_t  sp{start_off, cur().offset};
                expr_t* te = m_sema.make_this_expr(sp);
                if (record_decl_t* cur_cls = m_sema.current_class(); cur_cls != nullptr && cur_cls->is_lambda) {
                    sym_id_t ts = m_syms.s___this;
                    if (m_sema.types().lookup_field(cur_cls, ts).found())
                        return m_sema.check_member(te, ts, true, sp);
                }
                return te;
            }
            if (s == sym_kw_static_cast)      return parse_cxx_cast_expr(cxx_cast_kind_t::static_c);
            if (s == sym_kw_const_cast)       return parse_cxx_cast_expr(cxx_cast_kind_t::const_c);
            if (s == sym_kw_reinterpret_cast) return parse_cxx_cast_expr(cxx_cast_kind_t::reinterpret_c);
            if (s == sym_kw_dynamic_cast)     return parse_cxx_cast_expr(cxx_cast_kind_t::dynamic_c);
            if (s == sym_kw_typeid)           return parse_typeid_expr();
            if (s == sym_kw_noexcept)         return parse_noexcept_expr();
            if (s == sym_kw_requires)         return parse_requires_expr();
            if (s == sym_kw_operator) {
                // Unqualified operator call inside a member function (`operator()(a, b)` in `<__iterator/distance.h>`).
                cxx_op_t opk = cxx_op_t::none;
                type_t*  cty = nullptr;
                sym_id_t onm = parse_operator_name(opk, cty);
                span_t   osp{start_off, cur().offset};
                if (match(tok_kind_t::l_paren)) {
                    std::vector<expr_t*> args;
                    parse_arg_list(args, tok_kind_t::r_paren);
                    if (m_sema.current_class() != nullptr) {
                        expr_t* this_e = m_sema.make_this_expr(osp);
                        return m_sema.resolve_member_call(this_e, onm, true, false, nullptr, args,
                                                          span_t{start_off, cur().offset});
                    }
                    if (decl_t* od = m_sema.lookup_unqualified(onm))
                        return m_sema.check_call(m_sema.make_decl_ref_direct(od, osp), args,
                                                 span_t{start_off, cur().offset});
                }
                return m_sema.make_decl_ref(onm, osp);
            }

            if (s == m_syms.s___builtin_bit_cast)
                return parse_builtin_bit_cast();

            // Compiler type-trait builtins: `__is_same(T, U)`, `__is_base_of(B, D)`, `__array_extent(T, N)`, etc.
            builtin_trait_kind_t tk = m_sema.builtin_trait(s);
            if (tk != builtin_trait_kind_t::none && peek().kind == tok_kind_t::l_paren) {
                advance(); // trait name
                advance(); // '('
                std::vector<type_t*> targs;
                u64                  extra_dim = 0u;
                while (!at_eof() && kind() != tok_kind_t::r_paren) {
                    if (tk == builtin_trait_kind_t::array_extent && targs.size() == 1u) {
                        expr_t*     de = parse_assignment_expr();
                        const_val_t cv = m_sema.eval_const_int(de);
                        extra_dim      = cv.valid && cv.val >= 0 ? static_cast<u64>(cv.val) : 0u;
                    } else {
                        targs.push_back(parse_type_name());
                    }
                    if (!match(tok_kind_t::comma))
                        break;
                }
                u32 eo = cur().offset + cur().len;
                expect(tok_kind_t::r_paren, "')'");
                u64 res_val = eval_builtin_trait(tk, targs, extra_dim, m_sema);
                if (tk == builtin_trait_kind_t::array_rank || tk == builtin_trait_kind_t::array_extent
                    || tk == builtin_trait_kind_t::datasizeof) {
                    return m_sema.make_int_lit(res_val, true, span_t{start_off, eo}, m_sema.types().size_ty());
                }
                return m_sema.make_bool_lit(res_val != 0u, span_t{start_off, eo});
            }

            // C++23 decay-copy `auto(x)` or `auto{x}`!
            if (s == sym_kw_auto && (peek().kind == tok_kind_t::l_paren || peek().kind == tok_kind_t::l_brace)) {
                advance();
                tok_kind_t ck = match(tok_kind_t::l_paren) ? tok_kind_t::r_paren : (advance(), tok_kind_t::r_brace);
                expr_t*    inner = parse_assignment_expr();
                u32        eo    = cur().offset + cur().len;
                expect(ck, ck == tok_kind_t::r_paren ? "')'" : "'}'");
                type_t*    dty   = m_sema.types().decay(inner->type);
                expr_t*    cp    = m_sema.make_expr(expr_kind_t::cast, span_t{start_off, eo}, dty);
                cp->cast.operand = inner;
                cp->cast.target  = dty;
                return cp;
            }

            // Injected-class-name temporary construction inside a member function (`basic_string_view()`, `date_t(...)`)!
            if (m_sema.current_class() != nullptr && s == m_sema.current_class()->name
                && (peek().kind == tok_kind_t::l_paren || peek().kind == tok_kind_t::l_brace)) {
                advance();
                bool                 is_br   = (kind() == tok_kind_t::l_brace);
                tok_kind_t           close_k = is_br ? (advance(), tok_kind_t::r_brace) : (advance(), tok_kind_t::r_paren);
                std::vector<expr_t*> args;
                parse_arg_list(args, close_k);
                return m_sema.make_bind_temp(
                    m_sema.make_construct_expr(m_sema.current_class(), args, span_t{start_off, cur().offset}, true, is_br));
            }

            // Unqualified template expression: concept, variable template, function template, class template temporary / CTAD!
            // Fast skip when `s` is never a template name in this TU and not an injected-class-name `<`.
            template_decl_t* td = nullptr;
            if (m_sema.maybe_template_name(s)
                || (peek().kind == tok_kind_t::less && m_sema.current_class() != nullptr)) {
                bool is_local_val      = m_sema.is_local_value_name(s);
                bool shadowed_by_member = is_local_val;
                if (!shadowed_by_member && !m_sema.has_local_template(s)) {
                    for (record_decl_t* cr = m_sema.current_class(); cr != nullptr; cr = cr->parent_rec) {
                        if (m_sema.lookup_template_in_record(cr, s) != nullptr)
                            break;
                        if (m_sema.lookup_in_record(cr, s) != nullptr) {
                            shadowed_by_member = true;
                            break;
                        }
                    }
                }
                // ISO C++ [temp.local]/1: inside a class template or explicit specialization `C<...>`,
                // the injected-class-name `C` followed by `<` names the primary class template `C`
                // (e.g. `hash<__libcpp_thread_id>()` inside `struct hash<__thread_id>`).
                if (peek().kind == tok_kind_t::less && !is_local_val) {
                    for (record_decl_t* cr = m_sema.current_class(); cr != nullptr; cr = cr->parent_rec) {
                        if (cr->name == s && cr->tmpl_info != nullptr && cr->tmpl_info->primary != nullptr) {
                            td = cr->tmpl_info->primary;
                            break;
                        }
                    }
                }
                if (td == nullptr && !shadowed_by_member)
                    td = m_sema.lookup_template(s);
            }
            if (td != nullptr) {
                if (td->kind == tmpl_kind_t::concept_decl && peek().kind == tok_kind_t::less) {
                    advance();
                    std::vector<template_arg_t> cargs;
                    parse_template_arg_list(cargs);
                    bool sat = evaluate_concept(td, cargs, span_t{start_off, cur().offset});
                    return m_sema.make_bool_lit(sat, span_t{start_off, cur().offset});
                }
                if (td->kind == tmpl_kind_t::var_tmpl && peek().kind == tok_kind_t::less) {
                    advance();
                    std::vector<template_arg_t> vargs;
                    parse_template_arg_list(vargs);
                    if (decl_t* vd = instantiate_var_template(td, vargs, span_t{start_off, cur().offset}))
                        return m_sema.make_decl_ref_direct(vd, span_t{start_off, cur().offset});
                }
                if (td->kind == tmpl_kind_t::func_tmpl && (peek().kind == tok_kind_t::less || peek().kind == tok_kind_t::l_paren)) {
                    span_t lsp{cur().offset, cur().offset + cur().len};
                    advance();
                    std::vector<template_arg_t> eargs;
                    bool                        has_explicit = false;
                    if (kind() == tok_kind_t::less) {
                        has_explicit = true;
                        parse_template_arg_list(eargs);
                    }
                    if (match(tok_kind_t::l_paren)) {
                        std::size_t          arg_lo = m_pos;
                        std::vector<expr_t*> args;
                        parse_arg_list(args, tok_kind_t::r_paren);
                        std::size_t          arg_hi = m_pos > 0u ? m_pos - 1u : m_pos;
                        // Also check non-template overloads (including current class methods!) and ADL templates!
                        std::vector<decl_t*>          all_cands;
                        std::vector<template_decl_t*> adl_tmpls;
                        if (!has_explicit) {
                            if (m_sema.current_class() != nullptr)
                                m_sema.types().lookup_methods(m_sema.current_class(), s, all_cands);
                            if (decl_t* nt = m_sema.lookup_unqualified(s)) {
                                for (decl_t* c = nt; c != nullptr; c = c->next_overload) {
                                    if (c->kind == decl_kind_t::func_decl
                                        && std::find(all_cands.begin(), all_cands.end(), c) == all_cands.end()) {
                                        all_cands.push_back(c);
                                    }
                                }
                            }
                            bool phase1_adl_only = (m_sema.phase1_max_seq() != 0u)
                                                && !tokens_have_dependent_name(arg_lo, arg_hi);
                            m_sema.collect_adl_candidates(s, args, all_cands, adl_tmpls, phase1_adl_only);
                        }
                        record_decl_t* cur_obj_cls = td->is_member ? m_sema.current_class() : nullptr;
                        type_t*        cur_obj_ty  = nullptr;
                        if (cur_obj_cls != nullptr && cur_obj_cls->is_lambda) {
                            // Inside a lambda `[&] { enclosing_tmpl_method(); }`, use the captured `__this`
                            // pointee class/constness rather than the lambda's own `operator() const`!
                            sym_id_t       sym_this = m_syms.s___this;
                            field_lookup_t tlk      = m_sema.types().lookup_field(cur_obj_cls, sym_this);
                            if (tlk.found() && tlk.field != nullptr && tlk.field->type != nullptr
                                && tlk.field->type->non_ref()->unq->is_pointer()) {
                                type_t* pt = tlk.field->type->non_ref()->unq->pointee;
                                if (pt != nullptr && pt->is_record() && pt->record != nullptr) {
                                    cur_obj_cls = pt->record;
                                    cur_obj_ty  = pt;
                                }
                            }
                        } else if (cur_obj_cls != nullptr) {
                            bool is_c = (m_sema.current_func() != nullptr
                                         && m_sema.current_func()->parent_rec == cur_obj_cls
                                         && m_sema.current_func()->type != nullptr
                                         && m_sema.current_func()->type->is_func()
                                         && (m_sema.current_func()->type->flags & tyf_const_method) != 0);
                            cur_obj_ty = is_c ? m_sema.types().qual_of(cur_obj_cls->self_type, qual_const)
                                              : cur_obj_cls->self_type;
                        }
                        std::vector<decl_t*> inst_cands;
                        decl_t*              best_t = resolve_func_template_call(td, eargs, args,
                                                                                 cur_obj_cls,
                                                                                 cur_obj_ty,
                                                                                 true,
                                                                                 span_t{start_off, cur().offset}, &inst_cands,
                                                                                 has_explicit ? std::span<decl_t* const>{}
                                                                                              : std::span<decl_t* const>(all_cands));
                        if (best_t == nullptr && !adl_tmpls.empty()) {
                            for (template_decl_t* at : adl_tmpls) {
                                if (at == td)
                                    continue;
                                if (decl_t* af = resolve_func_template_call(at, eargs, args, nullptr, nullptr, true,
                                                                            span_t{start_off, cur().offset})) {
                                    best_t = af;
                                    break;
                                }
                            }
                        }
                        if (!all_cands.empty() && !has_explicit) {
                            std::vector<decl_t*> combined = all_cands;
                            if (best_t != nullptr)
                                combined.push_back(best_t);
                            type_t* obj_ty = m_sema.current_class() ? m_sema.current_class()->self_type : nullptr;
                            overload_res_t r = m_sema.resolve_overload(combined, args, obj_ty, true);
                            if (r.best != nullptr)
                                return m_sema.check_call(m_sema.make_decl_ref_direct(r.best, lsp), args, span_t{start_off, cur().offset});
                            // Prefer non-template on tie between non-template and template!
                            if (r.ambiguous && !all_cands.empty()) {
                                overload_res_t rnt = m_sema.resolve_overload(all_cands, args, obj_ty, true);
                                if (rnt.best != nullptr)
                                    return m_sema.check_call(m_sema.make_decl_ref_direct(rnt.best, lsp), args, span_t{start_off, cur().offset});
                            }
                        }
                        if (best_t != nullptr)
                            return m_sema.check_call(m_sema.make_decl_ref_direct(best_t, lsp), args, span_t{start_off, cur().offset});
                        m_sema.error(span_t{start_off, cur().offset},
                                     "no matching function template specialization for '"
                                         + std::string(m_sema.interner().view(s)) + "'");
                        return m_sema.make_expr(expr_kind_t::error_ex, span_t{start_off, cur().offset}, m_sema.types().error_ty());
                    } else if (has_explicit) {
                        for (template_decl_t* cand = td; cand != nullptr; cand = cand->next_overload) {
                            bool prev_spec = m_sema.speculating();
                            bool prev_serr = m_sema.spec_had_error();
                            auto tx        = m_sema.undo().begin();
                            m_sema.set_speculating(true);
                            m_sema.clear_spec_error();
                            decl_t* sig = instantiate_func_template(cand, eargs, lsp, true);
                            bool    ok  = (sig != nullptr && !m_sema.spec_had_error());
                            m_sema.set_speculating(prev_spec);
                            if (!prev_serr)
                                m_sema.clear_spec_error();
                            tx.rollback();
                            m_sema.recycle_transient_decl(sig);
                            if (ok) {
                                if (decl_t* fn = instantiate_func_template(cand, eargs, lsp, false))
                                    return m_sema.make_decl_ref_direct(fn, lsp);
                            }
                        }
                    }
                }
                if ((td->kind == tmpl_kind_t::class_tmpl || td->kind == tmpl_kind_t::alias_tmpl)
                    && peek().kind == tok_kind_t::less) {
                    advance();
                    std::vector<template_arg_t> targs;
                    parse_template_arg_list(targs);
                    type_t* inst = instantiate_class_or_alias(td, targs, span_t{start_off, cur().offset});
                    if (inst != nullptr && (kind() == tok_kind_t::l_paren || kind() == tok_kind_t::l_brace)) {
                        bool is_br = (kind() == tok_kind_t::l_brace);
                        if (inst->is_record()) {
                            record_decl_t* irec = m_sema.ensure_record_complete(inst->record, span_t{start_off, cur().offset});
                            inst                = irec->self_type;
                            if (is_br && !irec->has_user_ctor) {
                                expr_t* il = parse_init_list(inst);
                                il->kind   = expr_kind_t::compound_lit;
                                return il;
                            }
                            tok_kind_t close_k = is_br ? (advance(), tok_kind_t::r_brace) : (advance(), tok_kind_t::r_paren);
                            std::vector<expr_t*> args;
                            parse_arg_list(args, close_k);
                            return m_sema.make_bind_temp(m_sema.make_construct_expr(
                                inst->record, args, span_t{start_off, cur().offset}, true, is_br));
                        }
                        tok_kind_t close_k = is_br ? (advance(), tok_kind_t::r_brace) : (advance(), tok_kind_t::r_paren);
                        std::vector<expr_t*> args;
                        parse_arg_list(args, close_k);
                        if (args.empty())
                            return m_sema.make_int_lit(0u, !inst->is_signed(), span_t{start_off, cur().offset}, inst);
                        expr_t* c      = m_sema.make_expr(expr_kind_t::cast, span_t{start_off, cur().offset}, inst);
                        c->cast.operand = args[0];
                        c->cast.target  = inst;
                        return c;
                    }
                }
                if (td->kind == tmpl_kind_t::class_tmpl
                    && (peek().kind == tok_kind_t::l_paren || peek().kind == tok_kind_t::l_brace)) {
                    // CTAD temporary: `Box(42)` or `Pair{1, 2.0}`!
                    advance();
                    bool                 is_br   = (kind() == tok_kind_t::l_brace);
                    tok_kind_t           close_k = is_br ? (advance(), tok_kind_t::r_brace) : (advance(), tok_kind_t::r_paren);
                    std::vector<expr_t*> args;
                    parse_arg_list(args, close_k);
                    type_t* inst = deduce_class_template_ctad(td, args, span_t{start_off, cur().offset}, close_k == tok_kind_t::r_brace);
                    if (inst != nullptr && inst->is_record()) {
                        record_decl_t* irec = m_sema.ensure_record_complete(inst->record);
                        inst                = irec->self_type;
                        if (is_br && !irec->has_user_ctor) {
                            expr_t* il           = m_sema.make_expr(expr_kind_t::compound_lit,
                                                                    span_t{start_off, cur().offset},
                                                                    inst->record->self_type);
                            il->aux              = static_cast<u32>(args.size());
                            il->init_list.target = inst->record->self_type;
                            if (!args.empty()) {
                                il->init_list.items = m_sema.tu().ast_arena.alloc_array<expr_t*>(args.size());
                                std::memcpy(il->init_list.items, args.data(), args.size() * sizeof(expr_t*));
                            }
                            return m_sema.make_bind_temp(il);
                        }
                        return m_sema.make_bind_temp(m_sema.make_construct_expr(
                            inst->record, args, span_t{start_off, cur().offset}, true, is_br));
                    }
                }
            }

            // Unqualified call whose identifier isn't declared in any enclosing/using scope (or current class): try ADL!
            bool is_cur_cls_member = false;
            if (record_decl_t* cur_cls = m_sema.current_class()) {
                if (m_sema.types().lookup_field(cur_cls, s).found()
                    || m_sema.lookup_in_record(cur_cls, s) != nullptr) {
                    is_cur_cls_member = true;
                } else if (cur_cls->is_lambda) {
                    sym_id_t ts = m_syms.s___this;
                    field_lookup_t tlk = m_sema.types().lookup_field(cur_cls, ts);
                    if (tlk.found() && tlk.field != nullptr && tlk.field->type != nullptr
                        && tlk.field->type->non_ref()->unq->is_pointer()) {
                        type_t* pt = tlk.field->type->non_ref()->unq->pointee->unq;
                        if (pt->is_record() && pt->record != nullptr
                            && (m_sema.types().lookup_field(pt->record, s).found()
                                || m_sema.lookup_in_record(pt->record, s) != nullptr)) {
                            is_cur_cls_member = true;
                        }
                    }
                }
            }
            if (peek().kind == tok_kind_t::l_paren && !is_type_spec_start()
                && !is_cur_cls_member && m_sema.lookup_unqualified(s) == nullptr) {
                span_t lsp{cur().offset, cur().offset + cur().len};
                advance(); // ident
                advance(); // '('
                std::size_t          arg_lo = m_pos;
                std::vector<expr_t*> args;
                parse_arg_list(args, tok_kind_t::r_paren);
                std::size_t                   arg_hi          = m_pos > 0u ? m_pos - 1u : m_pos;
                bool                          phase1_adl_only = (m_sema.phase1_max_seq() != 0u)
                                                             && !tokens_have_dependent_name(arg_lo, arg_hi);
                std::vector<decl_t*>          adl_fns;
                std::vector<template_decl_t*> adl_tmpls;
                m_sema.collect_adl_candidates(s, args, adl_fns, adl_tmpls, phase1_adl_only);
                for (template_decl_t* at : adl_tmpls) {
                    resolve_func_template_call(at, {}, args, nullptr, nullptr, true,
                                               span_t{start_off, cur().offset}, &adl_fns);
                }
                if (!adl_fns.empty()) {
                    overload_res_t r = m_sema.resolve_overload(adl_fns, args);
                    if (r.best != nullptr)
                        return m_sema.check_call(m_sema.make_decl_ref_direct(r.best, lsp), args,
                                                 span_t{start_off, cur().offset});
                }
                m_sema.error(lsp, "use of undeclared identifier '" + std::string(m_sema.interner().view(s)) + "'");
                return m_sema.make_expr(expr_kind_t::error_ex, span_t{start_off, cur().offset}, m_sema.types().error_ty());
            }

            // Functional cast or temporary construction: `int(x)`, `Foo(1, 2)`, `Foo{1, 2}`
            // Only suppress functional cast when `s` names a non-type member (method/field/static var)
            // of the current class (e.g. `path_component::key()` hiding outer class `toml::key`).
            bool is_cur_cls_val_member = false;
            if (is_cur_cls_member) {
                if (record_decl_t* cur_cls = m_sema.current_class()) {
                    if (m_sema.types().lookup_field(cur_cls, s).found()) {
                        is_cur_cls_val_member = true;
                    } else if (decl_t* md = m_sema.lookup_in_record(cur_cls, s);
                               md != nullptr && md->kind != decl_kind_t::typedef_decl
                               && md->kind != decl_kind_t::record_decl && md->kind != decl_kind_t::enum_decl) {
                        is_cur_cls_val_member = true;
                    }
                }
            }
            if ((peek().kind == tok_kind_t::l_paren || peek().kind == tok_kind_t::l_brace)
                && !is_cur_cls_val_member && is_type_spec_start() && s != sym_kw_struct && s != sym_kw_class
                && s != sym_kw_union && s != sym_kw_enum) {
                decl_spec_t ds = parse_decl_specs();
                type_t*     ty = ds.base_type;
                bool        is_br = (kind() == tok_kind_t::l_brace);
                if (ty->is_record() && ty->record != nullptr) {
                    record_decl_t* trec = m_sema.ensure_record_complete(ty->record, span_t{start_off, cur().offset});
                    ty                  = m_sema.types().qual_of(trec->self_type, ty->quals);
                }
                if (is_br && (ty->is_array() || (ty->is_record() && !ty->record->has_user_ctor))) {
                    expr_t* il = parse_init_list(ty);
                    if (ty->is_array() && (ty->flags & tyf_incomplete_array) != 0)
                        il->type = m_sema.types().array_of(ty->arr.elem, il->aux, true);
                    il->kind   = expr_kind_t::compound_lit;
                    return il;
                }
                tok_kind_t close_k = is_br ? (advance(), tok_kind_t::r_brace)
                                           : (advance(), tok_kind_t::r_paren);
                std::vector<expr_t*> args;
                parse_arg_list(args, close_k);
                span_t sp{start_off, cur().offset};
                if (ty->is_record())
                    return m_sema.make_bind_temp(m_sema.make_construct_expr(ty->record, args, sp, true, is_br));
                if (args.empty())
                    return m_sema.make_int_lit(0u, false, sp, ty);
                return m_sema.check_cast(ty, args[0], sp);
            }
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

        bool prev_stop = m_stop_at_gt;
        m_stop_at_gt   = false;
        // Parenthesized qualified function template call `(std::min)(a, b)` (macro-suppression idiom).
        if (cpp_mode()) {
            parse_tx_t   ptx(*this);
            qual_scope_t qs;
            if (try_parse_qualified_scope(qs) && kind() == tok_kind_t::ident && peek().kind == tok_kind_t::r_paren) {
                sym_id_t         leaf = cur().sym;
                template_decl_t* td   = qs.rec ? m_sema.lookup_template_in_record(qs.rec, leaf)
                                               : m_sema.lookup_template_in_namespace(qs.ns, leaf, true);
                if (td != nullptr && td->kind == tmpl_kind_t::func_tmpl) {
                    span_t lsp{cur().offset, cur().offset + cur().len};
                    advance(); // leaf
                    advance(); // ')'
                    if (kind() == tok_kind_t::l_paren) {
                        ptx.commit();
                        m_stop_at_gt = prev_stop;
                        advance(); // '('
                        std::vector<expr_t*> args;
                        parse_arg_list(args, tok_kind_t::r_paren);
                        std::vector<decl_t*> nt_cands;
                        if (qs.ns != nullptr)
                            m_sema.collect_in_namespace(qs.ns, leaf, nt_cands);
                        decl_t* fn = resolve_func_template_call(
                            td, {}, args, qs.rec, qs.rec ? qs.rec->self_type : nullptr,
                            false, lsp, nullptr, nt_cands);
                        if (fn != nullptr)
                            return m_sema.check_call(m_sema.make_decl_ref_direct(fn, lsp), args, span_t{start_off, cur().offset});
                        return m_sema.make_expr(expr_kind_t::error_ex, span_t{start_off, cur().offset}, m_sema.types().error_ty());
                    }
                }
            }
        }
        expr_t* inner = parse_expression();
        m_stop_at_gt  = prev_stop;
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
