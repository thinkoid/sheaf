#include "xf/lex/pp.hh"
#include "xf/lex/builtin_arm_neon.hh"

#include <algorithm>
#include <cassert>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>

#include "xf/lex/lexer.hh"
#include "xf/support/hash.hh"
#include "xf/support/builtin_names.hh"

namespace xf {

namespace {

constexpr u32 placemarker_aux = 0xffffffffu;

token_t make_placemarker() noexcept {
    return token_t{tok_kind_t::other, tf_none, 0u, 0u, sym_invalid, placemarker_aux, 0};
}

bool is_placemarker(const token_t& t) noexcept {
    return t.kind == tok_kind_t::other && t.sym == sym_invalid && t.aux == placemarker_aux;
}

std::string parent_dir(const std::string& path) {
    std::filesystem::path p(path);
    if (p.has_parent_path())
        return p.parent_path().string();

    return ".";
}

std::shared_ptr<shared_pp_cache_t::xfi_replay_t>
decode_one_pp_replay(const shared_pp_cache_t::lazy_replay_entry_t& ent);

std::string normalize_path(const std::filesystem::path& p) {
    std::error_code       ec;
    std::filesystem::path can = std::filesystem::weakly_canonical(p, ec);
    if (!ec)
        return can.string();

    return p.lexically_normal().string();
}

bool file_exists_regular(const std::filesystem::path& p) noexcept {
    std::error_code ec;

    return std::filesystem::is_regular_file(p, ec) && !ec;
}

bool parse_int_literal(std::string_view s, u64& out_val, bool& out_unsigned) noexcept {
    if (s.empty())
        return false;
    if (s.size() == 1u && s[0] >= '0' && s[0] <= '9') {
        out_val      = static_cast<u64>(s[0] - '0');
        out_unsigned = false;
        return true;
    }

    std::size_t i = 0;
    u64         base = 10u;

    if (s[0] == '0' && s.size() > 1u) {
        if (s[1] == 'x' || s[1] == 'X') {
            base = 16u;
            i    = 2u;
        } else if (s[1] == 'b' || s[1] == 'B') {
            base = 2u;
            i    = 2u;
        } else if (s[1] >= '0' && s[1] <= '7') {
            base = 8u;
            i    = 1u;
        }
    }

    u64 val = 0;
    for (; i < s.size(); ++i) {
        char c = s[i];
        if (c == '\'')
            continue;

        u64 digit = 0;
        if (c >= '0' && c <= '9') {
            digit = static_cast<u64>(c - '0');
        } else if (base == 16u && c >= 'a' && c <= 'f') {
            digit = static_cast<u64>(10 + (c - 'a'));
        } else if (base == 16u && c >= 'A' && c <= 'F') {
            digit = static_cast<u64>(10 + (c - 'A'));
        } else {
            break;
        }

        if (digit >= base)
            break;
        val = val * base + digit;
    }

    bool is_u = false;
    for (; i < s.size(); ++i) {
        if (s[i] == 'u' || s[i] == 'U')
            is_u = true;
    }

    if (!is_u && val > static_cast<u64>(INT64_MAX))
        is_u = true;

    out_val      = val;
    out_unsigned = is_u;

    return true;
}

bool parse_char_literal(std::string_view s, u64& out_val) noexcept {
    std::size_t q = s.find('\'');
    if (q == std::string_view::npos || q + 1u >= s.size())
        return false;

    std::size_t i = q + 1u;
    u64         v = 0;

    if (s[i] == '\\' && i + 1u < s.size()) {
        ++i;
        char e = s[i++];
        switch (e) {
        case 'n':  v = '\n'; break;
        case 'r':  v = '\r'; break;
        case 't':  v = '\t'; break;
        case 'v':  v = '\v'; break;
        case 'f':  v = '\f'; break;
        case 'a':  v = '\a'; break;
        case 'b':  v = '\b'; break;
        case '\\': v = '\\'; break;
        case '\'': v = '\''; break;
        case '"':  v = '"'; break;
        case '?':  v = '?'; break;
        case 'x': {
            while (i < s.size() && s[i] != '\'') {
                char c = s[i];
                if (c >= '0' && c <= '9')
                    v = (v << 4) | static_cast<u64>(c - '0');
                else if (c >= 'a' && c <= 'f')
                    v = (v << 4) | static_cast<u64>(10 + (c - 'a'));
                else if (c >= 'A' && c <= 'F')
                    v = (v << 4) | static_cast<u64>(10 + (c - 'A'));
                else
                    break;
                ++i;
            }
            break;
        }
        default:
            if (e >= '0' && e <= '7') {
                v = static_cast<u64>(e - '0');
                for (int k = 0; k < 2 && i < s.size() && s[i] >= '0' && s[i] <= '7'; ++k, ++i)
                    v = (v << 3) | static_cast<u64>(s[i] - '0');
            } else {
                v = static_cast<u8>(e);
            }
            break;
        }
    } else {
        v = static_cast<u8>(s[i]);
    }

    out_val = v;

    return true;
}

std::string unescape_string_lit(std::string_view s) {
    std::size_t q0 = s.find('"');
    std::size_t q1 = s.rfind('"');
    if (q0 == std::string_view::npos || q1 <= q0)
        return {};

    std::string out;
    out.reserve(q1 - q0 - 1u);
    for (std::size_t i = q0 + 1u; i < q1; ++i) {
        if (s[i] == '\\' && i + 1u < q1 && (s[i + 1u] == '"' || s[i + 1u] == '\\')) {
            out.push_back(s[i + 1u]);
            ++i;
        } else {
            out.push_back(s[i]);
        }
    }

    return out;
}

struct pp_val_t {
    u64  val         = 0;
    bool is_unsigned = false;
};

class if_expr_parser_t {
public:
    if_expr_parser_t(std::span<const token_t> toks,
                     const interner_t&        interner,
                     bool                     cpp_mode) noexcept
        : m_toks(toks),
          m_interner(interner),
          m_cpp_mode(cpp_mode) {}

    bool evaluate() noexcept {
        if (m_toks.empty())
            return false;

        pp_val_t r = parse_comma(true);

        return r.val != 0;
    }

private:
    bool at_end() const noexcept { return m_pos >= m_toks.size(); }

    tok_kind_t peek_kind() const noexcept {
        return at_end() ? tok_kind_t::eof : m_toks[m_pos].kind;
    }

    bool match(tok_kind_t k) noexcept {
        if (peek_kind() == k) {
            ++m_pos;
            return true;
        }

        return false;
    }

    pp_val_t parse_comma(bool eval) noexcept {
        pp_val_t lhs = parse_ternary(eval);
        while (match(tok_kind_t::comma))
            lhs = parse_ternary(eval);

        return lhs;
    }

    pp_val_t parse_ternary(bool eval) noexcept {
        pp_val_t cond = parse_log_or(eval);
        if (!match(tok_kind_t::question))
            return cond;

        bool     take_lhs = eval && (cond.val != 0);
        bool     take_rhs = eval && (cond.val == 0);
        pp_val_t lhs      = parse_comma(take_lhs);
        match(tok_kind_t::colon);
        pp_val_t rhs      = parse_ternary(take_rhs);

        bool res_u = lhs.is_unsigned || rhs.is_unsigned;

        return pp_val_t{take_lhs ? lhs.val : rhs.val, res_u};
    }

    pp_val_t parse_log_or(bool eval) noexcept {
        pp_val_t lhs = parse_log_and(eval);
        while (match(tok_kind_t::pipe_pipe)) {
            bool     need_rhs = eval && (lhs.val == 0);
            pp_val_t rhs      = parse_log_and(need_rhs);
            lhs               = pp_val_t{(lhs.val != 0 || (need_rhs && rhs.val != 0)) ? 1u : 0u, false};
        }

        return lhs;
    }

    pp_val_t parse_log_and(bool eval) noexcept {
        pp_val_t lhs = parse_bit_or(eval);
        while (match(tok_kind_t::amp_amp)) {
            bool     need_rhs = eval && (lhs.val != 0);
            pp_val_t rhs      = parse_bit_or(need_rhs);
            lhs               = pp_val_t{(lhs.val != 0 && need_rhs && rhs.val != 0) ? 1u : 0u, false};
        }

        return lhs;
    }

    pp_val_t parse_bit_or(bool eval) noexcept {
        pp_val_t lhs = parse_bit_xor(eval);
        while (match(tok_kind_t::pipe)) {
            pp_val_t rhs = parse_bit_xor(eval);
            lhs          = pp_val_t{lhs.val | rhs.val, lhs.is_unsigned || rhs.is_unsigned};
        }

        return lhs;
    }

    pp_val_t parse_bit_xor(bool eval) noexcept {
        pp_val_t lhs = parse_bit_and(eval);
        while (match(tok_kind_t::caret)) {
            pp_val_t rhs = parse_bit_and(eval);
            lhs          = pp_val_t{lhs.val ^ rhs.val, lhs.is_unsigned || rhs.is_unsigned};
        }

        return lhs;
    }

    pp_val_t parse_bit_and(bool eval) noexcept {
        pp_val_t lhs = parse_eq(eval);
        while (match(tok_kind_t::amp)) {
            pp_val_t rhs = parse_eq(eval);
            lhs          = pp_val_t{lhs.val & rhs.val, lhs.is_unsigned || rhs.is_unsigned};
        }

        return lhs;
    }

    pp_val_t parse_eq(bool eval) noexcept {
        pp_val_t lhs = parse_rel(eval);
        for (;;) {
            if (match(tok_kind_t::eq_eq)) {
                pp_val_t rhs = parse_rel(eval);
                lhs          = pp_val_t{lhs.val == rhs.val ? 1u : 0u, false};
            } else if (match(tok_kind_t::bang_eq)) {
                pp_val_t rhs = parse_rel(eval);
                lhs          = pp_val_t{lhs.val != rhs.val ? 1u : 0u, false};
            } else {
                break;
            }
        }

        return lhs;
    }

    pp_val_t parse_rel(bool eval) noexcept {
        pp_val_t lhs = parse_shift(eval);
        for (;;) {
            tok_kind_t k = peek_kind();
            if (k != tok_kind_t::less && k != tok_kind_t::less_eq
                && k != tok_kind_t::greater && k != tok_kind_t::greater_eq) {
                break;
            }
            ++m_pos;

            pp_val_t rhs   = parse_shift(eval);
            bool     uns   = lhs.is_unsigned || rhs.is_unsigned;
            bool     truth = false;

            if (uns) {
                if (k == tok_kind_t::less)       truth = lhs.val < rhs.val;
                if (k == tok_kind_t::less_eq)    truth = lhs.val <= rhs.val;
                if (k == tok_kind_t::greater)    truth = lhs.val > rhs.val;
                if (k == tok_kind_t::greater_eq) truth = lhs.val >= rhs.val;
            } else {
                i64 a = static_cast<i64>(lhs.val);
                i64 b = static_cast<i64>(rhs.val);
                if (k == tok_kind_t::less)       truth = a < b;
                if (k == tok_kind_t::less_eq)    truth = a <= b;
                if (k == tok_kind_t::greater)    truth = a > b;
                if (k == tok_kind_t::greater_eq) truth = a >= b;
            }
            lhs = pp_val_t{truth ? 1u : 0u, false};
        }

        return lhs;
    }

    pp_val_t parse_shift(bool eval) noexcept {
        pp_val_t lhs = parse_add(eval);
        for (;;) {
            if (match(tok_kind_t::less_less)) {
                pp_val_t rhs = parse_add(eval);
                u64      sh  = rhs.val & 63u;
                lhs          = pp_val_t{lhs.val << sh, lhs.is_unsigned};
            } else if (match(tok_kind_t::greater_greater)) {
                pp_val_t rhs = parse_add(eval);
                u64      sh  = rhs.val & 63u;
                u64      res = lhs.is_unsigned
                                   ? (lhs.val >> sh)
                                   : static_cast<u64>(static_cast<i64>(lhs.val) >> sh);
                lhs          = pp_val_t{res, lhs.is_unsigned};
            } else {
                break;
            }
        }

        return lhs;
    }

    pp_val_t parse_add(bool eval) noexcept {
        pp_val_t lhs = parse_mul(eval);
        for (;;) {
            if (match(tok_kind_t::plus)) {
                pp_val_t rhs = parse_mul(eval);
                lhs          = pp_val_t{lhs.val + rhs.val, lhs.is_unsigned || rhs.is_unsigned};
            } else if (match(tok_kind_t::minus)) {
                pp_val_t rhs = parse_mul(eval);
                lhs          = pp_val_t{lhs.val - rhs.val, lhs.is_unsigned || rhs.is_unsigned};
            } else {
                break;
            }
        }

        return lhs;
    }

    pp_val_t parse_mul(bool eval) noexcept {
        pp_val_t lhs = parse_unary(eval);
        for (;;) {
            tok_kind_t k = peek_kind();
            if (k != tok_kind_t::star && k != tok_kind_t::slash && k != tok_kind_t::percent)
                break;
            ++m_pos;

            pp_val_t rhs = parse_unary(eval);
            bool     uns = lhs.is_unsigned || rhs.is_unsigned;

            if (!eval) {
                lhs = pp_val_t{0u, uns};
                continue;
            }

            if (k == tok_kind_t::star) {
                lhs = pp_val_t{lhs.val * rhs.val, uns};
            } else if (rhs.val == 0) {
                lhs = pp_val_t{0u, uns};
            } else if (k == tok_kind_t::slash) {
                if (uns) {
                    lhs = pp_val_t{lhs.val / rhs.val, true};
                } else {
                    i64 a = static_cast<i64>(lhs.val);
                    i64 b = static_cast<i64>(rhs.val);
                    lhs   = pp_val_t{static_cast<u64>((a == INT64_MIN && b == -1) ? INT64_MIN : a / b), false};
                }
            } else {
                if (uns) {
                    lhs = pp_val_t{lhs.val % rhs.val, true};
                } else {
                    i64 a = static_cast<i64>(lhs.val);
                    i64 b = static_cast<i64>(rhs.val);
                    lhs   = pp_val_t{static_cast<u64>((a == INT64_MIN && b == -1) ? 0 : a % b), false};
                }
            }
        }

        return lhs;
    }

    pp_val_t parse_unary(bool eval) noexcept {
        if (match(tok_kind_t::plus))
            return parse_unary(eval);
        if (match(tok_kind_t::minus)) {
            pp_val_t v = parse_unary(eval);
            return pp_val_t{static_cast<u64>(-static_cast<i64>(v.val)), v.is_unsigned};
        }
        if (match(tok_kind_t::tilde)) {
            pp_val_t v = parse_unary(eval);
            return pp_val_t{~v.val, v.is_unsigned};
        }
        if (match(tok_kind_t::bang)) {
            pp_val_t v = parse_unary(eval);
            return pp_val_t{v.val == 0 ? 1u : 0u, false};
        }

        return parse_primary(eval);
    }

    pp_val_t parse_primary(bool eval) noexcept {
        if (match(tok_kind_t::l_paren)) {
            pp_val_t v = parse_comma(eval);
            match(tok_kind_t::r_paren);
            return v;
        }

        if (at_end())
            return pp_val_t{0u, false};

        const token_t& tok = m_toks[m_pos++];
        if (tok.kind == tok_kind_t::pp_number) {
            u64  v   = 0;
            bool uns = false;
            parse_int_literal(m_interner.view(tok.sym), v, uns);
            return pp_val_t{v, uns};
        }
        if (tok.kind == tok_kind_t::char_lit) {
            u64 v = 0;
            parse_char_literal(m_interner.view(tok.sym), v);
            return pp_val_t{v, false};
        }
        if (tok.kind == tok_kind_t::ident && m_cpp_mode && tok.sym == sym_kw_true)
            return pp_val_t{1u, false};

        return pp_val_t{0u, false};
    }

    std::span<const token_t> m_toks;
    const interner_t&        m_interner;
    bool                     m_cpp_mode;
    std::size_t              m_pos = 0;
};

bool needs_separator(const token_t& prev, const token_t& cur, const interner_t& interner) noexcept {
    if (cur.has_space())
        return true;

    auto is_word = [](tok_kind_t k) noexcept {
        return k == tok_kind_t::ident || k == tok_kind_t::pp_number;
    };

    if (is_word(prev.kind) && is_word(cur.kind))
        return true;
    if (prev.kind == tok_kind_t::ident
        && (cur.kind == tok_kind_t::str_lit || cur.kind == tok_kind_t::char_lit)) {
        return true;
    }

    std::string_view a = token_spelling(prev, interner);
    std::string_view b = token_spelling(cur, interner);
    if (a.empty() || b.empty())
        return false;

    char ca = a.back();
    char cb = b.front();

    if ((ca == '+' && (cb == '+' || cb == '='))
        || (ca == '-' && (cb == '-' || cb == '=' || cb == '>'))
        || (ca == '<' && (cb == '<' || cb == '='))
        || (ca == '>' && (cb == '>' || cb == '='))
        || (ca == '=' && cb == '=')
        || (ca == '!' && cb == '=')
        || (ca == '&' && (cb == '&' || cb == '='))
        || (ca == '|' && (cb == '|' || cb == '='))
        || (ca == ':' && cb == ':')
        || (ca == '.' && (cb == '.' || cb == '*' || (cb >= '0' && cb <= '9')))
        || (ca == '/' && (cb == '/' || cb == '*' || cb == '='))
        || (ca == '*' && cb == '=')
        || (ca == '%' && cb == '=')
        || (ca == '^' && cb == '=')
        || (ca == '#' && cb == '#')) {
        return true;
    }

    return false;
}

} // namespace

preprocessor_t::preprocessor_t(source_map_t&  sm,
                               interner_t&    interner,
                               diag_engine_t& diag,
                               pp_config_t    cfg)
    : m_sm(sm),
      m_interner(interner),
      m_diag(diag),
      m_cfg(std::move(cfg)) {
    seed_known_symbols(m_interner);
    m_sym_zero = m_interner.intern("0");
    m_sym_one  = m_interner.intern("1");
    m_hide_sets.emplace_back(); // index 0 = empty hide-set

    if (m_cfg.seed_host_predefines)
        seed_predefined_macros();

    for (const auto& [k, v] : m_cfg.defines)
        define_object(k, v);
    for (const std::string& u : m_cfg.undefs)
        undef(u);

    if (m_cfg.shared_cache != nullptr && m_cfg.header_image != nullptr
        && m_cfg.shared_state_seed != 0u && m_interner.base_size() > 0u) {
        m_clean_prefix_ok   = true;
        m_clean_state_hash  = m_cfg.shared_state_seed;
        m_prefix_chain_hash = m_cfg.shared_state_seed;
    }
}

void preprocessor_t::register_macro(macro_def_t def) {
    sym_id_t id           = def.name;
    def.has_hash_hash      = false;
    def.has_pragma_op      = false;
    def.body_all_non_ident = true;
    for (const token_t& t : def.body) {
        if (t.kind == tok_kind_t::hash_hash)
            def.has_hash_hash = true;
        else if (t.kind == tok_kind_t::ident) {
            def.body_all_non_ident = false;
            if (t.sym == sym_pp_pragma_op)
                def.has_pragma_op = true;
        }
    }
    if (m_recording_replay && !m_replay_tainted && m_rec_replay != nullptr) {
        shared_pp_cache_t::macro_delta_t d;
        d.is_undef = false;
        d.name     = id;
        d.def      = def;
        m_rec_replay->macros.push_back(std::move(d));
    }
    if (id >= m_macro_table.size())
        m_macro_table.resize(id + 1u, nullptr);
    m_macro_pool.push_back(std::move(def));
    m_macro_table[id] = &m_macro_pool.back();
}

void preprocessor_t::unregister_macro(sym_id_t name) {
    if (m_recording_replay && !m_replay_tainted && m_rec_replay != nullptr) {
        shared_pp_cache_t::macro_delta_t d;
        d.is_undef = true;
        d.name     = name;
        m_rec_replay->macros.push_back(std::move(d));
    }
    if (name < m_macro_table.size())
        m_macro_table[name] = nullptr;
}

void preprocessor_t::define_object(std::string_view name, std::string_view value) {
    sym_id_t    id = m_interner.intern(name);
    macro_def_t def;
    def.name = id;

    if (!value.empty()) {
        lex_options_t opts;
        opts.link_brackets = false;
        opts.emit_eof      = false;
        opts.cpp_mode      = m_cfg.cpp_mode;
        lex_result_t lex   = lex_buffer(value, 0u, m_interner, &m_diag, opts);
        def.body.assign(lex.tokens.begin(), lex.tokens.end());
        if (!def.body.empty())
            def.body[0].flags &= static_cast<u8>(~(tf_bol | tf_space));
    }

    register_macro(std::move(def));
}

void preprocessor_t::mark_macro_mutation(sym_id_t name, bool is_user_site) noexcept {
    if (m_seeding_predefs || !is_user_site || m_in_system_header || m_cfg.header_image == nullptr)
        return;

    std::string_view sv = m_interner.view(name);
    // Any user macro touching stdlib configuration prefixes OR colliding with any symbol interned
    // inside the pre-tokenized stdlib image marks preprocessor state dirty -> automatic fallback to text parsing!
    if (sv.starts_with("_LIBCPP_") || sv.starts_with("_GLIBCXX_") || sv.starts_with("__STRICT_ANSI__")
        || sv == "NDEBUG" || sv == "_GNU_SOURCE" || sv == "_POSIX_C_SOURCE"
        || name <= m_cfg.header_image->interner_base().count) {
        m_stdlib_state_dirty = true;
    }
}

void preprocessor_t::define_from_cli(std::string_view spec) {
    std::size_t      eq   = spec.find('=');
    std::string_view name = eq == std::string_view::npos ? spec : spec.substr(0, eq);
    if (eq == std::string_view::npos) {
        define_object(spec, "1");
    } else {
        define_object(name, spec.substr(eq + 1u));
    }
    mark_macro_mutation(m_interner.intern(name), true);
}

void preprocessor_t::undef(std::string_view name) {
    sym_id_t id = m_interner.find(name);
    if (id != sym_invalid) {
        unregister_macro(id);
        mark_macro_mutation(id, true);
    }
}

bool preprocessor_t::is_defined(sym_id_t sym) const noexcept {
    if (sym == sym_pp_has_include || sym == sym_pp_has_include_next || sym == sym_pp_has_embed
        || sym == sym_pp_has_builtin || sym == sym_pp_has_attribute
        || sym == sym_pp_has_cpp_attribute || sym == sym_pp_has_feature
        || sym == sym_pp_has_extension) {
        return true;
    }
    return lookup_macro(sym) != nullptr;
}

void preprocessor_t::seed_predefined_macros() {
    m_seeding_predefs = true;
    auto add_builtin = [this](sym_id_t sym) {
        macro_def_t def;
        def.name       = sym;
        def.is_builtin = true;
        register_macro(std::move(def));
    };

    add_builtin(sym_pp_file);
    add_builtin(sym_pp_base_file);
    add_builtin(sym_pp_line_macro);
    add_builtin(sym_pp_date);
    add_builtin(sym_pp_time);
    add_builtin(sym_pp_counter);
    add_builtin(sym_pp_include_level);

    define_object("__STDC__", "1");
    define_object("__STDC_HOSTED__", "1");
    if (m_cfg.cpp_mode) {
        define_object("__cplusplus", std::to_string(m_cfg.cpp_std_ver) + "L");
        define_object("__GNUC__", "15");
        define_object("__GNUC_MINOR__", "0");
        define_object("__GNUC_PATCHLEVEL__", "0");
        define_object("__GNUG__", "15");
        define_object("__GXX_EXPERIMENTAL_CXX0X__", "1");
        define_object("__EXCEPTIONS", "1");
        define_object("__cpp_exceptions", "199711L");
        define_object("__GXX_RTTI", "1");
        define_object("__cpp_rtti", "199711L");
        define_object("__cpp_alias_templates", "200704L");
        define_object("__cpp_variadic_templates", "200704L");
        define_object("__cpp_rvalue_references", "200610L");
        define_object("__cpp_lambdas", "200907L");
        define_object("__cpp_decltype", "200707L");
        define_object("__cpp_decltype_auto", "201304L");
        define_object("__cpp_variable_templates", "201304L");
        define_object("__cpp_generic_lambdas", "201707L");
        define_object("__cpp_fold_expressions", "201603L");
        define_object("__cpp_if_constexpr", "201606L");
        define_object("__cpp_inline_variables", "201606L");
        define_object("__cpp_structured_bindings", "201606L");
        define_object("__cpp_deduction_guides", "201907L");
        define_object("__cpp_constexpr", "202211L");
        define_object("__cpp_consteval", "202211L");
        define_object("__cpp_concepts", "202002L");
        define_object("__cpp_impl_three_way_comparison", "201907L");
        define_object("__cpp_if_consteval", "202106L");
        define_object("__cpp_explicit_this_parameter", "202110L");
        define_object("__cpp_static_call_operator", "202207L");
        define_object("__cpp_multidimensional_subscript", "202211L");
        define_object("__SIZEOF_WCHAR_T__", "4");
        define_object("__SIZEOF_FLOAT__", "4");
        define_object("__SIZEOF_DOUBLE__", "8");
        define_object("__SIZEOF_LONG_DOUBLE__", "16");
        define_object("__SIZEOF_INT128__", "16");
        define_object("__WCHAR_MAX__", "4294967295U");
        define_object("__WCHAR_MIN__", "0U");
        define_object("_GNU_SOURCE", "1");
    } else {
        define_object("__STDC_VERSION__", "202311L");
    }

    define_object("__linux__", "1");
    define_object("__unix__", "1");
    define_object("__ELF__", "1");
    define_object("__LP64__", "1");
    define_object("_LP64", "1");
    define_object("__ATOMIC_RELAXED", "0");
    define_object("__ATOMIC_CONSUME", "1");
    define_object("__ATOMIC_ACQUIRE", "2");
    define_object("__ATOMIC_RELEASE", "3");
    define_object("__ATOMIC_ACQ_REL", "4");
    define_object("__ATOMIC_SEQ_CST", "5");
    define_object("__GCC_ATOMIC_BOOL_LOCK_FREE", "2");
    define_object("__GCC_ATOMIC_CHAR_LOCK_FREE", "2");
    define_object("__GCC_ATOMIC_SHORT_LOCK_FREE", "2");
    define_object("__GCC_ATOMIC_INT_LOCK_FREE", "2");
    define_object("__GCC_ATOMIC_LONG_LOCK_FREE", "2");
    define_object("__GCC_ATOMIC_LLONG_LOCK_FREE", "2");
    define_object("__GCC_ATOMIC_POINTER_LOCK_FREE", "2");

#if defined(__aarch64__)
    define_object("__aarch64__", "1");
    define_object("__AARCH64EL__", "1");
    define_object("__ARM_64BIT_STATE", "1");
    define_object("__ARM_ARCH", "8");
    define_object("__ARM_ARCH_ISA_A64", "1");
    define_object("__ARM_PCS_AAPCS64", "1");
    define_object("__ARM_ALIGN_MAX_STACK_PWR", "4");
    define_object("__ARM_NEON", "1");
    define_object("__ARM_NEON_FP", "0xE");
    define_object("__ARM_FP", "0xE");
#elif defined(__x86_64__)
    define_object("__x86_64__", "1");
#endif

    define_object("__ORDER_LITTLE_ENDIAN__", "1234");
    define_object("__ORDER_BIG_ENDIAN__", "4321");
    define_object("__BYTE_ORDER__", "1234");
    define_object("__CHAR_BIT__", "8");
    define_object("__SIZEOF_SHORT__", "2");
    define_object("__SIZEOF_INT__", "4");
    define_object("__SIZEOF_LONG__", "8");
    define_object("__SIZEOF_LONG_LONG__", "8");
    define_object("__SIZEOF_POINTER__", "8");
    define_object("__SIZEOF_SIZE_T__", "8");
    define_object("__SIZEOF_PTRDIFF_T__", "8");
    define_object("__SIZE_TYPE__", "long unsigned int");
    define_object("__PTRDIFF_TYPE__", "long int");
    define_object("__INT8_TYPE__", "signed char");
    define_object("__INT16_TYPE__", "short int");
    define_object("__INT32_TYPE__", "int");
    define_object("__INT64_TYPE__", "long int");
    define_object("__UINT8_TYPE__", "unsigned char");
    define_object("__UINT16_TYPE__", "short unsigned int");
    define_object("__UINT32_TYPE__", "unsigned int");
    define_object("__UINT64_TYPE__", "long unsigned int");
    define_object("__INTMAX_TYPE__", "long int");
    define_object("__UINTMAX_TYPE__", "long unsigned int");
    define_object("__INTPTR_TYPE__", "long int");
    define_object("__UINTPTR_TYPE__", "long unsigned int");
    define_object("__WCHAR_TYPE__", "unsigned int");
    define_object("__WINT_TYPE__", "unsigned int");
    define_object("__SCHAR_MAX__", "127");
    define_object("__SHRT_MAX__", "32767");
    define_object("__INT_MAX__", "2147483647");
    define_object("__LONG_MAX__", "9223372036854775807L");
    define_object("__LONG_LONG_MAX__", "9223372036854775807LL");
    define_object("__SIZE_MAX__", "18446744073709551615UL");
    define_object("__FLT_RADIX__", "2");
    define_object("__FLT_MANT_DIG__", "24");
    define_object("__FLT_DIG__", "6");
    define_object("__FLT_MIN_EXP__", "(-125)");
    define_object("__FLT_MAX_EXP__", "128");
    define_object("__FLT_MIN_10_EXP__", "(-37)");
    define_object("__FLT_MAX_10_EXP__", "38");
    define_object("__FLT_MAX__", "3.40282346638528859811704183484516925e+38F");
    define_object("__FLT_MIN__", "1.17549435082228750796873653722224568e-38F");
    define_object("__FLT_EPSILON__", "1.19209289550781250000000000000000000e-7F");
    define_object("__FLT_DENORM_MIN__", "1.40129846432481707092372958328991613e-45F");
    define_object("__FLT_HAS_DENORM__", "1");
    define_object("__FLT_HAS_INFINITY__", "1");
    define_object("__FLT_HAS_QUIET_NAN__", "1");
    define_object("__DBL_MANT_DIG__", "53");
    define_object("__DBL_DIG__", "15");
    define_object("__DBL_MIN_EXP__", "(-1021)");
    define_object("__DBL_MAX_EXP__", "1024");
    define_object("__DBL_MIN_10_EXP__", "(-307)");
    define_object("__DBL_MAX_10_EXP__", "308");
    define_object("__DBL_MAX__", "1.79769313486231570814527423731704357e+308");
    define_object("__DBL_MIN__", "2.22507385850720138309023271733240406e-308");
    define_object("__DBL_EPSILON__", "2.22044604925031308084726333618164062e-16");
    define_object("__DBL_DENORM_MIN__", "4.94065645841246544176568792868221372e-324");
    define_object("__DBL_HAS_DENORM__", "1");
    define_object("__DBL_HAS_INFINITY__", "1");
    define_object("__DBL_HAS_QUIET_NAN__", "1");
    define_object("__LDBL_MANT_DIG__", "113");
    define_object("__LDBL_DIG__", "33");
    define_object("__LDBL_MIN_EXP__", "(-16381)");
    define_object("__LDBL_MAX_EXP__", "16384");
    define_object("__LDBL_MIN_10_EXP__", "(-4931)");
    define_object("__LDBL_MAX_10_EXP__", "4932");
    define_object("__LDBL_MAX__", "1.18973149535723176508575932662800702e+4932L");
    define_object("__LDBL_MIN__", "3.36210314311209350626267781732175260e-4932L");
    define_object("__LDBL_EPSILON__", "1.92592994438723585305597794258492732e-34L");
    define_object("__LDBL_DENORM_MIN__", "6.47517511943802511092443895822764655e-4966L");
    define_object("__LDBL_HAS_DENORM__", "1");
    define_object("__LDBL_HAS_INFINITY__", "1");
    define_object("__LDBL_HAS_QUIET_NAN__", "1");
    define_object("__GCC_DESTRUCTIVE_SIZE", "64");
    define_object("__GCC_CONSTRUCTIVE_SIZE", "64");
    define_object("__SHEAF__", "1");
    m_seeding_predefs = false;
}

u32 preprocessor_t::intern_hide_set(const hide_set_t& hs) {
    if (hs.empty())
        return 0u;
    if (hs.size() == 1u && (hs[0] & 0x80000000u) == 0u)
        return 0x80000000u | hs[0];

    m_hide_sets.push_back(hs);

    return static_cast<u32>(m_hide_sets.size() - 1u);
}

u32 preprocessor_t::union_hide_set(u32 hs_a, u32 hs_b, sym_id_t add_sym) {
    // Fast path: 98% of macro expansions have empty incoming hide sets -> encode single sym inline!
    if (hs_a == 0u && hs_b == 0u) {
        if (add_sym == sym_invalid)
            return 0u;
        if ((add_sym & 0x80000000u) == 0u)
            return 0x80000000u | add_sym;
    }
    if (hs_b == 0u && (hs_a & 0x80000000u) != 0u && (hs_a & 0x7FFFFFFFu) == add_sym)
        return hs_a;

    static constexpr std::size_t k_hs_cache_sz = 4096u;
    if (m_hs_union_cache.empty())
        m_hs_union_cache.resize(k_hs_cache_sz);
    u64 h = (static_cast<u64>(hs_a) * 0x9e3779b97f4a7c15ULL)
          ^ (static_cast<u64>(hs_b) * 0xbf58476d1ce4e5b9ULL)
          ^ (static_cast<u64>(add_sym) * 0x94d049bb133111ebULL);
    std::size_t      slot_idx = static_cast<std::size_t>((h ^ (h >> 32)) & (k_hs_cache_sz - 1u));
    hs_union_slot_t& slot     = m_hs_union_cache[slot_idx];
    if (slot.res != 0u && slot.hs_a == hs_a && slot.hs_b == hs_b && slot.add_sym == add_sym) {
#ifndef XF_VERIFY_MEMO
        return slot.res;
#endif
    }

    hide_set_t merged;
    auto       push_unique = [&merged](sym_id_t s) {
        for (sym_id_t existing : merged) {
            if (existing == s)
                return;
        }
        merged.push_back(s);
    };

    auto add_hs = [&](u32 hval) {
        if (hval == 0u)
            return;
        if ((hval & 0x80000000u) != 0u) {
            push_unique(hval & 0x7FFFFFFFu);
        } else if (hval < m_hide_sets.size()) {
            for (sym_id_t s : m_hide_sets[hval])
                push_unique(s);
        }
    };

    add_hs(hs_a);
    add_hs(hs_b);
    if (add_sym != sym_invalid)
        push_unique(add_sym);

#ifdef XF_VERIFY_MEMO
    if (slot.res != 0u && slot.hs_a == hs_a && slot.hs_b == hs_b && slot.add_sym == add_sym) {
        for (sym_id_t s : merged)
            assert(hidden_in(slot.res, s) && "XF_VERIFY_MEMO: hide-set union cache missing symbol");
        return slot.res;
    }
#endif

    u32 res      = intern_hide_set(merged);
    slot.hs_a    = hs_a;
    slot.hs_b    = hs_b;
    slot.add_sym = add_sym;
    slot.res     = res;

    return res;
}

bool preprocessor_t::hidden_in(u32 hs_idx, sym_id_t sym) const noexcept {
    if (hs_idx == 0u)
        return false;
    if ((hs_idx & 0x80000000u) != 0u)
        return (hs_idx & 0x7FFFFFFFu) == sym;
    if (hs_idx >= m_hide_sets.size())
        return false;

    for (sym_id_t s : m_hide_sets[hs_idx]) {
        if (s == sym)
            return true;
    }

    return false;
}

bool preprocessor_t::cond_is_active(const small_vec_t<cond_frame_t, 16>& conds) const noexcept {
    return conds.empty() || conds.back().this_active;
}

sym_id_t preprocessor_t::detect_include_guard(std::span<const token_t> toks) noexcept {
    // Recognize canonical `#ifndef GUARD` / `#define GUARD` ... `#endif` spanning the entire file.
    if (toks.size() < 7u)
        return sym_invalid;

    if (!toks[0].at_bol() || toks[0].kind != tok_kind_t::hash)
        return sym_invalid;
    if (toks[1].kind != tok_kind_t::ident || toks[1].sym != sym_pp_ifndef)
        return sym_invalid;
    if (toks[2].kind != tok_kind_t::ident)
        return sym_invalid;

    sym_id_t guard = toks[2].sym;
    if (!toks[3].at_bol() || toks[3].kind != tok_kind_t::hash)
        return sym_invalid;
    if (toks[4].kind != tok_kind_t::ident || toks[4].sym != sym_pp_define)
        return sym_invalid;
    if (toks[5].kind != tok_kind_t::ident || toks[5].sym != guard)
        return sym_invalid;

    // Verify nesting depth returns to 0 only at the final directive in the file.
    int         depth     = 1;
    std::size_t endif_pos = 0;

    for (std::size_t i = 6u; i < toks.size(); ++i) {
        if (toks[i].at_bol() && toks[i].kind == tok_kind_t::hash && i + 1u < toks.size()
            && toks[i + 1u].kind == tok_kind_t::ident) {
            sym_id_t dir = toks[i + 1u].sym;
            if (dir == sym_kw_if || dir == sym_pp_ifdef || dir == sym_pp_ifndef) {
                ++depth;
            } else if (dir == sym_pp_endif) {
                --depth;
                if (depth == 0) {
                    endif_pos = i + 2u;
                    break;
                }
            } else if ((dir == sym_kw_else || dir == sym_pp_elif || dir == sym_pp_elifdef
                        || dir == sym_pp_elifndef)
                       && depth == 1) {
                return sym_invalid;
            }
        }
    }

    if (depth != 0 || endif_pos != toks.size())
        return sym_invalid;

    return guard;
}

token_t preprocessor_t::stringify_tokens(std::span<const token_t> toks, u32 offset, u8 flags) {
    std::string out;
    out.push_back('"');

    bool first = true;
    for (const token_t& t : toks) {
        if (is_placemarker(t))
            continue;
        if (!first && t.has_space())
            out.push_back(' ');
        first = false;

        std::string_view sp = token_spelling(t, m_interner);
        if (t.kind == tok_kind_t::str_lit || t.kind == tok_kind_t::char_lit) {
            for (char ch : sp) {
                if (ch == '\\' || ch == '"')
                    out.push_back('\\');
                out.push_back(ch);
            }
        } else {
            out.append(sp);
        }
    }
    out.push_back('"');

    sym_id_t sym = m_interner.intern(out);

    return token_t{
        tok_kind_t::str_lit,
        flags,
        static_cast<u16>(std::min<std::size_t>(out.size(), 65535u)),
        offset,
        sym,
        0u,
        0,
    };
}

token_t preprocessor_t::paste_tokens(const token_t& lhs, const token_t& rhs, u32 offset) {
    // Fast path: pasting ident ## ident or ident ## [A-Za-z0-9_$]+ always produces a single ident token.
    if (lhs.kind == tok_kind_t::ident
        && (rhs.kind == tok_kind_t::ident || rhs.kind == tok_kind_t::pp_number)) {
        std::string_view la = m_interner.view(lhs.sym);
        std::string_view rb = m_interner.view(rhs.sym);
        bool             ok = (rhs.kind == tok_kind_t::ident);
        if (!ok) {
            ok = !rb.empty();
            for (char c : rb) {
                if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'z')
                      || (c >= 'A' && c <= 'Z') || c == '_' || c == '$')) {
                    ok = false;
                    break;
                }
            }
        }
        if (ok && la.size() + rb.size() <= 256u) {
            char buf[256];
            std::memcpy(buf, la.data(), la.size());
            std::memcpy(buf + la.size(), rb.data(), rb.size());
            std::size_t tot = la.size() + rb.size();
            sym_id_t    sym = m_interner.intern(std::string_view(buf, tot));
            return token_t{
                tok_kind_t::ident,
                static_cast<u8>((lhs.flags & (tf_bol | tf_space)) | tf_pasted),
                static_cast<u16>(tot),
                offset,
                sym,
                0u,
                0,
            };
        }
    }

    std::string combined;
    combined.append(token_spelling(lhs, m_interner));
    combined.append(token_spelling(rhs, m_interner));

    lex_options_t opts;
    opts.link_brackets = false;
    opts.emit_eof      = false;
    opts.cpp_mode      = m_cfg.cpp_mode;
    lex_result_t lex   = lex_buffer(combined, 0u, m_interner, &m_diag, opts);

    if (lex.tokens.empty())
        return make_placemarker();

    token_t pasted = lex.tokens[0];
    pasted.flags   = static_cast<u8>((lhs.flags & (tf_bol | tf_space)) | tf_pasted);
    pasted.offset  = offset;
    pasted.aux     = 0u;

    if (lex.tokens.size() > 1u) {
        m_diag.error(span_t{offset, offset + 1u},
                     "pasting '" + std::string(token_spelling(lhs, m_interner))
                         + "' and '" + std::string(token_spelling(rhs, m_interner))
                         + "' does not give a valid preprocessing token");
    }

    return pasted;
}

bool preprocessor_t::expand_one_macro(const token_t&            inv_tok,
                                      const macro_def_t&        def,
                                      small_vec_t<token_t, 16>& pending,
                                      std::size_t&              in_pos,
                                      const active_file_t&      ctx,
                                      std::vector<token_t>&     produced) {
    // Builtin dynamic macros.
    if (def.is_builtin) {
        if (m_recording_replay && (def.name == sym_pp_base_file || def.name == sym_pp_counter)) {
            m_replay_tainted = true;
            m_replay_fatal   = true;
        }
        std::string text;
        tok_kind_t  kind = tok_kind_t::pp_number;

        if (def.name == sym_pp_file) {
            std::string fname;
            if (!ctx.line_file.empty()) {
                fname = ctx.line_file;
            } else if (ctx.from_image) {
                fname = ctx.image_header_name;
            } else {
                line_col_t loc = m_sm.resolve(inv_tok.offset);
                fname          = loc.valid() ? std::string(loc.filename) : ctx.canonical_path;
            }
            text = "\"" + fname + "\"";
            kind = tok_kind_t::str_lit;
        } else if (def.name == sym_pp_base_file) {
            text = "\"" + m_base_file + "\"";
            kind = tok_kind_t::str_lit;
        } else if (def.name == sym_pp_line_macro) {
            u32 line = 1u;
            if (ctx.from_image) {
                line = inv_tok.offset + 1u + ctx.line_bias;
            } else {
                line_col_t loc = m_sm.resolve(inv_tok.offset);
                line           = (loc.valid() ? loc.line : 1u) + ctx.line_bias;
            }
            text = std::to_string(line);
        } else if (def.name == sym_pp_date) {
            text = "\"Jan  1 1970\"";
            kind = tok_kind_t::str_lit;
        } else if (def.name == sym_pp_time) {
            text = "\"00:00:00\"";
            kind = tok_kind_t::str_lit;
        } else if (def.name == sym_pp_counter) {
            text = std::to_string(m_counter++);
        } else if (def.name == sym_pp_include_level) {
            text = std::to_string(m_include_depth);
        }

        sym_id_t sym = m_interner.intern(text);
        produced.push_back(token_t{
            kind,
            static_cast<u8>(inv_tok.flags & (tf_bol | tf_space)),
            static_cast<u16>(std::min<std::size_t>(text.size(), 65535u)),
            inv_tok.offset,
            sym,
            0u,
            0,
        });
        return true;
    }

    (void)in_pos;

    // Object-like macro.
    if (!def.is_func_like) {
        u32 hs = union_hide_set(inv_tok.aux, 0u, def.name);

        // Handle ## inside object-like macros.
        std::vector<token_t> subst;
        subst.reserve(def.body.size());
        for (token_t t : def.body) {
            t.offset = inv_tok.offset;
            subst.push_back(t);
        }

        std::vector<token_t> pasted;
        pasted.reserve(subst.size());
        for (std::size_t i = 0; i < subst.size(); ++i) {
            if (i + 2u < subst.size() && subst[i + 1u].kind == tok_kind_t::hash_hash) {
                token_t cur = subst[i];
                while (i + 2u < subst.size() && subst[i + 1u].kind == tok_kind_t::hash_hash) {
                    cur = paste_tokens(cur, subst[i + 2u], inv_tok.offset);
                    i  += 2u;
                }
                pasted.push_back(cur);
            } else {
                pasted.push_back(subst[i]);
            }
        }

        for (std::size_t i = 0; i < pasted.size(); ++i) {
            if (is_placemarker(pasted[i]))
                continue;
            token_t t = pasted[i];
            t.aux     = hs;
            if (produced.empty()) {
                t.flags = static_cast<u8>((t.flags & ~(tf_bol | tf_space))
                                          | (inv_tok.flags & (tf_bol | tf_space)));
            }
            produced.push_back(t);
        }

        return true;
    }

    // Function-like macro: caller already collected arguments into `pending`?
    // Handled directly inside expand_stream where both pending & input are visible.
    (void)pending;

    return false;
}

void preprocessor_t::expand_stream(std::span<const token_t> input,
                                   const active_file_t&     ctx,
                                   std::vector<token_t>&    out,
                                   bool                     in_if_expr) {
    small_vec_t<token_t, 16> pending;
    std::size_t              in_pos = 0;
    const token_t* const     in_ptr = input.data();
    const std::size_t        in_len = input.size();
    if (out.empty() && in_len > 64u)
        out.reserve(in_len);

    auto has_next = [&]() noexcept -> bool {
        return !pending.empty() || in_pos < in_len;
    };

    auto peek_next = [&]() noexcept -> token_t {
        if (!pending.empty())
            return pending.back();

        return in_ptr[in_pos];
    };

    auto pop_next = [&]() noexcept -> token_t {
        if (!pending.empty()) {
            token_t t = pending.back();
            pending.pop_back();
            return t;
        }

        return in_ptr[in_pos++];
    };

    auto push_front = [&](std::span<const token_t> toks) {
        for (std::size_t i = toks.size(); i > 0; --i)
            pending.push_back(toks[i - 1u]);
    };

    while (has_next()) {
        // Fast-copy run when pending is empty: scan to next macro/pragma and bulk-insert via memcpy.
        if (pending.empty()) {
            std::size_t run_start     = in_pos;
            bool        need_zero_aux = false;
            while (in_pos < in_len) {
                const token_t& tok = in_ptr[in_pos];
                if (tok.kind == tok_kind_t::ident && !tok.no_expand()) {
                    if ((!in_if_expr && tok.sym == sym_pp_pragma_op) || lookup_macro(tok.sym) != nullptr)
                        break;
                }
                if (tok.aux != 0u)
                    need_zero_aux = true;
                ++in_pos;
            }
            if (in_pos > run_start) {
                std::size_t old_sz = out.size();
                out.insert(out.end(), in_ptr + run_start, in_ptr + in_pos);
                if (need_zero_aux) {
                    for (std::size_t i = old_sz; i < out.size(); ++i)
                        out[i].aux = 0u;
                }
            }
            if (in_pos >= in_len)
                break;
        }

        token_t tok = pop_next();

        // Handle _Pragma("...") anywhere outside #if expressions (expanding macro args inside parens!).
        if (!in_if_expr && tok.kind == tok_kind_t::ident && tok.sym == sym_pp_pragma_op
            && !tok.no_expand()) {
            if (has_next() && peek_next().kind == tok_kind_t::l_paren) {
                pop_next(); // '('
                std::vector<token_t> pargs;
                u32                  pdep = 1u;
                while (has_next() && pdep > 0u) {
                    token_t pt = pop_next();
                    if (pt.kind == tok_kind_t::l_paren) {
                        ++pdep;
                        pargs.push_back(pt);
                    } else if (pt.kind == tok_kind_t::r_paren) {
                        if (--pdep > 0u)
                            pargs.push_back(pt);
                    } else {
                        pargs.push_back(pt);
                    }
                }
                std::vector<token_t> pexp;
                expand_stream(pargs, ctx, pexp, false);
                if (!pexp.empty() && pexp[0].kind == tok_kind_t::str_lit) {
                    std::string_view raw_lit = m_interner.view(pexp[0].sym);
                    // Only `#pragma once` has semantic effect; skip lexing diagnostic/warning pragmas.
                    if (raw_lit.find("once") != std::string_view::npos
                        || raw_lit.find("pack") != std::string_view::npos) {
                        std::string   raw = unescape_string_lit(raw_lit);
                        lex_options_t lopts;
                        lopts.link_brackets = false;
                        lopts.emit_eof      = false;
                        lopts.cpp_mode      = m_cfg.cpp_mode;
                        lex_result_t  plex  = lex_buffer(raw, tok.offset, m_interner, &m_diag, lopts);
                        handle_pragma_tokens(plex.tokens, ctx, &out);
                    }
                }
                continue;
            }
        }

        if (tok.kind != tok_kind_t::ident || tok.no_expand()) {
            tok.aux = 0u;
            out.push_back(tok);
            continue;
        }

        const macro_def_t* def_ptr = lookup_macro(tok.sym);
        if (def_ptr == nullptr) {
            tok.aux = 0u;
            out.push_back(tok);
            continue;
        }

        if (hidden_in(tok.aux, tok.sym)) {
            tok.flags |= tf_no_expand;
            tok.aux    = 0u;
            out.push_back(tok);
            continue;
        }

        const macro_def_t& def = *def_ptr;

        if (!def.is_func_like) {
            if (!def.is_builtin) {
                if (def.body.empty())
                    continue;
                if (!def.has_hash_hash) {
                    bool direct = !def.has_pragma_op && def.body_all_non_ident;
                    if (!direct && !def.has_pragma_op) {
                        direct = true;
                        for (const token_t& bt : def.body) {
                            if (bt.kind == tok_kind_t::ident && is_maybe_macro(bt.sym)) {
                                direct = false;
                                break;
                            }
                        }
                    }
                    if (direct) {
                        const std::size_t n = def.body.size();
                        for (std::size_t bi = 0u; bi < n; ++bi) {
                            token_t t = def.body[bi];
                            t.offset  = tok.offset;
                            t.aux     = 0u;
                            if (bi == 0u) {
                                t.flags = static_cast<u8>((t.flags & ~(tf_bol | tf_space))
                                                          | (tok.flags & (tf_bol | tf_space)));
                            }
                            out.push_back(t);
                        }
                        continue;
                    }
                    u32 hs = union_hide_set(tok.aux, 0u, def.name);
                    for (std::size_t bi = def.body.size(); bi > 0u; --bi) {
                        token_t t = def.body[bi - 1u];
                        t.offset  = tok.offset;
                        t.aux     = hs;
                        if (bi == 1u) {
                            t.flags = static_cast<u8>((t.flags & ~(tf_bol | tf_space))
                                                      | (tok.flags & (tf_bol | tf_space)));
                        }
                        pending.push_back(t);
                    }
                    continue;
                }
            }
            std::vector<token_t> produced;
            expand_one_macro(tok, def, pending, in_pos, ctx, produced);
            push_front(produced);
            continue;
        }

        // Function-like macro: requires immediately following '('.
        if (!has_next() || peek_next().kind != tok_kind_t::l_paren) {
            tok.aux = 0u;
            out.push_back(tok);
            continue;
        }

        pop_next(); // consume '('

        // Fast path: empty-body function-like macro (e.g. annotation/diagnostic macros) — just skip balanced args!
        if (def.body.empty()) {
            u32  paren_depth = 1u;
            bool closed      = false;
            while (has_next()) {
                token_t t = pop_next();
                if (t.kind == tok_kind_t::l_paren) {
                    ++paren_depth;
                } else if (t.kind == tok_kind_t::r_paren) {
                    if (--paren_depth == 0u) {
                        closed = true;
                        break;
                    }
                }
            }
            if (!closed) {
                m_diag.error(span_t{tok.offset, tok.offset + 1u},
                             "unterminated function-like macro invocation");
            }
            continue;
        }

        // Flatten raw arguments into stack small_vec_t buffers to avoid nested vector heap churn.
        small_vec_t<token_t, 32> raw_toks;
        small_vec_t<u32, 8>      raw_off;
        small_vec_t<u32, 8>      raw_len;
        u32                      cur_arg_start = 0u;
        u32                      paren_depth   = 1u;
        token_t                  close_tok{};
        bool                     closed        = false;

        while (has_next()) {
            token_t t = pop_next();
            if (t.kind == tok_kind_t::l_paren) {
                ++paren_depth;
                raw_toks.push_back(t);
            } else if (t.kind == tok_kind_t::r_paren) {
                --paren_depth;
                if (paren_depth == 0) {
                    close_tok = t;
                    closed    = true;
                    break;
                }
                raw_toks.push_back(t);
            } else if (t.kind == tok_kind_t::comma && paren_depth == 1u) {
                raw_off.push_back(cur_arg_start);
                raw_len.push_back(static_cast<u32>(raw_toks.size()) - cur_arg_start);
                cur_arg_start = static_cast<u32>(raw_toks.size());
            } else {
                raw_toks.push_back(t);
            }
        }

        if (!closed) {
            m_diag.error(span_t{tok.offset, tok.offset + 1u},
                         "unterminated function-like macro invocation");
            continue;
        }

        if (raw_toks.size() > cur_arg_start || !raw_off.empty()) {
            raw_off.push_back(cur_arg_start);
            raw_len.push_back(static_cast<u32>(raw_toks.size()) - cur_arg_start);
        }

        const std::size_t n_raw    = raw_off.size();
        const std::size_t n_params = def.params.size();

        small_vec_t<token_t, 16> va_raw;
        if (def.is_variadic && n_raw > n_params) {
            for (std::size_t a = n_params; a < n_raw; ++a) {
                if (a > n_params)
                    va_raw.push_back(token_t{tok_kind_t::comma, tf_none, 1u, tok.offset, sym_invalid, 0u, 0});
                u32 off = raw_off[a];
                u32 len = raw_len[a];
                for (u32 k = 0u; k < len; ++k)
                    va_raw.push_back(raw_toks[off + k]);
            }
        }

        // Lazy cache for expanded arguments in a single flat vector + small_vec_t slice metadata.
        std::vector<token_t> exp_pool;
        small_vec_t<u32, 8>  bound_exp_off;
        small_vec_t<u32, 8>  bound_exp_len;
        small_vec_t<u8, 8>   bound_exp_done;
        bound_exp_off.resize(n_params, 0u);
        bound_exp_len.resize(n_params, 0u);
        bound_exp_done.resize(n_params, 0u);
        u32  va_exp_off  = 0u;
        u32  va_exp_len  = 0u;
        bool va_exp_done = false;

        auto get_param_index = [&](sym_id_t s) noexcept -> int {
            for (std::size_t p = 0; p < n_params; ++p) {
                if (def.params[p] == s)
                    return static_cast<int>(p);
            }
            if (def.is_variadic && s == def.va_param)
                return static_cast<int>(n_params);

            return -1;
        };

        auto get_raw_arg = [&](int pi) noexcept -> std::span<const token_t> {
            if (pi == static_cast<int>(n_params))
                return std::span<const token_t>(va_raw.data(), va_raw.size());
            std::size_t idx = static_cast<std::size_t>(pi);
            if (idx >= n_raw)
                return {};
            return std::span<const token_t>(raw_toks.data() + raw_off[idx], raw_len[idx]);
        };

        auto get_exp_arg = [&](int pi) -> std::span<const token_t> {
            if (pi == static_cast<int>(n_params)) {
                if (!va_exp_done) {
                    va_exp_off = static_cast<u32>(exp_pool.size());
                    if (!va_raw.empty())
                        expand_stream(std::span<const token_t>(va_raw.data(), va_raw.size()), ctx, exp_pool, false);
                    va_exp_len  = static_cast<u32>(exp_pool.size()) - va_exp_off;
                    va_exp_done = true;
                }
                return std::span<const token_t>(exp_pool.data() + va_exp_off, va_exp_len);
            }

            std::size_t idx = static_cast<std::size_t>(pi);
            if (!bound_exp_done[idx]) {
                bound_exp_off[idx] = static_cast<u32>(exp_pool.size());
                std::span<const token_t> raw_sp = get_raw_arg(pi);
                if (!raw_sp.empty())
                    expand_stream(raw_sp, ctx, exp_pool, false);
                bound_exp_len[idx]  = static_cast<u32>(exp_pool.size()) - bound_exp_off[idx];
                bound_exp_done[idx] = 1u;
            }

            return std::span<const token_t>(exp_pool.data() + bound_exp_off[idx], bound_exp_len[idx]);
        };

        // Substitute body tokens (including #, ##, and C++20/C23 __VA_OPT__).
        auto subst_range = [&](auto&& self, std::span<const token_t> seq,
                               small_vec_t<token_t, 32>& dst) -> void {
            for (std::size_t i = 0; i < seq.size(); ++i) {
                const token_t& bt = seq[i];

                // C++20 / C23 __VA_OPT__(...)
                if (def.is_variadic && bt.kind == tok_kind_t::ident && bt.sym == sym_pp_va_opt
                    && i + 1u < seq.size() && seq[i + 1u].kind == tok_kind_t::l_paren) {
                    std::size_t j     = i + 2u;
                    u32         depth = 1u;
                    while (j < seq.size() && depth > 0) {
                        if (seq[j].kind == tok_kind_t::l_paren)
                            ++depth;
                        else if (seq[j].kind == tok_kind_t::r_paren)
                            --depth;
                        ++j;
                    }
                    std::span<const token_t> opt_body = seq.subspan(i + 2u, j - (i + 2u) - 1u);
                    const auto&              ve       = get_exp_arg(static_cast<int>(def.params.size()));
                    if (!ve.empty()) {
                        self(self, opt_body, dst);
                    } else {
                        dst.push_back(make_placemarker());
                    }
                    i = j - 1u;
                    continue;
                }

                // Stringification: # param
                if (bt.kind == tok_kind_t::hash && i + 1u < seq.size()
                    && seq[i + 1u].kind == tok_kind_t::ident) {
                    int pi = get_param_index(seq[i + 1u].sym);
                    if (pi >= 0) {
                        dst.push_back(stringify_tokens(get_raw_arg(pi), tok.offset,
                                                       static_cast<u8>(bt.flags & tf_space)));
                        ++i;
                        continue;
                    }
                }

                // GNU `, ## __VA_ARGS__` elision when variadic arg is empty.
                if (def.is_variadic && bt.kind == tok_kind_t::comma
                    && i + 2u < seq.size() && seq[i + 1u].kind == tok_kind_t::hash_hash
                    && seq[i + 2u].kind == tok_kind_t::ident && seq[i + 2u].sym == def.va_param) {
                    if (!va_raw.empty()) {
                        token_t c = bt;
                        c.offset  = tok.offset;
                        dst.push_back(c);
                        const auto& ve = get_exp_arg(static_cast<int>(def.params.size()));
                        for (token_t vt : ve)
                            dst.push_back(vt);
                    } else {
                        dst.push_back(make_placemarker());
                    }
                    i += 2u;
                    continue;
                }

                if (bt.kind == tok_kind_t::ident) {
                    int pi = get_param_index(bt.sym);
                    if (pi >= 0) {
                        bool adj_paste = (i > 0 && seq[i - 1u].kind == tok_kind_t::hash_hash)
                                      || (i + 1u < seq.size() && seq[i + 1u].kind == tok_kind_t::hash_hash);
                        const auto& arg = adj_paste ? get_raw_arg(pi) : get_exp_arg(pi);
                        if (arg.empty()) {
                            dst.push_back(make_placemarker());
                        } else {
                            std::size_t start_idx = dst.size();
                            for (token_t at : arg)
                                dst.push_back(at);
                            if (bt.has_space())
                                dst[start_idx].flags |= tf_space;
                            else
                                dst[start_idx].flags &= static_cast<u8>(~tf_space);
                        }
                        continue;
                    }
                }

                token_t copy = bt;
                copy.offset  = tok.offset;
                dst.push_back(copy);
            }
        };

        small_vec_t<token_t, 32> subst;
        subst.reserve(def.body.size() * 2u);
        subst_range(subst_range, def.body, subst);

        // Apply combined hide-set (inv_tok U close_tok U {def.name}) and leading flags.
        u32 hs = union_hide_set(tok.aux, close_tok.aux, def.name);
        if (!def.has_hash_hash) {
            bool first = true;
            for (std::size_t i = 0; i < subst.size(); ++i) {
                if (is_placemarker(subst[i]))
                    continue;
                subst[i].aux = hs;
                if (first) {
                    subst[i].flags = static_cast<u8>((subst[i].flags & ~(tf_bol | tf_space))
                                                     | (tok.flags & (tf_bol | tf_space)));
                    first = false;
                }
            }
            for (std::size_t i = subst.size(); i > 0u; --i) {
                if (!is_placemarker(subst[i - 1u]))
                    pending.push_back(subst[i - 1u]);
            }
            continue;
        }

        // Execute ## token pasting across the substituted sequence.
        small_vec_t<token_t, 32> pasted;
        pasted.reserve(subst.size());
        for (std::size_t i = 0; i < subst.size(); ++i) {
            if (subst[i].kind == tok_kind_t::hash_hash)
                continue;

            token_t cur = subst[i];
            while (i + 2u < subst.size() && subst[i + 1u].kind == tok_kind_t::hash_hash) {
                const token_t& rhs = subst[i + 2u];
                if (is_placemarker(cur)) {
                    cur = rhs;
                } else if (!is_placemarker(rhs)) {
                    cur = paste_tokens(cur, rhs, tok.offset);
                }
                i += 2u;
            }
            if (!is_placemarker(cur))
                pasted.push_back(cur);
        }

        for (std::size_t i = 0; i < pasted.size(); ++i) {
            pasted[i].aux = hs;
            if (i == 0) {
                pasted[i].flags = static_cast<u8>((pasted[i].flags & ~(tf_bol | tf_space))
                                                  | (tok.flags & (tf_bol | tf_space)));
            }
        }

        push_front(pasted);
    }
}

void preprocessor_t::eval_special_if_ops(std::span<const token_t> raw,
                                         const active_file_t&     ctx,
                                         std::vector<token_t>&    out) {
    auto emit_num = [&](u64 v, u32 off, u8 flags) {
        if (v <= 1u) {
            out.push_back(token_t{
                tok_kind_t::pp_number,
                flags,
                1u,
                off,
                v == 0u ? m_sym_zero : m_sym_one,
                0u,
                0,
            });
            return;
        }
        std::string s   = std::to_string(v);
        sym_id_t    sym = m_interner.intern(s);
        out.push_back(token_t{
            tok_kind_t::pp_number,
            flags,
            static_cast<u16>(s.size()),
            off,
            sym,
            0u,
            0,
        });
    };

    for (std::size_t i = 0; i < raw.size(); ++i) {
        const token_t& t = raw[i];
        if (t.kind != tok_kind_t::ident) {
            out.push_back(t);
            continue;
        }

        // defined X or defined(X)
        if (t.sym == sym_pp_defined) {
            sym_id_t target = sym_invalid;
            if (i + 1u < raw.size() && raw[i + 1u].kind == tok_kind_t::l_paren) {
                if (i + 2u < raw.size() && raw[i + 2u].kind == tok_kind_t::ident) {
                    target = raw[i + 2u].sym;
                    i += (i + 3u < raw.size() && raw[i + 3u].kind == tok_kind_t::r_paren) ? 3u : 2u;
                }
            } else if (i + 1u < raw.size() && raw[i + 1u].kind == tok_kind_t::ident) {
                target = raw[i + 1u].sym;
                ++i;
            }
            emit_num(target != sym_invalid && is_defined(target) ? 1u : 0u, t.offset,
                     static_cast<u8>(t.flags & tf_space));
            continue;
        }

        // __has_include(...) / __has_include_next(...) / __has_embed(...)
        if (t.sym == sym_pp_has_include || t.sym == sym_pp_has_include_next || t.sym == sym_pp_has_embed) {
            if (i + 1u < raw.size() && raw[i + 1u].kind == tok_kind_t::l_paren) {
                std::size_t j     = i + 2u;
                u32         depth = 1u;
                while (j < raw.size() && depth > 0) {
                    if (raw[j].kind == tok_kind_t::l_paren)
                        ++depth;
                    else if (raw[j].kind == tok_kind_t::r_paren)
                        --depth;
                    ++j;
                }
                std::span<const token_t> arg = raw.subspan(i + 2u, j - (i + 2u) - 1u);
                std::string              hname;
                bool                     angled = false;
                u64                      val    = 0;

                if (parse_include_target(arg, ctx, hname, angled)) {
                    resolved_header_t rh = resolve_header(hname, angled,
                                                          t.sym == sym_pp_has_include_next, ctx);
                    if (rh.found) {
                        if (t.sym == sym_pp_has_embed) {
                            std::error_code ec;
                            auto            sz = std::filesystem::file_size(rh.path, ec);
                            val                = (!ec && sz == 0) ? 2u : 1u;
                        } else {
                            val = 1u;
                        }
                    }
                }
                emit_num(val, t.offset, static_cast<u8>(t.flags & tf_space));
                i = j - 1u;
                continue;
            }
        }

        // __has_builtin / __has_attribute / __has_cpp_attribute / __has_feature / __has_extension
        if (t.sym == sym_pp_has_builtin || t.sym == sym_pp_has_attribute
            || t.sym == sym_pp_has_cpp_attribute || t.sym == sym_pp_has_feature
            || t.sym == sym_pp_has_extension) {
            if (i + 1u < raw.size() && raw[i + 1u].kind == tok_kind_t::l_paren) {
                std::size_t j     = i + 2u;
                u32         depth = 1u;
                while (j < raw.size() && depth > 0) {
                    if (raw[j].kind == tok_kind_t::l_paren)
                        ++depth;
                    else if (raw[j].kind == tok_kind_t::r_paren)
                        --depth;
                    ++j;
                }
                std::span<const token_t> arg = raw.subspan(i + 2u, j - (i + 2u) - 1u);
                u64                      val = 0u;
                // Extract last identifier (handles `gnu::always_inline` / `clang::...` too).
                std::string_view qname;
                for (const token_t& at : arg) {
                    if (at.kind == tok_kind_t::ident)
                        qname = m_interner.view(at.sym);
                }
                if (!qname.empty()) {
                    if (t.sym == sym_pp_has_builtin)
                        val = query_compiler_builtin(qname) ? 1u : 0u;
                    else if (t.sym == sym_pp_has_feature || t.sym == sym_pp_has_extension)
                        val = query_compiler_feature(qname) ? 1u : 0u;
                    else if (t.sym == sym_pp_has_attribute)
                        val = query_compiler_attribute(qname) ? 1u : 0u;
                    else if (t.sym == sym_pp_has_cpp_attribute)
                        val = query_cpp_attribute(qname);
                }
                emit_num(val, t.offset, static_cast<u8>(t.flags & tf_space));
                i = j - 1u;
                continue;
            }
        }

        out.push_back(t);
    }
}

bool preprocessor_t::eval_if_expr(std::span<const token_t> expr_toks, const active_file_t& ctx) {
    m_if_stage1.clear();
    eval_special_if_ops(expr_toks, ctx, m_if_stage1);

    bool needs_exp = false;
    for (const token_t& t : m_if_stage1) {
        if (t.kind == tok_kind_t::ident && is_maybe_macro(t.sym)) {
            needs_exp = true;
            break;
        }
    }

    std::span<const token_t> exp_view = m_if_stage1;
    if (needs_exp) {
        m_if_expanded.clear();
        expand_stream(m_if_stage1, ctx, m_if_expanded, true);
        exp_view = m_if_expanded;
    }

    // Second pass handles `defined` or `__has_*` produced by macro expansion.
    bool needs_special2 = false;
    if (needs_exp) {
        for (const token_t& t : exp_view) {
            if (t.kind == tok_kind_t::ident
                && (t.sym == sym_pp_defined || t.sym == sym_pp_has_include
                    || t.sym == sym_pp_has_include_next || t.sym == sym_pp_has_embed
                    || t.sym == sym_pp_has_builtin || t.sym == sym_pp_has_attribute
                    || t.sym == sym_pp_has_cpp_attribute || t.sym == sym_pp_has_feature
                    || t.sym == sym_pp_has_extension)) {
                needs_special2 = true;
                break;
            }
        }
    }

    std::span<const token_t> final_view = exp_view;
    if (needs_special2) {
        m_if_final.clear();
        eval_special_if_ops(exp_view, ctx, m_if_final);
        final_view = m_if_final;
    }

    if_expr_parser_t parser(final_view, m_interner, m_cfg.cpp_mode);

    return parser.evaluate();
}

bool preprocessor_t::parse_include_target(std::span<const token_t> args,
                                          const active_file_t&     ctx,
                                          std::string&             out_name,
                                          bool&                    out_angled) {
    if (args.empty())
        return false;

    auto extract_from = [&](std::span<const token_t> seq) -> bool {
        if (seq.empty())
            return false;

        if (seq[0].kind == tok_kind_t::str_lit) {
            std::string_view sp = m_interner.view(seq[0].sym);
            if (sp.size() >= 2u && sp.front() == '"' && sp.back() == '"') {
                out_name   = std::string(sp.substr(1u, sp.size() - 2u));
                out_angled = false;
                return true;
            }
            return false;
        }

        if (seq[0].kind == tok_kind_t::less) {
            std::string joined;
            for (std::size_t i = 1u; i < seq.size(); ++i) {
                if (seq[i].kind == tok_kind_t::greater) {
                    out_name   = std::move(joined);
                    out_angled = true;
                    return true;
                }
                if (i > 1u && seq[i].has_space())
                    joined.push_back(' ');
                joined.append(token_spelling(seq[i], m_interner));
            }
            return false;
        }

        return false;
    };

    if (extract_from(args))
        return true;

    // Computed include: macro-expand arguments and retry.
    std::vector<token_t> expanded;
    expand_stream(args, ctx, expanded, false);

    return extract_from(expanded);
}

preprocessor_t::resolved_header_t preprocessor_t::resolve_header(std::string_view     header_name,
                                                                 bool                 is_angled,
                                                                 bool                 is_next,
                                                                 const active_file_t& ctx) {
    resolved_header_t res;

    // Check pre-tokenized .xfi overlay image first for angle includes (not #include_next)
    // ONLY when preprocessor state is clean and dialect flags match; otherwise fall back to disk text parsing!
    bool image_has_header = false;
    token_image_file_t::header_slice_t img_slice{};
    if (!is_next && m_cfg.header_image != nullptr && m_cfg.header_image->is_open()) {
        img_slice        = m_cfg.header_image->find_header(header_name, m_interner);
        image_has_header = img_slice.found;
        bool dialect_ok  = (m_cfg.expected_image_flags == 0u)
                        || ((m_cfg.header_image->dialect_flags() & m_cfg.expected_image_flags) == m_cfg.expected_image_flags);
        if (image_has_header && !m_stdlib_state_dirty && dialect_ok) {
            res.found           = true;
            res.from_image      = true;
            res.image_name_sym  = img_slice.name_sym;
            res.image_guard_sym = img_slice.guard_sym;
            res.image_tokens    = img_slice.tokens;
            return res;
        }
    }

    // Disk resolution cache keyed by (is_angled, is_next, ctx.search_idx, quote_dir/image_name, header_name).
    std::string cache_key;
    cache_key.reserve(header_name.size() + 32u);
    cache_key.push_back(is_angled ? 'A' : 'Q');
    cache_key.push_back(is_next ? 'N' : 'F');
    cache_key.push_back('|');
    if (is_next) {
        if (ctx.from_image)
            cache_key.append(ctx.image_header_name);
        else
            cache_key.append(std::to_string(ctx.search_idx));
    } else if (!is_angled) {
        cache_key.append(ctx.dir);
    }
    cache_key.push_back('|');
    cache_key.append(header_name);

    auto resolve_disk_uncached = [&]() -> disk_resolve_entry_t {
        disk_resolve_entry_t d;
        std::filesystem::path req(header_name);
        if (req.is_absolute()) {
            if (file_exists_regular(req)) {
                d.found = true;
                d.path  = normalize_path(req);
                d.dir   = parent_dir(d.path);
            }
            return d;
        }

        if (!is_angled && !is_next && !ctx.dir.empty()) {
            std::filesystem::path cand = std::filesystem::path(ctx.dir) / req;
            if (file_exists_regular(cand)) {
                d.found      = true;
                d.path       = normalize_path(cand);
                d.dir        = parent_dir(d.path);
                d.search_idx = -1;
                return d;
            }
        }

        int start_idx = is_next ? (ctx.search_idx + 1) : 0;
        if (is_next && ctx.from_image && !ctx.image_header_name.empty()) {
            int found_idx = static_cast<int>(m_cfg.include_dirs.size());
            std::filesystem::path ih(ctx.image_header_name);
            for (std::size_t si = 0; si < m_cfg.system_dirs.size(); ++si) {
                if (file_exists_regular(std::filesystem::path(m_cfg.system_dirs[si]) / ih)) {
                    found_idx = static_cast<int>(m_cfg.include_dirs.size() + si);
                    break;
                }
            }
            start_idx = found_idx + 1;
        }
        int idx = 0;

        auto try_dir = [&](const std::string& dir_s) -> bool {
            int cur_idx = idx++;
            if (cur_idx < start_idx)
                return false;

            std::filesystem::path cand = std::filesystem::path(dir_s) / req;
            if (file_exists_regular(cand)) {
                d.found      = true;
                d.path       = normalize_path(cand);
                d.dir        = parent_dir(d.path);
                d.search_idx = cur_idx;
                return true;
            }

            return false;
        };

        for (const std::string& dir_s : m_cfg.include_dirs) {
            if (try_dir(dir_s))
                return d;
        }
        for (const std::string& dir_s : m_cfg.system_dirs) {
            if (try_dir(dir_s))
                return d;
        }

        return d;
    };

    auto cit = m_disk_resolve_cache.find(cache_key);
    disk_resolve_entry_t disk_res;
    if (cit != m_disk_resolve_cache.end()) {
        disk_res = cit->second;
#ifdef XF_VERIFY_MEMO
        disk_resolve_entry_t fresh = resolve_disk_uncached();
        assert(fresh.found == disk_res.found && fresh.path == disk_res.path
               && fresh.search_idx == disk_res.search_idx
               && "XF_VERIFY_MEMO: disk header resolution cache mismatch");
#endif
    } else {
        bool shared_hit = false;
        if (m_cfg.shared_cache != nullptr && m_cfg.shared_cache->enable_disk_cache) {
            std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
            auto sit = m_cfg.shared_cache->disk_resolve.find(cache_key);
            if (sit != m_cfg.shared_cache->disk_resolve.end()) {
                disk_res.found      = sit->second.found;
                disk_res.path       = sit->second.path;
                disk_res.dir        = sit->second.dir;
                disk_res.search_idx = sit->second.search_idx;
                shared_hit          = true;
            }
        }
        if (shared_hit) {
#ifdef XF_VERIFY_MEMO
            disk_resolve_entry_t fresh = resolve_disk_uncached();
            assert(fresh.found == disk_res.found && fresh.path == disk_res.path
                   && fresh.search_idx == disk_res.search_idx
                   && "XF_VERIFY_MEMO: shared disk header resolution cache mismatch");
#endif
        } else {
            disk_res = resolve_disk_uncached();
            if (m_cfg.shared_cache != nullptr && m_cfg.shared_cache->enable_disk_cache) {
                std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
                m_cfg.shared_cache->disk_resolve.emplace(
                    cache_key, shared_pp_cache_t::disk_resolve_t{disk_res.found, disk_res.path,
                                                                 disk_res.dir, disk_res.search_idx});
            }
        }
        m_disk_resolve_cache.emplace(std::move(cache_key), disk_res);
    }

    if (disk_res.found) {
        res.found      = true;
        res.path       = std::move(disk_res.path);
        res.dir        = std::move(disk_res.dir);
        res.search_idx = disk_res.search_idx;
        if (image_has_header && res.search_idx >= static_cast<int>(m_cfg.include_dirs.size()))
            ++m_image_fallbacks;
        return res;
    }

    // Virtual-only header present in .xfi image but not on disk: still serve from image.
    if (image_has_header) {
        res.found           = true;
        res.from_image      = true;
        res.image_name_sym  = img_slice.name_sym;
        res.image_guard_sym = img_slice.guard_sym;
        res.image_tokens    = img_slice.tokens;
        return res;
    }

    return res;
}

void preprocessor_t::record_prefix_step(u64 step_hash, std::size_t out_size) {
    if (!m_clean_prefix_ok || m_stdlib_state_dirty || m_include_depth >= 63u)
        return;
    u64 enclosing_mask = (u64{1} << (m_include_depth + 1u)) - 1u;
    if ((m_emitted_depth_mask & enclosing_mask) != 0u)
        return;
    m_prefix_chain_hash = hash_u64(m_prefix_chain_hash ^ step_hash);
    if (out_size >= 20000u && (m_prefix_cands.empty() || out_size >= m_prefix_cands.back().end_tok + 4000u)) {
        u64 kh = hash_u64(m_prefix_chain_hash ^ (static_cast<u64>(out_size) * 0x9e3779b97f4a7c15ULL));
        m_prefix_cands.push_back(shared_pp_cache_t::prefix_cand_t{out_size, kh, m_prefix_chain_hash});
        if (m_recording_replay && m_rec_replay != nullptr && out_size >= m_rec_out_before) {
            m_rec_replay->rel_prefix_cands.push_back(
                shared_pp_cache_t::prefix_cand_t{out_size - m_rec_out_before, kh, m_prefix_chain_hash});
        }
    }
}

void preprocessor_t::handle_include(std::span<const token_t> args,
                                    bool                     is_next,
                                    const active_file_t&     ctx,
                                    std::vector<token_t>&    out) {
    std::string hname;
    bool        angled = false;
    u32         err_off = args.empty() ? 0u : args[0].offset;

    if (!parse_include_target(args, ctx, hname, angled)) {
        m_diag.error(span_t{err_off, err_off + 1u}, "expected \"FILENAME\" or <FILENAME> in #include");
        return;
    }

    if (m_include_depth >= 200u) {
        m_diag.fatal(span_t{err_off, err_off + 1u}, "#include nested too deeply");
        return;
    }

    // Built-in clean-room AArch64 <arm_neon.h> (self-contained, independent of host Clang resource headers).
    if (angled && !is_next && hname == "arm_neon.h") {
        sym_id_t neon_sym = m_interner.find("__ARM_NEON");
        if (neon_sym != sym_invalid && is_defined(neon_sym)) {
            static constexpr std::string_view k_vpath = "<builtin>/arm_neon.h";
            if (m_pragma_once.contains(std::string(k_vpath))) {
                ++m_guard_skips;
                return;
            }
            m_pragma_once.insert(std::string(k_vpath));
            file_id_t     vfid = m_sm.add_buffer(std::string(k_vpath), std::string(k_builtin_arm_neon_h));
            lex_options_t lopts;
            lopts.link_brackets = false;
            lopts.emit_eof      = false;
            lopts.cpp_mode      = m_cfg.cpp_mode;
            lex_result_t  lex   = lex_buffer(m_sm.content(vfid), m_sm.base_offset(vfid), m_interner, &m_diag, lopts);
            active_file_t child;
            child.file_id        = vfid;
            child.canonical_path = std::string(k_vpath);
            bool prev_sys        = m_in_system_header;
            m_in_system_header   = true;
            ++m_include_depth;
            process_token_stream(lex.tokens, child, out);
            --m_include_depth;
            clear_child_emitted_depth();
            m_in_system_header = prev_sys;
            if (!prev_sys)
                record_prefix_step(hash_str(k_vpath) ^ 0x9e3779b97f4a7c15ULL, out.size());
            return;
        }
    }

    resolved_header_t rh = resolve_header(hname, angled, is_next, ctx);
    if (!rh.found) {
        m_diag.error(span_t{err_off, err_off + 1u},
                     "'" + hname + "' file not found");
        return;
    }

    if (rh.from_image) {
        if (is_image_pragma_once(rh.image_name_sym)) {
            ++m_guard_skips;
            return;
        }
#ifdef XF_VERIFY_MEMO
        assert(detect_include_guard(rh.image_tokens) == rh.image_guard_sym
               && "XF_VERIFY_MEMO: precomputed .xfi guard_sym mismatch");
#endif
        if (rh.image_guard_sym != sym_invalid && is_defined(rh.image_guard_sym)) {
            ++m_guard_skips;
            return;
        }
        const u64 img_step_hash = hash_str(hname) ^ 0x517cc1b727220a95ULL;

        // Stage E1: clean-prefix .xfi stdlib header replay cache (outermost system include boundary).
        if (!m_in_system_header && !m_recording_replay && m_clean_prefix_ok && !m_stdlib_state_dirty
            && m_cfg.shared_cache != nullptr && rh.image_name_sym != sym_invalid) {
            u64 rkey = hash_u64(m_clean_state_hash ^ (static_cast<u64>(rh.image_name_sym) * 0x9e3779b97f4a7c15ULL));
            std::shared_ptr<const shared_pp_cache_t::xfi_replay_t> cached;
            shared_pp_cache_t::lazy_replay_entry_t                 lazy_ent{};
            bool                                                   has_lazy = false;
            {
                std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
                auto rit = m_cfg.shared_cache->xfi_replays.find(rkey);
                if (rit != m_cfg.shared_cache->xfi_replays.end()
                    && rit->second->state_hash == m_clean_state_hash
                    && rit->second->header_sym == rh.image_name_sym) {
                    cached = rit->second;
                } else if (!m_cfg.shared_cache->lazy_xfi_replays.empty()) {
                    auto lit = m_cfg.shared_cache->lazy_xfi_replays.find(rkey);
                    if (lit != m_cfg.shared_cache->lazy_xfi_replays.end()
                        && lit->second.state_hash == m_clean_state_hash
                        && lit->second.header_sym == rh.image_name_sym) {
                        lazy_ent = lit->second;
                        has_lazy = true;
                    }
                }
            }
            if (cached == nullptr && has_lazy) {
                auto decoded = decode_one_pp_replay(lazy_ent);
                if (decoded != nullptr) {
                    std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
                    auto [it, ins] = m_cfg.shared_cache->xfi_replays.emplace(rkey, std::move(decoded));
                    m_cfg.shared_cache->lazy_xfi_replays.erase(rkey);
                    cached = it->second;
                }
            }
            if (cached != nullptr) {
                m_cfg.shared_cache->xfi_replay_hits.fetch_add(1u, std::memory_order_relaxed);
                const std::span<const token_t> ctoks    = cached->token_span();
                u32                            base_lim = cached->base_lim;
                std::vector<sym_id_t> sym_remap(cached->extra_syms.size(), sym_invalid);
                for (std::size_t k = 0u; k < cached->extra_syms.size(); ++k)
                    sym_remap[k] = m_interner.intern(cached->extra_syms[k]);
                auto map_sym = [&](sym_id_t s) noexcept -> sym_id_t {
                    if (s == sym_invalid || s <= base_lim)
                        return s;
                    return sym_remap[static_cast<std::size_t>(s - base_lim - 1u)];
                };
#ifdef XF_VERIFY_MEMO
                std::size_t out_before = out.size();
                ++m_image_hits;
                active_file_t child;
                child.from_image        = true;
                child.image_name_sym    = rh.image_name_sym;
                child.image_header_name = std::move(hname);
                m_in_system_header      = true;
                ++m_include_depth;
                process_token_stream(rh.image_tokens, child, out);
                --m_include_depth;
                clear_child_emitted_depth();
                m_in_system_header = false;
                assert(out.size() - out_before == ctoks.size()
                       && "XF_VERIFY_MEMO: .xfi replay token count mismatch");
                for (std::size_t k = 0u; k < ctoks.size(); ++k) {
                    const token_t& a = out[out_before + k];
                    const token_t& b = ctoks[k];
                    assert(a.kind == b.kind && a.flags == b.flags && a.len == b.len
                           && a.sym == map_sym(b.sym)
                           && "XF_VERIFY_MEMO: .xfi replay token content mismatch");
                }
                m_clean_state_hash = hash_u64(
                    m_clean_state_hash ^ (static_cast<u64>(rh.image_name_sym) + 0x517cc1b727220a95ULL));
                record_prefix_step(img_step_hash, out.size());
                if (m_include_depth == 0u && !m_root_emitted_tok && m_clean_prefix_ok && !m_stdlib_state_dirty && !out.empty()) {
                    if (m_first_include_end_tok == 0u) {
                        m_first_include_end_tok = out.size();
                        m_first_include_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x9e3779b97f4a7c15ULL));
                    }
                    m_all_includes_end_tok = out.size();
                    m_all_includes_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x517cc1b727220a95ULL));
                }
                return;
#else
                std::size_t old_sz = out.size();
                out.insert(out.end(), ctoks.begin(), ctoks.end());
                if (!sym_remap.empty()) {
                    for (std::size_t k = old_sz; k < out.size(); ++k) {
                        if (out[k].sym > base_lim)
                            out[k].sym = map_sym(out[k].sym);
                    }
                }
                for (const auto& md : cached->macros) {
                    if (md.is_undef) {
                        unregister_macro(map_sym(md.name));
                    } else if (sym_remap.empty()) {
                        register_macro(md.def);
                    } else {
                        macro_def_t def = md.def;
                        def.name        = map_sym(def.name);
                        def.va_param    = map_sym(def.va_param);
                        for (sym_id_t& p : def.params)
                            p = map_sym(p);
                        for (token_t& t : def.body)
                            t.sym = map_sym(t.sym);
                        register_macro(std::move(def));
                    }
                }
                for (sym_id_t ps : cached->pragma_once) {
                    sym_id_t ms = map_sym(ps);
                    if (ms >= m_image_pragma_once.size())
                        m_image_pragma_once.resize(ms + 1u, 0u);
                    m_image_pragma_once[ms] = 1u;
                }
                for (const std::string& pp_path : cached->pragma_once_paths)
                    m_pragma_once.insert(pp_path);
                m_image_hits  += cached->image_hits;
                m_guard_skips += cached->guard_skips;
                m_clean_state_hash = hash_u64(
                    m_clean_state_hash ^ (static_cast<u64>(rh.image_name_sym) + 0x517cc1b727220a95ULL));
                record_prefix_step(img_step_hash, out.size());
                if (m_include_depth == 0u && !m_root_emitted_tok && m_clean_prefix_ok && !m_stdlib_state_dirty && !out.empty()) {
                    if (m_first_include_end_tok == 0u) {
                        m_first_include_end_tok = out.size();
                        m_first_include_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x9e3779b97f4a7c15ULL));
                    }
                    m_all_includes_end_tok = out.size();
                    m_all_includes_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x517cc1b727220a95ULL));
                }
                return;
#endif
            }

            // Cache miss: only record tokens + macro/pragma_once deltas when reusable by another TU/client.
            m_cfg.shared_cache->xfi_replay_misses.fetch_add(1u, std::memory_order_relaxed);
            const u64   next_chain   = hash_u64(m_prefix_chain_hash ^ img_step_hash);
            const bool  want_record  = m_cfg.shared_cache->enable_xfi_record
                                    && m_cfg.shared_cache->should_record_chain(next_chain);
            std::size_t out_before   = out.size();
            u64         hits_before  = m_image_hits;
            u64         skips_before = m_guard_skips;
            u64         state_before = m_clean_state_hash;
            if (want_record) {
                m_rec_replay             = std::make_shared<shared_pp_cache_t::xfi_replay_t>();
                m_rec_replay->state_hash = state_before;
                m_rec_replay->header_sym = rh.image_name_sym;
                m_rec_replay->base_lim   = m_interner.base_size();
                m_recording_replay       = true;
                m_replay_tainted         = false;
                m_replay_fatal           = false;
            }

            ++m_image_hits;
            active_file_t child;
            child.from_image        = true;
            child.image_name_sym    = rh.image_name_sym;
            child.image_header_name = std::move(hname);

            m_in_system_header = true;
            ++m_include_depth;
            process_token_stream(rh.image_tokens, child, out);
            --m_include_depth;
            clear_child_emitted_depth();
            m_in_system_header = false;
            if (want_record) {
                m_recording_replay = false;
                if (m_diag.has_errors() || m_stdlib_state_dirty || m_replay_fatal) {
                    m_replay_tainted  = true;
                    m_clean_prefix_ok = false;
                }
                if (!m_replay_tainted) {
                    u32                                    base_lim = m_rec_replay->base_lim;
                    std::unordered_map<sym_id_t, sym_id_t> local_to_canon;
                    auto canon_sym = [&](sym_id_t s) -> sym_id_t {
                        if (s == sym_invalid || s <= base_lim)
                            return s;
                        auto it = local_to_canon.find(s);
                        if (it != local_to_canon.end())
                            return it->second;
                        sym_id_t ns = static_cast<sym_id_t>(base_lim + 1u + m_rec_replay->extra_syms.size());
                        m_rec_replay->extra_syms.emplace_back(m_interner.view(s));
                        local_to_canon.emplace(s, ns);
                        return ns;
                    };
                    m_rec_replay->tokens.assign(out.begin() + static_cast<std::ptrdiff_t>(out_before), out.end());
                    for (token_t& t : m_rec_replay->tokens) {
                        t.aux    = 0u;
                        t.offset = 0u;
                        if (t.sym > base_lim)
                            t.sym = canon_sym(t.sym);
                    }
                    for (auto& md : m_rec_replay->macros) {
                        md.name = canon_sym(md.name);
                        if (!md.is_undef) {
                            md.def.name     = md.name;
                            md.def.va_param = canon_sym(md.def.va_param);
                            for (sym_id_t& p : md.def.params)
                                p = canon_sym(p);
                            for (token_t& t : md.def.body) {
                                t.offset = 0u;
                                if (t.sym > base_lim)
                                    t.sym = canon_sym(t.sym);
                            }
                        }
                    }
                    for (sym_id_t& ps : m_rec_replay->pragma_once)
                        ps = canon_sym(ps);
                    m_rec_replay->image_hits  = m_image_hits - hits_before;
                    m_rec_replay->guard_skips = m_guard_skips - skips_before;
                    std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
                    m_cfg.shared_cache->xfi_replays.emplace(rkey, m_rec_replay);
                }
                m_rec_replay.reset();
            } else if (m_diag.has_errors() || m_stdlib_state_dirty || m_replay_fatal) {
                m_clean_prefix_ok = false;
            }
            if (m_clean_prefix_ok) {
                m_clean_state_hash = hash_u64(
                    state_before ^ (static_cast<u64>(rh.image_name_sym) + 0x517cc1b727220a95ULL));
                record_prefix_step(img_step_hash, out.size());
                if (m_include_depth == 0u && !m_root_emitted_tok && !m_stdlib_state_dirty && !out.empty()) {
                    if (m_first_include_end_tok == 0u) {
                        m_first_include_end_tok = out.size();
                        m_first_include_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x9e3779b97f4a7c15ULL));
                    }
                    m_all_includes_end_tok = out.size();
                    m_all_includes_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x517cc1b727220a95ULL));
                }
            }
            return;
        }

        ++m_image_hits;
        active_file_t child;
        child.from_image        = true;
        child.image_name_sym    = rh.image_name_sym;
        child.image_header_name = std::move(hname);

        bool prev_sys      = m_in_system_header;
        m_in_system_header = true;
        ++m_include_depth;
        process_token_stream(rh.image_tokens, child, out);
        --m_include_depth;
        clear_child_emitted_depth();
        m_in_system_header = prev_sys;
        if (!prev_sys)
            record_prefix_step(img_step_hash, out.size());
        return;
    }

    if (m_recording_replay && (m_cfg.shared_cache == nullptr || !m_cfg.shared_cache->enable_disk_cache))
        m_replay_tainted = true;

    if (m_pragma_once.contains(rh.path)) {
        ++m_guard_skips;
        return;
    }

    // Stage E2: clean-prefix outermost disk-header replay cache in batch/daemon mode
    // (shares full expanded token streams + macro/pragma_once deltas for shared headers like
    // `native_common.hh`, `ir.hh`, `sema.hh`, `parser.hh`, `lower_impl.hh`).
    if (m_include_depth == 0u && !m_in_system_header && m_clean_prefix_ok && !m_stdlib_state_dirty
        && !m_recording_replay && m_cfg.shared_cache != nullptr
        && m_cfg.shared_cache->enable_disk_cache && m_cfg.header_image != nullptr) {
        u64 rkey = hash_u64(m_clean_state_hash ^ hash_str(rh.path) ^ 0x6a09e667f3bcc908ULL);
        std::shared_ptr<const shared_pp_cache_t::xfi_replay_t> cached;
        {
            std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
            auto rit = m_cfg.shared_cache->disk_replays.find(rkey);
            if (rit != m_cfg.shared_cache->disk_replays.end()
                && rit->second->state_hash == m_clean_state_hash
                && rit->second->disk_path == rh.path) {
                cached = rit->second;
            }
        }
        if (cached != nullptr) {
            m_cfg.shared_cache->disk_replay_hits.fetch_add(1u, std::memory_order_relaxed);
            u32                   base_lim = cached->base_lim;
            std::vector<sym_id_t> sym_remap(cached->extra_syms.size(), sym_invalid);
            for (std::size_t k = 0u; k < cached->extra_syms.size(); ++k)
                sym_remap[k] = m_interner.intern(cached->extra_syms[k]);
            auto map_sym = [&](sym_id_t s) noexcept -> sym_id_t {
                if (s == sym_invalid || s <= base_lim)
                    return s;
                return sym_remap[static_cast<std::size_t>(s - base_lim - 1u)];
            };
#ifdef XF_VERIFY_MEMO
            std::size_t out_before = out.size();
            file_id_t   vfid       = file_invalid;
            {
                auto loaded = m_sm.load_file(rh.path);
                if (!loaded.has_value()) {
                    m_diag.error(span_t{err_off, err_off + 1u}, loaded.error());
                    return;
                }
                vfid = *loaded;
            }
            lex_options_t vlopts;
            vlopts.link_brackets = false;
            vlopts.emit_eof      = false;
            vlopts.cpp_mode      = m_cfg.cpp_mode;
            lex_result_t vlex    = lex_buffer(m_sm.content(vfid), m_sm.base_offset(vfid), m_interner, &m_diag, vlopts);
            active_file_t vchild;
            vchild.file_id        = vfid;
            vchild.canonical_path = rh.path;
            vchild.dir            = rh.dir;
            vchild.search_idx     = rh.search_idx;
            bool v_sys            = (rh.search_idx >= static_cast<int>(m_cfg.include_dirs.size()));
            bool v_prev_sys       = m_in_system_header;
            if (v_sys)
                m_in_system_header = true;
            ++m_include_depth;
            process_token_stream(vlex.tokens.span(), vchild, out);
            --m_include_depth;
            clear_child_emitted_depth();
            m_in_system_header = v_prev_sys;
            assert(out.size() - out_before == cached->tokens.size()
                   && "XF_VERIFY_MEMO: disk header replay token count mismatch");
            for (std::size_t k = 0u; k < cached->tokens.size(); ++k) {
                const token_t& a = out[out_before + k];
                const token_t& b = cached->tokens[k];
                assert(a.kind == b.kind && a.flags == b.flags && a.len == b.len
                       && a.sym == map_sym(b.sym)
                       && "XF_VERIFY_MEMO: disk header replay token content mismatch");
            }
            m_clean_state_hash = cached->end_state_hash;
            if (!v_sys)
                record_prefix_step(hash_str(rh.path) ^ 0xbb67ae8584caa73bULL, out.size());
            else if (!v_prev_sys)
                record_prefix_step(hash_str(hname) ^ 0x517cc1b727220a95ULL, out.size());
            if (m_include_depth == 0u && !m_root_emitted_tok && m_clean_prefix_ok && !m_stdlib_state_dirty && !out.empty()) {
                if (m_first_include_end_tok == 0u) {
                    m_first_include_end_tok = out.size();
                    m_first_include_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x9e3779b97f4a7c15ULL));
                }
                m_all_includes_end_tok = out.size();
                m_all_includes_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x517cc1b727220a95ULL));
            }
            return;
#else
            std::size_t old_sz = out.size();
            out.insert(out.end(), cached->tokens.begin(), cached->tokens.end());
            if (!sym_remap.empty()) {
                for (std::size_t k = old_sz; k < out.size(); ++k) {
                    if (out[k].sym > base_lim)
                        out[k].sym = map_sym(out[k].sym);
                }
            }
            for (const auto& md : cached->macros) {
                if (md.is_undef) {
                    unregister_macro(map_sym(md.name));
                } else if (sym_remap.empty()) {
                    register_macro(md.def);
                } else {
                    macro_def_t def = md.def;
                    def.name        = map_sym(def.name);
                    def.va_param    = map_sym(def.va_param);
                    for (sym_id_t& p : def.params)
                        p = map_sym(p);
                    for (token_t& t : def.body)
                        t.sym = map_sym(t.sym);
                    register_macro(std::move(def));
                }
            }
            for (sym_id_t ps : cached->pragma_once) {
                sym_id_t ms = map_sym(ps);
                if (ms >= m_image_pragma_once.size())
                    m_image_pragma_once.resize(ms + 1u, 0u);
                m_image_pragma_once[ms] = 1u;
            }
            for (const std::string& pp_path : cached->pragma_once_paths)
                m_pragma_once.insert(pp_path);
            m_image_hits  += cached->image_hits;
            m_guard_skips += cached->guard_skips;
            if (m_in_pure_stdlib_prefix && cached->emitted_non_sys) {
                m_in_pure_stdlib_prefix = false;
                m_stdlib_prefix_end_tok = old_sz + cached->stdlib_end_rel;
                m_stdlib_prefix_hash    = cached->stdlib_state_hash;
            }
            m_clean_state_hash = cached->end_state_hash;
            if (m_clean_prefix_ok && !m_stdlib_state_dirty && m_include_depth < 63u
                && (m_emitted_depth_mask & ((u64{1} << (m_include_depth + 1u)) - 1u)) == 0u) {
                for (const auto& rc : cached->rel_prefix_cands) {
                    std::size_t abs_end = old_sz + rc.end_tok;
                    if (abs_end >= 20000u && (m_prefix_cands.empty() || abs_end >= m_prefix_cands.back().end_tok + 4000u)) {
                        u64 kh = hash_u64(rc.chain_hash ^ (static_cast<u64>(abs_end) * 0x9e3779b97f4a7c15ULL));
                        m_prefix_cands.push_back(shared_pp_cache_t::prefix_cand_t{abs_end, kh, rc.chain_hash});
                    }
                }
                m_prefix_chain_hash = cached->end_prefix_chain_hash;
            }
            if (m_include_depth == 0u && !m_root_emitted_tok && m_clean_prefix_ok && !m_stdlib_state_dirty && !out.empty()) {
                if (m_first_include_end_tok == 0u) {
                    m_first_include_end_tok = out.size();
                    m_first_include_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x9e3779b97f4a7c15ULL));
                }
                m_all_includes_end_tok = out.size();
                m_all_includes_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x517cc1b727220a95ULL));
            }
            return;
#endif
        }

        // Cache miss: only record full expansion of this outermost disk header when shared by >= 2 TUs (or daemon).
        m_cfg.shared_cache->disk_replay_misses.fetch_add(1u, std::memory_order_relaxed);
        const bool  want_disk_record = m_cfg.shared_cache->should_record_top_disk(rh.path);
        std::size_t out_before       = out.size();
        u64         hits_before      = m_image_hits;
        u64         skips_before     = m_guard_skips;
        u64         state_before     = m_clean_state_hash;
        if (want_disk_record) {
            m_rec_replay             = std::make_shared<shared_pp_cache_t::xfi_replay_t>();
            m_rec_replay->state_hash = state_before;
            m_rec_replay->disk_path  = rh.path;
            m_rec_replay->base_lim   = m_interner.base_size();
            m_rec_out_before         = out_before;
            m_recording_replay       = true;
            m_replay_tainted         = false;
            m_replay_fatal           = false;
        }

        file_id_t rfid = file_invalid;
        {
            std::shared_ptr<const std::string> cached_txt;
            {
                std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
                auto fit = m_cfg.shared_cache->file_texts.find(rh.path);
                if (fit != m_cfg.shared_cache->file_texts.end())
                    cached_txt = fit->second;
            }
            if (cached_txt != nullptr) {
                rfid = m_sm.add_buffer(rh.path, *cached_txt);
            } else {
                auto loaded = m_sm.load_file(rh.path);
                if (!loaded.has_value()) {
                    m_recording_replay = false;
                    m_rec_replay.reset();
                    m_diag.error(span_t{err_off, err_off + 1u}, loaded.error());
                    return;
                }
                rfid = *loaded;
                auto txt = std::make_shared<std::string>(m_sm.content(rfid));
                std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
                m_cfg.shared_cache->file_texts.emplace(rh.path, std::move(txt));
            }
        }
        lex_options_t rlopts;
        rlopts.link_brackets = false;
        rlopts.emit_eof      = false;
        rlopts.cpp_mode      = m_cfg.cpp_mode;
        lex_result_t rlex    = lex_buffer(m_sm.content(rfid), m_sm.base_offset(rfid), m_interner, &m_diag, rlopts);
        cached_file_t rcf;
        rcf.file_id        = rfid;
        rcf.has_directives = rlex.has_directives;
        rcf.guard_sym      = detect_include_guard(rlex.tokens);
        rcf.tokens         = std::move(rlex.tokens);
        auto [rins_it, _]  = m_file_cache.emplace(rh.path, std::move(rcf));

        active_file_t rchild;
        rchild.file_id        = rfid;
        rchild.canonical_path = rh.path;
        rchild.dir            = rh.dir;
        rchild.search_idx     = rh.search_idx;
        bool is_sys_disk      = (rh.search_idx >= static_cast<int>(m_cfg.include_dirs.size()));
        bool prev_sys         = m_in_system_header;
        if (is_sys_disk)
            m_in_system_header = true;
        ++m_include_depth;
        process_token_stream(rins_it->second.tokens, rchild, out);
        --m_include_depth;
        clear_child_emitted_depth();
        m_in_system_header = prev_sys;

        if (m_diag.has_errors() || m_stdlib_state_dirty || m_replay_fatal || !m_clean_prefix_ok) {
            m_replay_tainted  = true;
            m_clean_prefix_ok = false;
        }
        if (m_clean_prefix_ok) {
            m_clean_state_hash = hash_u64(
                m_clean_state_hash ^ hash_str(rh.path) ^ 0xbb67ae8584caa73bULL);
            if (!is_sys_disk)
                record_prefix_step(hash_str(rh.path) ^ 0xbb67ae8584caa73bULL, out.size());
            else if (!prev_sys)
                record_prefix_step(hash_str(hname) ^ 0x517cc1b727220a95ULL, out.size());
            if (m_include_depth == 0u && !m_root_emitted_tok && !m_stdlib_state_dirty && !out.empty()) {
                if (m_first_include_end_tok == 0u) {
                    m_first_include_end_tok = out.size();
                    m_first_include_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x9e3779b97f4a7c15ULL));
                }
                m_all_includes_end_tok = out.size();
                m_all_includes_hash    = hash_u64(m_clean_state_hash ^ (static_cast<u64>(out.size()) * 0x517cc1b727220a95ULL));
            }
        }
        m_recording_replay = false;
        if (want_disk_record && !m_replay_tainted && m_rec_replay != nullptr
            && m_cfg.shared_cache->should_record_chain(m_prefix_chain_hash)) {
            u32                                    base_lim = m_rec_replay->base_lim;
            std::unordered_map<sym_id_t, sym_id_t> local_to_canon;
            auto canon_sym = [&](sym_id_t s) -> sym_id_t {
                if (s == sym_invalid || s <= base_lim)
                    return s;
                auto cit = local_to_canon.find(s);
                if (cit != local_to_canon.end())
                    return cit->second;
                sym_id_t ns = static_cast<sym_id_t>(base_lim + 1u + m_rec_replay->extra_syms.size());
                m_rec_replay->extra_syms.emplace_back(m_interner.view(s));
                local_to_canon.emplace(s, ns);
                return ns;
            };
            m_rec_replay->tokens.assign(out.begin() + static_cast<std::ptrdiff_t>(out_before), out.end());
            for (token_t& t : m_rec_replay->tokens) {
                t.aux    = 0u;
                t.offset = 0u;
                if (t.sym > base_lim)
                    t.sym = canon_sym(t.sym);
            }
            for (auto& md : m_rec_replay->macros) {
                md.name = canon_sym(md.name);
                if (!md.is_undef) {
                    md.def.name     = md.name;
                    md.def.va_param = canon_sym(md.def.va_param);
                    for (sym_id_t& p : md.def.params)
                        p = canon_sym(p);
                    for (token_t& t : md.def.body) {
                        t.offset = 0u;
                        if (t.sym > base_lim)
                            t.sym = canon_sym(t.sym);
                    }
                }
            }
            for (sym_id_t& ps : m_rec_replay->pragma_once)
                ps = canon_sym(ps);
            m_rec_replay->image_hits            = m_image_hits - hits_before;
            m_rec_replay->guard_skips           = m_guard_skips - skips_before;
            m_rec_replay->end_state_hash        = m_clean_state_hash;
            m_rec_replay->end_prefix_chain_hash = m_prefix_chain_hash;
            std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
            m_cfg.shared_cache->disk_replays.emplace(rkey, m_rec_replay);
        }
        m_rec_replay.reset();
        return;
    }

    auto it = m_file_cache.find(rh.path);
    if (it != m_file_cache.end()) {
        const cached_file_t& cf = it->second;
        if (cf.pragma_once || (cf.guard_sym != sym_invalid && is_defined(cf.guard_sym))) {
            ++m_guard_skips;
            return;
        }
        ++m_cache_hits;

        active_file_t child;
        child.file_id        = cf.file_id;
        child.canonical_path = rh.path;
        child.dir            = rh.dir;
        child.search_idx     = rh.search_idx;

        ++m_include_depth;
        process_token_stream(cf.tokens, child, out);
        --m_include_depth;
        clear_child_emitted_depth();
        if (rh.search_idx < static_cast<int>(m_cfg.include_dirs.size()))
            record_prefix_step(hash_str(rh.path) ^ 0xbb67ae8584caa73bULL, out.size());
        else if (!m_in_system_header)
            record_prefix_step(hash_str(hname) ^ 0x517cc1b727220a95ULL, out.size());
        return;
    }

    file_id_t fid = file_invalid;
    if (m_cfg.shared_cache != nullptr && m_cfg.shared_cache->enable_disk_cache) {
        std::shared_ptr<const std::string> cached_txt;
        {
            std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
            auto fit = m_cfg.shared_cache->file_texts.find(rh.path);
            if (fit != m_cfg.shared_cache->file_texts.end())
                cached_txt = fit->second;
        }
        if (cached_txt != nullptr) {
            fid = m_sm.add_buffer(rh.path, *cached_txt);
        } else {
            auto loaded = m_sm.load_file(rh.path);
            if (!loaded.has_value()) {
                m_diag.error(span_t{err_off, err_off + 1u}, loaded.error());
                return;
            }
            fid = *loaded;
            auto txt = std::make_shared<std::string>(m_sm.content(fid));
            std::lock_guard<std::mutex> lk(m_cfg.shared_cache->mu);
            m_cfg.shared_cache->file_texts.emplace(rh.path, std::move(txt));
        }
    } else {
        auto loaded = m_sm.load_file(rh.path);
        if (!loaded.has_value()) {
            m_diag.error(span_t{err_off, err_off + 1u}, loaded.error());
            return;
        }
        fid = *loaded;
    }
    lex_options_t lopts;
    lopts.link_brackets = false;
    lopts.emit_eof      = false;
    lopts.cpp_mode      = m_cfg.cpp_mode;
    lex_result_t  lex   = lex_buffer(m_sm.content(fid), m_sm.base_offset(fid), m_interner, &m_diag, lopts);

    cached_file_t cf;
    cf.file_id        = fid;
    cf.has_directives = lex.has_directives;
    cf.guard_sym      = detect_include_guard(lex.tokens);
    cf.tokens         = std::move(lex.tokens);

    auto [ins_it, _] = m_file_cache.emplace(rh.path, std::move(cf));

    active_file_t child;
    child.file_id        = fid;
    child.canonical_path = rh.path;
    child.dir            = rh.dir;
    child.search_idx     = rh.search_idx;

    bool is_sys_disk = (rh.search_idx >= static_cast<int>(m_cfg.include_dirs.size()));
    bool prev_sys    = m_in_system_header;
    if (is_sys_disk)
        m_in_system_header = true;
    ++m_include_depth;
    process_token_stream(ins_it->second.tokens, child, out);
    --m_include_depth;
    clear_child_emitted_depth();
    m_in_system_header = prev_sys;
    if (is_sys_disk && !prev_sys && m_clean_prefix_ok)
        m_clean_state_hash = hash_u64(m_clean_state_hash ^ hash_str(rh.path));
    if (!is_sys_disk)
        record_prefix_step(hash_str(rh.path) ^ 0xbb67ae8584caa73bULL, out.size());
    else if (!prev_sys)
        record_prefix_step(hash_str(hname) ^ 0x517cc1b727220a95ULL, out.size());
}

void preprocessor_t::handle_embed(std::span<const token_t> args,
                                  const active_file_t&     ctx,
                                  std::vector<token_t>&    out) {
    u32 err_off = args.empty() ? 0u : args[0].offset;

    // Separate target header name from optional embed parameters (limit, prefix, suffix, if_empty).
    std::size_t target_end = 0;
    if (!args.empty() && args[0].kind == tok_kind_t::str_lit) {
        target_end = 1u;
    } else if (!args.empty() && args[0].kind == tok_kind_t::less) {
        for (std::size_t i = 1u; i < args.size(); ++i) {
            if (args[i].kind == tok_kind_t::greater) {
                target_end = i + 1u;
                break;
            }
        }
    }

    std::string hname;
    bool        angled = false;
    if (target_end == 0 || !parse_include_target(args.subspan(0, target_end), ctx, hname, angled)) {
        m_diag.error(span_t{err_off, err_off + 1u}, "expected filename in #embed");
        return;
    }

    resolved_header_t rh = resolve_header(hname, angled, false, ctx);
    if (!rh.found || rh.from_image) {
        m_diag.error(span_t{err_off, err_off + 1u}, "embed resource '" + hname + "' not found");
        return;
    }

    bool                 has_limit = false;
    u64                  limit_val = 0;
    std::vector<token_t> prefix_toks;
    std::vector<token_t> suffix_toks;
    std::vector<token_t> empty_toks;

    std::span<const token_t> params = args.subspan(target_end);
    for (std::size_t i = 0; i < params.size(); ++i) {
        if (params[i].kind != tok_kind_t::ident)
            continue;
        sym_id_t pname = params[i].sym;
        if (i + 1u < params.size() && params[i + 1u].kind == tok_kind_t::l_paren) {
            std::size_t j     = i + 2u;
            u32         depth = 1u;
            while (j < params.size() && depth > 0) {
                if (params[j].kind == tok_kind_t::l_paren)
                    ++depth;
                else if (params[j].kind == tok_kind_t::r_paren)
                    --depth;
                ++j;
            }
            std::span<const token_t> inner = params.subspan(i + 2u, j - (i + 2u) - 1u);
            if (pname == sym_pp_limit) {
                std::vector<token_t> exp;
                expand_stream(inner, ctx, exp, true);
                if (!exp.empty() && exp[0].kind == tok_kind_t::pp_number) {
                    bool uns = false;
                    parse_int_literal(m_interner.view(exp[0].sym), limit_val, uns);
                    has_limit = true;
                }
            } else if (pname == sym_pp_prefix) {
                expand_stream(inner, ctx, prefix_toks, false);
            } else if (pname == sym_pp_suffix) {
                expand_stream(inner, ctx, suffix_toks, false);
            } else if (pname == sym_pp_if_empty) {
                expand_stream(inner, ctx, empty_toks, false);
            }
            i = j - 1u;
        }
    }

    std::ifstream in(rh.path, std::ios::in | std::ios::binary);
    if (!in) {
        m_diag.error(span_t{err_off, err_off + 1u}, "cannot open embed resource '" + rh.path + "'");
        return;
    }

    std::vector<u8> bytes;
    char            buf[4096];
    while (in) {
        std::size_t want = sizeof(buf);
        if (has_limit) {
            if (bytes.size() >= limit_val)
                break;
            want = std::min<std::size_t>(want, static_cast<std::size_t>(limit_val - bytes.size()));
        }
        in.read(buf, static_cast<std::streamsize>(want));
        std::streamsize got = in.gcount();
        if (got > 0)
            bytes.insert(bytes.end(), reinterpret_cast<u8*>(buf), reinterpret_cast<u8*>(buf) + got);
    }

    if (bytes.empty()) {
        out.insert(out.end(), empty_toks.begin(), empty_toks.end());
        return;
    }

    out.insert(out.end(), prefix_toks.begin(), prefix_toks.end());

    // Cache symbol IDs for "0".."255".
    sym_id_t byte_syms[256]{};
    for (std::size_t idx = 0; idx < bytes.size(); ++idx) {
        if (idx > 0) {
            out.push_back(token_t{tok_kind_t::comma, tf_none, 1u, err_off, sym_invalid, 0u, 0});
        }
        u8 b = bytes[idx];
        if (byte_syms[b] == sym_invalid)
            byte_syms[b] = m_interner.intern(std::to_string(b));

        u8 flags = idx > 0 ? tf_space : tf_none;
        out.push_back(token_t{
            tok_kind_t::pp_number,
            flags,
            static_cast<u16>(m_interner.view(byte_syms[b]).size()),
            err_off,
            byte_syms[b],
            0u,
            0,
        });
    }

    out.insert(out.end(), suffix_toks.begin(), suffix_toks.end());
}

void preprocessor_t::handle_pragma_tokens(std::span<const token_t> toks,
                                          const active_file_t&     ctx,
                                          std::vector<token_t>*    out) {
    if (toks.empty())
        return;

    if (toks[0].kind == tok_kind_t::ident && toks[0].sym == sym_pp_once) {
        if (ctx.from_image && ctx.image_name_sym != sym_invalid) {
            if (ctx.image_name_sym >= m_image_pragma_once.size())
                m_image_pragma_once.resize(ctx.image_name_sym + 1u, 0u);
            m_image_pragma_once[ctx.image_name_sym] = 1u;
            if (m_recording_replay && !m_replay_tainted && m_rec_replay != nullptr)
                m_rec_replay->pragma_once.push_back(ctx.image_name_sym);
            return;
        }
        if (!ctx.canonical_path.empty()) {
            m_pragma_once.insert(ctx.canonical_path);
            if (m_recording_replay && !m_replay_tainted && m_rec_replay != nullptr)
                m_rec_replay->pragma_once_paths.push_back(ctx.canonical_path);
        }
        auto it = m_file_cache.find(ctx.canonical_path);
        if (it != m_file_cache.end())
            it->second.pragma_once = true;
        return;
    }

    if (out != nullptr && toks[0].kind == tok_kind_t::ident && m_interner.view(toks[0].sym) == "pack") {
        std::vector<token_t> exp;
        expand_stream(toks.subspan(1u), ctx, exp, false);
        if (exp.size() < 2u || exp[0].kind != tok_kind_t::l_paren)
            return;
        std::size_t end = 1u;
        while (end < exp.size() && exp[end].kind != tok_kind_t::r_paren)
            ++end;
        std::string action;
        if (end == 1u) {
            action = "__xf_pack_reset";
        } else if (exp[1].kind == tok_kind_t::pp_number) {
            u64  n   = 0u;
            bool uns = false;
            if (parse_int_literal(m_interner.view(exp[1].sym), n, uns) && n > 0u && n <= 16u)
                action = "__xf_pack_set_" + std::to_string(n);
        } else if (exp[1].kind == tok_kind_t::ident) {
            std::string_view kw = m_interner.view(exp[1].sym);
            if (kw == "push") {
                u64 n = 0u;
                for (std::size_t k = 2u; k < end; ++k) {
                    if (exp[k].kind == tok_kind_t::pp_number) {
                        bool uns = false;
                        if (parse_int_literal(m_interner.view(exp[k].sym), n, uns))
                            break;
                    }
                }
                action = (n > 0u && n <= 16u) ? ("__xf_pack_push_" + std::to_string(n)) : "__xf_pack_push";
            } else if (kw == "pop") {
                action = "__xf_pack_pop";
            }
        }
        if (!action.empty()) {
            token_t pt{};
            pt.kind   = tok_kind_t::pragma;
            pt.offset = toks[0].offset;
            pt.sym    = m_interner.intern(action);
            out->push_back(pt);
        }
    }
}

void preprocessor_t::handle_directive(std::span<const token_t>       line,
                                      active_file_t&                 ctx,
                                      small_vec_t<cond_frame_t, 16>& conds,
                                      std::vector<token_t>&          out) {
    if (line.size() < 2u || line[1].kind != tok_kind_t::ident)
        return;

    sym_id_t                 dir  = line[1].sym;
    std::span<const token_t> args = line.subspan(2u);
    bool                     act  = cond_is_active(conds);

    // Conditional directives are processed even in inactive blocks to track nesting.
    if (dir == sym_kw_if || dir == sym_pp_ifdef || dir == sym_pp_ifndef) {
        cond_frame_t f;
        f.parent_active = act;
        if (act) {
            bool truth = false;
            if (dir == sym_kw_if) {
                truth = eval_if_expr(args, ctx);
            } else if (dir == sym_pp_ifdef) {
                truth = !args.empty() && args[0].kind == tok_kind_t::ident && is_defined(args[0].sym);
            } else {
                truth = !args.empty() && args[0].kind == tok_kind_t::ident && !is_defined(args[0].sym);
            }
            f.this_active  = truth;
            f.branch_taken = truth;
        } else {
            f.this_active  = false;
            f.branch_taken = true;
        }
        conds.push_back(f);
        return;
    }

    if (dir == sym_pp_elif || dir == sym_pp_elifdef || dir == sym_pp_elifndef) {
        if (conds.empty() || conds.back().seen_else) {
            m_diag.error(span_t{line[1].offset, line[1].offset + 4u}, "misplaced #elif directive");
            return;
        }
        cond_frame_t& f = conds.back();
        if (!f.parent_active || f.branch_taken) {
            f.this_active = false;
            return;
        }
        bool truth = false;
        if (dir == sym_pp_elif) {
            truth = eval_if_expr(args, ctx);
        } else if (dir == sym_pp_elifdef) {
            truth = !args.empty() && args[0].kind == tok_kind_t::ident && is_defined(args[0].sym);
        } else {
            truth = !args.empty() && args[0].kind == tok_kind_t::ident && !is_defined(args[0].sym);
        }
        f.this_active  = truth;
        f.branch_taken = truth;
        return;
    }

    if (dir == sym_kw_else) {
        if (conds.empty() || conds.back().seen_else) {
            m_diag.error(span_t{line[1].offset, line[1].offset + 4u}, "misplaced #else directive");
            return;
        }
        cond_frame_t& f = conds.back();
        f.seen_else     = true;
        f.this_active   = f.parent_active && !f.branch_taken;
        f.branch_taken  = true;
        return;
    }

    if (dir == sym_pp_endif) {
        if (conds.empty()) {
            m_diag.error(span_t{line[1].offset, line[1].offset + 5u}, "#endif without #if");
            return;
        }
        conds.pop_back();
        return;
    }

    if (!act)
        return;

    if (dir == sym_pp_define) {
        if (args.empty() || args[0].kind != tok_kind_t::ident) {
            m_diag.error(span_t{line[1].offset, line[1].offset + 6u}, "macro name must be an identifier");
            return;
        }

        macro_def_t def;
        def.name            = args[0].sym;
        std::size_t body_at = 1u;

        // Function-like macro ONLY if '(' immediately follows name with NO whitespace.
        if (args.size() > 1u && args[1].kind == tok_kind_t::l_paren && !args[1].has_space()) {
            def.is_func_like = true;
            std::size_t i    = 2u;
            while (i < args.size() && args[i].kind != tok_kind_t::r_paren) {
                if (args[i].kind == tok_kind_t::ellipsis) {
                    def.is_variadic = true;
                    def.va_param    = sym_pp_va_args;
                    ++i;
                } else if (args[i].kind == tok_kind_t::ident) {
                    sym_id_t pname = args[i].sym;
                    ++i;
                    if (i < args.size() && args[i].kind == tok_kind_t::ellipsis) {
                        def.is_variadic = true;
                        def.va_param    = pname;
                        ++i;
                    } else {
                        def.params.push_back(pname);
                    }
                }
                if (i < args.size() && args[i].kind == tok_kind_t::comma)
                    ++i;
            }
            body_at = i < args.size() ? i + 1u : args.size();
        }

        if (body_at < args.size()) {
            def.body.assign(args.begin() + static_cast<std::ptrdiff_t>(body_at), args.end());
            def.body[0].flags &= static_cast<u8>(~(tf_bol | tf_space));
        }

        sym_id_t mname = def.name;
        register_macro(std::move(def));
        if (!ctx.from_image && !m_in_system_header)
            m_clean_prefix_ok = false;
        mark_macro_mutation(mname, m_include_depth == 0u);
        return;
    }

    if (dir == sym_pp_undef) {
        if (!args.empty() && args[0].kind == tok_kind_t::ident) {
            unregister_macro(args[0].sym);
            if (!ctx.from_image && !m_in_system_header)
                m_clean_prefix_ok = false;
            mark_macro_mutation(args[0].sym, m_include_depth == 0u);
        }
        return;
    }

    if (dir == sym_pp_include || dir == sym_pp_include_next) {
        handle_include(args, dir == sym_pp_include_next, ctx, out);
        return;
    }

    if (dir == sym_pp_embed) {
        handle_embed(args, ctx, out);
        return;
    }

    if (dir == sym_pp_pragma) {
        handle_pragma_tokens(args, ctx, &out);
        return;
    }

    if (dir == sym_pp_line) {
        std::vector<token_t> exp;
        expand_stream(args, ctx, exp, false);
        if (!exp.empty() && exp[0].kind == tok_kind_t::pp_number) {
            u64  target_line = 0;
            bool uns         = false;
            if (parse_int_literal(m_interner.view(exp[0].sym), target_line, uns)) {
                line_col_t loc = m_sm.resolve(line[1].offset);
                u32        cur = loc.valid() ? loc.line + 1u : 1u;
                ctx.line_bias  = static_cast<u32>(target_line) - cur;
            }
            if (exp.size() > 1u && exp[1].kind == tok_kind_t::str_lit)
                ctx.line_file = unescape_string_lit(m_interner.view(exp[1].sym));
        }
        return;
    }

    if (dir == sym_pp_error || dir == sym_pp_warning) {
        std::string msg;
        for (std::size_t i = 0; i < args.size(); ++i) {
            if (i > 0 && args[i].has_space())
                msg.push_back(' ');
            msg.append(token_spelling(args[i], m_interner));
        }
        if (dir == sym_pp_error)
            m_diag.error(span_t{line[1].offset, line[1].offset + 5u}, msg);
        else
            m_diag.warning(span_t{line[1].offset, line[1].offset + 7u}, msg);
        return;
    }
}

void preprocessor_t::process_token_stream(std::span<const token_t> toks,
                                          active_file_t&           ctx,
                                          std::vector<token_t>&    out) {
    small_vec_t<cond_frame_t, 16> conds;
    std::size_t                   i = 0;

    while (i < toks.size()) {
        if (toks[i].at_bol() && toks[i].kind == tok_kind_t::hash) {
            std::size_t end = i + 1u;
            while (end < toks.size() && !toks[end].at_bol())
                ++end;

            handle_directive(toks.subspan(i, end - i), ctx, conds, out);
            i = end;
            continue;
        }

        if (!cond_is_active(conds)) {
            ++i;
            while (i < toks.size() && !(toks[i].at_bol() && toks[i].kind == tok_kind_t::hash))
                ++i;
            continue;
        }

        // Gather contiguous non-directive tokens (supports multi-line macro calls).
        std::size_t start      = i;
        bool        needs_exp  = false;
        while (i < toks.size() && !(toks[i].at_bol() && toks[i].kind == tok_kind_t::hash)) {
            if (toks[i].kind == tok_kind_t::ident
                && (is_maybe_macro(toks[i].sym) || toks[i].sym == sym_pp_pragma_op)) {
                needs_exp = true;
            }
            ++i;
        }

        std::span<const token_t> chunk = toks.subspan(start, i - start);
        if (m_include_depth < 64u)
            m_emitted_depth_mask |= (u64{1} << m_include_depth);
        if (m_include_depth == 0u && !m_root_emitted_tok)
            m_root_emitted_tok = true;
        if (!ctx.from_image && !m_in_system_header) {
            if (m_in_pure_stdlib_prefix) {
                m_in_pure_stdlib_prefix = false;
                m_stdlib_prefix_end_tok = out.size();
                m_stdlib_prefix_hash    = m_clean_state_hash;
            }
            if (m_recording_replay && m_rec_replay != nullptr && !m_rec_replay->emitted_non_sys) {
                m_rec_replay->emitted_non_sys   = true;
                m_rec_replay->stdlib_end_rel    = out.size() - m_rec_out_before;
                m_rec_replay->stdlib_state_hash = m_clean_state_hash;
            }
        }
        if (!needs_exp) {
            out.insert(out.end(), chunk.begin(), chunk.end());
        } else {
            expand_stream(chunk, ctx, out, false);
        }
    }

    if (!conds.empty())
        m_diag.error(span_t{}, "unterminated conditional directive");
}

std::vector<token_t> preprocessor_t::preprocess_file(file_id_t root_file) {
    std::vector<token_t> out;
    preprocess_file_into(root_file, out);
    return out;
}

void preprocessor_t::preprocess_file_into(file_id_t root_file, std::vector<token_t>& out) {
    pod_vec_t<token_t> fast_buf;
    std::span<const token_t> view = preprocess_file_view(root_file, fast_buf, out);
    if (view.data() == fast_buf.data())
        out.assign(view.begin(), view.end());
}

std::span<const token_t> preprocessor_t::preprocess_file_view(file_id_t             root_file,
                                                              pod_vec_t<token_t>&   fast_buf,
                                                              std::vector<token_t>& slow_buf) {
    fast_buf.clear();
    slow_buf.clear();
    std::string_view src  = m_sm.content(root_file);
    std::string      name = std::string(m_sm.filename(root_file));
    m_base_file           = name;

    lex_options_t lopts;
    lopts.link_brackets = false;
    lopts.emit_eof      = false;
    lopts.cpp_mode      = m_cfg.cpp_mode;
    bool has_directives = lex_buffer_into(src, m_sm.base_offset(root_file), m_interner, fast_buf, &m_diag, lopts);

    // True zero-copy preprocessor bypass when no '#' directives and no active macro hits.
    if (!has_directives) {
        bool any_macro = false;
        for (const token_t& t : fast_buf) {
            if (t.kind == tok_kind_t::ident
                && (is_maybe_macro(t.sym) || t.sym == sym_pp_pragma_op)) {
                any_macro = true;
                break;
            }
        }
        if (!any_macro) {
            fast_buf.push_back(token_t{
                tok_kind_t::eof,
                tf_none,
                0u,
                m_sm.base_offset(root_file) + static_cast<u32>(src.size()),
                sym_invalid,
                0u,
                0,
            });
            if (m_cfg.link_brackets)
                link_bracket_tokens(fast_buf.span());
            return fast_buf.span();
        }
    }

    active_file_t root_ctx;
    root_ctx.file_id        = root_file;
    root_ctx.canonical_path = name;
    root_ctx.dir            = parent_dir(name);
    root_ctx.search_idx     = -1;

    std::size_t want_cap = m_cfg.cpp_mode && m_cfg.header_image != nullptr
                               ? std::max<std::size_t>(fast_buf.size() + 64u,
                                                       fast_buf.size() >= 1024u ? 524288u : 262144u)
                               : fast_buf.size() + 64u;
    if (slow_buf.capacity() < want_cap)
        slow_buf.reserve(want_cap);

    process_token_stream(fast_buf, root_ctx, slow_buf);

    slow_buf.push_back(token_t{
        tok_kind_t::eof,
        tf_none,
        0u,
        m_sm.base_offset(root_file) + static_cast<u32>(src.size()),
        sym_invalid,
        0u,
        0,
    });

    if (m_cfg.link_brackets)
        link_bracket_tokens(slow_buf);
    return std::span<const token_t>(slow_buf);
}

std::string format_preprocessed(std::span<const token_t> tokens, const interner_t& interner) {
    std::string out;
    out.reserve(tokens.size() * 6u);

    bool    has_prev = false;
    token_t prev{};

    for (const token_t& tok : tokens) {
        if (tok.kind == tok_kind_t::eof)
            break;

        if (has_prev) {
            if (tok.at_bol()) {
                out.push_back('\n');
            } else if (needs_separator(prev, tok, interner)) {
                out.push_back(' ');
            }
        }

        out.append(token_spelling(tok, interner));
        prev     = tok;
        has_prev = true;
    }

    if (has_prev)
        out.push_back('\n');

    return out;
}

namespace {

constexpr u64 k_precompile_seed  = 0x5846493450524543ULL;
constexpr u64 k_replay_dir_magic = 0x5846524944583031ULL;

struct replay_dir_hdr_t {
    u64 magic    = 0u;
    u32 count    = 0u;
    u32 reserved = 0u;
};

static_assert(sizeof(replay_dir_hdr_t) == 16);

struct replay_dir_entry_t {
    u64      orig_state  = 0u;
    sym_id_t header_sym  = sym_invalid;
    u32      reserved    = 0u;
    u64      byte_offset = 0u;
    u64      byte_size   = 0u;
};

static_assert(sizeof(replay_dir_entry_t) == 32);

template <typename T>
void put_pod(std::vector<u8>& buf, const T& v) {
    const auto* p = reinterpret_cast<const u8*>(&v);
    buf.insert(buf.end(), p, p + sizeof(T));
}

void pad8(std::vector<u8>& buf) {
    while ((buf.size() & 7u) != 0u)
        buf.push_back(0u);
}

void put_str(std::vector<u8>& buf, std::string_view sv) {
    u32 n = static_cast<u32>(sv.size());
    put_pod(buf, n);
    if (n > 0u)
        buf.insert(buf.end(), reinterpret_cast<const u8*>(sv.data()),
                   reinterpret_cast<const u8*>(sv.data()) + n);
}

template <typename T>
bool get_pod(std::span<const u8> blob, std::size_t& off, T& out) noexcept {
    if (off + sizeof(T) > blob.size())
        return false;
    std::memcpy(&out, blob.data() + off, sizeof(T));
    off += sizeof(T);
    return true;
}

bool get_str(std::span<const u8> blob, std::size_t& off, std::string& out) {
    u32 n = 0u;
    if (!get_pod(blob, off, n) || off + n > blob.size())
        return false;
    out.assign(reinterpret_cast<const char*>(blob.data() + off), n);
    off += n;
    return true;
}

bool skip_str(std::span<const u8> blob, std::size_t& off) noexcept {
    u32 n = 0u;
    if (!get_pod(blob, off, n) || off + n > blob.size())
        return false;
    off += n;
    return true;
}

std::shared_ptr<shared_pp_cache_t::xfi_replay_t>
decode_one_pp_replay(const shared_pp_cache_t::lazy_replay_entry_t& ent) {
    std::span<const u8> blob       = ent.entry_blob;
    std::size_t         off        = 0u;
    auto                rep        = std::make_shared<shared_pp_cache_t::xfi_replay_t>();
    u64                 orig_state = 0u;
    if (!get_pod(blob, off, orig_state) || !get_pod(blob, off, rep->header_sym)
        || !get_pod(blob, off, rep->base_lim) || !get_pod(blob, off, rep->image_hits)
        || !get_pod(blob, off, rep->guard_skips)) {
        return nullptr;
    }
    rep->state_hash = ent.state_hash;

    u32 n_extra = 0u;
    if (!get_pod(blob, off, n_extra))
        return nullptr;
    rep->extra_syms.resize(n_extra);
    for (u32 i = 0u; i < n_extra; ++i) {
        if (!get_str(blob, off, rep->extra_syms[i]))
            return nullptr;
    }

    if (ent.aligned_tokens) {
        off        = (off + 7u) & ~std::size_t{7};
        u32 n_toks = 0u;
        u32 pad    = 0u;
        if (!get_pod(blob, off, n_toks) || !get_pod(blob, off, pad)
            || off + static_cast<std::size_t>(n_toks) * sizeof(token_t) > blob.size()) {
            return nullptr;
        }
        if (n_toks > 0u) {
            const u8* tp = blob.data() + off;
            if ((reinterpret_cast<std::uintptr_t>(tp) % alignof(token_t)) == 0u) {
                rep->mmap_tokens = std::span<const token_t>(reinterpret_cast<const token_t*>(tp), n_toks);
            } else {
                rep->tokens.resize(n_toks);
                std::memcpy(rep->tokens.data(), tp, static_cast<std::size_t>(n_toks) * sizeof(token_t));
            }
            off += static_cast<std::size_t>(n_toks) * sizeof(token_t);
        }
    } else {
        u32 n_toks = 0u;
        if (!get_pod(blob, off, n_toks)
            || off + static_cast<std::size_t>(n_toks) * sizeof(token_t) > blob.size()) {
            return nullptr;
        }
        rep->tokens.resize(n_toks);
        if (n_toks > 0u) {
            std::memcpy(rep->tokens.data(), blob.data() + off,
                        static_cast<std::size_t>(n_toks) * sizeof(token_t));
            off += static_cast<std::size_t>(n_toks) * sizeof(token_t);
        }
    }

    u32 n_macs = 0u;
    if (!get_pod(blob, off, n_macs))
        return nullptr;
    rep->macros.resize(n_macs);
    for (u32 i = 0u; i < n_macs; ++i) {
        auto& md    = rep->macros[i];
        u8    flags = 0u;
        if (!get_pod(blob, off, flags) || !get_pod(blob, off, md.name))
            return nullptr;
        md.is_undef = (flags & 1u) != 0u;
        if (!md.is_undef) {
            md.def.name               = md.name;
            md.def.is_func_like       = (flags & 2u) != 0u;
            md.def.is_variadic        = (flags & 4u) != 0u;
            md.def.has_hash_hash      = (flags & 8u) != 0u;
            md.def.has_pragma_op      = (flags & 16u) != 0u;
            md.def.body_all_non_ident = (flags & 32u) != 0u;
            u32 np = 0u;
            if (!get_pod(blob, off, md.def.va_param) || !get_pod(blob, off, np)
                || off + static_cast<std::size_t>(np) * sizeof(sym_id_t) > blob.size()) {
                return nullptr;
            }
            md.def.params.resize(np);
            if (np > 0u) {
                std::memcpy(md.def.params.data(), blob.data() + off,
                            static_cast<std::size_t>(np) * sizeof(sym_id_t));
                off += static_cast<std::size_t>(np) * sizeof(sym_id_t);
            }
            u32 nb = 0u;
            if (!get_pod(blob, off, nb)
                || off + static_cast<std::size_t>(nb) * sizeof(token_t) > blob.size()) {
                return nullptr;
            }
            md.def.body.resize(nb);
            if (nb > 0u) {
                std::memcpy(md.def.body.data(), blob.data() + off,
                            static_cast<std::size_t>(nb) * sizeof(token_t));
                off += static_cast<std::size_t>(nb) * sizeof(token_t);
            }
        }
    }

    u32 n_po = 0u;
    if (!get_pod(blob, off, n_po) || off + static_cast<std::size_t>(n_po) * sizeof(sym_id_t) > blob.size())
        return nullptr;
    rep->pragma_once.resize(n_po);
    if (n_po > 0u) {
        std::memcpy(rep->pragma_once.data(), blob.data() + off,
                    static_cast<std::size_t>(n_po) * sizeof(sym_id_t));
        off += static_cast<std::size_t>(n_po) * sizeof(sym_id_t);
    }

    u32 n_pop = 0u;
    if (!get_pod(blob, off, n_pop))
        return nullptr;
    rep->pragma_once_paths.resize(n_pop);
    for (u32 i = 0u; i < n_pop; ++i) {
        if (!get_str(blob, off, rep->pragma_once_paths[i]))
            return nullptr;
    }

    return rep;
}

} // namespace

std::vector<u8> serialize_pp_replays(const shared_pp_cache_t& cache, u32& out_count) {
    std::vector<const shared_pp_cache_t::xfi_replay_t*> reps;
    reps.reserve(cache.xfi_replays.size());
    for (const auto& [rkey, rep] : cache.xfi_replays) {
        (void)rkey;
        if (rep == nullptr || !rep->disk_path.empty() || rep->header_sym == sym_invalid)
            continue;
        reps.push_back(rep.get());
    }
    std::sort(reps.begin(), reps.end(), [](const auto* a, const auto* b) {
        return (a->state_hash != b->state_hash) ? (a->state_hash < b->state_hash)
                                                : (a->header_sym < b->header_sym);
    });

    out_count = static_cast<u32>(reps.size());
    if (reps.empty())
        return {};

    std::vector<u8>  buf;
    replay_dir_hdr_t hdr{k_replay_dir_magic, out_count, 0u};
    put_pod(buf, hdr);
    const std::size_t dir_off = buf.size();
    buf.resize(dir_off + static_cast<std::size_t>(out_count) * sizeof(replay_dir_entry_t), 0u);

    std::vector<replay_dir_entry_t> dir(out_count);
    for (u32 idx = 0u; idx < out_count; ++idx) {
        const auto* rep = reps[idx];
        pad8(buf);
        const std::size_t entry_start = buf.size();

        put_pod(buf, rep->state_hash);
        put_pod(buf, rep->header_sym);
        put_pod(buf, rep->base_lim);
        put_pod(buf, rep->image_hits);
        put_pod(buf, rep->guard_skips);

        u32 n_extra = static_cast<u32>(rep->extra_syms.size());
        put_pod(buf, n_extra);
        for (const std::string& s : rep->extra_syms)
            put_str(buf, s);

        // Align token payload to 8 bytes so readers can zero-copy span directly from mmap.
        pad8(buf);
        const std::span<const token_t> rtoks  = rep->token_span();
        u32                            n_toks = static_cast<u32>(rtoks.size());
        u32                            zpad   = 0u;
        put_pod(buf, n_toks);
        put_pod(buf, zpad);
        if (n_toks > 0u) {
            const auto* tp = reinterpret_cast<const u8*>(rtoks.data());
            buf.insert(buf.end(), tp, tp + static_cast<std::size_t>(n_toks) * sizeof(token_t));
        }

        u32 n_macs = static_cast<u32>(rep->macros.size());
        put_pod(buf, n_macs);
        for (const auto& md : rep->macros) {
            u8 flags = static_cast<u8>((md.is_undef ? 1u : 0u)
                                       | (md.def.is_func_like ? 2u : 0u)
                                       | (md.def.is_variadic ? 4u : 0u)
                                       | (md.def.has_hash_hash ? 8u : 0u)
                                       | (md.def.has_pragma_op ? 16u : 0u)
                                       | (md.def.body_all_non_ident ? 32u : 0u));
            put_pod(buf, flags);
            put_pod(buf, md.name);
            if (!md.is_undef) {
                put_pod(buf, md.def.va_param);
                u32 np = static_cast<u32>(md.def.params.size());
                put_pod(buf, np);
                if (np > 0u) {
                    const auto* pp = reinterpret_cast<const u8*>(md.def.params.data());
                    buf.insert(buf.end(), pp, pp + static_cast<std::size_t>(np) * sizeof(sym_id_t));
                }
                u32 nb = static_cast<u32>(md.def.body.size());
                put_pod(buf, nb);
                if (nb > 0u) {
                    const auto* bp = reinterpret_cast<const u8*>(md.def.body.data());
                    buf.insert(buf.end(), bp, bp + static_cast<std::size_t>(nb) * sizeof(token_t));
                }
            }
        }

        u32 n_po = static_cast<u32>(rep->pragma_once.size());
        put_pod(buf, n_po);
        if (n_po > 0u) {
            const auto* pop = reinterpret_cast<const u8*>(rep->pragma_once.data());
            buf.insert(buf.end(), pop, pop + static_cast<std::size_t>(n_po) * sizeof(sym_id_t));
        }

        u32 n_pop = static_cast<u32>(rep->pragma_once_paths.size());
        put_pod(buf, n_pop);
        for (const std::string& p : rep->pragma_once_paths)
            put_str(buf, p);

        dir[idx] = replay_dir_entry_t{
            rep->state_hash,
            rep->header_sym,
            0u,
            static_cast<u64>(entry_start),
            static_cast<u64>(buf.size() - entry_start),
        };
    }

    std::memcpy(buf.data() + dir_off, dir.data(), dir.size() * sizeof(replay_dir_entry_t));
    return buf;
}

u32 hydrate_pp_replays(std::span<const u8> blob, u64 target_seed, shared_pp_cache_t& cache) {
    if (blob.empty())
        return 0u;

    u32 loaded = 0u;
    std::lock_guard<std::mutex> lk(cache.mu);

    // Fast demand-paged indexed format: touch only the <1 KiB directory page, 0 heap token copies.
    if (blob.size() >= sizeof(replay_dir_hdr_t)) {
        replay_dir_hdr_t hdr{};
        std::memcpy(&hdr, blob.data(), sizeof(hdr));
        if (hdr.magic == k_replay_dir_magic) {
            std::size_t dir_bytes = static_cast<std::size_t>(hdr.count) * sizeof(replay_dir_entry_t);
            if (sizeof(hdr) + dir_bytes > blob.size())
                return 0u;
            for (u32 i = 0u; i < hdr.count; ++i) {
                replay_dir_entry_t de{};
                std::memcpy(&de, blob.data() + sizeof(hdr) + static_cast<std::size_t>(i) * sizeof(de), sizeof(de));
                if (de.byte_offset > blob.size() || de.byte_size > blob.size() - de.byte_offset)
                    continue;
                u64 st   = (de.orig_state == k_precompile_seed) ? target_seed : de.orig_state;
                u64 rkey = hash_u64(st ^ (static_cast<u64>(de.header_sym) * 0x9e3779b97f4a7c15ULL));
                if (!cache.xfi_replays.contains(rkey)) {
                    cache.lazy_xfi_replays.emplace(
                        rkey,
                        shared_pp_cache_t::lazy_replay_entry_t{
                            st,
                            de.header_sym,
                            blob.subspan(static_cast<std::size_t>(de.byte_offset),
                                         static_cast<std::size_t>(de.byte_size)),
                            true,
                        });
                }
                ++loaded;
            }
            return loaded;
        }
    }

    // Legacy unindexed v4 fallback: index entry offsets without faulting or copying token payloads.
    std::size_t off = 0u;
    while (off < blob.size()) {
        std::size_t entry_start = off;
        u64         orig_state  = 0u;
        sym_id_t    header_sym  = sym_invalid;
        u32         base_lim    = 0u;
        u64         image_hits  = 0u;
        u64         guard_skips = 0u;
        if (!get_pod(blob, off, orig_state) || !get_pod(blob, off, header_sym)
            || !get_pod(blob, off, base_lim) || !get_pod(blob, off, image_hits)
            || !get_pod(blob, off, guard_skips)) {
            break;
        }

        u32 n_extra = 0u;
        if (!get_pod(blob, off, n_extra))
            break;
        bool ok = true;
        for (u32 i = 0u; i < n_extra && ok; ++i)
            ok = skip_str(blob, off);
        if (!ok)
            break;

        u32 n_toks = 0u;
        if (!get_pod(blob, off, n_toks)
            || off + static_cast<std::size_t>(n_toks) * sizeof(token_t) > blob.size()) {
            break;
        }
        off += static_cast<std::size_t>(n_toks) * sizeof(token_t);

        u32 n_macs = 0u;
        if (!get_pod(blob, off, n_macs))
            break;
        for (u32 i = 0u; i < n_macs && ok; ++i) {
            u8       flags = 0u;
            sym_id_t mname = sym_invalid;
            if (!get_pod(blob, off, flags) || !get_pod(blob, off, mname)) {
                ok = false;
                break;
            }
            if ((flags & 1u) == 0u) {
                sym_id_t va = sym_invalid;
                u32      np = 0u;
                if (!get_pod(blob, off, va) || !get_pod(blob, off, np)
                    || off + static_cast<std::size_t>(np) * sizeof(sym_id_t) > blob.size()) {
                    ok = false;
                    break;
                }
                off += static_cast<std::size_t>(np) * sizeof(sym_id_t);
                u32 nb = 0u;
                if (!get_pod(blob, off, nb)
                    || off + static_cast<std::size_t>(nb) * sizeof(token_t) > blob.size()) {
                    ok = false;
                    break;
                }
                off += static_cast<std::size_t>(nb) * sizeof(token_t);
            }
        }
        if (!ok)
            break;

        u32 n_po = 0u;
        if (!get_pod(blob, off, n_po) || off + static_cast<std::size_t>(n_po) * sizeof(sym_id_t) > blob.size())
            break;
        off += static_cast<std::size_t>(n_po) * sizeof(sym_id_t);

        u32 n_pop = 0u;
        if (!get_pod(blob, off, n_pop))
            break;
        for (u32 i = 0u; i < n_pop && ok; ++i)
            ok = skip_str(blob, off);
        if (!ok)
            break;

        u64 st   = (orig_state == k_precompile_seed) ? target_seed : orig_state;
        u64 rkey = hash_u64(st ^ (static_cast<u64>(header_sym) * 0x9e3779b97f4a7c15ULL));
        if (!cache.xfi_replays.contains(rkey)) {
            cache.lazy_xfi_replays.emplace(
                rkey,
                shared_pp_cache_t::lazy_replay_entry_t{
                    st,
                    header_sym,
                    blob.subspan(entry_start, off - entry_start),
                    false,
                });
        }
        ++loaded;
    }

    return loaded;
}

} // namespace xf
