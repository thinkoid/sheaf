#include "xf/lex/lexer.hh"

#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

#include "xf/support/hash.hh"
#include "xf/support/small_vec.hh"

namespace xf {

namespace {

enum char_cat_t : u8 {
    cc_other      = 0,
    cc_ident_init = 1u << 0,
    cc_ident_cont = 1u << 1,
    cc_digit      = 1u << 2,
    cc_hspace     = 1u << 3,
    cc_str_prefix = 1u << 4,
};

constexpr std::array<u8, 256> build_char_table() noexcept {
    std::array<u8, 256> t{};
    for (int c = 'a'; c <= 'z'; ++c)
        t[static_cast<std::size_t>(c)] = cc_ident_init | cc_ident_cont;
    for (int c = 'A'; c <= 'Z'; ++c)
        t[static_cast<std::size_t>(c)] = cc_ident_init | cc_ident_cont;
    t['_'] = cc_ident_init | cc_ident_cont;
    t['$'] = cc_ident_init | cc_ident_cont;
    t['R'] |= cc_str_prefix;
    t['L'] |= cc_str_prefix;
    t['u'] |= cc_str_prefix;
    t['U'] |= cc_str_prefix;
    for (int c = '0'; c <= '9'; ++c)
        t[static_cast<std::size_t>(c)] = cc_ident_cont | cc_digit;
    for (int c = 128; c <= 255; ++c)
        t[static_cast<std::size_t>(c)] = cc_ident_init | cc_ident_cont;
    t[' ']  = cc_hspace;
    t['\t'] = cc_hspace;
    t['\v'] = cc_hspace;
    t['\f'] = cc_hspace;

    return t;
}

constexpr std::array<u8, 256> build_simple_punct_table() noexcept {
    std::array<u8, 256> t{};
    t[';'] = static_cast<u8>(tok_kind_t::semi);
    t[','] = static_cast<u8>(tok_kind_t::comma);
    t['?'] = static_cast<u8>(tok_kind_t::question);
    t['~'] = static_cast<u8>(tok_kind_t::tilde);

    return t;
}

alignas(64) constexpr std::array<u8, 256> g_char_table   = build_char_table();
alignas(64) constexpr std::array<u8, 256> g_simple_punct = build_simple_punct_table();

inline bool is_ident_init(u8 c) noexcept {
    return (g_char_table[c] & cc_ident_init) != 0;
}

inline bool is_ident_cont(u8 c) noexcept {
    return (g_char_table[c] & cc_ident_cont) != 0;
}

inline bool is_digit(u8 c) noexcept {
    return (g_char_table[c] & cc_digit) != 0;
}

inline bool is_hspace(u8 c) noexcept {
    return (g_char_table[c] & cc_hspace) != 0;
}

inline u64 load_masked_u64(const char* p, std::size_t len, const char* end) noexcept {
    if (p + 8 <= end) [[likely]] {
        u64 w = 0;
        std::memcpy(&w, p, 8u);
        u64 mask = len >= 8u ? ~u64{0} : ((u64{1} << (len * 8u)) - 1u);
        return w & mask;
    }

    u64 w = 0;
    for (std::size_t i = 0; i < len; ++i)
        w |= static_cast<u64>(static_cast<u8>(p[i])) << (i * 8u);

    return w;
}

// 512-entry L1D-resident direct-mapped identifier cache (12 KiB).
struct ident_cache_t {
    static constexpr std::size_t cap  = 512u;
    static constexpr std::size_t mask = cap - 1u;

    struct slot_t {
        u64      w0;
        u64      w1;
        u32      len;
        sym_id_t id;
    };

    std::array<slot_t, cap> slots{};

    sym_id_t lookup_or_intern(const char* p, std::size_t len, const char* end, interner_t& interner) {
        if (len <= 8u) [[likely]] {
            u64         w0 = load_masked_u64(p, len, end);
            std::size_t i  = static_cast<std::size_t>((w0 * 0x9e3779b97f4a7c15ULL) >> 55) & mask;
            slot_t&     s  = slots[i];

            if (s.w0 == w0 && s.len == len && s.id != sym_invalid) [[likely]]
                return s.id;

            sym_id_t id = interner.intern(std::string_view(p, len));
            s.w0        = w0;
            s.w1        = 0;
            s.len       = static_cast<u32>(len);
            s.id        = id;

            return id;
        }

        if (len <= 16u) [[likely]] {
            u64 w0 = 0;
            std::memcpy(&w0, p, 8u);
            u64         w1 = load_masked_u64(p + 8u, len - 8u, end);
            u64         h  = (w0 * 0x9e3779b97f4a7c15ULL) ^ (w1 * 0xbf58476d1ce4e5b9ULL);
            std::size_t i  = static_cast<std::size_t>(h >> 55) & mask;
            slot_t&     s  = slots[i];

            if (s.w0 == w0 && s.w1 == w1 && s.len == len && s.id != sym_invalid) [[likely]]
                return s.id;

            sym_id_t id = interner.intern(std::string_view(p, len));
            s.w0        = w0;
            s.w1        = w1;
            s.len       = static_cast<u32>(len);
            s.id        = id;

            return id;
        }

        return interner.intern(std::string_view(p, len));
    }
};

inline std::size_t splice_len(const char* p, const char* end) noexcept {
    if (p < end && *p == '\\') {
        if (p + 1 < end && p[1] == '\n')
            return 2u;
        if (p + 2 < end && p[1] == '\r' && p[2] == '\n')
            return 3u;
    }

    return 0;
}

bool buffer_has_line_splice(const char* data, std::size_t len) noexcept {
    const char* p   = data;
    const char* end = data + len;

    while (p < end) {
        const void* hit = std::memchr(p, '\\', static_cast<std::size_t>(end - p));
        if (hit == nullptr)
            return false;

        const char* q = static_cast<const char*>(hit);
        if (splice_len(q, end) != 0)
            return true;
        p = q + 1;
    }

    return false;
}

struct spliced_buf_t {
    std::string      text;
    std::vector<u32> map;
};

spliced_buf_t splice_lines(std::string_view src) {
    spliced_buf_t out;
    out.text.reserve(src.size());
    out.map.reserve(src.size() + 1u);

    const char* p   = src.data();
    const char* end = p + src.size();

    while (p < end) {
        std::size_t sl = splice_len(p, end);
        if (sl != 0) {
            p += sl;
            continue;
        }
        out.map.push_back(static_cast<u32>(p - src.data()));
        out.text.push_back(*p++);
    }
    out.map.push_back(static_cast<u32>(src.size()));

    return out;
}

inline const char* scan_raw_string(const char* p, const char* end) noexcept {
    const char* d_start = p + 1;
    const char* q       = d_start;

    while (q < end && *q != '(') {
        u8 ch = static_cast<u8>(*q);
        if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == ')' || ch == '\\')
            return nullptr;
        ++q;
    }
    if (q >= end)
        return nullptr;

    std::size_t d_len = static_cast<std::size_t>(q - d_start);
    if (d_len > 16u)
        return nullptr;

    ++q;
    while (q < end) {
        const void* hit = std::memchr(q, ')', static_cast<std::size_t>(end - q));
        if (hit == nullptr)
            return end;

        const char* r = static_cast<const char*>(hit);
        if (static_cast<std::size_t>(end - (r + 1)) >= d_len + 1u
            && (d_len == 0 || std::memcmp(r + 1, d_start, d_len) == 0)
            && r[1 + d_len] == '"') {
            return r + 2 + d_len;
        }
        q = r + 1;
    }

    return end;
}

inline const char* scan_quoted(const char* p, const char* end, char quote) noexcept {
    ++p;
    while (p < end) {
        char c = *p++;
        if (c == quote)
            return p;
        if (c == '\\') {
            if (p < end)
                ++p;
        } else if (c == '\n') {
            return p - 1;
        }
    }

    return end;
}

inline const char* scan_ident_suffix(const char* p, const char* end) noexcept {
    if (p < end && is_ident_init(static_cast<u8>(*p))) {
        ++p;
        while (p < end && is_ident_cont(static_cast<u8>(*p)))
            ++p;
    }

    return p;
}

inline const char* skip_lazy_brace_body(const char* p, const char* end, bool cpp_mode) noexcept {
    u32 depth = 1u;
    ++p;

    while (p < end && depth > 0) {
        char c = *p++;
        if (c == '{') {
            ++depth;
        } else if (c == '}') {
            --depth;
        } else if (c == '"' || c == '\'') {
            p = scan_quoted(p - 1, end, c);
        } else if (c == 'R' && cpp_mode && p < end && *p == '"') {
            const char* r = scan_raw_string(p, end);
            if (r != nullptr)
                p = r;
        } else if (c == '/' && p < end) {
            if (*p == '/') {
                const void* nl = std::memchr(p + 1, '\n', static_cast<std::size_t>(end - (p + 1)));
                p = nl != nullptr ? static_cast<const char*>(nl) + 1 : end;
            } else if (*p == '*') {
                ++p;
                while (p + 1 < end && !(p[0] == '*' && p[1] == '/'))
                    ++p;
                p = p + 1 < end ? p + 2 : end;
            }
        }
    }

    return p;
}

template <bool HasMap>
inline u32 map_off_t(const u32* off_map, u32 base_offset, std::size_t rel) noexcept {
    if constexpr (HasMap)
        return base_offset + off_map[rel];
    else
        return base_offset + static_cast<u32>(rel);
}

inline void write_tok_fast(token_t* dst, tok_kind_t k, u8 flags, u16 clen,
                           u32 off, sym_id_t sym, i64 ival) noexcept {
    dst->kind   = k;
    dst->flags  = flags;
    dst->len    = clen;
    dst->offset = off;
    dst->sym    = sym;
    dst->aux    = 0u;
    dst->ival   = ival;
}

struct raw_lex_state_t {
    const char*         data;
    const char*         end;
    const u32*          off_map;
    u32                 base_offset;
    interner_t&         interner;
    diag_engine_t*      diag;
    lex_options_t       opts;
    ident_cache_t       icache;
    pod_vec_t<token_t>& out;
    bool                has_directives = false;

    template <bool HasMap, bool LinkInline>
    void run() {
        std::size_t src_len  = static_cast<std::size_t>(end - data);
        std::size_t init_cap = src_len / 3u + 64u;
        out.clear();
        out.reserve_exact(init_cap);

        token_t* base_dst = out.data();
        token_t* dst      = base_dst;
        token_t* dst_end  = base_dst + out.capacity();

        small_vec_t<u32, 64> bstack;

        auto grow_out = [&]() {
            std::size_t cur_count = static_cast<std::size_t>(dst - base_dst);
            out.set_size_unchecked(cur_count);
            out.reserve(out.capacity() * 2u);
            base_dst = out.data();
            dst      = base_dst + cur_count;
            dst_end  = base_dst + out.capacity();
        };

        auto emit = [&](tok_kind_t k, u8 flags, std::size_t rel, std::size_t len,
                        sym_id_t sym = sym_invalid, i64 ival = 0) {
            if (dst == dst_end) [[unlikely]]
                grow_out();
            u16 clen = len > 65535u ? 65535u : static_cast<u16>(len);
            write_tok_fast(dst++, k, flags, clen,
                           map_off_t<HasMap>(off_map, base_offset, rel), sym, ival);
        };

        auto emit_open = [&](tok_kind_t k, u8 flags, std::size_t rel) {
            if (dst == dst_end) [[unlikely]]
                grow_out();
            if constexpr (LinkInline)
                bstack.push_back(static_cast<u32>(dst - base_dst));
            write_tok_fast(dst++, k, flags, 1u,
                           map_off_t<HasMap>(off_map, base_offset, rel), sym_invalid, 0);
        };

        auto emit_close = [&](tok_kind_t k, u8 flags, std::size_t rel) {
            if (dst == dst_end) [[unlikely]]
                grow_out();
            i64 delta = 0;
            if constexpr (LinkInline) {
                u32 close_i = static_cast<u32>(dst - base_dst);
                if (!bstack.empty() && matching_close(base_dst[bstack.back()].kind) == k) {
                    u32 open_i            = bstack.back();
                    bstack.pop_back();
                    delta                 = static_cast<i64>(close_i) - static_cast<i64>(open_i);
                    base_dst[open_i].ival = delta;
                    delta                 = -delta;
                }
            }
            write_tok_fast(dst++, k, flags, 1u,
                           map_off_t<HasMap>(off_map, base_offset, rel), sym_invalid, delta);
        };

        const char* p           = data;
        u8          flags       = tf_bol;
        u32         brace_depth = 0;

        while (p < end) {
            u8 c = static_cast<u8>(*p);

            // 1. Whitespace & newlines (single comparison filters <= ' ').
            if (c <= ' ') {
                if (c == ' ') [[likely]] {
                    flags |= tf_space;
                    ++p;
                    while (p < end && *p == ' ')
                        ++p;
                } else if (c == '\n') {
                    flags = tf_bol;
                    ++p;
                } else if (c == '\r') {
                    flags = tf_bol;
                    ++p;
                    if (p < end && *p == '\n')
                        ++p;
                } else if (is_hspace(c)) {
                    flags |= tf_space;
                    ++p;
                    while (p < end && is_hspace(static_cast<u8>(*p)))
                        ++p;
                } else {
                    std::size_t rel = static_cast<std::size_t>(p - data);
                    sym_id_t    sym = interner.intern(std::string_view(p, 1u));
                    emit(tok_kind_t::other, flags, rel, 1u, sym);
                    flags = tf_none;
                    ++p;
                }
                continue;
            }

            u8          cat = g_char_table[c];
            std::size_t rel = static_cast<std::size_t>(p - data);

            // 2. Identifiers (hottest token class).
            if ((cat & cc_ident_init) != 0) {
                const char* start = p;

                if ((cat & cc_str_prefix) != 0) [[unlikely]] {
                    const char* q = p + 1;
                    if (c == 'u' && q < end && *q == '8')
                        ++q;
                    bool is_raw = false;
                    if (opts.cpp_mode && ((c == 'R') || (q < end && *q == 'R'))) {
                        if (c != 'R')
                            ++q;
                        if (q < end && *q == '"')
                            is_raw = true;
                    }
                    if (is_raw) {
                        const char* r_end = scan_raw_string(q, end);
                        if (r_end != nullptr) {
                            p               = scan_ident_suffix(r_end, end);
                            std::size_t len = static_cast<std::size_t>(p - start);
                            sym_id_t    sym = interner.intern(std::string_view(start, len));
                            emit(tok_kind_t::str_lit, flags, rel, len, sym);
                            flags = tf_none;
                            continue;
                        }
                    } else if (c != 'R' && q < end && (*q == '"' || *q == '\'')) {
                        char        quote = *q;
                        const char* q_end = scan_quoted(q, end, quote);
                        p                 = scan_ident_suffix(q_end, end);
                        std::size_t len   = static_cast<std::size_t>(p - start);
                        sym_id_t    sym   = interner.intern(std::string_view(start, len));
                        emit(quote == '"' ? tok_kind_t::str_lit : tok_kind_t::char_lit, flags, rel, len, sym);
                        flags = tf_none;
                        continue;
                    }
                }

                ++p;
                while (p < end && is_ident_cont(static_cast<u8>(*p)))
                    ++p;

                std::size_t len = static_cast<std::size_t>(p - start);
                if (opts.cpp_mode && len >= 2u && len <= 6u) {
                    std::string_view sv(start, len);
                    tok_kind_t       alt = tok_kind_t::eof;
                    if (sv == "and")         alt = tok_kind_t::amp_amp;
                    else if (sv == "or")     alt = tok_kind_t::pipe_pipe;
                    else if (sv == "not")    alt = tok_kind_t::bang;
                    else if (sv == "bitand") alt = tok_kind_t::amp;
                    else if (sv == "bitor")  alt = tok_kind_t::pipe;
                    else if (sv == "xor")    alt = tok_kind_t::caret;
                    else if (sv == "compl")  alt = tok_kind_t::tilde;
                    else if (sv == "and_eq") alt = tok_kind_t::amp_eq;
                    else if (sv == "or_eq")  alt = tok_kind_t::pipe_eq;
                    else if (sv == "xor_eq") alt = tok_kind_t::caret_eq;
                    else if (sv == "not_eq") alt = tok_kind_t::bang_eq;
                    if (alt != tok_kind_t::eof) {
                        emit(alt, flags, rel, len);
                        flags = tf_none;
                        continue;
                    }
                }
                sym_id_t    sym = icache.lookup_or_intern(start, len, end, interner);
                emit(tok_kind_t::ident, flags, rel, len, sym);
                flags = tf_none;
                continue;
            }

            // 3. Unambiguous single-character punctuators (`;`, `,`, `?`, `~`).
            u8 spk = g_simple_punct[c];
            if (spk != 0) {
                emit(static_cast<tok_kind_t>(spk), flags, rel, 1u);
                flags = tf_none;
                ++p;
                continue;
            }

            // 4. Numbers.
            if ((cat & cc_digit) != 0) {
                const char* start = p++;
                while (p < end) {
                    u8 ch = static_cast<u8>(*p);
                    if (is_ident_cont(ch) || ch == '.') {
                        if ((ch == 'e' || ch == 'E' || ch == 'p' || ch == 'P')
                            && p + 1 < end && (p[1] == '+' || p[1] == '-')) {
                            p += 2;
                            continue;
                        }
                        ++p;
                    } else if (opts.cpp_mode && ch == '\'' && p + 1 < end
                               && is_ident_cont(static_cast<u8>(p[1]))) {
                        p += 2;
                    } else {
                        break;
                    }
                }
                std::size_t len = static_cast<std::size_t>(p - start);
                sym_id_t    sym = icache.lookup_or_intern(start, len, end, interner);
                emit(tok_kind_t::pp_number, flags, rel, len, sym);
                flags = tf_none;
                continue;
            }

            // 5. Brackets, comments, quotes, and multi-character punctuators.
            u8 cur_flags = flags;
            flags        = tf_none;

            switch (c) {
            case '(': emit_open(tok_kind_t::l_paren, cur_flags, rel); ++p; break;
            case ')': emit_close(tok_kind_t::r_paren, cur_flags, rel); ++p; break;
            case '[': emit_open(tok_kind_t::l_bracket, cur_flags, rel); ++p; break;
            case ']': emit_close(tok_kind_t::r_bracket, cur_flags, rel); ++p; break;
            case '{':
                if (opts.defer_bodies && brace_depth >= opts.defer_min_depth) {
                    const char* b_end = skip_lazy_brace_body(p, end, opts.cpp_mode);
                    std::size_t blen  = static_cast<std::size_t>(b_end - p);
                    emit(tok_kind_t::lazy_body, cur_flags, rel, blen, sym_invalid, static_cast<i64>(blen));
                    p = b_end;
                } else {
                    ++brace_depth;
                    emit_open(tok_kind_t::l_brace, cur_flags, rel);
                    ++p;
                }
                break;
            case '}':
                if (brace_depth > 0)
                    --brace_depth;
                emit_close(tok_kind_t::r_brace, cur_flags, rel);
                ++p;
                break;
            case '"':
            case '\'': {
                const char* start = p;
                const char* q_end = scan_quoted(p, end, static_cast<char>(c));
                p                 = scan_ident_suffix(q_end, end);
                std::size_t len   = static_cast<std::size_t>(p - start);
                sym_id_t    sym   = interner.intern(std::string_view(start, len));
                emit(c == '"' ? tok_kind_t::str_lit : tok_kind_t::char_lit, cur_flags, rel, len, sym);
                break;
            }
            case '/':
                if (p + 1 < end && p[1] == '/') {
                    flags          = static_cast<u8>(cur_flags | tf_space);
                    const void* nl = std::memchr(p + 2, '\n', static_cast<std::size_t>(end - (p + 2)));
                    p              = nl != nullptr ? static_cast<const char*>(nl) : end;
                } else if (p + 1 < end && p[1] == '*') {
                    flags            = static_cast<u8>(cur_flags | tf_space);
                    const char* st_p = p;
                    p               += 2;
                    bool closed      = false;
                    while (p < end) {
                        const void* hit = std::memchr(p, '*', static_cast<std::size_t>(end - p));
                        if (hit == nullptr) {
                            p = end;
                            break;
                        }
                        const char* s = static_cast<const char*>(hit);
                        if (s + 1 < end && s[1] == '/') {
                            p      = s + 2;
                            closed = true;
                            break;
                        }
                        p = s + 1;
                    }
                    if (!closed && diag != nullptr) {
                        u32 o = map_off_t<HasMap>(off_map, base_offset, static_cast<std::size_t>(st_p - data));
                        diag->error(span_t{o, o + 2u}, "unterminated block comment");
                    }
                } else if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::slash_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::slash, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case ':':
                if (opts.cpp_mode && p + 1 < end && p[1] == ':') {
                    emit(tok_kind_t::colon_colon, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::colon, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '.':
                if (p + 1 < end && is_digit(static_cast<u8>(p[1]))) {
                    const char* start = p++;
                    while (p < end) {
                        u8 ch = static_cast<u8>(*p);
                        if (is_ident_cont(ch) || ch == '.') {
                            if ((ch == 'e' || ch == 'E' || ch == 'p' || ch == 'P')
                                && p + 1 < end && (p[1] == '+' || p[1] == '-')) {
                                p += 2;
                                continue;
                            }
                            ++p;
                        } else {
                            break;
                        }
                    }
                    std::size_t len = static_cast<std::size_t>(p - start);
                    sym_id_t    sym = icache.lookup_or_intern(start, len, end, interner);
                    emit(tok_kind_t::pp_number, cur_flags, rel, len, sym);
                } else if (p + 2 < end && p[1] == '.' && p[2] == '.') {
                    emit(tok_kind_t::ellipsis, cur_flags, rel, 3u);
                    p += 3;
                } else if (opts.cpp_mode && p + 1 < end && p[1] == '*') {
                    emit(tok_kind_t::dot_star, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::dot, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '-':
                if (p + 1 < end && p[1] == '>') {
                    if (opts.cpp_mode && p + 2 < end && p[2] == '*') {
                        emit(tok_kind_t::arrow_star, cur_flags, rel, 3u);
                        p += 3;
                    } else {
                        emit(tok_kind_t::arrow, cur_flags, rel, 2u);
                        p += 2;
                    }
                } else if (p + 1 < end && p[1] == '-') {
                    emit(tok_kind_t::minus_minus, cur_flags, rel, 2u);
                    p += 2;
                } else if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::minus_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::minus, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '+':
                if (p + 1 < end && p[1] == '+') {
                    emit(tok_kind_t::plus_plus, cur_flags, rel, 2u);
                    p += 2;
                } else if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::plus_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::plus, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '*':
                if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::star_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::star, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '%':
                if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::percent_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::percent, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '!':
                if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::bang_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::bang, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '=':
                if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::eq_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::eq, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '&':
                if (p + 1 < end && p[1] == '&') {
                    emit(tok_kind_t::amp_amp, cur_flags, rel, 2u);
                    p += 2;
                } else if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::amp_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::amp, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '|':
                if (p + 1 < end && p[1] == '|') {
                    emit(tok_kind_t::pipe_pipe, cur_flags, rel, 2u);
                    p += 2;
                } else if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::pipe_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::pipe, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '^':
                if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::caret_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::caret, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '<':
                if (p + 1 < end && p[1] == '<') {
                    if (p + 2 < end && p[2] == '=') {
                        emit(tok_kind_t::less_less_eq, cur_flags, rel, 3u);
                        p += 3;
                    } else {
                        emit(tok_kind_t::less_less, cur_flags, rel, 2u);
                        p += 2;
                    }
                } else if (p + 1 < end && p[1] == '=') {
                    if (opts.cpp_mode && p + 2 < end && p[2] == '>') {
                        emit(tok_kind_t::spaceship, cur_flags, rel, 3u);
                        p += 3;
                    } else {
                        emit(tok_kind_t::less_eq, cur_flags, rel, 2u);
                        p += 2;
                    }
                } else {
                    emit(tok_kind_t::less, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '>':
                if (p + 1 < end && p[1] == '>') {
                    if (p + 2 < end && p[2] == '=') {
                        emit(tok_kind_t::greater_greater_eq, cur_flags, rel, 3u);
                        p += 3;
                    } else {
                        emit(tok_kind_t::greater_greater, cur_flags, rel, 2u);
                        p += 2;
                    }
                } else if (p + 1 < end && p[1] == '=') {
                    emit(tok_kind_t::greater_eq, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::greater, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            case '#':
                if ((cur_flags & tf_bol) != 0)
                    has_directives = true;
                if (p + 1 < end && p[1] == '#') {
                    emit(tok_kind_t::hash_hash, cur_flags, rel, 2u);
                    p += 2;
                } else {
                    emit(tok_kind_t::hash, cur_flags, rel, 1u);
                    ++p;
                }
                break;
            default: {
                sym_id_t sym = interner.intern(std::string_view(p, 1u));
                emit(tok_kind_t::other, cur_flags, rel, 1u, sym);
                ++p;
                break;
            }
            }
        }

        if (opts.emit_eof)
            emit(tok_kind_t::eof, tf_none, src_len, 0u);

        out.set_size_unchecked(static_cast<std::size_t>(dst - base_dst));
    }
};

bool can_split_parallel(std::string_view src) noexcept {
    if (src.find("/*") != std::string_view::npos)
        return false;
    if (src.find("R\"") != std::string_view::npos)
        return false;

    return true;
}

} // namespace

bool buffer_has_hash(std::string_view src) noexcept {
    return std::memchr(src.data(), '#', src.size()) != nullptr;
}

void link_bracket_tokens(std::span<token_t> tokens) {
    small_vec_t<u32, 64> stack;

    for (u32 i = 0; i < tokens.size(); ++i) {
        tok_kind_t k = tokens[i].kind;
        if (is_open_bracket(k)) {
            tokens[i].ival = 0;
            stack.push_back(i);
        } else if (is_close_bracket(k)) {
            tokens[i].ival = 0;
            if (!stack.empty() && matching_close(tokens[stack.back()].kind) == k) {
                u32 open_idx          = stack.back();
                stack.pop_back();
                i64 delta             = static_cast<i64>(i) - static_cast<i64>(open_idx);
                tokens[open_idx].ival = delta;
                tokens[i].ival        = -delta;
            }
        }
    }
}

bool lex_buffer_into(std::string_view    src,
                     u32                 base_offset,
                     interner_t&         interner,
                     pod_vec_t<token_t>& out,
                     diag_engine_t*      diag,
                     lex_options_t       opts) {
    spliced_buf_t spliced;
    const char*   data    = src.data();
    std::size_t   len     = src.size();
    const u32*    off_map = nullptr;

    if (buffer_has_line_splice(data, len)) {
        spliced = splice_lines(src);
        data    = spliced.text.data();
        len     = spliced.text.size();
        off_map = spliced.map.data();
    }

    constexpr std::size_t parallel_min_bytes = 256u * 1024u;
    if (opts.jobs > 1u && !opts.defer_bodies && len >= parallel_min_bytes
        && can_split_parallel(std::string_view(data, len))) {
        u32                      njobs = std::min<u32>(opts.jobs, 16u);
        std::vector<std::size_t> cuts;
        cuts.push_back(0u);

        std::size_t step = len / njobs;
        for (u32 j = 1u; j < njobs; ++j) {
            std::size_t target = j * step;
            const void* nl     = std::memchr(data + target, '\n', len - target);
            if (nl == nullptr)
                break;
            std::size_t pos = static_cast<std::size_t>(static_cast<const char*>(nl) - data) + 1u;
            if (pos > cuts.back() && pos < len)
                cuts.push_back(pos);
        }
        cuts.push_back(len);

        std::size_t nchunks = cuts.size() - 1u;
        if (nchunks > 1u) {
            interner_image_t                base_img = interner.export_image();
            interner_base_view_t            base_v   = base_img.view();
            std::vector<interner_t>         chunk_in(nchunks);
            std::vector<pod_vec_t<token_t>> chunk_toks(nchunks);
            std::vector<u8>                 chunk_dirs(nchunks, 0u);
            std::vector<std::thread>        threads;
            threads.reserve(nchunks);

            for (std::size_t c = 0; c < nchunks; ++c) {
                chunk_in[c].attach_base(base_v);
                threads.emplace_back([&, c]() {
                    std::size_t   s0  = cuts[c];
                    std::size_t   s1  = cuts[c + 1u];
                    lex_options_t sub = opts;
                    sub.jobs          = 1u;
                    sub.link_brackets = false;
                    sub.emit_eof      = false;

                    raw_lex_state_t st{
                        data + s0,
                        data + s1,
                        off_map != nullptr ? off_map + s0 : nullptr,
                        base_offset + (off_map != nullptr ? 0u : static_cast<u32>(s0)),
                        chunk_in[c],
                        nullptr,
                        sub,
                        {},
                        chunk_toks[c],
                        false,
                    };
                    if (off_map != nullptr)
                        st.run<true, false>();
                    else
                        st.run<false, false>();
                    chunk_dirs[c] = st.has_directives ? 1u : 0u;
                });
            }

            for (auto& th : threads)
                th.join();

            bool        has_dirs   = false;
            std::size_t total_toks = opts.emit_eof ? 1u : 0u;
            for (std::size_t c = 0; c < nchunks; ++c) {
                total_toks += chunk_toks[c].size();
                if (chunk_dirs[c] != 0)
                    has_dirs = true;
            }
            out.resize_uninit(total_toks);

            u32      base_cnt = base_v.count;
            token_t* out_p    = out.data();
            for (std::size_t c = 0; c < nchunks; ++c) {
                u32                   ov = chunk_in[c].overlay_size();
                std::vector<sym_id_t> remap(ov);
                for (u32 k = 0; k < ov; ++k)
                    remap[k] = interner.intern(chunk_in[c].view(base_cnt + k + 1u));

                std::size_t n = chunk_toks[c].size();
                if (ov == 0) {
                    if (n > 0)
                        std::memcpy(out_p, chunk_toks[c].data(), n * sizeof(token_t));
                    out_p += n;
                } else {
                    const token_t* src_p = chunk_toks[c].data();
                    for (std::size_t i = 0; i < n; ++i) {
                        token_t tok = src_p[i];
                        if (tok.sym > base_cnt)
                            tok.sym = remap[tok.sym - base_cnt - 1u];
                        *out_p++ = tok;
                    }
                }
            }

            if (opts.emit_eof) {
                write_tok_fast(out_p, tok_kind_t::eof, tf_none, 0u,
                               off_map != nullptr ? base_offset + off_map[len]
                                                  : base_offset + static_cast<u32>(len),
                               sym_invalid, 0);
            }
            if (opts.link_brackets)
                link_bracket_tokens(out.span());

            return has_dirs;
        }
    }

    raw_lex_state_t st{
        data,
        data + len,
        off_map,
        base_offset,
        interner,
        diag,
        opts,
        {},
        out,
        false,
    };

    if (off_map != nullptr) {
        if (opts.link_brackets)
            st.run<true, true>();
        else
            st.run<true, false>();
    } else {
        if (opts.link_brackets)
            st.run<false, true>();
        else
            st.run<false, false>();
    }

    return st.has_directives;
}

lex_result_t lex_buffer(std::string_view src,
                        u32              base_offset,
                        interner_t&      interner,
                        diag_engine_t*   diag,
                        lex_options_t    opts) {
    lex_result_t res;
    res.has_directives = lex_buffer_into(src, base_offset, interner, res.tokens, diag, opts);

    return res;
}

pod_vec_t<token_t> materialize_lazy_body(const token_t&      lazy_tok,
                                         const source_map_t& sm,
                                         interner_t&         interner,
                                         diag_engine_t*      diag,
                                         bool                cpp_mode) {
    assert(lazy_tok.kind == tok_kind_t::lazy_body);
    u32              blen = static_cast<u32>(lazy_tok.ival);
    std::string_view text = sm.slice(span_t{lazy_tok.offset, lazy_tok.offset + blen});

    lex_options_t opts;
    opts.link_brackets = true;
    opts.defer_bodies  = false;
    opts.emit_eof      = false;
    opts.cpp_mode      = cpp_mode;

    lex_result_t res = lex_buffer(text, lazy_tok.offset, interner, diag, opts);

    return std::move(res.tokens);
}

} // namespace xf
