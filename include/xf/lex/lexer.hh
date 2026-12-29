#pragma once

#include <cstddef>
#include <span>
#include <string_view>

#include "xf/lex/token.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/pod_vec.hh"
#include "xf/support/source_map.hh"
#include "xf/support/types.hh"

namespace xf {

struct lex_options_t {
    bool link_brackets   = true;
    bool defer_bodies    = false;
    u32  defer_min_depth = 1u;   // brace depth at which `{...}` becomes lazy_body
    u32  jobs            = 1u;   // > 1 enables parallel chunk lexing on >= 256 KiB buffers
    bool emit_eof        = true;
    bool cpp_mode        = true; // enables `<=>`, `.*`, `->*`, `::`, raw strings, `'` digit sep
};

struct lex_result_t {
    pod_vec_t<token_t> tokens;
    bool               has_directives = false;
};

// Fast check whether a buffer contains '#' (enables zero-copy PP bypass).
bool buffer_has_hash(std::string_view src) noexcept;

// Link matching (), {}, [] jump deltas in token_t::ival.
void link_bracket_tokens(std::span<token_t> tokens);

// Lex a single NUL-terminated buffer starting at `base_offset`.
lex_result_t lex_buffer(std::string_view src,
                        u32              base_offset,
                        interner_t&      interner,
                        diag_engine_t*   diag = nullptr,
                        lex_options_t    opts = {});

// Lex directly into a caller-owned reusable token buffer (avoids remapping).
bool lex_buffer_into(std::string_view    src,
                     u32                 base_offset,
                     interner_t&         interner,
                     pod_vec_t<token_t>& out,
                     diag_engine_t*      diag = nullptr,
                     lex_options_t       opts = {});

// Materialize a tok_kind_t::lazy_body token back into its token stream.
pod_vec_t<token_t> materialize_lazy_body(const token_t&      lazy_tok,
                                         const source_map_t& sm,
                                         interner_t&         interner,
                                         diag_engine_t*      diag = nullptr,
                                         bool                cpp_mode = true);

} // namespace xf
