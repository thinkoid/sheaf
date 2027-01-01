#pragma once

#include <span>

#include "xf/front/ast.hh"
#include "xf/front/template.hh"
#include "xf/lex/token.hh"
#include "xf/support/hash.hh"
#include "xf/support/interner.hh"

namespace xf {

inline u64 hash_token_spellings(u64 h, std::span<const token_t> toks, const interner_t& interner) noexcept {
    const std::size_t n = toks.size();
    h = hash_u64(h ^ static_cast<u64>(n));
    const std::size_t head_end = (n < 48u) ? n : 48u;
    const std::size_t tail_beg = (n > 16u && (n - 16u) > head_end) ? (n - 16u) : head_end;

    for (std::size_t i = 0u; i < head_end; ++i) {
        const token_t& t = toks[i];
        h = hash_u64(h ^ static_cast<u64>(t.kind));
        if (t.sym != sym_invalid)
            h = hash_u64(h ^ hash_str(interner.view(t.sym)));
    }
    // Pack up to 8 middle token kinds per 64-bit mix word (avoids per-token 64-bit multiply).
    u64 word = 0u;
    u32 lane = 0u;
    for (std::size_t i = head_end; i < tail_beg; ++i) {
        word |= static_cast<u64>(static_cast<u8>(toks[i].kind)) << (lane * 8u);
        if (++lane == 8u) {
            h    = hash_u64(h ^ word);
            word = 0u;
            lane = 0u;
        }
    }
    if (lane != 0u)
        h = hash_u64(h ^ word);

    for (std::size_t i = tail_beg; i < n; ++i) {
        const token_t& t = toks[i];
        h = hash_u64(h ^ static_cast<u64>(t.kind));
        if (t.sym != sym_invalid)
            h = hash_u64(h ^ hash_str(interner.view(t.sym)));
    }

    return h;
}

// Compute a TU-independent content hash of a LinkOnceOdr / WeakOdr function's source definition.
// Returns 0 if the declaration is not eligible for content-addressed cross-TU ODR sharing.
inline u64 hash_odr_decl_def(const decl_t* d, const interner_t& interner) noexcept {
    if (d == nullptr || d->kind != decl_kind_t::func_decl)
        return 0u;

    u64 h = 0x517cc1b727220a95ULL;
    h     = hash_u64(h ^ static_cast<u64>(d->cxx_flags & (df_ctor | df_dtor | df_virtual | df_constexpr | df_consteval)));

    if (d->fn.lazy_env != nullptr && d->fn.lazy_env->tok_base != nullptr) {
        const lazy_method_env_t* env = d->fn.lazy_env;
        bool                     any = false;
        if (d->fn.init_tok_end > d->fn.init_tok_start && d->fn.init_tok_end <= env->tok_len) {
            h   = hash_token_spellings(h, std::span<const token_t>(env->tok_base + d->fn.init_tok_start,
                                                                   d->fn.init_tok_end - d->fn.init_tok_start),
                                       interner);
            any = true;
        }
        if (d->fn.body_tok_end > d->fn.body_tok_start && d->fn.body_tok_end <= env->tok_len) {
            h   = hash_token_spellings(h, std::span<const token_t>(env->tok_base + d->fn.body_tok_start,
                                                                   d->fn.body_tok_end - d->fn.body_tok_start),
                                       interner);
            any = true;
        }
        if (any)
            return h == 0u ? 1u : h;
    }

    if (d->tmpl_info != nullptr && d->tmpl_info->primary != nullptr) {
        const template_decl_t* p = d->tmpl_info->primary;
        if (p->tok_base != nullptr && p->decl_tok_end > p->decl_tok_start && p->decl_tok_end <= p->tok_len) {
            u64 th = p->odr_def_hash;
            if (th == 0u) {
                th = hash_token_spellings(0x243f6a8885a308d3ULL,
                                          std::span<const token_t>(p->tok_base + p->decl_tok_start,
                                                                   p->decl_tok_end - p->decl_tok_start),
                                          interner);
                if (th == 0u)
                    th = 1u;
                if (!p->is_frozen)
                    p->odr_def_hash = th;
            }
            h = hash_u64(h ^ th);
            return h == 0u ? 1u : h;
        }
    }

    if (d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr
        && d->parent_rec->tmpl_info->primary != nullptr) {
        const template_decl_t* p = d->parent_rec->tmpl_info->primary;
        if (p->tok_base != nullptr && p->decl_tok_end > p->decl_tok_start && p->decl_tok_end <= p->tok_len) {
            // Mix primary class template tokens length + start/end + method name so out-of-line & defaulted
            // member functions of class templates get a stable definition digest without scanning huge bodies.
            u64 ch = p->odr_cls_sample_hash;
            if (ch == 0u) {
                u32 sample_n = (p->decl_tok_end - p->decl_tok_start) < 64u ? (p->decl_tok_end - p->decl_tok_start) : 64u;
                ch = hash_u64(static_cast<u64>(p->decl_tok_end - p->decl_tok_start));
                ch = hash_token_spellings(ch, std::span<const token_t>(p->tok_base + p->decl_tok_start, sample_n), interner);
                if (ch == 0u)
                    ch = 1u;
                if (!p->is_frozen)
                    p->odr_cls_sample_hash = ch;
            }
            h = hash_u64(h ^ ch);
            if (d->name != sym_invalid)
                h = hash_u64(h ^ hash_str(interner.view(d->name)));
            h = hash_u64(h ^ d->parent_rec->size ^ (static_cast<u64>(d->parent_rec->align) << 32));
            return h == 0u ? 1u : h;
        }
    }

    return 0u;
}

} // namespace xf
