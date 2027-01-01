#include "xf/front/sema_snapshot.hh"

#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#include <unordered_set>
#include <unistd.h>

#include "xf/front/parser.hh"
#include "xf/lex/token.hh"
#include "xf/support/diag.hh"
#include "xf/support/source_map.hh"
#include "xf/support/undo_log.hh"

namespace xf {

namespace {

constexpr u64 k_sema_cache_magic   = 0x584653454D413031ULL;
constexpr u32 k_sema_cache_version = 1u;

struct sema_cache_hdr_t {
    u64 magic         = k_sema_cache_magic;
    u32 version       = k_sema_cache_version;
    u32 reserved      = 0u;
    u32 concept_count = 0u;
    u32 var_count     = 0u;
};

struct disk_concept_rec_t {
    u64 h1    = 0u;
    u64 h2    = 0u;
    u8  state = 0u;
    u8  pad[7]{};
};

struct disk_var_rec_t {
    u64 h1        = 0u;
    u64 h2        = 0u;
    i64 ival      = 0;
    u8  type_kind = 0u;
    u8  quals     = 0u;
    u8  flags     = 0u;
    u8  pad[5]{};
};

inline std::size_t eval_shard_idx(u64 h1) noexcept {
    return static_cast<std::size_t>(h1 >> 20u) & (shared_tmpl_eval_cache_t::num_shards - 1u);
}

} // namespace

bool shared_tmpl_eval_cache_t::lookup_concept(u64 h1, u64 h2, bool& out_sat) const {
    if (h1 == 0u)
        return false;
    const shard_t& sh = shards[eval_shard_idx(h1)];
    std::lock_guard<std::mutex> lk(sh.mu);
    if (sh.concepts.empty())
        return false;
    std::size_t mask = sh.concepts.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h1) & mask;
    for (;;) {
        const concept_slot_t& s = sh.concepts[idx];
        if (s.state == 0u)
            return false;
        if (s.h1 == h1 && s.h2 == h2) {
            out_sat = (s.state == 2u);
            concept_hits.fetch_add(1u, std::memory_order_relaxed);
            return true;
        }
        idx = (idx + 1u) & mask;
    }
}

void shared_tmpl_eval_cache_t::store_concept(u64 h1, u64 h2, bool sat) {
    if (h1 == 0u)
        return;
    shard_t& sh = shards[eval_shard_idx(h1)];
    std::lock_guard<std::mutex> lk(sh.mu);
    if (sh.concepts.empty() || (sh.concept_count + 1u) * 2u > sh.concepts.size()) {
        std::size_t                 ncap = sh.concepts.empty() ? 128u : sh.concepts.size() * 2u;
        std::vector<concept_slot_t> ntab(ncap);
        std::size_t                 nmask = ncap - 1u;
        for (const concept_slot_t& old : sh.concepts) {
            if (old.state == 0u)
                continue;
            std::size_t ni = static_cast<std::size_t>(old.h1) & nmask;
            while (ntab[ni].state != 0u)
                ni = (ni + 1u) & nmask;
            ntab[ni] = old;
        }
        sh.concepts.swap(ntab);
    }
    std::size_t mask = sh.concepts.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h1) & mask;
    for (;;) {
        concept_slot_t& s = sh.concepts[idx];
        if (s.state == 0u) {
            s.h1    = h1;
            s.h2    = h2;
            s.state = sat ? 2u : 1u;
            ++sh.concept_count;
            concept_stores.fetch_add(1u, std::memory_order_relaxed);
            return;
        }
        if (s.h1 == h1 && s.h2 == h2)
            return;
        idx = (idx + 1u) & mask;
    }
}

bool shared_tmpl_eval_cache_t::lookup_var(u64 h1, u64 h2, var_val_t& out_val) const {
    if (h1 == 0u)
        return false;
    const shard_t& sh = shards[eval_shard_idx(h1)];
    std::lock_guard<std::mutex> lk(sh.mu);
    if (sh.vars.empty())
        return false;
    std::size_t mask = sh.vars.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h1) & mask;
    for (;;) {
        const var_slot_t& s = sh.vars[idx];
        if ((s.flags & 1u) == 0u)
            return false;
        if (s.h1 == h1 && s.h2 == h2) {
            out_val.ival        = s.ival;
            out_val.type_kind   = s.type_kind;
            out_val.quals       = s.quals;
            out_val.is_unsigned = (s.flags & 2u) != 0u;
            var_hits.fetch_add(1u, std::memory_order_relaxed);
            return true;
        }
        idx = (idx + 1u) & mask;
    }
}

void shared_tmpl_eval_cache_t::store_var(u64 h1, u64 h2, const var_val_t& val) {
    if (h1 == 0u)
        return;
    shard_t& sh = shards[eval_shard_idx(h1)];
    std::lock_guard<std::mutex> lk(sh.mu);
    if (sh.vars.empty() || (sh.var_count + 1u) * 2u > sh.vars.size()) {
        std::size_t             ncap = sh.vars.empty() ? 128u : sh.vars.size() * 2u;
        std::vector<var_slot_t> ntab(ncap);
        std::size_t             nmask = ncap - 1u;
        for (const var_slot_t& old : sh.vars) {
            if ((old.flags & 1u) == 0u)
                continue;
            std::size_t ni = static_cast<std::size_t>(old.h1) & nmask;
            while ((ntab[ni].flags & 1u) != 0u)
                ni = (ni + 1u) & nmask;
            ntab[ni] = old;
        }
        sh.vars.swap(ntab);
    }
    std::size_t mask = sh.vars.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h1) & mask;
    for (;;) {
        var_slot_t& s = sh.vars[idx];
        if ((s.flags & 1u) == 0u) {
            s.h1        = h1;
            s.h2        = h2;
            s.ival      = val.ival;
            s.type_kind = val.type_kind;
            s.quals     = val.quals;
            s.flags     = static_cast<u8>(1u | (val.is_unsigned ? 2u : 0u));
            ++sh.var_count;
            var_stores.fetch_add(1u, std::memory_order_relaxed);
            return;
        }
        if (s.h1 == h1 && s.h2 == h2)
            return;
        idx = (idx + 1u) & mask;
    }
}

bool shared_tmpl_eval_cache_t::contains_sema_odr(u64 h1, u64 h2) const {
    if (h1 == 0u)
        return false;
    const shard_t& sh = shards[eval_shard_idx(h1)];
    std::lock_guard<std::mutex> lk(sh.mu);
    if (sh.odr_fns.empty())
        return false;
    std::size_t mask = sh.odr_fns.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h1) & mask;
    for (;;) {
        const odr_fn_slot_t& s = sh.odr_fns[idx];
        if (s.h1 == 0u)
            return false;
        if (s.h1 == h1 && s.h2 == h2) {
            sema_odr_hits.fetch_add(1u, std::memory_order_relaxed);
            return true;
        }
        idx = (idx + 1u) & mask;
    }
}

void shared_tmpl_eval_cache_t::publish_sema_odr(u64 h1, u64 h2) {
    if (h1 == 0u)
        return;
    shard_t& sh = shards[eval_shard_idx(h1)];
    std::lock_guard<std::mutex> lk(sh.mu);
    if (sh.odr_fns.empty() || (sh.odr_fn_count + 1u) * 2u > sh.odr_fns.size()) {
        std::size_t                ncap = sh.odr_fns.empty() ? 128u : sh.odr_fns.size() * 2u;
        std::vector<odr_fn_slot_t> ntab(ncap);
        std::size_t                nmask = ncap - 1u;
        for (const odr_fn_slot_t& old : sh.odr_fns) {
            if (old.h1 == 0u)
                continue;
            std::size_t ni = static_cast<std::size_t>(old.h1) & nmask;
            while (ntab[ni].h1 != 0u)
                ni = (ni + 1u) & nmask;
            ntab[ni] = old;
        }
        sh.odr_fns.swap(ntab);
    }
    std::size_t mask = sh.odr_fns.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h1) & mask;
    for (;;) {
        odr_fn_slot_t& s = sh.odr_fns[idx];
        if (s.h1 == 0u) {
            s.h1 = h1;
            s.h2 = h2;
            ++sh.odr_fn_count;
            sema_odr_stores.fetch_add(1u, std::memory_order_relaxed);
            return;
        }
        if (s.h1 == h1 && s.h2 == h2)
            return;
        idx = (idx + 1u) & mask;
    }
}

bool shared_tmpl_eval_cache_t::load_file(std::string_view path) {
    std::string   pstr(path);
    std::ifstream ifs(pstr, std::ios::binary);
    if (!ifs)
        return false;
    sema_cache_hdr_t hdr{};
    if (!ifs.read(reinterpret_cast<char*>(&hdr), sizeof(hdr)))
        return false;
    if (hdr.magic != k_sema_cache_magic || hdr.version != k_sema_cache_version)
        return false;
    if (hdr.concept_count > 1000000u || hdr.var_count > 1000000u)
        return false;

    std::vector<disk_concept_rec_t> crecs(hdr.concept_count);
    if (hdr.concept_count > 0u
        && !ifs.read(reinterpret_cast<char*>(crecs.data()),
                     static_cast<std::streamsize>(crecs.size() * sizeof(disk_concept_rec_t)))) {
        return false;
    }
    std::vector<disk_var_rec_t> vrecs(hdr.var_count);
    if (hdr.var_count > 0u
        && !ifs.read(reinterpret_cast<char*>(vrecs.data()),
                     static_cast<std::streamsize>(vrecs.size() * sizeof(disk_var_rec_t)))) {
        return false;
    }

    for (const disk_concept_rec_t& r : crecs) {
        if (r.h1 != 0u && (r.state == 1u || r.state == 2u))
            store_concept(r.h1, r.h2, r.state == 2u);
    }
    for (const disk_var_rec_t& r : vrecs) {
        if (r.h1 != 0u && (r.flags & 1u) != 0u) {
            var_val_t v;
            v.ival        = r.ival;
            v.type_kind   = static_cast<type_kind_t>(r.type_kind);
            v.quals       = r.quals;
            v.is_unsigned = (r.flags & 2u) != 0u;
            store_var(r.h1, r.h2, v);
        }
    }
    return true;
}

bool shared_tmpl_eval_cache_t::save_file(std::string_view path) const {
    std::vector<disk_concept_rec_t> crecs;
    std::vector<disk_var_rec_t>     vrecs;
    for (const shard_t& sh : shards) {
        std::lock_guard<std::mutex> lk(sh.mu);
        for (const concept_slot_t& s : sh.concepts) {
            if (s.state != 0u)
                crecs.push_back(disk_concept_rec_t{s.h1, s.h2, s.state, {}});
        }
        for (const var_slot_t& s : sh.vars) {
            if ((s.flags & 1u) != 0u) {
                vrecs.push_back(disk_var_rec_t{s.h1, s.h2, s.ival,
                                               static_cast<u8>(s.type_kind), s.quals, s.flags, {}});
            }
        }
    }
    if (crecs.empty() && vrecs.empty())
        return true;

    std::string   tmp_path = std::string(path) + ".tmp." + std::to_string(static_cast<u64>(::getpid()));
    std::ofstream ofs(tmp_path, std::ios::binary | std::ios::trunc);
    if (!ofs)
        return false;

    sema_cache_hdr_t hdr{};
    hdr.concept_count = static_cast<u32>(crecs.size());
    hdr.var_count     = static_cast<u32>(vrecs.size());
    ofs.write(reinterpret_cast<const char*>(&hdr), sizeof(hdr));
    if (!crecs.empty()) {
        ofs.write(reinterpret_cast<const char*>(crecs.data()),
                  static_cast<std::streamsize>(crecs.size() * sizeof(disk_concept_rec_t)));
    }
    if (!vrecs.empty()) {
        ofs.write(reinterpret_cast<const char*>(vrecs.data()),
                  static_cast<std::streamsize>(vrecs.size() * sizeof(disk_var_rec_t)));
    }
    ofs.flush();
    if (!ofs) {
        std::remove(tmp_path.c_str());
        return false;
    }
    ofs.close();
    if (std::rename(tmp_path.c_str(), std::string(path).c_str()) != 0) {
        std::remove(tmp_path.c_str());
        return false;
    }
    return true;
}

sema_snapshot_t::~sema_snapshot_t() {
    if (tu != nullptr) {
        tu->sema_arena.unprotect_read_write();
        tu->ast_arena.unprotect_read_write();
    }
}

namespace {

void freeze_decl(decl_t* d, type_system_t& ts) noexcept;
void freeze_tmpl(template_decl_t* t, type_system_t& ts) noexcept;
void freeze_record(record_decl_t* r, type_system_t& ts) noexcept;

void freeze_enum(enum_decl_t* e, type_system_t& ts) noexcept {
    if (e == nullptr || e->is_frozen)
        return;
    e->is_frozen = true;
    ts.mark_frozen_type(e->self_type);
    ts.mark_frozen_type(e->underlying);
}

void freeze_record(record_decl_t* r, type_system_t& ts) noexcept {
    if (r == nullptr || r->is_frozen)
        return;
    r->is_frozen = true;
    ts.mark_frozen_type(r->self_type);
    freeze_decl(r->self_decl, ts);
    for (u32 i = 0u; i < r->field_count; ++i)
        ts.mark_frozen_type(r->fields[i].type);
    for (u32 i = 0u; i < r->base_count; ++i)
        freeze_record(r->bases[i].base, ts);
    for (u32 i = 0u; i < r->method_count; ++i)
        freeze_decl(r->methods[i], ts);
    for (u32 i = 0u; i < r->static_member_count; ++i)
        freeze_decl(r->static_members[i], ts);
    for (u32 i = 0u; i < r->nested_decl_count; ++i)
        freeze_decl(r->nested_decls[i], ts);
    for (u32 i = 0u; i < r->friend_class_count; ++i)
        freeze_record(r->friend_classes[i], ts);
    for (u32 i = 0u; i < r->friend_func_count; ++i)
        freeze_decl(r->friend_funcs[i], ts);
    for (u32 i = 0u; i < r->member_template_count; ++i)
        freeze_tmpl(r->member_templates[i], ts);
    freeze_decl(r->dtor, ts);
    freeze_decl(r->default_ctor, ts);
    freeze_decl(r->copy_ctor, ts);
    freeze_decl(r->move_ctor, ts);
    freeze_decl(r->copy_assign, ts);
    freeze_decl(r->move_assign, ts);
    if (r->tmpl_info != nullptr) {
        freeze_tmpl(r->tmpl_info->primary, ts);
        for (u32 i = 0u; i < r->tmpl_info->arg_count; ++i) {
            if (r->tmpl_info->args[i].kind == tmpl_arg_kind_t::type_arg)
                ts.mark_frozen_type(r->tmpl_info->args[i].type);
        }
    }
}

void freeze_decl(decl_t* d, type_system_t& ts) noexcept {
    for (; d != nullptr; d = d->next_overload) {
        if ((d->flags & decl_flag_frozen) != 0)
            return;
        d->flags |= decl_flag_frozen;
        ts.mark_frozen_type(d->type);
        if (d->kind == decl_kind_t::record_decl) {
            freeze_record(d->record, ts);
        } else if (d->kind == decl_kind_t::enum_decl) {
            freeze_enum(d->enm, ts);
        } else if (d->kind == decl_kind_t::func_decl) {
            for (u32 i = 0u; i < d->fn.param_count; ++i)
                freeze_decl(d->fn.params[i], ts);
        } else if (d->kind == decl_kind_t::using_decl) {
            freeze_decl(d->using_target, ts);
        } else if (d->kind == decl_kind_t::template_decl) {
            freeze_tmpl(d->tmpl, ts);
        } else if (d->kind == decl_kind_t::typedef_decl && d->type != nullptr) {
            type_t* u = d->type->non_ref()->unq;
            if (u->is_record())
                freeze_record(u->record, ts);
            else if (u->is_enum())
                freeze_enum(u->enm, ts);
        }
        if (d->tmpl_info != nullptr)
            freeze_tmpl(d->tmpl_info->primary, ts);
    }
}

void freeze_tmpl(template_decl_t* t, type_system_t& ts) noexcept {
    for (; t != nullptr; t = t->next_overload) {
        if (t->is_frozen)
            return;
        t->is_frozen = true;
        for (template_inst_entry_t* e = t->insts; e != nullptr; e = e->next) {
            ts.mark_frozen_type(e->res_type);
            if (e->res_type != nullptr) {
                type_t* u = e->res_type->non_ref()->unq;
                if (u->is_record())
                    freeze_record(u->record, ts);
                else if (u->is_enum())
                    freeze_enum(u->enm, ts);
            }
            freeze_decl(e->res_decl, ts);
        }
        freeze_tmpl(t->alias_target, ts);
        freeze_tmpl(t->guides, ts);
        freeze_tmpl(t->ool_nested, ts);
        freeze_tmpl(t->ool_methods, ts);
        freeze_tmpl(t->ool_statics, ts);
    }
}

void collect_namespaces(ns_decl_t*                        ns,
                        std::vector<ns_decl_t*>&          out,
                        std::unordered_set<const void*>&  seen) {
    if (ns == nullptr || !seen.insert(ns).second)
        return;
    out.push_back(ns);
    for (ns_member_t* m = ns->members; m != nullptr; m = m->next) {
        if (m->sub_ns != nullptr)
            collect_namespaces(m->sub_ns, out, seen);
    }
    if (ns->hash_slots != nullptr) {
        for (u32 i = 0u; i < ns->hash_cap; ++i) {
            if (ns->hash_slots[i].sub_ns != nullptr)
                collect_namespaces(ns->hash_slots[i].sub_ns, out, seen);
        }
    }
    for (u32 i = 0u; i < ns->using_ns_count; ++i)
        collect_namespaces(ns->using_ns[i], out, seen);
}

} // namespace

void link_snapshot_brackets(std::span<token_t> toks) noexcept {
    std::vector<std::size_t> stk;
    stk.reserve(64u);
    for (std::size_t i = 0u; i < toks.size(); ++i) {
        tok_kind_t k = toks[i].kind;
        if (is_open_bracket(k)) {
            toks[i].ival = 0;
            stk.push_back(i);
        } else if (is_close_bracket(k)) {
            toks[i].ival = 0;
            if (!stk.empty() && matching_close(toks[stk.back()].kind) == k) {
                std::size_t open_i = stk.back();
                stk.pop_back();
                i64 delta         = static_cast<i64>(i - open_i);
                toks[open_i].ival = delta;
                toks[i].ival      = -delta;
            }
        }
    }
}

std::shared_ptr<const sema_snapshot_t> build_sema_snapshot(
    u64                         prefix_key,
    std::span<const token_t>    prefix_toks_in,
    const interner_t&           src_interner,
    const interner_base_view_t* xfi_base,
    bool                        char_is_signed,
    bool                        cpp_mode) {
    if (prefix_toks_in.empty())
        return nullptr;

    auto snap              = std::make_shared<sema_snapshot_t>();
    snap->prefix_key       = prefix_key;
    snap->prefix_tok_count = prefix_toks_in.size();
    snap->char_is_signed   = char_is_signed;
    snap->cpp_mode         = cpp_mode;

    interner_t snap_interner;
    u32        base_lim = 0u;
    if (xfi_base != nullptr) {
        snap_interner.attach_base(*xfi_base);
        base_lim = snap_interner.base_size();
    }

    // Copy prefix tokens and remap any symbols above the shared .xfi base into `snap_interner`.
    snap->prefix_toks.resize(prefix_toks_in.size() + 1u);
    std::vector<sym_id_t> sym_map(src_interner.size() + 1u, sym_invalid);
    for (std::size_t i = 0u; i < prefix_toks_in.size(); ++i) {
        token_t t = prefix_toks_in[i];
        t.offset  = 0u;
        t.aux     = 0u;
        if (t.sym != sym_invalid && t.sym > base_lim) {
            sym_id_t mapped = sym_map[t.sym];
            if (mapped == sym_invalid) {
                mapped         = snap_interner.intern(src_interner.view(t.sym));
                sym_map[t.sym] = mapped;
            }
            t.sym = mapped;
        }
        snap->prefix_toks[i] = t;
    }
    snap->prefix_toks[prefix_toks_in.size()] =
        token_t{tok_kind_t::eof, tf_none, 0u, 0u, sym_invalid, 0u, 0};

    source_map_t  sm;
    diag_engine_t diag(sm);
    snap->tu = std::make_unique<tu_t>(char_is_signed, cpp_mode);
    undo_log_t undo;
    sema_t     sema(*snap->tu, snap_interner, diag, undo);
    parser_t   parser(snap->prefix_toks, sema);

    // Parse prefix declarations without finalizing lazy special members yet (preserves exact
    // end-of-TU instantiation order so consumer TUs emit bit-for-bit identical object files).
    parser.parse_translation_unit(false);
    if (diag.has_errors())
        return nullptr;

    // Collect all reachable namespaces (parent before child).
    std::unordered_set<const void*> ns_seen;
    collect_namespaces(snap->tu->global_ns, snap->all_namespaces, ns_seen);

    // Pre-materialize lazy record caches and self_decl before freezing arenas read-only.
    for (record_decl_t* r : snap->tu->records) {
        sema.ensure_self_decl(r);
        snap->tu->types.prebuild_record_indices(r);
    }

    for (record_decl_t* r : snap->tu->records)
        freeze_record(r, snap->tu->types);
    for (decl_t* d : snap->tu->decls)
        freeze_decl(d, snap->tu->types);
    for (ns_decl_t* ns : snap->all_namespaces) {
        ns->is_frozen = true;
        for (ns_member_t* m = ns->members; m != nullptr; m = m->next) {
            freeze_decl(m->decl, snap->tu->types);
            freeze_tmpl(m->tmpl, snap->tu->types);
        }
        if (ns->hash_slots != nullptr) {
            for (u32 i = 0u; i < ns->hash_cap; ++i) {
                freeze_decl(ns->hash_slots[i].decl, snap->tu->types);
                freeze_decl(ns->hash_slots[i].tag, snap->tu->types);
                freeze_tmpl(ns->hash_slots[i].tmpl, snap->tu->types);
            }
        }
    }

    sema.capture_snapshot_state(*snap);
    for (const auto& [sym, d] : snap->file_ord_decls)
        freeze_decl(d, snap->tu->types);
    for (const auto& [sym, d] : snap->file_tag_decls)
        freeze_decl(d, snap->tu->types);
    for (decl_t* d : snap->pending_lazy_methods)
        freeze_decl(d, snap->tu->types);
    for (const auto& p : snap->pending_func_tmpls) {
        freeze_decl(p.fn, snap->tu->types);
        freeze_tmpl(p.tmpl, snap->tu->types);
    }

    snap->tu->types.mark_all_frozen_types();
    snap->interner_img = snap_interner.export_image();

    // Hardware-enforce immutability under XF_VERIFY_MEMO (mprotect PROT_READ).
    snap->tu->sema_arena.protect_read_only();
    snap->tu->ast_arena.protect_read_only();
    snap->valid = true;

    return snap;
}

} // namespace xf
