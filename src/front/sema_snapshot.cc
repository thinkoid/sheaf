#include "xf/front/sema_snapshot.hh"

#include <unordered_set>

#include "xf/front/parser.hh"
#include "xf/lex/token.hh"
#include "xf/support/diag.hh"
#include "xf/support/source_map.hh"
#include "xf/support/undo_log.hh"

namespace xf {

sema_snapshot_t::~sema_snapshot_t() {
    if (tu != nullptr) {
        tu->sema_arena.unprotect_read_write();
        tu->ast_arena.unprotect_read_write();
    }
}

namespace {

void freeze_decl(decl_t* d, type_system_t& ts, std::unordered_set<const void*>& seen) noexcept;
void freeze_tmpl(template_decl_t* t, type_system_t& ts, std::unordered_set<const void*>& seen) noexcept;
void freeze_record(record_decl_t* r, type_system_t& ts, std::unordered_set<const void*>& seen) noexcept;

void freeze_enum(enum_decl_t* e, type_system_t& ts, std::unordered_set<const void*>& seen) noexcept {
    if (e == nullptr || !seen.insert(e).second)
        return;
    e->is_frozen = true;
    ts.mark_frozen_type(e->self_type);
    ts.mark_frozen_type(e->underlying);
}

void freeze_record(record_decl_t* r, type_system_t& ts, std::unordered_set<const void*>& seen) noexcept {
    if (r == nullptr || !seen.insert(r).second)
        return;
    r->is_frozen = true;
    ts.mark_frozen_type(r->self_type);
    freeze_decl(r->self_decl, ts, seen);
    for (u32 i = 0u; i < r->field_count; ++i)
        ts.mark_frozen_type(r->fields[i].type);
    for (u32 i = 0u; i < r->base_count; ++i)
        freeze_record(r->bases[i].base, ts, seen);
    for (u32 i = 0u; i < r->method_count; ++i)
        freeze_decl(r->methods[i], ts, seen);
    for (u32 i = 0u; i < r->static_member_count; ++i)
        freeze_decl(r->static_members[i], ts, seen);
    for (u32 i = 0u; i < r->nested_decl_count; ++i)
        freeze_decl(r->nested_decls[i], ts, seen);
    for (u32 i = 0u; i < r->friend_func_count; ++i)
        freeze_decl(r->friend_funcs[i], ts, seen);
    for (u32 i = 0u; i < r->member_template_count; ++i)
        freeze_tmpl(r->member_templates[i], ts, seen);
    freeze_decl(r->dtor, ts, seen);
    freeze_decl(r->default_ctor, ts, seen);
    freeze_decl(r->copy_ctor, ts, seen);
    freeze_decl(r->move_ctor, ts, seen);
    freeze_decl(r->copy_assign, ts, seen);
    freeze_decl(r->move_assign, ts, seen);
    if (r->tmpl_info != nullptr) {
        freeze_tmpl(r->tmpl_info->primary, ts, seen);
        for (u32 i = 0u; i < r->tmpl_info->arg_count; ++i) {
            if (r->tmpl_info->args[i].kind == tmpl_arg_kind_t::type_arg)
                ts.mark_frozen_type(r->tmpl_info->args[i].type);
        }
    }
}

void freeze_decl(decl_t* d, type_system_t& ts, std::unordered_set<const void*>& seen) noexcept {
    for (; d != nullptr; d = d->next_overload) {
        if (!seen.insert(d).second)
            return;
        d->flags |= decl_flag_frozen;
        ts.mark_frozen_type(d->type);
        if (d->kind == decl_kind_t::record_decl) {
            freeze_record(d->record, ts, seen);
        } else if (d->kind == decl_kind_t::enum_decl) {
            freeze_enum(d->enm, ts, seen);
        } else if (d->kind == decl_kind_t::func_decl) {
            for (u32 i = 0u; i < d->fn.param_count; ++i)
                freeze_decl(d->fn.params[i], ts, seen);
        } else if (d->kind == decl_kind_t::using_decl) {
            freeze_decl(d->using_target, ts, seen);
        } else if (d->kind == decl_kind_t::template_decl) {
            freeze_tmpl(d->tmpl, ts, seen);
        } else if (d->kind == decl_kind_t::typedef_decl && d->type != nullptr) {
            type_t* u = d->type->non_ref()->unq;
            if (u->is_record())
                freeze_record(u->record, ts, seen);
            else if (u->is_enum())
                freeze_enum(u->enm, ts, seen);
        }
        if (d->tmpl_info != nullptr)
            freeze_tmpl(d->tmpl_info->primary, ts, seen);
    }
}

void freeze_tmpl(template_decl_t* t, type_system_t& ts, std::unordered_set<const void*>& seen) noexcept {
    for (; t != nullptr; t = t->next_overload) {
        if (!seen.insert(t).second)
            return;
        t->is_frozen = true;
        for (template_inst_entry_t* e = t->insts; e != nullptr; e = e->next) {
            ts.mark_frozen_type(e->res_type);
            if (e->res_type != nullptr) {
                type_t* u = e->res_type->non_ref()->unq;
                if (u->is_record())
                    freeze_record(u->record, ts, seen);
                else if (u->is_enum())
                    freeze_enum(u->enm, ts, seen);
            }
            freeze_decl(e->res_decl, ts, seen);
        }
        freeze_tmpl(t->ool_nested, ts, seen);
        freeze_tmpl(t->ool_methods, ts, seen);
        freeze_tmpl(t->ool_statics, ts, seen);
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
    link_snapshot_brackets(snap->prefix_toks);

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

    // Eagerly complete tiny std iterator wrappers (`__wrap_iter<T*>`) referenced by completed
    // container signatures (e.g. `vector<T>::begin()`) so consumer TUs don't bail out completing them.
    {
        sym_id_t s_wrap_iter = snap_interner.find("__wrap_iter");
        if (s_wrap_iter != sym_invalid) {
            std::vector<record_decl_t*> inc_recs;
            for (record_decl_t* r : snap->tu->records) {
                if (r != nullptr && !r->is_complete && r->name == s_wrap_iter
                    && r->tmpl_info != nullptr && r->tmpl_info->primary != nullptr) {
                    inc_recs.push_back(r);
                }
            }
            for (record_decl_t* r : inc_recs) {
                if (!r->is_complete)
                    sema.ensure_record_complete(r, r->span);
            }
            if (diag.has_errors())
                return nullptr;
        }
    }

    // Re-collect namespaces in case eager completion created any.
    snap->all_namespaces.clear();
    ns_seen.clear();
    collect_namespaces(snap->tu->global_ns, snap->all_namespaces, ns_seen);

    // Pre-materialize lazy record caches and self_decl before freezing arenas read-only.
    for (record_decl_t* r : snap->tu->records) {
        sema.ensure_self_decl(r);
        snap->tu->types.prebuild_record_indices(r);
    }

    std::unordered_set<const void*> seen;
    for (record_decl_t* r : snap->tu->records)
        freeze_record(r, snap->tu->types, seen);
    for (decl_t* d : snap->tu->decls)
        freeze_decl(d, snap->tu->types, seen);
    for (ns_decl_t* ns : snap->all_namespaces) {
        for (ns_member_t* m = ns->members; m != nullptr; m = m->next) {
            freeze_decl(m->decl, snap->tu->types, seen);
            freeze_tmpl(m->tmpl, snap->tu->types, seen);
        }
        if (ns->hash_slots != nullptr) {
            for (u32 i = 0u; i < ns->hash_cap; ++i) {
                freeze_decl(ns->hash_slots[i].decl, snap->tu->types, seen);
                freeze_tmpl(ns->hash_slots[i].tmpl, snap->tu->types, seen);
            }
        }
    }

    sema.capture_snapshot_state(*snap);
    for (const auto& [sym, d] : snap->file_ord_decls)
        freeze_decl(d, snap->tu->types, seen);
    for (const auto& [sym, d] : snap->file_tag_decls)
        freeze_decl(d, snap->tu->types, seen);
    for (decl_t* d : snap->pending_lazy_methods)
        freeze_decl(d, snap->tu->types, seen);
    for (const auto& p : snap->pending_func_tmpls) {
        freeze_decl(p.fn, snap->tu->types, seen);
        freeze_tmpl(p.tmpl, snap->tu->types, seen);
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
