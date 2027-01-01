#include "lower_impl.hh"

#include <algorithm>
#include <cstring>

namespace xf::ir::detail {

namespace {

abi_arg_t make_direct_arg(val_ty_t vt) {
    abi_arg_t a;
    a.kind      = abi_kind_t::direct;
    a.direct_ty = vt;
    a.size      = val_ty_bytes(vt);
    a.align     = std::max<u32>(1u, a.size);
    return a;
}

abi_sig_t make_rt_sig(val_ty_t ret_vt, std::initializer_list<val_ty_t> params, bool variadic = false) {
    abi_sig_t s;
    if (ret_vt != val_ty_t::void_ty)
        s.ret = make_direct_arg(ret_vt);
    for (val_ty_t p : params)
        s.params.push_back(make_direct_arg(p));
    s.is_variadic  = variadic;
    s.fixed_params = static_cast<u32>(s.params.size());
    return s;
}

void write_u32_le(std::vector<u8>& buf, u64 off, u32 v) {
    std::memcpy(buf.data() + off, &v, 4u);
}

void write_i64_le(std::vector<u8>& buf, u64 off, i64 v) {
    std::memcpy(buf.data() + off, &v, 8u);
}

} // namespace

u32 lowerer_t::ensure_rt_func(const std::string& name, abi_sig_t sig) {
    auto it = m_func_by_name.find(name);
    if (it != m_func_by_name.end())
        return it->second;

    func_t fn;
    fn.name           = name;
    fn.linkage        = linkage_t::external;
    fn.is_declaration = true;
    fn.is_nounwind    = (name == "_ZdlPv" || name == "_ZdaPv" || name == "_ZdlPvm" || name == "_ZdaPvm"
                         || name == "_ZdlPvSt11align_val_t" || name == "_ZdaPvSt11align_val_t"
                         || name == "free" || name == "memcpy" || name == "memmove" || name == "memset"
                         || name == "memcmp" || name == "strlen" || name == "abort");
    fn.sig            = std::move(sig);

    u32 fid              = m_mod.add_func(std::move(fn));
    m_func_by_name[name] = fid;

    return fid;
}

u32 lowerer_t::ensure_rt_global(const std::string& name, bool is_const, u64 size, u32 align,
                                visibility_t vis) {
    auto it = m_global_by_name.find(name);
    if (it != m_global_by_name.end())
        return it->second;

    global_t g;
    g.name           = name;
    g.linkage        = linkage_t::external;
    g.visibility     = vis;
    g.is_const       = is_const;
    g.is_declaration = true;
    g.byte_size      = size;
    g.align          = align;

    u32 gid                = m_mod.add_global(std::move(g));
    m_global_by_name[name] = gid;

    return gid;
}

u32 lowerer_t::ensure_personality() {
    return ensure_rt_func("__gxx_personality_v0", make_rt_sig(val_ty_t::i32, {}, true));
}

bool lowerer_t::is_key_func_defined_here(const record_decl_t* rec) const noexcept {
    if (rec == nullptr || rec->vtable == nullptr || rec->vtable->key_func == nullptr)
        return false;

    const decl_t* kf = rec->vtable->key_func;

    return m_tu.fn_body(kf) != nullptr || kf->is_defaulted() || (m_tu.fn_cxx_flags(kf) & df_is_defined) != 0;
}

bool lowerer_t::should_emit_record_metadata(const record_decl_t* rec) const noexcept {
    if (rec == nullptr || !rec->is_complete)
        return false;

    if (m_tu.is_extern_tmpl_record(rec))
        return false;

    if (rec->tmpl_info != nullptr)
        return true; // class template instantiations have vague (linkonce_odr) linkage

    if (rec->vtable == nullptr || rec->vtable->key_func == nullptr)
        return true; // no key function -> linkonce_odr COMDAT wherever needed

    return is_key_func_defined_here(rec);
}

linkage_t lowerer_t::record_metadata_linkage(const record_decl_t* rec,
                                             std::string&         out_comdat,
                                             const std::string&   sym) const {
    out_comdat.clear();
    if (rec != nullptr) {
        for (ns_decl_t* ns = rec->parent_ns; ns != nullptr; ns = ns->parent) {
            if (ns->is_anonymous)
                return linkage_t::internal;
        }
        if (rec->is_lambda)
            return linkage_t::internal;
        if (rec->tmpl_info == nullptr && rec->vtable != nullptr
            && rec->vtable->key_func != nullptr && is_key_func_defined_here(rec)) {
            return linkage_t::external;
        }
    }

    out_comdat = sym;

    return linkage_t::linkonce_odr;
}

u32 lowerer_t::ensure_ctor(decl_t* d, ctor_kind_t k) {
    bool ext_t = m_tu.is_extern_tmpl_func(d);
    bool cdef  = !ext_t && (m_tu.fn_body(d) != nullptr || d->is_defaulted()
                            || (m_tu.fn_cxx_flags(d) & df_odr_cached) != 0);

    bool in_anon = false;
    if (d->parent_rec != nullptr) {
        for (ns_decl_t* ns = d->parent_rec->parent_ns; ns != nullptr; ns = ns->parent) {
            if (ns->is_anonymous) {
                in_anon = true;
                break;
            }
        }
    }
    bool is_tmpl_mem      = d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr;
    bool is_inline        = (d->storage & sc_inline) != 0 || (d->cxx_flags & df_in_class_defined) != 0
                         || (d->cxx_flags & df_implicit) != 0 || d->is_constexpr()
                         || (d->cxx_flags & df_is_template_inst) != 0 || is_tmpl_mem;
    bool is_explicit_inst = (m_tu.fn_cxx_flags(d) & df_explicit_inst) != 0;
    bool is_discardable   = !ext_t
                         && (((d->parent_rec != nullptr && d->parent_rec->is_lambda) || in_anon)
                             || (is_inline && !is_explicit_inst));

    // For discardable/internal ctors of classes without virtual bases, C1 and C2 are ABI-identical:
    // direct C1 calls straight to C2 so we never lower, optimize, or emit duplicate C1 bodies.
    if (k == ctor_kind_t::complete && cdef && is_discardable
        && d->parent_rec != nullptr && !d->parent_rec->has_virtual_bases) {
        return ensure_ctor(d, ctor_kind_t::base);
    }

    std::string name  = mangle_ctor(d, k, m_interner);
    auto        pkind = (k == ctor_kind_t::complete)
                            ? pending_func_t::kind_t::ctor_c1
                            : pending_func_t::kind_t::ctor_c2;
    auto        it    = m_func_by_name.find(name);
    if (it != m_func_by_name.end()) {
        u32 fid = it->second;
        if (d->type != nullptr && (d->type->flags & tyf_noexcept) != 0)
            m_mod.funcs[fid].is_nounwind = true;
        if (cdef && m_mod.funcs[fid].is_declaration) {
            m_mod.funcs[fid].is_declaration = false;
            if (!m_lowered_funcs.contains(fid))
                m_pending_funcs.push_back(pending_func_t{d, pkind});
        }
        return fid;
    }

    bool      has_vtt = (k == ctor_kind_t::base) && d->parent_rec != nullptr && d->parent_rec->has_virtual_bases;
    abi_sig_t sig     = classify_method_type_sig(d->type, has_vtt);

    func_t fn;
    fn.name           = name;
    fn.sig            = std::move(sig);
    fn.is_declaration = !cdef;
    fn.is_nounwind    = (d->type != nullptr && (d->type->flags & tyf_noexcept) != 0);

    if (ext_t) {
        fn.linkage = linkage_t::external;
    } else if ((d->parent_rec != nullptr && d->parent_rec->is_lambda) || in_anon) {
        fn.linkage = linkage_t::internal;
    } else if (is_inline) {
        fn.linkage = is_explicit_inst ? linkage_t::weak_odr : linkage_t::linkonce_odr;
        if (!fn.is_declaration)
            fn.comdat = name;
    } else {
        fn.linkage = linkage_t::external;
    }

    u32 fid              = m_mod.add_func(std::move(fn));
    m_func_by_name[name] = fid;
    if (cdef && !m_lowered_funcs.contains(fid)) {
        m_pending_funcs.push_back(pending_func_t{d, pkind});
    }

    return fid;
}

u32 lowerer_t::ensure_dtor(decl_t* d, dtor_kind_t k) {
    bool ext_t = m_tu.is_extern_tmpl_func(d);
    bool ddef  = !ext_t && (m_tu.fn_body(d) != nullptr || d->is_defaulted()
                            || (m_tu.fn_cxx_flags(d) & df_odr_cached) != 0);

    bool in_anon = false;
    if (d->parent_rec != nullptr) {
        for (ns_decl_t* ns = d->parent_rec->parent_ns; ns != nullptr; ns = ns->parent) {
            if (ns->is_anonymous) {
                in_anon = true;
                break;
            }
        }
    }
    bool is_tmpl_mem      = d->parent_rec != nullptr && d->parent_rec->tmpl_info != nullptr;
    bool is_inline        = (d->storage & sc_inline) != 0 || (d->cxx_flags & df_in_class_defined) != 0
                         || (d->cxx_flags & df_implicit) != 0 || d->is_constexpr()
                         || (d->cxx_flags & df_is_template_inst) != 0 || is_tmpl_mem;
    bool is_explicit_inst = (m_tu.fn_cxx_flags(d) & df_explicit_inst) != 0;
    bool is_discardable   = !ext_t
                         && (((d->parent_rec != nullptr && d->parent_rec->is_lambda) || in_anon)
                             || (is_inline && !is_explicit_inst));

    // For non-virtual discardable/internal dtors of classes without virtual bases, D1 and D2 are
    // ABI-identical: direct D1 calls straight to D2 so we never emit duplicate D1 wrappers.
    if (k == dtor_kind_t::complete && ddef && is_discardable && !d->is_virtual()
        && d->parent_rec != nullptr && !d->parent_rec->has_virtual_bases) {
        return ensure_dtor(d, dtor_kind_t::base);
    }

    std::string name  = mangle_dtor(d, k, m_interner);
    auto        pkind = (k == dtor_kind_t::complete)
                            ? pending_func_t::kind_t::dtor_d1
                            : (k == dtor_kind_t::base ? pending_func_t::kind_t::dtor_d2
                                                      : pending_func_t::kind_t::dtor_d0);
    auto        it    = m_func_by_name.find(name);
    if (it != m_func_by_name.end()) {
        u32 fid = it->second;
        m_mod.funcs[fid].is_nounwind = true;
        if (ddef && m_mod.funcs[fid].is_declaration) {
            m_mod.funcs[fid].is_declaration = false;
            if (!m_lowered_funcs.contains(fid))
                m_pending_funcs.push_back(pending_func_t{d, pkind});
        }
        return fid;
    }

    bool      has_vtt = (k == dtor_kind_t::base) && d->parent_rec != nullptr && d->parent_rec->has_virtual_bases;
    abi_sig_t sig     = classify_method_type_sig(d->type, has_vtt);

    func_t fn;
    fn.name           = name;
    fn.sig            = std::move(sig);
    fn.is_declaration = !ddef;
    fn.is_nounwind    = true;

    if (ext_t) {
        fn.linkage = linkage_t::external;
    } else if ((d->parent_rec != nullptr && d->parent_rec->is_lambda) || in_anon) {
        fn.linkage = linkage_t::internal;
    } else if (is_inline) {
        fn.linkage = is_explicit_inst ? linkage_t::weak_odr : linkage_t::linkonce_odr;
        if (!fn.is_declaration)
            fn.comdat = name;
    } else {
        fn.linkage = linkage_t::external;
    }

    u32 fid              = m_mod.add_func(std::move(fn));
    m_func_by_name[name] = fid;
    if (ddef && !m_lowered_funcs.contains(fid)) {
        m_pending_funcs.push_back(pending_func_t{d, pkind});
    }

    return fid;
}

u32 lowerer_t::ensure_rtti(const type_t* ty) {
    if (ty == nullptr)
        ty = m_tu.types.void_ty();

    // Strip references and top-level cv-qualifiers for typeinfo identity.
    ty = ty->non_ref()->unq;

    std::string zti_name = mangle_rtti(ty, m_interner);
    auto        it       = m_rtti_map.find(zti_name);
    if (it != m_rtti_map.end())
        return it->second;

    // Fundamental / builtin types live in libstdc++ / libc++abi.
    if (!ty->is_record() && !ty->is_pointer() && !ty->is_enum() && !ty->is_member_ptr()) {
        u32 gid              = ensure_rt_global(zti_name, true, 0u, 8u);
        m_rtti_map[zti_name] = gid;
        return gid;
    }

    // Pointer typeinfo (`__pointer_type_info`).
    if (ty->is_pointer()) {
        std::string zts_name = mangle_rtti_name(ty, m_interner);
        std::string zts_str  = mangle_rtti_name_string(ty, m_interner);

        global_t zts;
        zts.name       = zts_name;
        zts.linkage    = linkage_t::linkonce_odr;
        zts.comdat     = zts_name;
        zts.is_const   = true;
        zts.align      = 1u;
        zts.byte_size  = zts_str.size() + 1u;
        zts.init_bytes.assign(zts_str.begin(), zts_str.end());
        zts.init_bytes.push_back(0u);
        u32 zts_gid = m_mod.add_global(std::move(zts));

        u32 vtbl_g  = ensure_rt_global("_ZTVN10__cxxabiv119__pointer_type_infoE", true, 0u, 8u);
        u32 pte_zti = ensure_rtti(ty->pointee);

        u32 flags = 0u;
        if (ty->pointee->is_const())    flags |= 0x1u;
        if (ty->pointee->is_volatile()) flags |= 0x2u;

        global_t zti;
        zti.name      = zti_name;
        zti.linkage   = linkage_t::linkonce_odr;
        zti.comdat    = zti_name;
        zti.is_const  = true;
        zti.align     = 8u;
        zti.byte_size = 32u;
        zti.init_bytes.assign(32u, 0u);
        write_u32_le(zti.init_bytes, 16u, flags);
        zti.relocs.push_back(reloc_t{0u, false, vtbl_g, 16});
        zti.relocs.push_back(reloc_t{8u, false, zts_gid, 0});
        zti.relocs.push_back(reloc_t{24u, false, pte_zti, 0});

        u32 gid                = m_mod.add_global(std::move(zti));
        m_rtti_map[zti_name]   = gid;
        m_global_by_name[zti_name] = gid;
        return gid;
    }

    // Class / Struct / Enum RTTI.
    if (ty->is_record() && ty->record != nullptr) {
        const record_decl_t* rec = ty->record;

        // If key function lives in another TU, emit external declaration of _ZTI!
        if (!should_emit_record_metadata(rec)) {
            u32 gid              = ensure_rt_global(zti_name, true, 0u, 8u);
            m_rtti_map[zti_name] = gid;
            return gid;
        }

        // Reserve placeholder first to break any cycles.
        std::string zts_name = mangle_rtti_name(ty, m_interner);
        std::string zts_str  = mangle_rtti_name_string(ty, m_interner);
        std::string zts_comdat;
        linkage_t   zts_link = record_metadata_linkage(rec, zts_comdat, zts_name);

        global_t zts;
        zts.name      = zts_name;
        zts.linkage   = zts_link;
        zts.comdat    = zts_comdat;
        zts.is_const  = true;
        zts.align     = 1u;
        zts.byte_size = zts_str.size() + 1u;
        zts.init_bytes.assign(zts_str.begin(), zts_str.end());
        zts.init_bytes.push_back(0u);
        u32 zts_gid = m_mod.add_global(std::move(zts));

        std::string zti_comdat;
        linkage_t   zti_link = record_metadata_linkage(rec, zti_comdat, zti_name);

        // Determine class typeinfo kind per Itanium C++ ABI §2.9.5:
        //   0 bases -> __class_type_info
        //   1 single public non-virtual base at offset 0 -> __si_class_type_info
        //   otherwise -> __vmi_class_type_info
        bool is_si = (rec->base_count == 1u && !rec->bases[0].is_virtual
                      && rec->bases[0].access == access_t::pub && rec->bases[0].offset == 0u);

        global_t zti;
        zti.name     = zti_name;
        zti.linkage  = zti_link;
        zti.comdat   = zti_comdat;
        zti.is_const = true;
        zti.align    = 8u;

        if (rec->base_count == 0u) {
            u32 vtbl_g    = ensure_rt_global("_ZTVN10__cxxabiv117__class_type_infoE", true, 0u, 8u);
            zti.byte_size = 16u;
            zti.init_bytes.assign(16u, 0u);
            zti.relocs.push_back(reloc_t{0u, false, vtbl_g, 16});
            zti.relocs.push_back(reloc_t{8u, false, zts_gid, 0});
        } else if (is_si) {
            u32 vtbl_g   = ensure_rt_global("_ZTVN10__cxxabiv120__si_class_type_infoE", true, 0u, 8u);
            u32 base_zti = ensure_rtti(rec->bases[0].base->self_type);
            zti.byte_size = 24u;
            zti.init_bytes.assign(24u, 0u);
            zti.relocs.push_back(reloc_t{0u, false, vtbl_g, 16});
            zti.relocs.push_back(reloc_t{8u, false, zts_gid, 0});
            zti.relocs.push_back(reloc_t{16u, false, base_zti, 0});
        } else {
            u32 vtbl_g = ensure_rt_global("_ZTVN10__cxxabiv121__vmi_class_type_infoE", true, 0u, 8u);
            u64 sz     = 24u + static_cast<u64>(rec->base_count) * 16u;
            zti.byte_size = sz;
            zti.init_bytes.assign(static_cast<std::size_t>(sz), 0u);

            u32 vmi_flags = (rec->vmi_non_diamond_repeat ? 1u : 0u) | (rec->vmi_diamond_shaped ? 2u : 0u);
            write_u32_le(zti.init_bytes, 16u, vmi_flags);
            write_u32_le(zti.init_bytes, 20u, rec->base_count);
            zti.relocs.push_back(reloc_t{0u, false, vtbl_g, 16});
            zti.relocs.push_back(reloc_t{8u, false, zts_gid, 0});

            for (u32 i = 0; i < rec->base_count; ++i) {
                const base_spec_t& bs       = rec->bases[i];
                u32                base_zti = ensure_rtti(bs.base->self_type);
                u64                boff     = 24u + static_cast<u64>(i) * 16u;
                zti.relocs.push_back(reloc_t{boff, false, base_zti, 0});

                i64 off_field = bs.is_virtual ? bs.vbase_offset : static_cast<i64>(bs.offset);
                i64 off_flags = (off_field << 8)
                              | (bs.access == access_t::pub ? 2 : 0)
                              | (bs.is_virtual ? 1 : 0);
                write_i64_le(zti.init_bytes, boff + 8u, off_flags);
            }
        }

        u32 gid                    = m_mod.add_global(std::move(zti));
        m_rtti_map[zti_name]       = gid;
        m_global_by_name[zti_name] = gid;
        return gid;
    }

    // Enum RTTI fallback (`__enum_type_info`).
    u32 gid              = ensure_rt_global(zti_name, true, 0u, 8u);
    m_rtti_map[zti_name] = gid;
    return gid;
}

u32 lowerer_t::ensure_nv_thunk(const vslot_t& slot) {
    bool        is_dtor = slot.is_dtor_d1 || slot.is_dtor_d0;
    dtor_kind_t dk      = slot.is_dtor_d0 ? dtor_kind_t::deleting : dtor_kind_t::complete;
    std::string name    = mangle_nv_thunk(slot.fn, slot.this_adj, slot.ret_adj, is_dtor, dk, m_interner);

    auto it = m_func_by_name.find(name);
    if (it != m_func_by_name.end())
        return it->second;

    u32       target_fid = is_dtor ? ensure_dtor(slot.fn, dk) : ensure_func(slot.fn);
    abi_sig_t sig        = m_mod.funcs[target_fid].sig;

    func_t fn;
    fn.name           = name;
    fn.linkage        = linkage_t::linkonce_odr;
    fn.comdat         = name;
    fn.is_declaration = false;
    fn.sig            = sig;

    u32 fid              = m_mod.add_func(std::move(fn));
    m_func_by_name[name] = fid;

    // Emit thunk body (saving and restoring active lowerer state if called mid-function!).
    u32 saved_fn = m_cur_fn;
    u32 saved_bb = m_cur_bb;

    m_cur_fn = fid;
    m_cur_bb = cur_fn().add_block("entry");

    u32              pidx      = 0u;
    bool             has_sret  = (sig.ret.kind == abi_kind_t::sret);
    u32              sret_val  = invalid_id;
    std::vector<u32> fwd_args;

    if (has_sret) {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        sret_val    = emit(std::move(p));
        fwd_args.push_back(sret_val);
    }

    // Param 0 (or 1 if sret) is `this`: add `slot.this_adj`.
    {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        u32 this_p  = emit(std::move(p));
        u32 adj_p   = emit_gep_bytes(this_p, emit_const_int(val_ty_t::i64, static_cast<u64>(slot.this_adj)));
        fwd_args.push_back(adj_p);
    }

    for (std::size_t i = 1u; i < sig.params.size(); ++i) {
        const abi_arg_t& pa = sig.params[i];
        if (pa.kind == abi_kind_t::ignore)
            continue;
        inst_t p;
        p.op        = op_t::param;
        p.ty        = (pa.kind == abi_kind_t::direct) ? pa.direct_ty : val_ty_t::ptr;
        p.target_id = pidx++;
        fwd_args.push_back(emit(std::move(p)));
    }

    u32    ret_slot = invalid_id;
    inst_t ci;
    ci.op        = op_t::call;
    ci.target_id = target_fid;
    if (sig.ret.kind == abi_kind_t::coerce) {
        ret_slot = emit_entry_alloca(sig.ret.size, sig.ret.align);
        ci.ty    = val_ty_t::void_ty;
        add_op(ci, ret_slot);
    } else if (sig.ret.kind == abi_kind_t::direct) {
        ci.ty = sig.ret.direct_ty;
    } else {
        ci.ty = val_ty_t::void_ty;
    }
    for (u32 a : fwd_args)
        add_op(ci, a);

    u32 res = emit(std::move(ci));

    // Covariant return adjustment when returning a non-null derived pointer.
    if (slot.ret_adj != 0 && sig.ret.kind == abi_kind_t::direct && sig.ret.direct_ty == val_ty_t::ptr) {
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, res, emit_null_ptr());
        u32 adj_ret = emit_gep_bytes(res, emit_const_int(val_ty_t::i64, static_cast<u64>(slot.ret_adj)));
        inst_t sel;
        sel.op = op_t::select;
        sel.ty = val_ty_t::ptr;
        add_op(sel, is_null);
        add_op(sel, res);
        add_op(sel, adj_ret);
        res = emit(std::move(sel));
    }

    inst_t ri;
    ri.op = op_t::ret;
    ri.ty = val_ty_t::void_ty;
    if (sig.ret.kind == abi_kind_t::direct)
        add_op(ri, res);
    else if (sig.ret.kind == abi_kind_t::coerce)
        add_op(ri, ret_slot);
    emit(std::move(ri));

    m_cur_fn = saved_fn;
    m_cur_bb = saved_bb;

    return fid;
}

u32 lowerer_t::ensure_v_thunk(const vslot_t& slot) {
    bool        is_dtor = slot.is_dtor_d1 || slot.is_dtor_d0;
    dtor_kind_t dk      = slot.is_dtor_d0 ? dtor_kind_t::deleting : dtor_kind_t::complete;
    std::string name    = mangle_v_thunk(slot.fn, slot.vcall_offset, slot.ret_adj, is_dtor, dk, m_interner);

    auto it = m_func_by_name.find(name);
    if (it != m_func_by_name.end())
        return it->second;

    u32       target_fid = is_dtor ? ensure_dtor(slot.fn, dk) : ensure_func(slot.fn);
    abi_sig_t sig        = m_mod.funcs[target_fid].sig;

    func_t fn;
    fn.name           = name;
    fn.linkage        = linkage_t::linkonce_odr;
    fn.comdat         = name;
    fn.is_declaration = false;
    fn.sig            = sig;

    u32 fid              = m_mod.add_func(std::move(fn));
    m_func_by_name[name] = fid;

    u32 saved_fn = m_cur_fn;
    u32 saved_bb = m_cur_bb;

    m_cur_fn = fid;
    m_cur_bb = cur_fn().add_block("entry");

    u32              pidx = 0u;
    std::vector<u32> fwd_args;

    if (sig.ret.kind == abi_kind_t::sret) {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        fwd_args.push_back(emit(std::move(p)));
    }

    // Load vptr from `this`, load vcall offset at `vptr + slot.vcall_offset`, adjust `this`.
    {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        u32 this_p  = emit(std::move(p));
        u32 vptr    = emit_load(val_ty_t::ptr, this_p, 8u);
        u32 vc_ptr  = emit_gep_bytes(vptr, emit_const_int(val_ty_t::i64, static_cast<u64>(slot.vcall_offset)));
        u32 vc_off  = emit_load(val_ty_t::i64, vc_ptr, 8u);
        u32 adj_p   = emit_gep_bytes(this_p, vc_off);
        fwd_args.push_back(adj_p);
    }

    for (std::size_t i = 1u; i < sig.params.size(); ++i) {
        const abi_arg_t& pa = sig.params[i];
        if (pa.kind == abi_kind_t::ignore)
            continue;
        inst_t p;
        p.op        = op_t::param;
        p.ty        = (pa.kind == abi_kind_t::direct) ? pa.direct_ty : val_ty_t::ptr;
        p.target_id = pidx++;
        fwd_args.push_back(emit(std::move(p)));
    }

    u32    ret_slot = invalid_id;
    inst_t ci;
    ci.op        = op_t::call;
    ci.target_id = target_fid;
    if (sig.ret.kind == abi_kind_t::coerce) {
        ret_slot = emit_entry_alloca(sig.ret.size, sig.ret.align);
        ci.ty    = val_ty_t::void_ty;
        add_op(ci, ret_slot);
    } else if (sig.ret.kind == abi_kind_t::direct) {
        ci.ty = sig.ret.direct_ty;
    } else {
        ci.ty = val_ty_t::void_ty;
    }
    for (u32 a : fwd_args)
        add_op(ci, a);

    u32 res = emit(std::move(ci));

    if (slot.ret_adj != 0 && sig.ret.kind == abi_kind_t::direct && sig.ret.direct_ty == val_ty_t::ptr) {
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, res, emit_null_ptr());
        u32 adj_ret = emit_gep_bytes(res, emit_const_int(val_ty_t::i64, static_cast<u64>(slot.ret_adj)));
        inst_t sel;
        sel.op = op_t::select;
        sel.ty = val_ty_t::ptr;
        add_op(sel, is_null);
        add_op(sel, res);
        add_op(sel, adj_ret);
        res = emit(std::move(sel));
    }

    inst_t ri;
    ri.op = op_t::ret;
    ri.ty = val_ty_t::void_ty;
    if (sig.ret.kind == abi_kind_t::direct)
        add_op(ri, res);
    else if (sig.ret.kind == abi_kind_t::coerce)
        add_op(ri, ret_slot);
    emit(std::move(ri));

    m_cur_fn = saved_fn;
    m_cur_bb = saved_bb;

    return fid;
}

u32 lowerer_t::ensure_vtable(record_decl_t* rec) {
    if (rec == nullptr || !rec->is_polymorphic || rec->vtable == nullptr)
        return invalid_id;

    auto it = m_vtable_map.find(rec);
    if (it != m_vtable_map.end())
        return it->second;

    std::string ztv_name = mangle_vtable(rec, m_interner);

    if (!should_emit_record_metadata(rec)) {
        u32 gid                = ensure_rt_global(ztv_name, true, 0u, 8u);
        m_vtable_map[rec]      = gid;
        return gid;
    }

    const vtable_layout_t* vt   = rec->vtable;
    u32                    rtti = ensure_rtti(rec->self_type);
    u32                    pure = invalid_id;

    std::string comdat;
    linkage_t   link = record_metadata_linkage(rec, comdat, ztv_name);

    global_t g;
    g.name      = ztv_name;
    g.linkage   = link;
    g.comdat    = comdat;
    g.is_const  = true;
    g.align     = 8u;
    g.byte_size = static_cast<u64>(vt->total_words) * 8u;
    g.init_bytes.assign(static_cast<std::size_t>(g.byte_size), 0u);

    u32 gid                    = m_mod.add_global(std::move(g));
    m_vtable_map[rec]          = gid;
    m_global_by_name[ztv_name] = gid;

    // Populate flattened words into m_mod.globals[gid] (note: ensure_* below may reallocate m_mod.globals!).
    std::vector<u8>      bytes(static_cast<std::size_t>(vt->total_words) * 8u, 0u);
    std::vector<reloc_t> relocs;
    u64                  off = 0u;

    for (u32 si = 0; si < vt->section_count; ++si) {
        const vtable_section_t& sec = vt->sections[si];

        for (u32 k = 0; k < sec.vcall_count; ++k, off += 8u)
            write_i64_le(bytes, off, sec.vcall_offsets[k]);
        for (u32 k = 0; k < sec.vbase_count; ++k, off += 8u)
            write_i64_le(bytes, off, sec.vbase_offsets[k]);

        write_i64_le(bytes, off, sec.offset_to_top);
        off += 8u;

        relocs.push_back(reloc_t{off, false, rtti, 0});
        off += 8u;

        for (u32 k = 0; k < sec.slot_count; ++k, off += 8u) {
            const vslot_t& s = sec.slots[k];
            if (s.is_pure || s.fn == nullptr) {
                if (pure == invalid_id)
                    pure = ensure_rt_func("__cxa_pure_virtual", make_rt_sig(val_ty_t::void_ty, {}));
                relocs.push_back(reloc_t{off, true, pure, 0});
            } else if (s.needs_vcall_thunk) {
                u32 tid = ensure_v_thunk(s);
                relocs.push_back(reloc_t{off, true, tid, 0});
            } else if (s.this_adj != 0 || s.ret_adj != 0) {
                u32 tid = ensure_nv_thunk(s);
                relocs.push_back(reloc_t{off, true, tid, 0});
            } else if (s.is_dtor_d1) {
                u32 fid = ensure_dtor(s.fn, dtor_kind_t::complete);
                relocs.push_back(reloc_t{off, true, fid, 0});
            } else if (s.is_dtor_d0) {
                u32 fid = ensure_dtor(s.fn, dtor_kind_t::deleting);
                relocs.push_back(reloc_t{off, true, fid, 0});
            } else {
                u32 fid = ensure_func(s.fn);
                relocs.push_back(reloc_t{off, true, fid, 0});
            }
        }
    }

    m_mod.globals[gid].init_bytes = std::move(bytes);
    m_mod.globals[gid].relocs     = std::move(relocs);

    return gid;
}

u32 lowerer_t::ensure_ctor_vtable(record_decl_t* derived, u64 base_off, record_decl_t* base) {
    if (base == nullptr || !base->is_polymorphic || base->vtable == nullptr)
        return invalid_id;

    std::string ztc_name = mangle_ctor_vtable(derived, base_off, base, m_interner);
    auto        it       = m_global_by_name.find(ztc_name);
    if (it != m_global_by_name.end())
        return it->second;

    const vtable_layout_t* bvt  = base->vtable;
    u32                    rtti = ensure_rtti(base->self_type);
    u32                    pure = invalid_id;

    std::string comdat;
    linkage_t   link = record_metadata_linkage(derived, comdat, ztc_name);

    global_t g;
    g.name      = ztc_name;
    g.linkage   = link;
    g.comdat    = comdat;
    g.is_const  = true;
    g.align     = 8u;
    g.byte_size = static_cast<u64>(bvt->total_words) * 8u;
    g.init_bytes.assign(static_cast<std::size_t>(g.byte_size), 0u);

    u32 gid                    = m_mod.add_global(std::move(g));
    m_global_by_name[ztc_name] = gid;

    std::vector<u8>      bytes(static_cast<std::size_t>(bvt->total_words) * 8u, 0u);
    std::vector<reloc_t> relocs;
    u64                  off = 0u;

    auto find_vb_off_in_derived = [&](record_decl_t* vb) -> u64 {
        for (u32 vi = 0; vi < derived->vbase_count; ++vi) {
            if (derived->vbases[vi].base == vb)
                return derived->vbases[vi].complete_offset;
        }
        return base_off;
    };

    for (u32 si = 0; si < bvt->section_count; ++si) {
        const vtable_section_t& sec = bvt->sections[si];

        u64 actual_sec_off = sec.is_virtual_base ? find_vb_off_in_derived(sec.subobj_cls)
                                                 : (base_off + sec.subobj_offset);
        i64 rel_off        = static_cast<i64>(base_off) - static_cast<i64>(actual_sec_off);

        for (u32 k = 0; k < sec.vcall_count; ++k, off += 8u) {
            i64 vc = (sec.vcall_offsets[k] != 0) ? rel_off : 0;
            write_i64_le(bytes, off, vc);
        }

        if (si == 0u) {
            for (u32 vi = base->vbase_count; vi > 0u; --vi, off += 8u) {
                i64 vb_rel = static_cast<i64>(find_vb_off_in_derived(base->vbases[vi - 1u].base))
                           - static_cast<i64>(base_off);
                write_i64_le(bytes, off, vb_rel);
            }
        } else {
            for (u32 k = 0; k < sec.vbase_count; ++k, off += 8u)
                write_i64_le(bytes, off, sec.vbase_offsets[k]);
        }

        write_i64_le(bytes, off, rel_off);
        off += 8u;

        relocs.push_back(reloc_t{off, false, rtti, 0});
        off += 8u;

        for (u32 k = 0; k < sec.slot_count; ++k, off += 8u) {
            const vslot_t& s = sec.slots[k];
            if (s.is_pure || s.fn == nullptr) {
                if (pure == invalid_id)
                    pure = ensure_rt_func("__cxa_pure_virtual", make_rt_sig(val_ty_t::void_ty, {}));
                relocs.push_back(reloc_t{off, true, pure, 0});
            } else if (s.needs_vcall_thunk) {
                u32 tid = ensure_v_thunk(s);
                relocs.push_back(reloc_t{off, true, tid, 0});
            } else if (s.this_adj != 0 || s.ret_adj != 0) {
                u32 tid = ensure_nv_thunk(s);
                relocs.push_back(reloc_t{off, true, tid, 0});
            } else if (s.is_dtor_d1) {
                relocs.push_back(reloc_t{off, true, ensure_dtor(s.fn, dtor_kind_t::complete), 0});
            } else if (s.is_dtor_d0) {
                relocs.push_back(reloc_t{off, true, ensure_dtor(s.fn, dtor_kind_t::deleting), 0});
            } else {
                relocs.push_back(reloc_t{off, true, ensure_func(s.fn), 0});
            }
        }
    }

    m_mod.globals[gid].init_bytes = std::move(bytes);
    m_mod.globals[gid].relocs     = std::move(relocs);

    return gid;
}

u32 lowerer_t::ensure_vtt(record_decl_t* rec) {
    if (rec == nullptr || !rec->has_virtual_bases || !rec->is_polymorphic || rec->vtable == nullptr)
        return invalid_id;

    auto it = m_vtt_map.find(rec);
    if (it != m_vtt_map.end())
        return it->second;

    std::string ztt_name = mangle_vtt(rec, m_interner);
    if (!should_emit_record_metadata(rec)) {
        u32 gid         = ensure_rt_global(ztt_name, true, 0u, 8u);
        m_vtt_map[rec]  = gid;
        return gid;
    }

    u32                    ztv_gid = ensure_vtable(rec);
    const vtable_layout_t* vt      = rec->vtable;

    // Build VTT entries per Itanium C++ ABI §2.6.2:
    //   [0]: primary vptr in _ZTV<rec>
    //   [...]: secondary VTTs for direct non-virtual bases that have virtual bases (using _ZTC)
    //   [...]: secondary virtual pointers in _ZTV<rec> (for virtual bases and non-primary non-virtual bases)
    std::vector<reloc_t> entries;
    entries.push_back(reloc_t{0u, false, ztv_gid, static_cast<i64>(vt->sections[0].address_point_word) * 8});

    for (u32 i = 0; i < rec->base_count; ++i) {
        const base_spec_t& bs = rec->bases[i];
        if (bs.is_virtual || bs.base == nullptr || !bs.base->has_virtual_bases || !bs.base->is_polymorphic)
            continue;
        u32 sub_idx = static_cast<u32>(entries.size());
        m_vtt_sub_idx[rec][bs.offset] = sub_idx;

        u32 ztc_gid = ensure_ctor_vtable(rec, bs.offset, bs.base);
        const vtable_layout_t* bvt = bs.base->vtable;
        for (u32 si = 0; si < bvt->section_count; ++si) {
            u64 off = static_cast<u64>(entries.size()) * 8u;
            entries.push_back(reloc_t{off, false, ztc_gid,
                                      static_cast<i64>(bvt->sections[si].address_point_word) * 8});
        }
    }

    // Secondary virtual pointers in _ZTV<rec> (virtual bases first, then non-primary non-virtual bases).
    for (u32 si = 1u; si < vt->section_count; ++si) {
        if (vt->sections[si].is_virtual_base) {
            u64 off = static_cast<u64>(entries.size()) * 8u;
            entries.push_back(reloc_t{off, false, ztv_gid,
                                      static_cast<i64>(vt->sections[si].address_point_word) * 8});
        }
    }
    for (u32 si = 1u; si < vt->section_count; ++si) {
        if (!vt->sections[si].is_virtual_base) {
            u64 off = static_cast<u64>(entries.size()) * 8u;
            entries.push_back(reloc_t{off, false, ztv_gid,
                                      static_cast<i64>(vt->sections[si].address_point_word) * 8});
        }
    }

    std::string comdat;
    linkage_t   link = record_metadata_linkage(rec, comdat, ztt_name);

    global_t g;
    g.name         = ztt_name;
    g.linkage      = link;
    g.comdat       = comdat;
    g.is_const     = true;
    g.unnamed_addr = true;
    g.align        = 8u;
    g.byte_size    = static_cast<u64>(entries.size()) * 8u;
    g.init_bytes.assign(static_cast<std::size_t>(g.byte_size), 0u);
    g.relocs       = std::move(entries);

    u32 gid                    = m_mod.add_global(std::move(g));
    m_vtt_map[rec]             = gid;
    m_global_by_name[ztt_name] = gid;

    return gid;
}

void lowerer_t::emit_root_record_abi() {
    // Emit only TU-root record definitions: out-of-line external methods and polymorphic
    // vtables/VTTs/RTTI whose key function is defined in this TU.  Inline, implicit, template,
    // and no-key-function record metadata are emitted on demand when ODR-referenced.
    for (record_decl_t* rec : m_tu.records) {
        if (rec == nullptr || !rec->is_complete)
            continue;

        for (u32 i = 0; i < rec->method_count; ++i) {
            decl_t* m = rec->methods[i];
            if (is_root_func(m))
                enqueue_root_func(m);
        }

        bool in_anon = false;
        for (ns_decl_t* ns = rec->parent_ns; ns != nullptr; ns = ns->parent) {
            if (ns->is_anonymous) {
                in_anon = true;
                break;
            }
        }
        if (rec->is_polymorphic && rec->tmpl_info == nullptr && !rec->is_lambda && !in_anon
            && is_key_func_defined_here(rec)) {
            ensure_rtti(rec->self_type);
            ensure_vtable(rec);
            if (rec->has_virtual_bases)
                ensure_vtt(rec);
        }
    }
}

void lowerer_t::emit_global_ctors() {
    if (m_dyn_init_globals.empty())
        return;

    std::string init_name = "_GLOBAL__sub_I_sheaf";
    func_t      fn;
    fn.name           = init_name;
    fn.linkage        = linkage_t::internal;
    fn.section        = ".text.startup";
    fn.is_declaration = false;
    fn.sig            = make_rt_sig(val_ty_t::void_ty, {});

    u32 fid = m_mod.add_func(std::move(fn));
    reset_fn_state(fid, m_tu.types.void_ty());

    u32 atexit_fid = invalid_id;
    u32 dso_gid    = invalid_id;

    for (decl_t* d : m_dyn_init_globals) {
        u32    gid = ensure_global(d);
        inst_t ga;
        ga.op        = op_t::global_addr;
        ga.ty        = val_ty_t::ptr;
        ga.target_id = gid;
        u32 gaddr    = emit(std::move(ga));

        if (d->init != nullptr) {
            lower_local_init(gaddr, d->type, d->init);
            emit_temp_cleanups();
        } else if (d->type->is_record() && d->type->record != nullptr && d->type->record->default_ctor != nullptr) {
            lower_construct_at(gaddr, d->type->record->default_ctor, {});
            emit_temp_cleanups();
        }

        if (d->type->is_record() && d->type->record != nullptr
            && !d->type->record->is_trivially_destructible && d->type->record->dtor != nullptr) {
            if (atexit_fid == invalid_id) {
                atexit_fid = ensure_rt_func("__cxa_atexit",
                                            make_rt_sig(val_ty_t::i32, {val_ty_t::ptr, val_ty_t::ptr, val_ty_t::ptr}));
                dso_gid    = ensure_rt_global("__dso_handle", false, 1u, 1u, visibility_t::hidden_vis);
            }
            u32    dtor_fid = ensure_dtor(d->type->record->dtor, dtor_kind_t::complete);
            inst_t fa;
            fa.op        = op_t::func_addr;
            fa.ty        = val_ty_t::ptr;
            fa.target_id = dtor_fid;
            u32 dptr     = emit(std::move(fa));

            inst_t da;
            da.op        = op_t::global_addr;
            da.ty        = val_ty_t::ptr;
            da.target_id = dso_gid;
            u32 dso_p    = emit(std::move(da));

            inst_t call;
            call.op        = op_t::call;
            call.ty        = val_ty_t::i32;
            call.target_id = atexit_fid;
            add_op(call, dptr);
            add_op(call, gaddr);
            add_op(call, dso_p);
            emit(std::move(call));
        }
    }

    finish_fn_blocks();
    m_mod.global_ctors.push_back(fid);
}

// ---------------------------------------------------------------------------
// EH & RAII Cleanup Engine
// ---------------------------------------------------------------------------

void lowerer_t::ensure_eh_slots() {
    if (m_exn_slot == invalid_id) {
        m_exn_slot = emit_entry_alloca(8u, 8u);
        m_sel_slot = emit_entry_alloca(4u, 4u);
    }
}

void lowerer_t::run_cleanup_item(const cleanup_item_t& item) {
    switch (item.kind) {
    case cleanup_item_t::kind_t::dtor_obj:
        if (item.dtor_decl != nullptr && item.obj_ptr != invalid_id) {
            u32    fid = ensure_dtor(item.dtor_decl, dtor_kind_t::complete);
            inst_t ci;
            ci.op        = op_t::call;
            ci.ty        = val_ty_t::void_ty;
            ci.target_id = fid;
            add_op(ci, item.obj_ptr);
            emit(std::move(ci)); // destructors are implicitly noexcept during cleanup
        }
        break;

    case cleanup_item_t::kind_t::catch_end: {
        u32    fid = ensure_rt_func("__cxa_end_catch", make_rt_sig(val_ty_t::void_ty, {}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::void_ty;
        ci.target_id = fid;
        emit(std::move(ci));
        break;
    }

    case cleanup_item_t::kind_t::guard_abort: {
        u32    fid = ensure_rt_func("__cxa_guard_abort", make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::void_ty;
        ci.target_id = fid;
        add_op(ci, item.obj_ptr);
        emit(std::move(ci));
        break;
    }

    case cleanup_item_t::kind_t::free_exn: {
        u32    fid = ensure_rt_func("__cxa_free_exception", make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::void_ty;
        ci.target_id = fid;
        add_op(ci, item.obj_ptr);
        emit(std::move(ci));
        break;
    }
    }
}

void lowerer_t::emit_cleanups_to_depth(u32 target_depth, bool is_eh) {
    for (std::size_t i = m_cleanups.size(); i > 0u; --i) {
        const cleanup_item_t& item = m_cleanups[i - 1u];
        if (item.scope_depth <= target_depth)
            break;
        if (!is_eh && item.eh_only)
            continue;
        run_cleanup_item(item);
    }
}

void lowerer_t::emit_temp_cleanups() {
    while (!m_cleanups.empty() && m_cleanups.back().is_temp) {
        cleanup_item_t item = m_cleanups.back();
        m_cleanups.pop_back();
        if (!cur_bb_terminated())
            run_cleanup_item(item);
    }
}

void lowerer_t::push_obj_cleanup(u32 obj_ptr, record_decl_t* rec, bool eh_only, bool is_temp) {
    rec = m_tu.types.resolve_record(rec);
    if (rec == nullptr || rec->is_trivially_destructible || rec->dtor == nullptr)
        return;

    cleanup_item_t ci;
    ci.kind        = cleanup_item_t::kind_t::dtor_obj;
    ci.obj_ptr     = obj_ptr;
    ci.dtor_decl   = rec->dtor;
    ci.scope_depth = m_scope_depth;
    ci.eh_only     = eh_only;
    ci.is_temp     = is_temp;
    m_cleanups.push_back(ci);
}

u32 lowerer_t::create_landingpad_bb() {
    ensure_eh_slots();
    cur_fn().personality_fn = ensure_personality();

    u32         saved_bb    = m_cur_bb;
    u32         stop_depth  = m_eh_frames.empty() ? 0u : m_eh_frames.back().scope_depth;
    u32         frame_depth = static_cast<u32>(m_eh_frames.size());
    std::size_t first_idx   = m_cleanups.size();
    while (first_idx > 0u && m_cleanups[first_idx - 1u].scope_depth > stop_depth)
        --first_idx;
    bool has_top = (first_idx < m_cleanups.size());

    // Build/reuse O(1)-per-item chained EH cleanup blocks ending in catch_dispatch or a shared resume block.
    u32 next_bb = invalid_id;
    if (!m_eh_frames.empty()) {
        next_bb = m_eh_frames.back().catch_dispatch_bb;
    } else {
        if (m_eh_resume_bb == invalid_id) {
            m_eh_resume_bb = cur_fn().add_block("eh_resume");
            m_cur_bb       = m_eh_resume_bb;
            u32    exn     = emit_load(val_ty_t::ptr, m_exn_slot, 8u);
            u32    sel     = emit_load(val_ty_t::i32, m_sel_slot, 4u);
            inst_t res;
            res.op = op_t::resume;
            res.ty = val_ty_t::void_ty;
            add_op(res, exn);
            add_op(res, sel);
            emit(std::move(res));
        }
        next_bb = m_eh_resume_bb;
    }

    for (std::size_t i = first_idx; i < m_cleanups.size(); ++i) {
        cleanup_item_t& item = m_cleanups[i];
        if (item.eh_cleanup_bb == invalid_id || item.eh_next_bb != next_bb) {
            u32 cb   = cur_fn().add_block("eh_clean");
            m_cur_bb = cb;
            run_cleanup_item(item);
            if (!cur_bb_terminated())
                emit_br(next_bb);
            item.eh_cleanup_bb = cb;
            item.eh_next_bb    = next_bb;
        }
        next_bb = item.eh_cleanup_bb;
    }

    // Deduplicate landingpad blocks when the active cleanup chain and try-frame stack are unchanged.
    if (has_top) {
        cleanup_item_t& top = m_cleanups.back();
        if (top.eh_lpad_bb != invalid_id && top.eh_lpad_frame == frame_depth && top.eh_lpad_target == next_bb) {
            m_cur_bb = saved_bb;
            return top.eh_lpad_bb;
        }
    } else if (!m_eh_frames.empty() && m_eh_frames.back().eh_lpad_bb != invalid_id) {
        m_cur_bb = saved_bb;
        return m_eh_frames.back().eh_lpad_bb;
    }

    u32 lp_bb = cur_fn().add_block("lpad");
    m_cur_bb  = lp_bb;

    inst_t lp;
    lp.op = op_t::landingpad;
    lp.ty = val_ty_t::ptr;
    lp.set_lp_cleanup(!m_cleanups.empty());

    // Add catch clauses from enclosing try frames (innermost to outermost).
    std::vector<u32> lp_catches;
    for (std::size_t i = m_eh_frames.size(); i > 0u; --i) {
        for (u32 cg : m_eh_frames[i - 1u].catch_globals)
            lp_catches.push_back(cg);
    }
    if (lp_catches.empty())
        lp.set_lp_cleanup(true);
    else
        cur_fn().set_catch_globals(lp, lp_catches);

    u32 exn_ptr = emit(std::move(lp));
    u32 sel_i32 = emit_unop(op_t::eh_selector, val_ty_t::i32, exn_ptr);
    emit_store(exn_ptr, m_exn_slot, 8u);
    emit_store(sel_i32, m_sel_slot, 4u);
    emit_br(next_bb);

    if (has_top) {
        cleanup_item_t& top = m_cleanups.back();
        top.eh_lpad_bb      = lp_bb;
        top.eh_lpad_frame   = frame_depth;
        top.eh_lpad_target  = next_bb;
    } else if (!m_eh_frames.empty()) {
        m_eh_frames.back().eh_lpad_bb = lp_bb;
    }

    m_cur_bb = saved_bb;

    return lp_bb;
}

u32 lowerer_t::emit_call_or_invoke(inst_t call_ins, bool can_throw) {
    if (!can_throw || !need_eh_invoke()
        || (call_ins.target_id != invalid_id && call_ins.target_id < m_mod.funcs.size()
            && m_mod.funcs[call_ins.target_id].is_nounwind)) {
        return emit(std::move(call_ins));
    }

    u32 lpad_bb = create_landingpad_bb();
    u32 norm_bb = cur_fn().add_block("inv_ok");

    call_ins.op       = op_t::invoke;
    call_ins.set_bb_true(norm_bb);
    call_ins.set_bb_false(lpad_bb);
    u32 res           = emit(std::move(call_ins));

    m_cur_bb = norm_bb;

    return res;
}

// ---------------------------------------------------------------------------
// Constructors & Destructors (C1/C2/D0/D1/D2)
// ---------------------------------------------------------------------------

void lowerer_t::lower_ctor_variant(decl_t* ctor, ctor_kind_t kind) {
    record_decl_t* rec = ctor->parent_rec;
    if (rec == nullptr)
        return;

    u32 fid = ensure_ctor(ctor, kind);
    if (!m_lowered_funcs.insert(fid).second)
        return;

    if (try_use_odr_cache(fid, ctor))
        return;

    m_mod.funcs[fid].is_declaration = false;
    reset_fn_state(fid, m_tu.types.void_ty());

    func_t& fn      = cur_fn();
    bool    has_vtt = (kind == ctor_kind_t::base) && rec->has_virtual_bases;

    // For classes without virtual bases, C1 (complete) and C2 (base) constructors are ABI-identical:
    // emit C1 as a 1-call trampoline to C2 so inlining collapses C1 and dead-strip removes duplicate bodies.
    if (kind == ctor_kind_t::complete && !rec->has_virtual_bases && !fn.sig.is_variadic) {
        bool all_fwd = true;
        for (const abi_arg_t& pa : fn.sig.params) {
            if (pa.kind != abi_kind_t::direct && pa.kind != abi_kind_t::indirect) {
                all_fwd = false;
                break;
            }
        }
        if (all_fwd) {
            u32    c2 = ensure_ctor(ctor, ctor_kind_t::base);
            inst_t call;
            call.op        = op_t::call;
            call.ty        = val_ty_t::void_ty;
            call.target_id = c2;
            u32 pidx       = 0u;
            for (const abi_arg_t& pa : cur_fn().sig.params) {
                inst_t p;
                p.op        = op_t::param;
                p.ty        = (pa.kind == abi_kind_t::direct) ? pa.direct_ty : val_ty_t::ptr;
                p.target_id = pidx++;
                add_op(call, emit(std::move(p)));
            }
            emit(std::move(call));
            finish_fn_blocks();
            return;
        }
    }

    u32     pidx    = 0u;

    {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        m_this_val  = emit(std::move(p));
    }
    if (has_vtt) {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        m_vtt_val   = emit(std::move(p));
    }

    u32      sig_off          = has_vtt ? 2u : 1u;
    decl_t** ctor_params      = m_tu.fn_params(ctor);
    u32      ctor_param_count = m_tu.fn_param_count(ctor);
    for (u32 i = 0; i < ctor_param_count; ++i) {
        decl_t* pd = ctor_params[i];
        if (pd == nullptr || i + sig_off >= fn.sig.params.size())
            continue;
        const abi_arg_t& pa = fn.sig.params[i + sig_off];
        if (pa.kind == abi_kind_t::direct) {
            inst_t p;
            p.op        = op_t::param;
            p.ty        = pa.direct_ty;
            p.target_id = pidx++;
            u32 pv      = emit(std::move(p));
            u32 slot    = emit_entry_alloca(std::max<u64>(1u, pd->type->size),
                                            std::max<u32>(1u, pd->type->align));
            emit_store(pv, slot, pd->type->align);
            m_local_slots[pd] = slot;
        } else if (pa.kind != abi_kind_t::ignore) {
            inst_t p;
            p.op        = op_t::param;
            p.ty        = val_ty_t::ptr;
            p.target_id = pidx++;
            m_local_slots[pd] = emit(std::move(p));
        }
    }

    stmt_t*            ctor_body       = m_tu.fn_body(ctor);
    const ctor_init_t* ctor_inits      = m_tu.fn_ctor_inits(ctor);
    u32                ctor_init_count = m_tu.fn_ctor_init_count(ctor);

    // Check for delegating constructor.
    for (u32 i = 0; i < ctor_init_count; ++i) {
        const ctor_init_t& ci = ctor_inits[i];
        if (ci.is_delegating && ci.init_expr != nullptr && ci.init_expr->kind == expr_kind_t::construct_ex) {
            lower_construct_at(m_this_val, ci.init_expr->ctor.ctor,
                               std::span<expr_t* const>(ci.init_expr->ctor.args, ci.init_expr->ctor.arg_count),
                               kind == ctor_kind_t::base, m_vtt_val);
            emit_temp_cleanups();
            if (ctor_body != nullptr)
                lower_stmt(ctor_body);
            finish_fn_blocks();
            return;
        }
    }

    // Implicit/defaulted copy or move constructor?
    bool is_default_copy = ctor->is_defaulted() && ctor_body == nullptr
                        && ctor->type != nullptr && ctor->type->is_func() && ctor->type->fn.param_count == 1u
                        && ctor->type->fn.params[0]->is_lvalue_ref()
                        && ctor->type->fn.params[0]->pointee->unq == rec->self_type;
    bool is_default_move = ctor->is_defaulted() && ctor_body == nullptr
                        && ctor->type != nullptr && ctor->type->is_func() && ctor->type->fn.param_count == 1u
                        && ctor->type->fn.params[0]->is_rvalue_ref()
                        && ctor->type->fn.params[0]->pointee->unq == rec->self_type;

    u32 copy_src_ptr = invalid_id;
    if (is_default_copy || is_default_move) {
        if (ctor_param_count >= 1u && ctor_params != nullptr && ctor_params[0] != nullptr) {
            copy_src_ptr = emit_load(val_ty_t::ptr, m_local_slots[ctor_params[0]], 8u);
        } else {
            // Synthesized implicit copy/move ctor has no param_decl; bind the ABI param directly!
            inst_t p;
            p.op        = op_t::param;
            p.ty        = val_ty_t::ptr;
            p.target_id = pidx++;
            copy_src_ptr = emit(std::move(p));
        }
    }

    // Defaulted copy/move ctor on a union (e.g. `std::__variant_detail::__union` / `std::expected::__union_t`)
    // copies dsize bytes (never clobbering tail padding reused via [[no_unique_address]]).
    if ((is_default_copy || is_default_move) && rec->is_union && copy_src_ptr != invalid_id) {
        u64 copy_sz = rec->dsize > 0u ? rec->dsize : std::max<u64>(1u, rec->size);
        emit_memcpy(m_this_val, copy_src_ptr, emit_const_int(val_ty_t::i64, copy_sz), rec->align);
        finish_fn_blocks();
        return;
    }

    auto find_base_init = [&](record_decl_t* bcls) -> const ctor_init_t* {
        for (u32 i = 0; i < ctor_init_count; ++i) {
            if (ctor_inits[i].is_base && ctor_inits[i].base_cls == bcls)
                return &ctor_inits[i];
        }
        return nullptr;
    };

    u32 subobj_scope = ++m_scope_depth;
    (void)subobj_scope;

    // Step A: Virtual bases (only in C1 complete object constructor!).
    if (kind == ctor_kind_t::complete) {
        for (u32 vi = 0; vi < rec->vbase_count; ++vi) {
            record_decl_t* vb   = rec->vbases[vi].base;
            u32            bptr = emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, rec->vbases[vi].complete_offset));
            if (const ctor_init_t* bi = find_base_init(vb)) {
                if (bi->init_expr != nullptr && bi->init_expr->kind == expr_kind_t::construct_ex) {
                    lower_construct_at(bptr, bi->init_expr->ctor.ctor,
                                       std::span<expr_t* const>(bi->init_expr->ctor.args, bi->init_expr->ctor.arg_count),
                                       true);
                }
            } else if (is_default_copy && vb->copy_ctor != nullptr) {
                u32    sb  = emit_gep_bytes(copy_src_ptr, emit_const_int(val_ty_t::i64, rec->vbases[vi].complete_offset));
                u32    cid = ensure_ctor(vb->copy_ctor, ctor_kind_t::base);
                inst_t ci;
                ci.op        = op_t::call;
                ci.ty        = val_ty_t::void_ty;
                ci.target_id = cid;
                add_op(ci, bptr);
                add_op(ci, sb);
                emit_call_or_invoke(std::move(ci), vb->copy_ctor->type == nullptr
                                                       || (vb->copy_ctor->type->flags & tyf_noexcept) == 0);
            } else if (decl_t* vdc = m_tu.record_default_ctor(vb); vdc != nullptr) {
                lower_construct_at(bptr, vdc, {}, true);
            }
            emit_temp_cleanups();
            push_obj_cleanup(bptr, vb, true);
        }
    }

    // Step B: Non-virtual direct bases in declaration order.
    u32 ztt_gid = (kind == ctor_kind_t::complete && rec->has_virtual_bases) ? ensure_vtt(rec) : invalid_id;

    for (u32 i = 0; i < rec->base_count; ++i) {
        const base_spec_t& bs = rec->bases[i];
        if (bs.is_virtual || bs.base == nullptr)
            continue;
        record_decl_t* b    = bs.base;
        u32            bptr = bs.offset == 0u ? m_this_val
                                              : emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, bs.offset));

        u32 sub_vtt = invalid_id;
        if (b->has_virtual_bases) {
            if (kind == ctor_kind_t::complete && ztt_gid != invalid_id) {
                u32    sidx = m_vtt_sub_idx[rec][bs.offset];
                inst_t ga;
                ga.op        = op_t::global_addr;
                ga.ty        = val_ty_t::ptr;
                ga.target_id = ztt_gid;
                u32 zttp     = emit(std::move(ga));
                sub_vtt      = emit_gep_bytes(zttp, emit_const_int(val_ty_t::i64, static_cast<u64>(sidx) * 8u));
            } else if (m_vtt_val != invalid_id) {
                sub_vtt = emit_gep_bytes(m_vtt_val, emit_const_int(val_ty_t::i64, 8u));
            }
        }

        if (const ctor_init_t* bi = find_base_init(b)) {
            if (bi->init_expr != nullptr && bi->init_expr->kind == expr_kind_t::construct_ex) {
                lower_construct_at(bptr, bi->init_expr->ctor.ctor,
                                   std::span<expr_t* const>(bi->init_expr->ctor.args, bi->init_expr->ctor.arg_count),
                                   true, sub_vtt);
            }
        } else if ((is_default_copy || is_default_move) && copy_src_ptr != invalid_id) {
            u32     sb    = bs.offset == 0u ? copy_src_ptr
                                            : emit_gep_bytes(copy_src_ptr, emit_const_int(val_ty_t::i64, bs.offset));
            decl_t* bctor = (is_default_move && b->move_ctor != nullptr && !b->move_ctor->is_deleted())
                                ? b->move_ctor
                                : b->copy_ctor;
            if (bctor != nullptr && !bctor->is_deleted()) {
                u32    cid = ensure_ctor(bctor, ctor_kind_t::base);
                inst_t ci;
                ci.op        = op_t::call;
                ci.ty        = val_ty_t::void_ty;
                ci.target_id = cid;
                add_op(ci, bptr);
                if (sub_vtt != invalid_id)
                    add_op(ci, sub_vtt);
                add_op(ci, sb);
                emit_call_or_invoke(std::move(ci), bctor->type == nullptr
                                                       || (bctor->type->flags & tyf_noexcept) == 0);
            } else if (!b->is_empty && b->size > 0u) {
                u64 copy_sz = (!b->is_union && b->dsize > 0u) ? b->dsize : b->size;
                emit_memcpy(bptr, sb, emit_const_int(val_ty_t::i64, copy_sz), b->align);
            }
        } else if (decl_t* bdc = m_tu.record_default_ctor(b); bdc != nullptr) {
            lower_construct_at(bptr, bdc, {}, true, sub_vtt);
        }
        emit_temp_cleanups();
        push_obj_cleanup(bptr, b, true);
    }

    // Step C: Store vptrs!
    if (rec->is_polymorphic && rec->vtable != nullptr) {
        if (has_vtt && m_vtt_val != invalid_id) {
            // Load primary vptr from VTT[0] and store into `this`.
            u32 pvptr = emit_load(val_ty_t::ptr, m_vtt_val, 8u);
            emit_store(pvptr, m_this_val, 8u);
        } else {
            u32    ztv_gid = ensure_vtable(rec);
            inst_t ga;
            ga.op        = op_t::global_addr;
            ga.ty        = val_ty_t::ptr;
            ga.target_id = ztv_gid;
            u32 ztv_base = emit(std::move(ga));

            for (u32 si = 0; si < rec->vtable->section_count; ++si) {
                const vtable_section_t& sec = rec->vtable->sections[si];
                if (kind == ctor_kind_t::base && sec.is_virtual_base)
                    continue;
                u32 vptr_val = emit_gep_bytes(ztv_base,
                                              emit_const_int(val_ty_t::i64, static_cast<u64>(sec.address_point_word) * 8u));
                u32 dst_slot = sec.subobj_offset == 0u
                                   ? m_this_val
                                   : emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, sec.subobj_offset));
                emit_store(vptr_val, dst_slot, 8u);
            }
        }
    }

    // Step D: Initialize non-static data members in declaration order.
    auto find_ctor_init = [&](const field_t* fld) -> const ctor_init_t* {
        for (u32 ci = 0; ci < ctor_init_count; ++ci) {
            if (ctor_inits[ci].field == fld)
                return &ctor_inits[ci];
        }
        return nullptr;
    };
    auto lower_field_init = [&](u32 fptr, const field_t& f, const expr_t* init_ex) {
        if (f.is_bitfield) {
            u32 v = lower_expr(init_ex);
            store_lval(lval_t{fptr, f.type, &f, false}, v, init_ex->type);
        } else {
            lower_local_init(fptr, f.type, init_ex);
        }
        emit_temp_cleanups();
    };
    auto lower_anon_sub_inits = [&](auto&& self, u32 base_ptr, record_decl_t* anon_rec) -> bool {
        bool any = false;
        for (u32 si = 0; si < anon_rec->field_count; ++si) {
            const field_t& sf   = anon_rec->fields[si];
            u32            sfpt = sf.byte_offset == 0u
                                      ? base_ptr
                                      : emit_gep_bytes(base_ptr, emit_const_int(val_ty_t::i64, sf.byte_offset));
            if (const ctor_init_t* smi = find_ctor_init(&sf); smi != nullptr && smi->init_expr != nullptr) {
                lower_field_init(sfpt, sf, smi->init_expr);
                any = true;
            } else if (sf.name == sym_invalid && sf.type->is_record() && sf.type->record != nullptr) {
                if (self(self, sfpt, sf.type->record))
                    any = true;
            } else if (sf.default_init != nullptr) {
                lower_field_init(sfpt, sf, sf.default_init);
                any = true;
            }
        }
        return any;
    };

    auto unwrap_array_record = [&](type_t* ty, u64& out_cnt, record_decl_t*& out_rec) -> bool {
        out_cnt = 1u;
        out_rec = nullptr;
        if (ty == nullptr || !ty->is_array())
            return false;
        while (ty != nullptr && ty->is_array()) {
            if ((ty->flags & tyf_incomplete_array) != 0 || ty->arr.count == 0u)
                return false;
            out_cnt *= ty->arr.count;
            ty = ty->arr.elem;
        }
        if (ty != nullptr && ty->is_record() && ty->record != nullptr) {
            out_rec = m_tu.types.resolve_record(ty->record);
            return out_rec != nullptr;
        }
        return false;
    };

    for (u32 fi = 0; fi < rec->field_count; ++fi) {
        const field_t&     f    = rec->fields[fi];
        u32                fptr = f.byte_offset == 0u ? m_this_val
                                                      : emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, f.byte_offset));
        const ctor_init_t* mi   = find_ctor_init(&f);

        if (mi != nullptr && mi->init_expr != nullptr) {
            lower_field_init(fptr, f, mi->init_expr);
        } else if (f.name == sym_invalid && f.type->is_record() && f.type->record != nullptr
                   && !(is_default_copy || is_default_move)
                   && lower_anon_sub_inits(lower_anon_sub_inits, fptr, f.type->record)) {
            // Anonymous struct/union sub-fields initialized via member-initializer list (e.g. `basic_string::__long`).
        } else if ((is_default_copy || is_default_move) && copy_src_ptr != invalid_id) {
            u32 sf = f.byte_offset == 0u ? copy_src_ptr
                                         : emit_gep_bytes(copy_src_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
            decl_t*        sub_ctor   = nullptr;
            u64            arr_cnt    = 0u;
            record_decl_t* arr_rec    = nullptr;
            bool           is_rec_arr = unwrap_array_record(f.type, arr_cnt, arr_rec);
            if (f.type->is_record() && f.type->record != nullptr && !f.type->record->is_trivially_copyable) {
                sub_ctor = (is_default_move && f.type->record->move_ctor != nullptr && !f.type->record->move_ctor->is_deleted())
                               ? f.type->record->move_ctor
                               : f.type->record->copy_ctor;
            } else if (is_rec_arr && !arr_rec->is_trivially_copyable) {
                sub_ctor = (is_default_move && arr_rec->move_ctor != nullptr && !arr_rec->move_ctor->is_deleted())
                               ? arr_rec->move_ctor
                               : arr_rec->copy_ctor;
            }
            if (is_rec_arr && sub_ctor != nullptr && !sub_ctor->is_deleted()) {
                u32 cid    = ensure_ctor(sub_ctor, ctor_kind_t::complete);
                u64 es     = std::max<u64>(1u, arr_rec->size);
                u32 i_slot = emit_entry_alloca(8u, 8u);
                emit_store(emit_const_int(val_ty_t::i64, 0u), i_slot, 8u);
                u32 cond_bb = cur_fn().add_block("arr_cp_cond");
                u32 body_bb = cur_fn().add_block("arr_cp_body");
                u32 done_bb = cur_fn().add_block("arr_cp_done");
                emit_br(cond_bb);

                m_cur_bb = cond_bb;
                u32 iv   = emit_load(val_ty_t::i64, i_slot, 8u);
                u32 cmp  = emit_binop(op_t::icmp_ult, val_ty_t::i1, iv, emit_const_int(val_ty_t::i64, arr_cnt));
                emit_cond_br(cmp, body_bb, done_bb);

                m_cur_bb = body_bb;
                u32 off  = emit_binop(op_t::mul, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, es));
                u32 dep  = emit_gep_bytes(fptr, off);
                u32 sep  = emit_gep_bytes(sf, off);
                inst_t cc;
                cc.op        = op_t::call;
                cc.ty        = val_ty_t::void_ty;
                cc.target_id = cid;
                add_op(cc, dep);
                add_op(cc, sep);
                emit_call_or_invoke(std::move(cc), sub_ctor->type == nullptr
                                                       || (sub_ctor->type->flags & tyf_noexcept) == 0);
                emit_store(emit_binop(op_t::add, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, 1u)), i_slot, 8u);
                emit_br(cond_bb);

                m_cur_bb = done_bb;
            } else if (!is_rec_arr && sub_ctor != nullptr && !sub_ctor->is_deleted()) {
                u32    cid = ensure_ctor(sub_ctor, ctor_kind_t::complete);
                inst_t cc;
                cc.op        = op_t::call;
                cc.ty        = val_ty_t::void_ty;
                cc.target_id = cid;
                add_op(cc, fptr);
                add_op(cc, sf);
                emit_call_or_invoke(std::move(cc), sub_ctor->type == nullptr
                                                       || (sub_ctor->type->flags & tyf_noexcept) == 0);
            } else if (!(f.type->is_record() && f.type->record != nullptr && f.type->record->is_empty)) {
                u64 copy_sz = (f.is_no_unique_address && f.type->is_record() && f.type->record != nullptr
                               && f.type->record->dsize > 0u)
                                  ? f.type->record->dsize
                                  : std::max<u64>(1u, f.type->size);
                emit_memcpy(fptr, sf, emit_const_int(val_ty_t::i64, copy_sz), f.type->align);
            }
        } else if (f.default_init != nullptr) {
            lower_field_init(fptr, f, f.default_init);
        } else if (!rec->is_union && f.type->is_record() && f.type->record != nullptr) {
            record_decl_t* frec = m_tu.types.resolve_record(f.type->record);
            if (!frec->is_trivial) {
                if (decl_t* fdc = m_tu.record_default_ctor(frec); fdc != nullptr) {
                    lower_construct_at(fptr, fdc, {});
                    emit_temp_cleanups();
                }
            }
        } else if (!rec->is_union) {
            u64            arr_cnt = 0u;
            record_decl_t* frec    = nullptr;
            if (unwrap_array_record(f.type, arr_cnt, frec) && !frec->is_trivial) {
                if (decl_t* fdc = m_tu.record_default_ctor(frec); fdc != nullptr) {
                    u64 es     = std::max<u64>(1u, frec->size);
                    u32 i_slot = emit_entry_alloca(8u, 8u);
                    emit_store(emit_const_int(val_ty_t::i64, 0u), i_slot, 8u);
                    u32 cond_bb = cur_fn().add_block("arr_ctor_cond");
                    u32 body_bb = cur_fn().add_block("arr_ctor_body");
                    u32 done_bb = cur_fn().add_block("arr_ctor_done");
                    emit_br(cond_bb);

                    m_cur_bb = cond_bb;
                    u32 iv   = emit_load(val_ty_t::i64, i_slot, 8u);
                    u32 cmp  = emit_binop(op_t::icmp_ult, val_ty_t::i1, iv, emit_const_int(val_ty_t::i64, arr_cnt));
                    emit_cond_br(cmp, body_bb, done_bb);

                    m_cur_bb = body_bb;
                    u32 off  = emit_binop(op_t::mul, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, es));
                    u32 ep   = emit_gep_bytes(fptr, off);
                    lower_construct_at(ep, fdc, {});
                    emit_temp_cleanups();
                    emit_store(emit_binop(op_t::add, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, 1u)), i_slot, 8u);
                    emit_br(cond_bb);

                    m_cur_bb = done_bb;
                }
            }
        }

        if (f.type->is_record() && f.type->record != nullptr)
            push_obj_cleanup(fptr, f.type->record, true);
    }

    // Step E: User constructor body.
    if (ctor_body != nullptr)
        lower_stmt(ctor_body);

    // Clear eh_only subobject cleanups on normal completion.
    m_cleanups.clear();
    m_scope_depth = 0u;
    finish_fn_blocks();
}

void lowerer_t::lower_dtor_variant(decl_t* dtor, dtor_kind_t kind) {
    record_decl_t* rec = dtor->parent_rec;
    if (rec == nullptr)
        return;

    u32 fid = ensure_dtor(dtor, kind);
    if (!m_lowered_funcs.insert(fid).second)
        return;

    if (try_use_odr_cache(fid, dtor))
        return;

    m_mod.funcs[fid].is_declaration = false;
    reset_fn_state(fid, m_tu.types.void_ty());

    bool has_vtt = (kind == dtor_kind_t::base) && rec->has_virtual_bases;
    u32  pidx    = 0u;
    {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        m_this_val  = emit(std::move(p));
    }
    if (has_vtt) {
        inst_t p;
        p.op        = op_t::param;
        p.ty        = val_ty_t::ptr;
        p.target_id = pidx++;
        m_vtt_val   = emit(std::move(p));
    }

    if (kind == dtor_kind_t::deleting) {
        // D0: call D1(this), then operator delete(this).
        u32    d1  = ensure_dtor(dtor, dtor_kind_t::complete);
        inst_t c1;
        c1.op        = op_t::call;
        c1.ty        = val_ty_t::void_ty;
        c1.target_id = d1;
        add_op(c1, m_this_val);
        emit(std::move(c1));

        u32    del = ensure_rt_func("_ZdlPv", make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr}));
        inst_t c2;
        c2.op        = op_t::call;
        c2.ty        = val_ty_t::void_ty;
        c2.target_id = del;
        add_op(c2, m_this_val);
        emit(std::move(c2));

        finish_fn_blocks();
        return;
    }

    if (kind == dtor_kind_t::complete) {
        // D1: call D2(this [, &_ZTT]), then destroy virtual bases in reverse DFS order.
        u32    d2 = ensure_dtor(dtor, dtor_kind_t::base);
        inst_t c1;
        c1.op        = op_t::call;
        c1.ty        = val_ty_t::void_ty;
        c1.target_id = d2;
        add_op(c1, m_this_val);
        if (rec->has_virtual_bases) {
            u32    ztt_gid = ensure_vtt(rec);
            inst_t ga;
            ga.op        = op_t::global_addr;
            ga.ty        = val_ty_t::ptr;
            ga.target_id = ztt_gid;
            add_op(c1, emit(std::move(ga)));
        }
        emit(std::move(c1));

        for (u32 vi = rec->vbase_count; vi > 0u; --vi) {
            record_decl_t* vb = rec->vbases[vi - 1u].base;
            if (vb != nullptr && !vb->is_trivially_destructible && vb->dtor != nullptr) {
                u32    bptr = emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, rec->vbases[vi - 1u].complete_offset));
                u32    vd2  = ensure_dtor(vb->dtor, dtor_kind_t::base);
                inst_t c2;
                c2.op        = op_t::call;
                c2.ty        = val_ty_t::void_ty;
                c2.target_id = vd2;
                add_op(c2, bptr);
                emit(std::move(c2));
            }
        }

        finish_fn_blocks();
        return;
    }

    // D2 (base object destructor):
    // 1. Reset vptrs to this class's vtable.
    if (rec->is_polymorphic && rec->vtable != nullptr) {
        if (has_vtt && m_vtt_val != invalid_id) {
            u32 pvptr = emit_load(val_ty_t::ptr, m_vtt_val, 8u);
            emit_store(pvptr, m_this_val, 8u);
        } else {
            u32    ztv_gid = ensure_vtable(rec);
            inst_t ga;
            ga.op        = op_t::global_addr;
            ga.ty        = val_ty_t::ptr;
            ga.target_id = ztv_gid;
            u32 ztv_base = emit(std::move(ga));
            for (u32 si = 0; si < rec->vtable->section_count; ++si) {
                const vtable_section_t& sec = rec->vtable->sections[si];
                if (sec.is_virtual_base)
                    continue;
                u32 vptr_val = emit_gep_bytes(ztv_base,
                                              emit_const_int(val_ty_t::i64, static_cast<u64>(sec.address_point_word) * 8u));
                u32 dst_slot = sec.subobj_offset == 0u
                                   ? m_this_val
                                   : emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, sec.subobj_offset));
                emit_store(vptr_val, dst_slot, 8u);
            }
        }
    }

    // 2. Run user destructor body.
    if (stmt_t* dbody = m_tu.fn_body(dtor); dbody != nullptr)
        lower_stmt(dbody);

    // 3. Destroy non-static data members in reverse declaration order (ISO C++ [class.dtor]/13: never for unions).
    if (!rec->is_union) {
        for (u32 fi = rec->field_count; fi > 0u; --fi) {
            const field_t& f = rec->fields[fi - 1u];
            if (f.type->is_record() && f.type->record != nullptr) {
                record_decl_t* frec = m_tu.types.resolve_record(f.type->record);
                if (!frec->is_trivially_destructible && frec->dtor != nullptr) {
                    u32    fp  = f.byte_offset == 0u ? m_this_val
                                                     : emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, f.byte_offset));
                    u32    df  = ensure_dtor(frec->dtor, dtor_kind_t::complete);
                    inst_t ci;
                    ci.op        = op_t::call;
                    ci.ty        = val_ty_t::void_ty;
                    ci.target_id = df;
                    add_op(ci, fp);
                    emit(std::move(ci));
                }
            } else if (f.type->is_array()) {
                u64     arr_cnt = 1u;
                type_t* et      = f.type;
                while (et != nullptr && et->is_array()) {
                    if ((et->flags & tyf_incomplete_array) != 0 || et->arr.count == 0u) {
                        arr_cnt = 0u;
                        break;
                    }
                    arr_cnt *= et->arr.count;
                    et = et->arr.elem;
                }
                if (arr_cnt > 0u && et != nullptr && et->is_record() && et->record != nullptr) {
                    record_decl_t* frec = m_tu.types.resolve_record(et->record);
                    if (!frec->is_trivially_destructible && frec->dtor != nullptr) {
                        u32 fp     = f.byte_offset == 0u ? m_this_val
                                                         : emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, f.byte_offset));
                        u32 df     = ensure_dtor(frec->dtor, dtor_kind_t::complete);
                        u64 es     = std::max<u64>(1u, frec->size);
                        u32 i_slot = emit_entry_alloca(8u, 8u);
                        emit_store(emit_const_int(val_ty_t::i64, arr_cnt), i_slot, 8u);
                        u32 cond_bb = cur_fn().add_block("arr_dtor_cond");
                        u32 body_bb = cur_fn().add_block("arr_dtor_body");
                        u32 done_bb = cur_fn().add_block("arr_dtor_done");
                        emit_br(cond_bb);

                        m_cur_bb = cond_bb;
                        u32 iv   = emit_load(val_ty_t::i64, i_slot, 8u);
                        u32 cmp  = emit_binop(op_t::icmp_ugt, val_ty_t::i1, iv, emit_const_int(val_ty_t::i64, 0u));
                        emit_cond_br(cmp, body_bb, done_bb);

                        m_cur_bb = body_bb;
                        u32 dec  = emit_binop(op_t::sub, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, 1u));
                        emit_store(dec, i_slot, 8u);
                        u32 off  = emit_binop(op_t::mul, val_ty_t::i64, dec, emit_const_int(val_ty_t::i64, es));
                        u32 ep   = emit_gep_bytes(fp, off);
                        inst_t ci;
                        ci.op        = op_t::call;
                        ci.ty        = val_ty_t::void_ty;
                        ci.target_id = df;
                        add_op(ci, ep);
                        emit(std::move(ci));
                        emit_br(cond_bb);

                        m_cur_bb = done_bb;
                    }
                }
            }
        }
    }

    // 4. Destroy non-virtual bases in reverse declaration order.
    for (u32 bi = rec->base_count; bi > 0u; --bi) {
        const base_spec_t& bs = rec->bases[bi - 1u];
        if (bs.is_virtual || bs.base == nullptr || bs.base->is_trivially_destructible || bs.base->dtor == nullptr)
            continue;
        u32    bp  = bs.offset == 0u ? m_this_val
                                     : emit_gep_bytes(m_this_val, emit_const_int(val_ty_t::i64, bs.offset));
        u32    bd2 = ensure_dtor(bs.base->dtor, dtor_kind_t::base);
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::void_ty;
        ci.target_id = bd2;
        add_op(ci, bp);
        if (bs.base->has_virtual_bases) {
            u32 sub_vtt = m_vtt_val != invalid_id
                              ? emit_gep_bytes(m_vtt_val, emit_const_int(val_ty_t::i64, 8u))
                              : emit_null_ptr();
            add_op(ci, sub_vtt);
        }
        emit(std::move(ci));
    }

    finish_fn_blocks();
}

// ---------------------------------------------------------------------------
// C++ Expressions & Statements Lowering
// ---------------------------------------------------------------------------

u32 lowerer_t::lower_construct_at(u32                      dst_ptr,
                                  decl_t*                  ctor,
                                  std::span<expr_t* const> args,
                                  bool                     is_base,
                                  u32                      vtt_ptr) {
    if (ctor == nullptr)
        return dst_ptr;

    // ISO C++ [dcl.init]/8: value-initialization `T()` of a class/union with a defaulted (non-user-provided)
    // default constructor zero-initializes the object first (e.g. `libc++` `basic_string() : __rep_() {}`!).
    if (args.empty() && !is_base && ctor->is_defaulted() && m_tu.fn_body(ctor) == nullptr
        && ctor->parent_rec != nullptr && !ctor->parent_rec->is_empty) {
        emit_memset(dst_ptr, emit_const_int(val_ty_t::i8, 0u),
                    emit_const_int(val_ty_t::i64, std::max<u64>(1u, ctor->parent_rec->size)),
                    ctor->parent_rec->align);
    }

    ctor_kind_t ck      = is_base ? ctor_kind_t::base : ctor_kind_t::complete;
    bool        has_vtt = is_base && ctor->parent_rec != nullptr && ctor->parent_rec->has_virtual_bases;
    u32         cid     = ensure_ctor(ctor, ck);
    abi_sig_t   sig     = m_mod.funcs[cid].sig;

    inst_t ci;
    ci.op        = op_t::call;
    ci.ty        = val_ty_t::void_ty;
    ci.target_id = cid;
    add_op(ci, dst_ptr);
    if (has_vtt)
        add_op(ci, vtt_ptr != invalid_id ? vtt_ptr : emit_null_ptr());

    u32 sig_off    = has_vtt ? 2u : 1u;
    u32 total_args = std::max<u32>(static_cast<u32>(args.size()), ctor->type->fn.param_count);
    for (u32 i = 0; i < total_args; ++i) {
        const expr_t* arg = (i < args.size())
                                ? args[i]
                                : (ctor->fn.default_args != nullptr ? ctor->fn.default_args[i] : nullptr);
        if (arg == nullptr)
            break;
        type_t*          pty = (i < ctor->type->fn.param_count) ? ctor->type->fn.params[i] : arg->type;
        const abi_arg_t& pa  = sig.params[i + sig_off];
        if (pty->is_reference()) {
            add_op(ci, lower_ref_init_addr(arg, pty));
        } else if (pa.kind == abi_kind_t::direct) {
            u32 v = lower_expr(arg);
            add_op(ci, emit_cast(v, arg->type, pty));
        } else if (pa.kind == abi_kind_t::indirect || pa.kind == abi_kind_t::byval) {
            u32 tmp = emit_entry_alloca(pa.size, pa.align);
            if (m_tu.cpp_mode && pty->is_record() && pty->record != nullptr
                && (!pty->record->is_trivially_copyable || !pty->record->is_trivially_destructible)) {
                lower_local_init(tmp, pty, arg);
                push_obj_cleanup(tmp, pty->record, false, true);
            } else {
                u32 src_p = lower_expr(arg);
                if (pty->is_member_func_ptr())
                    src_p = emit_cast(src_p, arg->type, pty);
                emit_memcpy(tmp, src_p, emit_const_int(val_ty_t::i64, pa.size), pa.align);
            }
            add_op(ci, tmp);
        } else {
            u32 src_p = lower_expr(arg);
            if (pty->is_member_func_ptr())
                src_p = emit_cast(src_p, arg->type, pty);
            add_op(ci, src_p);
        }
    }

    bool can_throw = (ctor->type->flags & tyf_noexcept) == 0;
    emit_call_or_invoke(std::move(ci), can_throw);

    return dst_ptr;
}

u32 lowerer_t::lower_derived_to_base_ptr(u32            ptr_val,
                                         record_decl_t* from_cls,
                                         record_decl_t* to_cls,
                                         bool           is_virt) {
    if (from_cls == to_cls)
        return ptr_val;

    base_path_t bp = m_tu.types.find_base_path(from_cls, to_cls);
    if (!bp.found)
        return ptr_val;

    if (!bp.is_virtual && !is_virt) {
        if (bp.offset == 0u)
            return ptr_val;
        // Preserve nullptr on derived* -> base*!
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, ptr_val, emit_null_ptr());
        u32 adj     = emit_gep_bytes(ptr_val, emit_const_int(val_ty_t::i64, bp.offset));
        inst_t sel;
        sel.op = op_t::select;
        sel.ty = val_ty_t::ptr;
        add_op(sel, is_null);
        add_op(sel, emit_null_ptr());
        add_op(sel, adj);
        return emit(std::move(sel));
    }

    // Virtual base adjustment: load vptr, read vbase offset at vptr + bp.vbase_slot, add to ptr_val!
    u32 nonnull_bb = cur_fn().add_block("vb_nn");
    u32 done_bb    = cur_fn().add_block("vb_done");
    u32 slot       = emit_entry_alloca(8u, 8u);
    emit_store(emit_null_ptr(), slot, 8u);

    u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, ptr_val, emit_null_ptr());
    emit_cond_br(is_null, done_bb, nonnull_bb);

    m_cur_bb    = nonnull_bb;
    u32 vptr    = emit_load(val_ty_t::ptr, ptr_val, 8u);
    u32 vb_slot = emit_gep_bytes(vptr, emit_const_int(val_ty_t::i64, static_cast<u64>(bp.vbase_slot)));
    u32 vb_off  = emit_load(val_ty_t::i64, vb_slot, 8u);
    u32 vb_ptr  = emit_gep_bytes(ptr_val, vb_off);
    if (bp.after_vbase_off != 0u)
        vb_ptr = emit_gep_bytes(vb_ptr, emit_const_int(val_ty_t::i64, bp.after_vbase_off));
    emit_store(vb_ptr, slot, 8u);
    emit_br(done_bb);

    m_cur_bb = done_bb;

    return emit_load(val_ty_t::ptr, slot, 8u);
}

u32 lowerer_t::try_lower_std_container_fast(const expr_t* e, u32 this_ptr, std::span<const u32> arg_vals) {
    const decl_t* m = e->mcall.method;
    if (!m_tu.cpp_mode || m == nullptr || m->parent_rec == nullptr || m->type == nullptr
        || !m->type->is_func() || this_ptr == invalid_id) {
        return invalid_id;
    }

    const record_decl_t* rec = m->parent_rec;
    // Strictly require verified host libc++ inline ABI namespace `std::__1`.
    if (rec->parent_rec != nullptr || rec->parent_ns == nullptr || rec->parent_ns->parent == nullptr
        || rec->parent_ns->name == sym_invalid || rec->parent_ns->parent->name == sym_invalid) {
        return invalid_id;
    }
    if (m_interner.view(rec->parent_ns->name) != "__1"
        || m_interner.view(rec->parent_ns->parent->name) != "std") {
        return invalid_id;
    }
    if (rec->name == sym_invalid || rec->tmpl_info == nullptr)
        return invalid_id;

    std::string_view rname = m_interner.view(rec->name);
    std::string_view mname = m->name != sym_invalid ? m_interner.view(m->name) : std::string_view{};
    const type_t*    ret_t = m->type->fn.ret;

    auto div_by_elem = [&](u32 byte_diff, u64 elem_sz) -> u32 {
        if (elem_sz <= 1u)
            return byte_diff;
        if ((elem_sz & (elem_sz - 1u)) == 0u) {
            u64 sh = 0u;
            u64 tmp = elem_sz;
            while (tmp > 1u) { tmp >>= 1u; ++sh; }
            return emit_binop(op_t::lshr, val_ty_t::i64, byte_diff, emit_const_int(val_ty_t::i64, sh));
        }
        return emit_binop(op_t::udiv, val_ty_t::i64, byte_diff, emit_const_int(val_ty_t::i64, elem_sz));
    };

    auto mul_by_elem = [&](u32 idx64, u64 elem_sz) -> u32 {
        if (elem_sz <= 1u)
            return idx64;
        if ((elem_sz & (elem_sz - 1u)) == 0u) {
            u64 sh = 0u;
            u64 tmp = elem_sz;
            while (tmp > 1u) { tmp >>= 1u; ++sh; }
            return emit_binop(op_t::shl, val_ty_t::i64, idx64, emit_const_int(val_ty_t::i64, sh));
        }
        return emit_binop(op_t::mul, val_ty_t::i64, idx64, emit_const_int(val_ty_t::i64, elem_sz));
    };

    // 1. libc++ `std::__1::vector<T, std::__1::allocator<T>>` (24 B: __begin_@0, __end_@8, __cap_@16).
    if (rname == "vector" && rec->size == 24u && rec->align == 8u && rec->tmpl_info->arg_count >= 1u
        && rec->tmpl_info->args[0].kind == tmpl_arg_kind_t::type_arg
        && rec->tmpl_info->args[0].type != nullptr) {
        const type_t* elem_ty = m_tu.types.resolve_type_unqual(rec->tmpl_info->args[0].type->unq);
        if (elem_ty->is_bool() || elem_ty->size == 0u)
            return invalid_id;
        if (rec->tmpl_info->arg_count >= 2u) {
            const auto& a1 = rec->tmpl_info->args[1];
            if (a1.kind != tmpl_arg_kind_t::type_arg || a1.type == nullptr
                || !a1.type->unq->is_record() || a1.type->unq->record == nullptr
                || a1.type->unq->record->name == sym_invalid
                || m_interner.view(a1.type->unq->record->name) != "allocator") {
                return invalid_id;
            }
        }
        u64 elem_sz = elem_ty->size;
        if (arg_vals.empty()) {
            if (mname == "data" && ret_t->is_pointer())
                return emit_load(val_ty_t::ptr, this_ptr, 8u);
            if (mname == "front" && ret_t->is_reference())
                return emit_load(val_ty_t::ptr, this_ptr, 8u);
            if (mname == "back" && ret_t->is_reference()) {
                u32 end_p = emit_load(val_ty_t::ptr, emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 8u)), 8u);
                return emit_gep_bytes(end_p, emit_const_int(val_ty_t::i64, static_cast<u64>(-static_cast<i64>(elem_sz))));
            }
            if (mname == "size" && ret_t->is_integer() && ret_t->size == 8u) {
                u32 beg_p = emit_load(val_ty_t::ptr, this_ptr, 8u);
                u32 end_p = emit_load(val_ty_t::ptr, emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 8u)), 8u);
                u32 diff  = emit_binop(op_t::sub, val_ty_t::i64,
                                       emit_unop(op_t::ptrtoint, val_ty_t::i64, end_p),
                                       emit_unop(op_t::ptrtoint, val_ty_t::i64, beg_p));
                return div_by_elem(diff, elem_sz);
            }
            if (mname == "capacity" && ret_t->is_integer() && ret_t->size == 8u) {
                u32 beg_p = emit_load(val_ty_t::ptr, this_ptr, 8u);
                u32 cap_p = emit_load(val_ty_t::ptr, emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 16u)), 8u);
                u32 diff  = emit_binop(op_t::sub, val_ty_t::i64,
                                       emit_unop(op_t::ptrtoint, val_ty_t::i64, cap_p),
                                       emit_unop(op_t::ptrtoint, val_ty_t::i64, beg_p));
                return div_by_elem(diff, elem_sz);
            }
            if (mname == "empty" && ret_t->is_bool()) {
                u32 beg_p = emit_load(val_ty_t::ptr, this_ptr, 8u);
                u32 end_p = emit_load(val_ty_t::ptr, emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 8u)), 8u);
                u32 eq    = emit_binop(op_t::icmp_eq, val_ty_t::i1, beg_p, end_p);
                return emit_unop(op_t::zext, val_ty_t::i8, eq);
            }
        } else if (arg_vals.size() == 1u && m->op_kind == cxx_op_t::subscript && ret_t->is_reference()) {
            u32 beg_p = emit_load(val_ty_t::ptr, this_ptr, 8u);
            u32 off   = mul_by_elem(arg_vals[0], elem_sz);
            return emit_gep_bytes(beg_p, off);
        }
        return invalid_id;
    }

    // 2. libc++ `std::__1::span<T, Extent>` (dynamic: 16 B __data_@0, __size_@8; static: 8 B __data_@0).
    if (rname == "span" && rec->tmpl_info->arg_count == 2u
        && rec->tmpl_info->args[0].kind == tmpl_arg_kind_t::type_arg
        && rec->tmpl_info->args[0].type != nullptr
        && rec->tmpl_info->args[1].kind == tmpl_arg_kind_t::value_arg) {
        const type_t* elem_ty = m_tu.types.resolve_type_unqual(rec->tmpl_info->args[0].type->unq);
        if (elem_ty->size == 0u)
            return invalid_id;
        u64  elem_sz    = elem_ty->size;
        i64  extent     = rec->tmpl_info->args[1].ival;
        bool is_dynamic = (extent == -1);
        if (is_dynamic && !(rec->size == 16u && rec->align == 8u))
            return invalid_id;
        if (!is_dynamic && !(rec->size == 8u && rec->align == 8u))
            return invalid_id;

        auto load_span_sz = [&]() -> u32 {
            return is_dynamic
                       ? emit_load(val_ty_t::i64, emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 8u)), 8u)
                       : emit_const_int(val_ty_t::i64, static_cast<u64>(extent));
        };

        if (arg_vals.empty()) {
            if (mname == "data" && ret_t->is_pointer())
                return emit_load(val_ty_t::ptr, this_ptr, 8u);
            if (mname == "front" && ret_t->is_reference())
                return emit_load(val_ty_t::ptr, this_ptr, 8u);
            if (mname == "back" && ret_t->is_reference()) {
                u32 data_p = emit_load(val_ty_t::ptr, this_ptr, 8u);
                u32 last_i = emit_binop(op_t::sub, val_ty_t::i64, load_span_sz(), emit_const_int(val_ty_t::i64, 1u));
                return emit_gep_bytes(data_p, mul_by_elem(last_i, elem_sz));
            }
            if (mname == "size" && ret_t->is_integer() && ret_t->size == 8u)
                return load_span_sz();
            if (mname == "size_bytes" && ret_t->is_integer() && ret_t->size == 8u)
                return mul_by_elem(load_span_sz(), elem_sz);
            if (mname == "empty" && ret_t->is_bool()) {
                u32 eq = emit_binop(op_t::icmp_eq, val_ty_t::i1, load_span_sz(), emit_const_int(val_ty_t::i64, 0u));
                return emit_unop(op_t::zext, val_ty_t::i8, eq);
            }
        } else if (arg_vals.size() == 1u && m->op_kind == cxx_op_t::subscript && ret_t->is_reference()) {
            u32 data_p = emit_load(val_ty_t::ptr, this_ptr, 8u);
            return emit_gep_bytes(data_p, mul_by_elem(arg_vals[0], elem_sz));
        }
        return invalid_id;
    }

    // 3. libc++ `std::__1::basic_string<char, char_traits<char>, allocator<char>>` (24 B ABI v1 LE LP64).
    if (rname == "basic_string" && rec->size == 24u && rec->align == 8u && rec->tmpl_info->arg_count >= 3u
        && rec->tmpl_info->args[0].kind == tmpl_arg_kind_t::type_arg
        && rec->tmpl_info->args[0].type != nullptr && rec->tmpl_info->args[0].type->unq->kind == type_kind_t::char_ty
        && rec->tmpl_info->args[1].kind == tmpl_arg_kind_t::type_arg
        && rec->tmpl_info->args[1].type != nullptr && rec->tmpl_info->args[1].type->unq->is_record()
        && rec->tmpl_info->args[1].type->unq->record != nullptr
        && rec->tmpl_info->args[1].type->unq->record->name != sym_invalid
        && m_interner.view(rec->tmpl_info->args[1].type->unq->record->name) == "char_traits"
        && rec->tmpl_info->args[2].kind == tmpl_arg_kind_t::type_arg
        && rec->tmpl_info->args[2].type != nullptr && rec->tmpl_info->args[2].type->unq->is_record()
        && rec->tmpl_info->args[2].type->unq->record != nullptr
        && rec->tmpl_info->args[2].type->unq->record->name != sym_invalid
        && m_interner.view(rec->tmpl_info->args[2].type->unq->record->name) == "allocator") {
        auto emit_str_is_long = [&](u32& out_b0) -> u32 {
            out_b0    = emit_load(val_ty_t::i8, this_ptr, 1u);
            u32 low1  = emit_binop(op_t::and_op, val_ty_t::i8, out_b0, emit_const_int(val_ty_t::i8, 1u));
            return emit_binop(op_t::icmp_ne, val_ty_t::i1, low1, emit_const_int(val_ty_t::i8, 0u));
        };
        auto emit_str_size = [&]() -> u32 {
            u32 b0       = invalid_id;
            u32 is_long  = emit_str_is_long(b0);
            u32 short_b  = emit_binop(op_t::lshr, val_ty_t::i8, b0, emit_const_int(val_ty_t::i8, 1u));
            u32 short_sz = emit_unop(op_t::zext, val_ty_t::i64, short_b);
            u32 long_sz  = emit_load(val_ty_t::i64, emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 8u)), 8u);
            inst_t sel;
            sel.op = op_t::select;
            sel.ty = val_ty_t::i64;
            add_op(sel, is_long);
            add_op(sel, long_sz);
            add_op(sel, short_sz);
            return emit(std::move(sel));
        };
        auto emit_str_data = [&]() -> u32 {
            u32 b0      = invalid_id;
            u32 is_long = emit_str_is_long(b0);
            u32 short_p = emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 1u));
            u32 long_p  = emit_load(val_ty_t::ptr, emit_gep_bytes(this_ptr, emit_const_int(val_ty_t::i64, 16u)), 8u);
            inst_t sel;
            sel.op = op_t::select;
            sel.ty = val_ty_t::ptr;
            add_op(sel, is_long);
            add_op(sel, long_p);
            add_op(sel, short_p);
            return emit(std::move(sel));
        };

        if (arg_vals.empty()) {
            if ((mname == "size" || mname == "length") && ret_t->is_integer() && ret_t->size == 8u)
                return emit_str_size();
            if (mname == "empty" && ret_t->is_bool()) {
                u32 eq = emit_binop(op_t::icmp_eq, val_ty_t::i1, emit_str_size(), emit_const_int(val_ty_t::i64, 0u));
                return emit_unop(op_t::zext, val_ty_t::i8, eq);
            }
            if ((mname == "data" || mname == "c_str") && ret_t->is_pointer())
                return emit_str_data();
        } else if (arg_vals.size() == 1u && m->op_kind == cxx_op_t::subscript && ret_t->is_reference()) {
            return emit_gep_bytes(emit_str_data(), arg_vals[0]);
        }
    }

    return invalid_id;
}

u32 lowerer_t::lower_member_call(const expr_t* e, u32 ret_slot_override) {
    decl_t* m = e->mcall.method;
    if (m == nullptr)
        return emit_const_int(val_ty_t::i32, 0u);

    bool is_static = (m->cxx_flags & df_static_member) != 0;
    bool is_arrow  = (e->flags & ef_arrow) != 0;
    bool is_qual   = (e->flags & ef_qualified) != 0;
    // ISO C++17 [expr.ass]/1: in `lhs op= rhs` (including overloaded `operator=`),
    // the right-hand operand is sequenced before the left-hand object expression!
    bool is_rhs_first = m_tu.cpp_mode && !is_static
                     && (m->op_kind == cxx_op_t::assign || m->op_kind == cxx_op_t::plus_eq
                         || m->op_kind == cxx_op_t::minus_eq || m->op_kind == cxx_op_t::mul_eq
                         || m->op_kind == cxx_op_t::div_eq || m->op_kind == cxx_op_t::mod_eq
                         || m->op_kind == cxx_op_t::bit_xor_eq || m->op_kind == cxx_op_t::bit_and_eq
                         || m->op_kind == cxx_op_t::bit_or_eq || m->op_kind == cxx_op_t::shl_eq
                         || m->op_kind == cxx_op_t::shr_eq);
    u32 this_ptr = invalid_id;

    abi_sig_t sig = classify_decl_sig(m);
    u32       sid = m_mod.add_sig(sig);

    auto lower_args = [&]() -> std::vector<u32> {
        std::vector<u32> arg_vals;
        arg_vals.reserve(e->mcall.arg_count);
        u32 sig_off = is_static ? 0u : 1u;
        for (u32 i = 0; i < e->mcall.arg_count; ++i) {
            const expr_t* arg = e->mcall.args[i];
            if (i + sig_off < sig.params.size()) {
                const abi_arg_t& pa  = sig.params[i + sig_off];
                type_t*          pty = m_tu.types.resolve_type(m_tu.fn_type(m)->fn.params[i]);
                if (pty->is_reference()) {
                    arg_vals.push_back(lower_ref_init_addr(arg, pty));
                } else if (pa.kind == abi_kind_t::direct) {
                    u32 v = lower_expr(arg);
                    arg_vals.push_back(emit_cast(v, arg->type, pty));
                } else if (pa.kind == abi_kind_t::indirect || pa.kind == abi_kind_t::byval) {
                    u32 tmp = emit_entry_alloca(pa.size, pa.align);
                    if (m_tu.cpp_mode && pty->is_record() && pty->record != nullptr
                        && (!pty->record->is_trivially_copyable || !pty->record->is_trivially_destructible)) {
                        lower_local_init(tmp, pty, arg);
                        push_obj_cleanup(tmp, pty->record, false, true);
                    } else {
                        u32 src_p = lower_expr(arg);
                        if (pty->is_member_func_ptr())
                            src_p = emit_cast(src_p, arg->type, pty);
                        emit_memcpy(tmp, src_p, emit_const_int(val_ty_t::i64, pa.size), pa.align);
                    }
                    arg_vals.push_back(tmp);
                } else {
                    u32 src_p = lower_expr(arg);
                    if (pty->is_member_func_ptr())
                        src_p = emit_cast(src_p, arg->type, pty);
                    arg_vals.push_back(src_p);
                }
            } else {
                arg_vals.push_back(lower_expr(arg));
            }
        }
        return arg_vals;
    };

    std::vector<u32> arg_vals;
    if (is_rhs_first)
        arg_vals = lower_args();

    if (!is_static)
        this_ptr = is_arrow ? lower_expr(e->mcall.base) : lower_lval(e->mcall.base).addr;

    if (!is_rhs_first)
        arg_vals = lower_args();

    bool do_virtual = !is_static && !is_qual && m->is_virtual() && m->vslot_index != ~u32{0}
                   && (is_arrow || e->mcall.base->is_glvalue());

    if (!is_static && !do_virtual && ret_slot_override == invalid_id) {
        u32 fast_v = try_lower_std_container_fast(e, this_ptr, arg_vals);
        if (fast_v != invalid_id) {
#ifdef XF_VERIFY_MEMO
            // Differentially verify the fast-path result at runtime against the real host libc++ method!
            inst_t vcall;
            vcall.op        = op_t::call;
            vcall.sig_id    = sid;
            vcall.target_id = ensure_func(m);
            vcall.ty        = sig.ret.kind == abi_kind_t::direct ? sig.ret.direct_ty : val_ty_t::void_ty;
            add_op(vcall, this_ptr);
            for (u32 av : arg_vals)
                add_op(vcall, av);
            u32 slow_v  = emit_call_or_invoke(std::move(vcall), (m->type->flags & tyf_noexcept) == 0);
            u32 eq_cond = emit_binop(op_t::icmp_eq, val_ty_t::i1, fast_v, slow_v);
            u32 ok_bb   = cur_fn().add_block("std_fast_ok");
            u32 trap_bb = cur_fn().add_block("std_fast_trap");
            emit_cond_br(eq_cond, ok_bb, trap_bb);
            m_cur_bb = trap_bb;
            abi_sig_t ab_sig;
            ab_sig.ret.kind = abi_kind_t::ignore;
            u32 ab_fid      = ensure_rt_func("abort", ab_sig);
            inst_t ab_ci;
            ab_ci.op        = op_t::call;
            ab_ci.ty        = val_ty_t::void_ty;
            ab_ci.target_id = ab_fid;
            ab_ci.sig_id    = m_mod.add_sig(ab_sig);
            emit(std::move(ab_ci));
            inst_t unreach;
            unreach.op = op_t::unreachable;
            unreach.ty = val_ty_t::void_ty;
            emit(std::move(unreach));
            m_cur_bb = ok_bb;
#endif
            return fast_v;
        }
    }

    inst_t call_ins;
    call_ins.op     = op_t::call;
    call_ins.sig_id = sid;

    if (do_virtual) {
        u32 vptr     = emit_load(val_ty_t::ptr, this_ptr, 8u);
        u32 slot_off = m->vslot_index * 8u;
        u32 slot_p   = slot_off == 0u ? vptr : emit_gep_bytes(vptr, emit_const_int(val_ty_t::i64, slot_off));
        u32 fn_ptr   = emit_load(val_ty_t::ptr, slot_p, 8u);
        call_ins.target_id = invalid_id;
        add_op(call_ins, fn_ptr);
    } else if (m->is_dtor()) {
        call_ins.target_id = ensure_dtor(m, dtor_kind_t::complete);
    } else {
        call_ins.target_id = ensure_func(m);
    }

    u32 ret_slot = invalid_id;
    if (sig.ret.kind == abi_kind_t::sret || sig.ret.kind == abi_kind_t::coerce) {
        ret_slot    = ret_slot_override != invalid_id
                          ? ret_slot_override
                          : emit_entry_alloca(sig.ret.size, sig.ret.align);
        call_ins.ty = val_ty_t::void_ty;
        add_op(call_ins, ret_slot);
    } else if (sig.ret.kind == abi_kind_t::direct) {
        call_ins.ty = sig.ret.direct_ty;
    } else {
        call_ins.ty = val_ty_t::void_ty;
    }

    if (!is_static)
        add_op(call_ins, this_ptr);

    for (u32 av : arg_vals)
        add_op(call_ins, av);

    bool can_throw = (m->type->flags & tyf_noexcept) == 0;
    u32  res       = emit_call_or_invoke(std::move(call_ins), can_throw);

    return ret_slot != invalid_id ? ret_slot : res;
}

u32 lowerer_t::lower_member_ptr_call(const expr_t*            mpop,
                                     std::span<expr_t* const> args,
                                     const type_t*            fn_ty) {
    bool is_arrow = (mpop->flags & ef_arrow) != 0;
    u32  base_p   = is_arrow ? lower_expr(mpop->binary.lhs) : lower_lval(mpop->binary.lhs).addr;
    u32  mfp_slot = lower_expr(mpop->binary.rhs); // ptr to 16-byte { i64 ptr_or_voff, i64 adj }

    u32 word0 = emit_load(val_ty_t::i64, mfp_slot, 8u);
    u32 word1 = emit_load(val_ty_t::i64, emit_gep_bytes(mfp_slot, emit_const_int(val_ty_t::i64, 8u)), 8u);

    u32 adj_this = invalid_id;
    u32 is_virt  = invalid_id;
    u32 voff     = invalid_id;

    if (m_mod.target.arch == arch_t::aarch64) {
        // AAPCS64 ARM C++ ABI: adj_this = base + (word1 >> 1), is_virt = (word1 & 1), voff = word0.
        u32 this_adj = emit_binop(op_t::ashr, val_ty_t::i64, word1, emit_const_int(val_ty_t::i64, 1u));
        adj_this     = emit_gep_bytes(base_p, this_adj);
        u32 vbit     = emit_binop(op_t::and_op, val_ty_t::i64, word1, emit_const_int(val_ty_t::i64, 1u));
        is_virt      = emit_binop(op_t::icmp_ne, val_ty_t::i1, vbit, emit_const_int(val_ty_t::i64, 0u));
        voff         = word0;
    } else {
        // SysV AMD64 generic Itanium ABI: adj_this = base + word1, is_virt = (word0 & 1), voff = word0 - 1.
        adj_this = emit_gep_bytes(base_p, word1);
        u32 vbit = emit_binop(op_t::and_op, val_ty_t::i64, word0, emit_const_int(val_ty_t::i64, 1u));
        is_virt  = emit_binop(op_t::icmp_ne, val_ty_t::i1, vbit, emit_const_int(val_ty_t::i64, 0u));
        voff     = emit_binop(op_t::sub, val_ty_t::i64, word0, emit_const_int(val_ty_t::i64, 1u));
    }

    u32 virt_bb = cur_fn().add_block("mfp_virt");
    u32 nonv_bb = cur_fn().add_block("mfp_nonv");
    u32 call_bb = cur_fn().add_block("mfp_call");
    u32 fn_slot = emit_entry_alloca(8u, 8u);

    emit_cond_br(is_virt, virt_bb, nonv_bb);

    m_cur_bb     = virt_bb;
    u32 vptr     = emit_load(val_ty_t::ptr, adj_this, 8u);
    u32 vfn_ptr  = emit_load(val_ty_t::ptr, emit_gep_bytes(vptr, voff), 8u);
    emit_store(vfn_ptr, fn_slot, 8u);
    emit_br(call_bb);

    m_cur_bb     = nonv_bb;
    u32 dfn_ptr  = emit_unop(op_t::inttoptr, val_ty_t::ptr, word0);
    emit_store(dfn_ptr, fn_slot, 8u);
    emit_br(call_bb);

    m_cur_bb = call_bb;
    u32 callee_p = emit_load(val_ty_t::ptr, fn_slot, 8u);

    abi_sig_t sig = classify_method_type_sig(fn_ty, false);
    u32       sid = m_mod.add_sig(sig);

    inst_t ci;
    ci.op        = op_t::call;
    ci.sig_id    = sid;
    ci.target_id = invalid_id;
    add_op(ci, callee_p);

    u32 ret_slot = invalid_id;
    if (sig.ret.kind == abi_kind_t::sret || sig.ret.kind == abi_kind_t::coerce) {
        ret_slot = emit_entry_alloca(sig.ret.size, sig.ret.align);
        ci.ty    = val_ty_t::void_ty;
        add_op(ci, ret_slot);
    } else if (sig.ret.kind == abi_kind_t::direct) {
        ci.ty = sig.ret.direct_ty;
    } else {
        ci.ty = val_ty_t::void_ty;
    }

    add_op(ci, adj_this);
    for (std::size_t i = 0; i < args.size(); ++i) {
        type_t*          pty = (i < fn_ty->fn.param_count) ? fn_ty->fn.params[i] : args[i]->type;
        const abi_arg_t& pa  = sig.params[i + 1u];
        if (pty->is_reference()) {
            add_op(ci, lower_ref_init_addr(args[i], pty));
        } else if (pa.kind == abi_kind_t::direct) {
            add_op(ci, emit_cast(lower_expr(args[i]), args[i]->type, pty));
        } else if (pa.kind == abi_kind_t::indirect || pa.kind == abi_kind_t::byval) {
            u32 tmp = emit_entry_alloca(pa.size, pa.align);
            if (m_tu.cpp_mode && pty->is_record() && pty->record != nullptr
                && (!pty->record->is_trivially_copyable || !pty->record->is_trivially_destructible)) {
                lower_local_init(tmp, pty, args[i]);
                push_obj_cleanup(tmp, pty->record, false, true);
            } else {
                u32 src_p = lower_expr(args[i]);
                emit_memcpy(tmp, src_p, emit_const_int(val_ty_t::i64, pa.size), pa.align);
            }
            add_op(ci, tmp);
        } else {
            add_op(ci, lower_expr(args[i]));
        }
    }

    u32 res = emit_call_or_invoke(std::move(ci), (fn_ty->flags & tyf_noexcept) == 0);

    return ret_slot != invalid_id ? ret_slot : res;
}

u32 lowerer_t::lower_dynamic_cast(const expr_t* e) {
    type_t* target = e->cast.target;
    bool    is_ref = target->is_reference();
    type_t* dst    = target->non_ref();
    type_t* src_ty = e->cast.operand->type->non_ref();

    u32 src_ptr = is_ref ? lower_lval(e->cast.operand).addr : lower_expr(e->cast.operand);

    // dynamic_cast<void*>(p): load offset_to_top at vptr[-2] and add to p!
    if (!is_ref && dst->is_void_ptr()) {
        u32 slot    = emit_entry_alloca(8u, 8u);
        u32 nn_bb   = cur_fn().add_block("dc_void_nn");
        u32 done_bb = cur_fn().add_block("dc_void_done");
        emit_store(emit_null_ptr(), slot, 8u);
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, src_ptr, emit_null_ptr());
        emit_cond_br(is_null, done_bb, nn_bb);

        m_cur_bb = nn_bb;
        u32 vptr = emit_load(val_ty_t::ptr, src_ptr, 8u);
        u32 ott  = emit_load(val_ty_t::i64,
                             emit_gep_bytes(vptr, emit_const_int(val_ty_t::i64, static_cast<u64>(-16))), 8u);
        emit_store(emit_gep_bytes(src_ptr, ott), slot, 8u);
        emit_br(done_bb);

        m_cur_bb = done_bb;
        return emit_load(val_ty_t::ptr, slot, 8u);
    }

    type_t* src_rec_ty = is_ref ? src_ty : src_ty->pointee;
    type_t* dst_rec_ty = is_ref ? dst : dst->pointee;

    u32 src_zti = ensure_rtti(src_rec_ty);
    u32 dst_zti = ensure_rtti(dst_rec_ty);

    // Compute src2dst_offset hint per Itanium C++ ABI §2.9.7:
    //   >= 0 if Dst has a unique public non-virtual base Src at that offset
    //   -1 otherwise (unknown / virtual / multiple)
    i64 hint = -1;
    if (dst_rec_ty->is_record() && src_rec_ty->is_record()) {
        base_path_t bp = m_tu.types.find_base_path(dst_rec_ty->record, src_rec_ty->record);
        if (bp.found && !bp.is_virtual && !bp.ambiguous && bp.accessible)
            hint = static_cast<i64>(bp.offset);
    }

    u32 dc_fid = ensure_rt_func("__dynamic_cast",
                                make_rt_sig(val_ty_t::ptr, {val_ty_t::ptr, val_ty_t::ptr, val_ty_t::ptr, val_ty_t::i64}));

    u32 slot    = emit_entry_alloca(8u, 8u);
    u32 nn_bb   = cur_fn().add_block("dc_nn");
    u32 done_bb = cur_fn().add_block("dc_done");
    emit_store(emit_null_ptr(), slot, 8u);

    if (!is_ref) {
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, src_ptr, emit_null_ptr());
        emit_cond_br(is_null, done_bb, nn_bb);
    } else {
        emit_br(nn_bb);
    }

    m_cur_bb = nn_bb;
    inst_t ga_s;
    ga_s.op        = op_t::global_addr;
    ga_s.ty        = val_ty_t::ptr;
    ga_s.target_id = src_zti;
    u32 s_ti_p     = emit(std::move(ga_s));

    inst_t ga_d;
    ga_d.op        = op_t::global_addr;
    ga_d.ty        = val_ty_t::ptr;
    ga_d.target_id = dst_zti;
    u32 d_ti_p     = emit(std::move(ga_d));

    inst_t ci;
    ci.op        = op_t::call;
    ci.ty        = val_ty_t::ptr;
    ci.target_id = dc_fid;
    add_op(ci, src_ptr);
    add_op(ci, s_ti_p);
    add_op(ci, d_ti_p);
    add_op(ci, emit_const_int(val_ty_t::i64, static_cast<u64>(hint)));
    u32 res = emit(std::move(ci));
    emit_store(res, slot, 8u);

    if (is_ref) {
        u32 bad_bb  = cur_fn().add_block("dc_bad");
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, res, emit_null_ptr());
        emit_cond_br(is_null, bad_bb, done_bb);

        m_cur_bb     = bad_bb;
        u32    bc    = ensure_rt_func("__cxa_bad_cast", make_rt_sig(val_ty_t::void_ty, {}));
        inst_t bcall;
        bcall.op        = op_t::call;
        bcall.ty        = val_ty_t::void_ty;
        bcall.target_id = bc;
        emit_call_or_invoke(std::move(bcall), true);
        inst_t un;
        un.op = op_t::unreachable;
        un.ty = val_ty_t::void_ty;
        emit(std::move(un));
    } else {
        emit_br(done_bb);
    }

    m_cur_bb = done_bb;

    return emit_load(val_ty_t::ptr, slot, 8u);
}

u32 lowerer_t::lower_typeid(const expr_t* e) {
    const expr_t* op = e->cast.operand;
    if (op != nullptr && op->is_glvalue() && op->type->non_ref()->is_record()
        && op->type->non_ref()->record->is_polymorphic) {
        u32 obj_p  = lower_lval(op).addr;
        u32 ok_bb  = cur_fn().add_block("ti_ok");
        u32 bad_bb = cur_fn().add_block("ti_bad");
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, obj_p, emit_null_ptr());
        emit_cond_br(is_null, bad_bb, ok_bb);

        m_cur_bb = bad_bb;
        u32    bt = ensure_rt_func("__cxa_bad_typeid", make_rt_sig(val_ty_t::void_ty, {}));
        inst_t bc;
        bc.op        = op_t::call;
        bc.ty        = val_ty_t::void_ty;
        bc.target_id = bt;
        emit_call_or_invoke(std::move(bc), true);
        inst_t un;
        un.op = op_t::unreachable;
        un.ty = val_ty_t::void_ty;
        emit(std::move(un));

        m_cur_bb = ok_bb;
        u32 vptr = emit_load(val_ty_t::ptr, obj_p, 8u);
        return emit_load(val_ty_t::ptr,
                         emit_gep_bytes(vptr, emit_const_int(val_ty_t::i64, static_cast<u64>(-8))), 8u);
    }

    u32    zti = ensure_rtti(e->cast.target);
    inst_t ga;
    ga.op        = op_t::global_addr;
    ga.ty        = val_ty_t::ptr;
    ga.target_id = zti;

    return emit(std::move(ga));
}

u32 lowerer_t::lower_new_expr(const expr_t* e) {
    const new_expr_data_t* nd = e->new_ex;
    type_t*                ty = nd->alloc_ty;
    u64                    es = std::max<u64>(1u, ty->size);

    if (!nd->is_array) {
        u32 ptr = invalid_id;
        if (nd->placement != nullptr) {
            ptr = lower_expr(nd->placement);
        } else {
            u32    nw = ensure_rt_func("_Znwm", make_rt_sig(val_ty_t::ptr, {val_ty_t::i64}));
            inst_t ci;
            ci.op        = op_t::call;
            ci.ty        = val_ty_t::ptr;
            ci.target_id = nw;
            add_op(ci, emit_const_int(val_ty_t::i64, es));
            ptr = emit_call_or_invoke(std::move(ci), true);
        }

        if (nd->ctor != nullptr) {
            lower_construct_at(ptr, nd->ctor, std::span<expr_t* const>(nd->args, nd->arg_count));
        } else if (nd->init_expr != nullptr) {
            lower_local_init(ptr, ty, nd->init_expr);
        }
        return ptr;
    }

    // Array new[n]: store element count cookie if non-trivially destructible!
    u32  cnt_raw     = lower_expr(nd->array_len);
    u32  cnt         = emit_cast(cnt_raw, nd->array_len->type, m_tu.types.ulong_ty());
    bool need_cookie = ty->is_record() && ty->record != nullptr && !ty->record->is_trivially_destructible;
    u32  elem_bytes  = emit_binop(op_t::mul, val_ty_t::i64, cnt, emit_const_int(val_ty_t::i64, es));
    u32  bytes       = elem_bytes;
    if (need_cookie)
        bytes = emit_binop(op_t::add, val_ty_t::i64, bytes, emit_const_int(val_ty_t::i64, 8u));

    u32    na = ensure_rt_func("_Znam", make_rt_sig(val_ty_t::ptr, {val_ty_t::i64}));
    inst_t ci;
    ci.op        = op_t::call;
    ci.ty        = val_ty_t::ptr;
    ci.target_id = na;
    add_op(ci, bytes);
    u32 raw_p = emit_call_or_invoke(std::move(ci), true);

    u32 elem_base = raw_p;
    if (need_cookie) {
        emit_store(cnt, raw_p, 8u);
        elem_base = emit_gep_bytes(raw_p, emit_const_int(val_ty_t::i64, 8u));
    }

    if (nd->init_expr != nullptr) {
        // ISO C++ [expr.new]/18: value-initialization (`new T[n]()` / `new T[n]{}`) zero-initializes!
        emit_memset(elem_base, emit_const_int(val_ty_t::i8, 0u), elem_bytes, std::max<u32>(1u, ty->align));
        if (nd->init_expr->kind == expr_kind_t::init_list && nd->init_expr->aux > 0u) {
            for (u32 k = 0u; k < nd->init_expr->aux; ++k) {
                u32 ep = (k == 0u) ? elem_base : emit_gep_bytes(elem_base, emit_const_int(val_ty_t::i64, k * es));
                lower_local_init(ep, ty, nd->init_expr->init_list.items[k]);
            }
        }
    }

    if (nd->ctor != nullptr) {
        u32 i_slot  = emit_entry_alloca(8u, 8u);
        emit_store(emit_const_int(val_ty_t::i64, 0u), i_slot, 8u);
        u32 cond_bb = cur_fn().add_block("new_arr_cond");
        u32 body_bb = cur_fn().add_block("new_arr_body");
        u32 done_bb = cur_fn().add_block("new_arr_done");
        emit_br(cond_bb);

        m_cur_bb = cond_bb;
        u32 iv   = emit_load(val_ty_t::i64, i_slot, 8u);
        u32 cmp  = emit_binop(op_t::icmp_ult, val_ty_t::i1, iv, cnt);
        emit_cond_br(cmp, body_bb, done_bb);

        m_cur_bb = body_bb;
        u32 off  = emit_binop(op_t::mul, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, es));
        u32 ep   = emit_gep_bytes(elem_base, off);
        lower_construct_at(ep, nd->ctor, {});
        emit_store(emit_binop(op_t::add, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, 1u)), i_slot, 8u);
        emit_br(cond_bb);

        m_cur_bb = done_bb;
    }

    return elem_base;
}

u32 lowerer_t::lower_delete_expr(const expr_t* e) {
    bool    is_array = (e->op != 0u);
    u32     ptr      = lower_expr(e->bind_temp.operand);
    decl_t* dtor     = e->bind_temp.dtor;

    u32 nn_bb   = cur_fn().add_block("del_nn");
    u32 done_bb = cur_fn().add_block("del_done");
    u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, ptr, emit_null_ptr());
    emit_cond_br(is_null, done_bb, nn_bb);

    m_cur_bb = nn_bb;

    if (!is_array) {
        if (dtor != nullptr && dtor->is_virtual() && dtor->vslot_index != ~u32{0}) {
            // Virtual deleting destructor D0 is at slot `vslot_index + 1`!
            u32       vptr = emit_load(val_ty_t::ptr, ptr, 8u);
            u32       d0p  = emit_load(val_ty_t::ptr,
                                       emit_gep_bytes(vptr, emit_const_int(val_ty_t::i64, (dtor->vslot_index + 1u) * 8u)),
                                       8u);
            abi_sig_t sig  = make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr});
            u32       sid  = m_mod.add_sig(sig);
            inst_t    ci;
            ci.op        = op_t::call;
            ci.ty        = val_ty_t::void_ty;
            ci.sig_id    = sid;
            ci.target_id = invalid_id;
            add_op(ci, d0p);
            add_op(ci, ptr);
            emit(std::move(ci));
        } else {
            if (dtor != nullptr && dtor->parent_rec != nullptr && !dtor->parent_rec->is_trivially_destructible) {
                u32    d1 = ensure_dtor(dtor, dtor_kind_t::complete);
                inst_t dc;
                dc.op        = op_t::call;
                dc.ty        = val_ty_t::void_ty;
                dc.target_id = d1;
                add_op(dc, ptr);
                emit(std::move(dc));
            }
            u32    del = ensure_rt_func("_ZdlPv", make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr}));
            inst_t fc;
            fc.op        = op_t::call;
            fc.ty        = val_ty_t::void_ty;
            fc.target_id = del;
            add_op(fc, ptr);
            emit(std::move(fc));
        }
    } else {
        u32 free_p = ptr;
        if (dtor != nullptr && dtor->parent_rec != nullptr && !dtor->parent_rec->is_trivially_destructible) {
            u32 cookie_p = emit_gep_bytes(ptr, emit_const_int(val_ty_t::i64, static_cast<u64>(-8)));
            u32 cnt      = emit_load(val_ty_t::i64, cookie_p, 8u);
            u64 es       = std::max<u64>(1u, dtor->parent_rec->size);

            u32 i_slot  = emit_entry_alloca(8u, 8u);
            emit_store(cnt, i_slot, 8u);
            u32 cond_bb = cur_fn().add_block("del_arr_cond");
            u32 body_bb = cur_fn().add_block("del_arr_body");
            u32 end_bb  = cur_fn().add_block("del_arr_end");
            emit_br(cond_bb);

            m_cur_bb = cond_bb;
            u32 iv   = emit_load(val_ty_t::i64, i_slot, 8u);
            u32 nz   = emit_binop(op_t::icmp_ne, val_ty_t::i1, iv, emit_const_int(val_ty_t::i64, 0u));
            emit_cond_br(nz, body_bb, end_bb);

            m_cur_bb = body_bb;
            u32 ni   = emit_binop(op_t::sub, val_ty_t::i64, iv, emit_const_int(val_ty_t::i64, 1u));
            emit_store(ni, i_slot, 8u);
            u32 ep   = emit_gep_bytes(ptr, emit_binop(op_t::mul, val_ty_t::i64, ni, emit_const_int(val_ty_t::i64, es)));
            u32 d1   = ensure_dtor(dtor, dtor_kind_t::complete);
            inst_t dc;
            dc.op        = op_t::call;
            dc.ty        = val_ty_t::void_ty;
            dc.target_id = d1;
            add_op(dc, ep);
            emit(std::move(dc));
            emit_br(cond_bb);

            m_cur_bb = end_bb;
            free_p   = cookie_p;
        }
        u32    da = ensure_rt_func("_ZdaPv", make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr}));
        inst_t fc;
        fc.op        = op_t::call;
        fc.ty        = val_ty_t::void_ty;
        fc.target_id = da;
        add_op(fc, free_p);
        emit(std::move(fc));
    }

    emit_br(done_bb);
    m_cur_bb = done_bb;

    return emit_const_int(val_ty_t::i32, 0u);
}

u32 lowerer_t::lower_throw_expr(const expr_t* e) {
    if (e->unary.operand == nullptr) {
        // Rethrow: `throw;`
        u32    rt = ensure_rt_func("__cxa_rethrow", make_rt_sig(val_ty_t::void_ty, {}));
        inst_t ci;
        ci.op        = op_t::call;
        ci.ty        = val_ty_t::void_ty;
        ci.target_id = rt;
        emit_call_or_invoke(std::move(ci), true);
        inst_t un;
        un.op = op_t::unreachable;
        un.ty = val_ty_t::void_ty;
        emit(std::move(un));
        m_cur_bb = cur_fn().add_block("after_rethrow");
        return emit_const_int(val_ty_t::i32, 0u);
    }

    const expr_t* op      = e->unary.operand;
    type_t*       exn_ty  = m_tu.types.decay(op->type);
    u64           exn_sz  = std::max<u64>(1u, exn_ty->size);

    u32    alloc_f = ensure_rt_func("__cxa_allocate_exception", make_rt_sig(val_ty_t::ptr, {val_ty_t::i64}));
    inst_t ac;
    ac.op        = op_t::call;
    ac.ty        = val_ty_t::ptr;
    ac.target_id = alloc_f;
    add_op(ac, emit_const_int(val_ty_t::i64, exn_sz));
    u32 buf = emit(std::move(ac));

    // Guard exception buffer against throws during copy-construction of the exception object.
    cleanup_item_t fe;
    fe.kind        = cleanup_item_t::kind_t::free_exn;
    fe.obj_ptr     = buf;
    fe.scope_depth = m_scope_depth;
    fe.eh_only     = true;
    const std::size_t fe_idx = m_cleanups.size();
    m_cleanups.push_back(fe);

    lower_local_init(buf, exn_ty, op);
    emit_temp_cleanups();
    if (fe_idx < m_cleanups.size() && m_cleanups[fe_idx].kind == cleanup_item_t::kind_t::free_exn
        && m_cleanups[fe_idx].obj_ptr == buf) {
        m_cleanups.erase(m_cleanups.begin() + static_cast<std::ptrdiff_t>(fe_idx));
    }

    u32    zti_gid = ensure_rtti(exn_ty);
    inst_t ga;
    ga.op        = op_t::global_addr;
    ga.ty        = val_ty_t::ptr;
    ga.target_id = zti_gid;
    u32 zti_p    = emit(std::move(ga));

    u32 dtor_p = emit_null_ptr();
    if (exn_ty->is_record() && exn_ty->record != nullptr && !exn_ty->record->is_trivially_destructible
        && exn_ty->record->dtor != nullptr) {
        inst_t fa;
        fa.op        = op_t::func_addr;
        fa.ty        = val_ty_t::ptr;
        fa.target_id = ensure_dtor(exn_ty->record->dtor, dtor_kind_t::complete);
        dtor_p       = emit(std::move(fa));
    }

    u32    thr_f = ensure_rt_func("__cxa_throw",
                                  make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr, val_ty_t::ptr, val_ty_t::ptr}));
    inst_t tc;
    tc.op        = op_t::call;
    tc.ty        = val_ty_t::void_ty;
    tc.target_id = thr_f;
    add_op(tc, buf);
    add_op(tc, zti_p);
    add_op(tc, dtor_p);
    emit_call_or_invoke(std::move(tc), true);

    inst_t un;
    un.op = op_t::unreachable;
    un.ty = val_ty_t::void_ty;
    emit(std::move(un));

    m_cur_bb = cur_fn().add_block("after_throw");

    return emit_const_int(val_ty_t::i32, 0u);
}

void lowerer_t::lower_try_stmt(const stmt_t* s) {
    const try_stmt_data_t* td = s->try_s;
    if (td == nullptr)
        return;

    ensure_eh_slots();
    cur_fn().personality_fn = ensure_personality();

    u32 dispatch_bb = cur_fn().add_block("catch_dispatch");
    u32 after_bb    = cur_fn().add_block("try_end");

    eh_frame_t frame;
    frame.scope_depth       = m_scope_depth;
    frame.catch_dispatch_bb = dispatch_bb;
    frame.catch_globals.reserve(td->handler_count);

    for (u32 i = 0; i < td->handler_count; ++i) {
        const catch_handler_t& ch = td->handlers[i];
        if (ch.is_catch_all) {
            frame.catch_globals.push_back(invalid_id);
        } else {
            type_t* cty = ch.catch_type != nullptr ? ch.catch_type->non_ref()->unq : m_tu.types.void_ty();
            frame.catch_globals.push_back(ensure_rtti(cty));
        }
    }

    m_eh_frames.push_back(frame);
    lower_stmt(td->try_body);
    m_eh_frames.pop_back();
    emit_br(after_bb);

    // Emit catch dispatch chain.
    m_cur_bb = dispatch_bb;
    u32 sel  = emit_load(val_ty_t::i32, m_sel_slot, 4u);

    u32 begin_catch_f = ensure_rt_func("__cxa_begin_catch", make_rt_sig(val_ty_t::ptr, {val_ty_t::ptr}));

    for (u32 i = 0; i < td->handler_count; ++i) {
        const catch_handler_t& ch         = td->handlers[i];
        u32                    handler_bb = cur_fn().add_block("catch_body");
        u32                    next_bb    = cur_fn().add_block("catch_next");

        if (ch.is_catch_all) {
            emit_br(handler_bb);
        } else {
            inst_t ti;
            ti.op        = op_t::eh_typeid;
            ti.ty        = val_ty_t::i32;
            ti.target_id = frame.catch_globals[i];
            u32 tid      = emit(std::move(ti));
            u32 eq       = emit_binop(op_t::icmp_eq, val_ty_t::i1, sel, tid);
            emit_cond_br(eq, handler_bb, next_bb);
        }

        m_cur_bb = handler_bb;
        u32 exn  = emit_load(val_ty_t::ptr, m_exn_slot, 8u);

        inst_t bc;
        bc.op        = op_t::call;
        bc.ty        = val_ty_t::ptr;
        bc.target_id = begin_catch_f;
        add_op(bc, exn);
        u32 caught_p = emit(std::move(bc));

        u32 prev_depth = m_scope_depth++;
        cleanup_item_t ce;
        ce.kind        = cleanup_item_t::kind_t::catch_end;
        ce.scope_depth = m_scope_depth;
        m_cleanups.push_back(ce);

        if (ch.param != nullptr && ch.catch_type != nullptr) {
            type_t* pty = ch.param->type;
            u32     slot = emit_entry_alloca(std::max<u64>(1u, pty->size), std::max<u32>(1u, pty->align));
            m_local_slots[ch.param] = slot;

            if (pty->is_reference() || pty->is_pointer()) {
                // In Itanium ABI, __cxa_begin_catch returns the adjusted pointer directly for pointer & ref catches!
                emit_store(caught_p, slot, 8u);
            } else if (pty->is_record() && pty->record != nullptr) {
                if (!pty->record->is_trivially_copyable && pty->record->copy_ctor != nullptr) {
                    u32    ccid = ensure_ctor(pty->record->copy_ctor, ctor_kind_t::complete);
                    inst_t cc;
                    cc.op        = op_t::call;
                    cc.ty        = val_ty_t::void_ty;
                    cc.target_id = ccid;
                    add_op(cc, slot);
                    add_op(cc, caught_p);
                    emit_call_or_invoke(std::move(cc));
                } else {
                    emit_memcpy(slot, caught_p, emit_const_int(val_ty_t::i64, pty->size), pty->align);
                }
                push_obj_cleanup(slot, pty->record);
            } else {
                u32 v = emit_load(lower_scalar_type(pty), caught_p, pty->align);
                emit_store(v, slot, pty->align);
            }
        }

        lower_stmt(ch.body);
        if (!cur_bb_terminated()) {
            emit_cleanups_to_depth(prev_depth, false);
            emit_br(after_bb);
        }

        while (!m_cleanups.empty() && m_cleanups.back().scope_depth > prev_depth)
            m_cleanups.pop_back();
        m_scope_depth = prev_depth;

        m_cur_bb = next_bb;
    }

    // No handler matched: unwind to next outer try frame or resume!
    u32 stop_depth = m_eh_frames.empty() ? 0u : m_eh_frames.back().scope_depth;
    emit_cleanups_to_depth(stop_depth, true);
    if (!m_eh_frames.empty()) {
        emit_br(m_eh_frames.back().catch_dispatch_bb);
    } else {
        u32    exn = emit_load(val_ty_t::ptr, m_exn_slot, 8u);
        u32    sl  = emit_load(val_ty_t::i32, m_sel_slot, 4u);
        inst_t res;
        res.op = op_t::resume;
        res.ty = val_ty_t::void_ty;
        add_op(res, exn);
        add_op(res, sl);
        emit(std::move(res));
    }

    m_cur_bb = after_bb;
}

void lowerer_t::lower_local_static_cxx(decl_t* d) {
    // ISO C++ [basic.link]/8 & Itanium C++ ABI §5.2.2: function-local statics (and their
    // initialization guards) inside inline / template-instantiation functions share vague
    // (`linkonce_odr`) linkage across translation units.
    bool is_vague = (cur_fn().linkage == linkage_t::linkonce_odr
                     || cur_fn().linkage == linkage_t::weak_odr);
    linkage_t var_link = is_vague ? linkage_t::linkonce_odr : linkage_t::internal;

    u32  gid         = invalid_id;
    bool first_visit = false;
    if (auto it = m_global_map.find(d); it != m_global_map.end()) {
        gid = it->second;
    } else {
        std::string var_name = mangle_decl(d, m_interner);
        global_t    g;
        g.name      = var_name;
        g.linkage   = var_link;
        g.is_const  = false;
        g.byte_size = std::max<u64>(1u, d->type->size);
        g.align     = d->align_override > 0 ? d->align_override : std::max<u32>(1u, d->type->align);
        gid         = m_mod.add_global(std::move(g));
        m_global_map[d] = gid;
        first_visit = true;
    }

    bool needs_dtor = d->type->is_record() && d->type->record != nullptr && !d->type->record->is_trivially_destructible;
    if (!needs_dtor) {
        if (d->init != nullptr && is_const_init_expr(d->type, d->init)) {
            if (first_visit)
                fill_global_init(gid, d->type, d->init);
            return;
        }
        if (d->init == nullptr
            && (!d->type->is_record() || d->type->record == nullptr || d->type->record->is_trivial
                || d->type->record->default_ctor == nullptr)) {
            return;
        }
    }

    // Thread-safe guarded local static via __cxa_guard_acquire / release / abort!
    std::string guard_name = mangle_guard(d, m_interner);
    u32         ggid       = invalid_id;
    if (!first_visit) {
        for (const global_t& eg : m_mod.globals) {
            if (eg.name == guard_name) {
                ggid = eg.id;
                break;
            }
        }
    }
    if (ggid == invalid_id) {
        global_t gg;
        gg.name      = guard_name;
        gg.linkage   = var_link;
        gg.byte_size = 8u;
        gg.align     = 8u;
        ggid         = m_mod.add_global(std::move(gg));
    }

    inst_t gga;
    gga.op        = op_t::global_addr;
    gga.ty        = val_ty_t::ptr;
    gga.target_id = ggid;
    u32 guard_p   = emit(std::move(gga));

    inst_t al;
    al.op    = op_t::atomic_load;
    al.ty    = val_ty_t::i8;
    al.set_order(mem_order_t::acquire);
    al.align = 8u;
    add_op(al, guard_p);
    u32 gbyte   = emit(std::move(al));
    u32 bit0    = emit_binop(op_t::and_op, val_ty_t::i8, gbyte, emit_const_int(val_ty_t::i8, 1u));
    u32 not_ini = emit_binop(op_t::icmp_eq, val_ty_t::i1, bit0, emit_const_int(val_ty_t::i8, 0u));

    u32 acq_bb  = cur_fn().add_block("guard_acq");
    u32 init_bb = cur_fn().add_block("guard_init");
    u32 done_bb = cur_fn().add_block("guard_done");

    emit_cond_br(not_ini, acq_bb, done_bb);

    m_cur_bb       = acq_bb;
    u32    acq_fid = ensure_rt_func("__cxa_guard_acquire", make_rt_sig(val_ty_t::i32, {val_ty_t::ptr}));
    inst_t ac;
    ac.op        = op_t::call;
    ac.ty        = val_ty_t::i32;
    ac.target_id = acq_fid;
    add_op(ac, guard_p);
    u32 got      = emit(std::move(ac));
    u32 do_init  = emit_binop(op_t::icmp_ne, val_ty_t::i1, got, emit_const_int(val_ty_t::i32, 0u));
    emit_cond_br(do_init, init_bb, done_bb);

    m_cur_bb = init_bb;
    cleanup_item_t gabort;
    gabort.kind        = cleanup_item_t::kind_t::guard_abort;
    gabort.obj_ptr     = guard_p;
    gabort.scope_depth = m_scope_depth;
    gabort.eh_only     = true;
    m_cleanups.push_back(gabort);

    inst_t vga;
    vga.op        = op_t::global_addr;
    vga.ty        = val_ty_t::ptr;
    vga.target_id = gid;
    u32 vaddr     = emit(std::move(vga));

    if (d->init != nullptr) {
        lower_local_init(vaddr, d->type, d->init);
        emit_temp_cleanups();
    } else if (d->type->is_record() && d->type->record->default_ctor != nullptr) {
        lower_construct_at(vaddr, d->type->record->default_ctor, {});
        emit_temp_cleanups();
    }

    m_cleanups.pop_back(); // initialization succeeded -> disarm guard_abort!

    if (needs_dtor && d->type->record->dtor != nullptr) {
        u32    atexit_fid = ensure_rt_func("__cxa_atexit",
                                           make_rt_sig(val_ty_t::i32, {val_ty_t::ptr, val_ty_t::ptr, val_ty_t::ptr}));
        u32    dso_gid    = ensure_rt_global("__dso_handle", false, 1u, 1u, visibility_t::hidden_vis);
        inst_t fa;
        fa.op        = op_t::func_addr;
        fa.ty        = val_ty_t::ptr;
        fa.target_id = ensure_dtor(d->type->record->dtor, dtor_kind_t::complete);
        u32 dptr     = emit(std::move(fa));

        inst_t da;
        da.op        = op_t::global_addr;
        da.ty        = val_ty_t::ptr;
        da.target_id = dso_gid;
        u32 dso_p    = emit(std::move(da));

        inst_t ax;
        ax.op        = op_t::call;
        ax.ty        = val_ty_t::i32;
        ax.target_id = atexit_fid;
        add_op(ax, dptr);
        add_op(ax, vaddr);
        add_op(ax, dso_p);
        emit(std::move(ax));
    }

    u32    rel_fid = ensure_rt_func("__cxa_guard_release", make_rt_sig(val_ty_t::void_ty, {val_ty_t::ptr}));
    inst_t rc;
    rc.op        = op_t::call;
    rc.ty        = val_ty_t::void_ty;
    rc.target_id = rel_fid;
    add_op(rc, guard_p);
    emit(std::move(rc));
    emit_br(done_bb);

    m_cur_bb = done_bb;
}

void lowerer_t::lower_local_tls_cxx(decl_t* d) {
    std::string gname = mangle_decl(d, m_interner) + ".tls." + std::to_string(m_static_counter++);
    global_t    g;
    g.name      = gname;
    g.linkage   = linkage_t::internal;
    g.tls       = tls_model_t::local_exec;
    g.is_const  = false;
    g.byte_size = std::max<u64>(1u, d->type->size);
    g.align     = d->align_override > 0 ? d->align_override : std::max<u32>(1u, d->type->align);
    u32 gid     = m_mod.add_global(std::move(g));
    m_global_map[d] = gid;

    bool needs_dtor = d->type->is_record() && d->type->record != nullptr && !d->type->record->is_trivially_destructible;
    if (d->init != nullptr && is_const_init_expr(d->type, d->init) && !needs_dtor) {
        fill_global_init(gid, d->type, d->init);
        return;
    }
    if (d->init == nullptr && !needs_dtor
        && !(d->type->is_record() && d->type->record != nullptr && d->type->record->default_ctor != nullptr)) {
        return;
    }

    // Per-thread 1-byte init guard in .tbss (no cross-thread synchronization needed!).
    global_t gg;
    gg.name      = gname + ".guard";
    gg.linkage   = linkage_t::internal;
    gg.tls       = tls_model_t::local_exec;
    gg.byte_size = 1u;
    gg.align     = 1u;
    u32 ggid     = m_mod.add_global(std::move(gg));

    inst_t gga;
    gga.op        = op_t::global_addr;
    gga.ty        = val_ty_t::ptr;
    gga.target_id = ggid;
    u32 guard_p   = emit(std::move(gga));

    u32 gbyte   = emit_load(val_ty_t::i8, guard_p, 1u);
    u32 not_ini = emit_binop(op_t::icmp_eq, val_ty_t::i1, gbyte, emit_const_int(val_ty_t::i8, 0u));

    u32 init_bb = cur_fn().add_block("tls_init");
    u32 done_bb = cur_fn().add_block("tls_done");
    emit_cond_br(not_ini, init_bb, done_bb);

    m_cur_bb = init_bb;
    emit_store(emit_const_int(val_ty_t::i8, 1u), guard_p, 1u);

    inst_t vga;
    vga.op        = op_t::global_addr;
    vga.ty        = val_ty_t::ptr;
    vga.target_id = gid;
    u32 vaddr     = emit(std::move(vga));

    if (d->init != nullptr) {
        lower_local_init(vaddr, d->type, d->init);
        emit_temp_cleanups();
    } else if (d->type->is_record() && d->type->record->default_ctor != nullptr) {
        lower_construct_at(vaddr, d->type->record->default_ctor, {});
        emit_temp_cleanups();
    }

    if (needs_dtor && d->type->record->dtor != nullptr) {
        u32    atexit_fid = ensure_rt_func("__cxa_thread_atexit",
                                           make_rt_sig(val_ty_t::i32, {val_ty_t::ptr, val_ty_t::ptr, val_ty_t::ptr}));
        u32    dso_gid    = ensure_rt_global("__dso_handle", false, 1u, 1u, visibility_t::hidden_vis);
        inst_t fa;
        fa.op        = op_t::func_addr;
        fa.ty        = val_ty_t::ptr;
        fa.target_id = ensure_dtor(d->type->record->dtor, dtor_kind_t::complete);
        u32 dptr     = emit(std::move(fa));

        inst_t da;
        da.op        = op_t::global_addr;
        da.ty        = val_ty_t::ptr;
        da.target_id = dso_gid;
        u32 dso_p    = emit(std::move(da));

        inst_t ax;
        ax.op        = op_t::call;
        ax.ty        = val_ty_t::i32;
        ax.target_id = atexit_fid;
        add_op(ax, dptr);
        add_op(ax, vaddr);
        add_op(ax, dso_p);
        emit(std::move(ax));
    }

    emit_br(done_bb);
    m_cur_bb = done_bb;
}

u32 lowerer_t::lower_cxx_expr(const expr_t* e) {
    switch (e->kind) {
    case expr_kind_t::this_ex:
        return m_this_val != invalid_id ? m_this_val : emit_null_ptr();

    case expr_kind_t::member_call:
        return lower_member_call(e);

    case expr_kind_t::construct_ex: {
        u32 slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), std::max<u32>(1u, e->type->align));
        lower_construct_at(slot, e->ctor.ctor, std::span<expr_t* const>(e->ctor.args, e->ctor.arg_count));
        return slot;
    }

    case expr_kind_t::bind_temp: {
        u32 addr = lower_expr(e->bind_temp.operand);
        if (e->type != nullptr && e->type->is_record() && e->type->record != nullptr)
            push_obj_cleanup(addr, e->type->record, false, true);
        return addr;
    }

    case expr_kind_t::lambda_ex: {
        u32 slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), std::max<u32>(1u, e->type->align));
        lower_local_init(slot, e->type, e);
        return slot;
    }

    case expr_kind_t::member_addr: {
        if (e->maddr.field != nullptr)
            return emit_const_int(val_ty_t::i64, e->maddr.byte_offset);

        // Pointer to member function: 16-byte { i64 ptr_or_voff, i64 adj }!
        u32     slot = emit_entry_alloca(16u, 8u);
        decl_t* m    = e->maddr.decl;
        u32     w0   = invalid_id;
        u32     w1   = invalid_id;

        if (m != nullptr && m->is_virtual() && m->vslot_index != ~u32{0}) {
            u64 voff = static_cast<u64>(m->vslot_index) * 8u;
            if (m_mod.target.arch == arch_t::aarch64) {
                w0 = emit_const_int(val_ty_t::i64, voff);
                w1 = emit_const_int(val_ty_t::i64, 1u);
            } else {
                w0 = emit_const_int(val_ty_t::i64, voff + 1u);
                w1 = emit_const_int(val_ty_t::i64, 0u);
            }
        } else if (m != nullptr) {
            inst_t fa;
            fa.op        = op_t::func_addr;
            fa.ty        = val_ty_t::ptr;
            fa.target_id = ensure_func(m);
            u32 fp       = emit(std::move(fa));
            w0           = emit_unop(op_t::ptrtoint, val_ty_t::i64, fp);
            w1           = emit_const_int(val_ty_t::i64, 0u);
        } else {
            w0 = emit_const_int(val_ty_t::i64, 0u);
            w1 = emit_const_int(val_ty_t::i64, 0u);
        }

        emit_store(w0, slot, 8u);
        emit_store(w1, emit_gep_bytes(slot, emit_const_int(val_ty_t::i64, 8u)), 8u);
        return slot;
    }

    case expr_kind_t::derived_to_base: {
        u32 ptr = e->base_conv.operand->type->is_pointer()
                      ? lower_expr(e->base_conv.operand)
                      : lower_lval(e->base_conv.operand).addr;
        return lower_derived_to_base_ptr(ptr, e->base_conv.from_cls, e->base_conv.to_cls, e->op != 0u);
    }

    case expr_kind_t::base_to_derived: {
        u32 ptr = e->base_conv.operand->type->is_pointer()
                      ? lower_expr(e->base_conv.operand)
                      : lower_lval(e->base_conv.operand).addr;
        if (e->base_conv.offset == 0)
            return ptr;
        u32 is_null = emit_binop(op_t::icmp_eq, val_ty_t::i1, ptr, emit_null_ptr());
        u32 adj     = emit_gep_bytes(ptr, emit_const_int(val_ty_t::i64, static_cast<u64>(-e->base_conv.offset)));
        inst_t sel;
        sel.op = op_t::select;
        sel.ty = val_ty_t::ptr;
        add_op(sel, is_null);
        add_op(sel, emit_null_ptr());
        add_op(sel, adj);
        return emit(std::move(sel));
    }

    case expr_kind_t::cxx_cast: {
        auto k = static_cast<cxx_cast_kind_t>(e->op);
        if (k == cxx_cast_kind_t::dynamic_c) {
            u32 addr = lower_dynamic_cast(e);
            if (e->cast.target != nullptr && e->cast.target->is_reference()
                && e->type != nullptr && !e->type->is_record() && !e->type->is_array() && !e->type->is_void())
                return load_lval(lval_t{addr, e->type, nullptr, false});
            return addr;
        }
        if (e->cast.target != nullptr && e->cast.target->is_reference()) {
            u32 addr = (k == cxx_cast_kind_t::reinterpret_c || k == cxx_cast_kind_t::const_c)
                           ? lower_lval(e->cast.operand).addr
                           : lower_ref_init_addr(e->cast.operand, e->cast.target);
            if (e->type != nullptr && !e->type->is_record() && !e->type->is_array() && !e->type->is_void())
                return load_lval(lval_t{addr, e->type, nullptr, false});
            return addr;
        }
        u32 v = lower_expr(e->cast.operand);
        return emit_cast(v, e->cast.operand->type, e->type);
    }

    case expr_kind_t::typeid_ex:
        return lower_typeid(e);

    case expr_kind_t::new_ex:
        return lower_new_expr(e);

    case expr_kind_t::delete_ex:
        return lower_delete_expr(e);

    case expr_kind_t::throw_ex:
        return lower_throw_expr(e);

    default:
        return emit_const_int(val_ty_t::i32, 0u);
    }
}

} // namespace xf::ir::detail
