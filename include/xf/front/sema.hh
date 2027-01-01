#pragma once

#include <algorithm>
#include <cstring>
#include <deque>
#include <span>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/front/ast.hh"
#include "xf/front/builtins.hh"
#include "xf/front/template.hh"
#include "xf/support/diag.hh"
#include "xf/support/interner.hh"
#include "xf/support/small_vec.hh"
#include "xf/support/undo_log.hh"

namespace xf {

struct sema_snapshot_t;
struct shared_tmpl_eval_cache_t;

struct frozen_tmpl_ext_t {
    template_inst_entry_t*  insts           = nullptr;
    template_inst_entry_t** inst_hash_slots = nullptr;
    u32                     inst_hash_cap   = 0;
    u32                     inst_count      = 0;
    template_spec_t*        specs           = nullptr;
    template_decl_t*       ool_nested     = nullptr;
    template_decl_t*       ool_methods    = nullptr;
    template_decl_t*       ool_statics    = nullptr;
    template_decl_t*       guides         = nullptr;
    const token_t*         tok_base       = nullptr;
    u32                    tok_len        = 0;
    u32                    decl_tok_start = 0;
    u32                    decl_tok_end   = 0;
    u32                    requires_start = 0;
    u32                    requires_end   = 0;
    u32                    decl_seq       = 0;
    template_param_t*      params         = nullptr;
    u32                    param_count    = 0;
    bool                   has_def        = false;
};

enum kw_flag_t : u8 {
    kwf_none       = 0,
    kwf_qual       = 1u << 0,
    kwf_storage    = 1u << 1,
    kwf_type_spec  = 1u << 2,
    kwf_decl_extra = 1u << 3,
};

struct parser_syms_t {
    sym_id_t s_Bool               = sym_invalid;
    sym_id_t s_Alignas            = sym_invalid;
    sym_id_t s_Alignof            = sym_invalid;
    sym_id_t s___alignof          = sym_invalid;
    sym_id_t s___alignof__        = sym_invalid;
    sym_id_t s_Static_assert      = sym_invalid;
    sym_id_t s_Thread_local       = sym_invalid;
    sym_id_t s_Noreturn           = sym_invalid;
    sym_id_t s_Atomic             = sym_invalid;
    sym_id_t s_Generic            = sym_invalid;
    sym_id_t s_Complex            = sym_invalid;
    sym_id_t s_Float32            = sym_invalid;
    sym_id_t s_Float64            = sym_invalid;
    sym_id_t s_Float128           = sym_invalid;
    sym_id_t s_Float32x           = sym_invalid;
    sym_id_t s_Float64x           = sym_invalid;
    sym_id_t s_typeof             = sym_invalid;
    sym_id_t s___typeof           = sym_invalid;
    sym_id_t s___typeof__         = sym_invalid;
    sym_id_t s___extension__      = sym_invalid;
    sym_id_t s___attribute        = sym_invalid;
    sym_id_t s___attribute__      = sym_invalid;
    sym_id_t s___restrict         = sym_invalid;
    sym_id_t s___restrict__       = sym_invalid;
    sym_id_t s___inline           = sym_invalid;
    sym_id_t s___inline__         = sym_invalid;
    sym_id_t s___const            = sym_invalid;
    sym_id_t s___const__          = sym_invalid;
    sym_id_t s___volatile         = sym_invalid;
    sym_id_t s___volatile__       = sym_invalid;
    sym_id_t s___signed           = sym_invalid;
    sym_id_t s___signed__         = sym_invalid;
    sym_id_t s___asm              = sym_invalid;
    sym_id_t s___asm__            = sym_invalid;
    sym_id_t s___int128           = sym_invalid;
    sym_id_t s___int128_t         = sym_invalid;
    sym_id_t s___uint128_t        = sym_invalid;
    sym_id_t s___builtin_va_list  = sym_invalid;
    sym_id_t s___builtin_va_arg   = sym_invalid;
    sym_id_t s___builtin_offsetof = sym_invalid;
    sym_id_t s___builtin_bit_cast = sym_invalid;
    sym_id_t s___make_integer_seq = sym_invalid;
    sym_id_t s_packed             = sym_invalid;
    sym_id_t s___packed__         = sym_invalid;
    sym_id_t s_aligned            = sym_invalid;
    sym_id_t s___aligned__        = sym_invalid;
    sym_id_t s_vector_size        = sym_invalid;
    sym_id_t s___vector_size__    = sym_invalid;
    sym_id_t s_neon_vector_type   = sym_invalid;
    sym_id_t s___neon_vector_type__ = sym_invalid;
    sym_id_t s_override           = sym_invalid;
    sym_id_t s_final              = sym_invalid;
    sym_id_t s_std                = sym_invalid;
    sym_id_t s_type               = sym_invalid;
    sym_id_t s_integral_constant  = sym_invalid;
    sym_id_t s_value              = sym_invalid;
    sym_id_t s___this             = sym_invalid;
    sym_id_t s_operator_conv      = sym_invalid;
    sym_id_t s_operator_call      = sym_invalid;
    sym_id_t s_operator_sub       = sym_invalid;
    sym_id_t s_operator_arrow     = sym_invalid;
};

enum class std_fast_kind_t : u8 {
    none = 0,
    // Alias templates (namespace std / std::__1)
    alias_enable_if_t,
    alias_conditional_t,
    alias_remove_cv_t,
    alias_remove_const_t,
    alias_remove_volatile_t,
    alias_remove_reference_t,
    alias_remove_cvref_t,
    alias_decay_t,
    alias_add_lvalue_ref_t,
    alias_add_rvalue_ref_t,
    alias_add_pointer_t,
    alias_add_const_t,
    alias_add_volatile_t,
    alias_add_cv_t,
    alias_remove_pointer_t,
    alias_remove_extent_t,
    alias_remove_all_extents_t,
    alias_underlying_type_t,
    alias_make_signed_t,
    alias_make_unsigned_t,
    alias_type_identity_t,
    alias_void_t,
    alias_bool_constant,
    alias_is_same,
    alias_is_not_same,
    alias_and,
    alias_or,
    // Simple empty { using type = ...; } class templates
    cls_enable_if,
    cls_conditional,
    cls_remove_cv,
    cls_remove_const,
    cls_remove_volatile,
    cls_remove_reference,
    cls_remove_cvref,
    cls_decay,
    cls_add_lvalue_ref,
    cls_add_rvalue_ref,
    cls_add_pointer,
    cls_add_const,
    cls_add_volatile,
    cls_add_cv,
    cls_remove_pointer,
    cls_remove_extent,
    cls_remove_all_extents,
    cls_underlying_type,
    cls_make_signed,
    cls_make_unsigned,
    cls_type_identity,
    // Boolean class traits inheriting from std::integral_constant<bool, V>
    cls_is_same,
    cls_is_const,
    cls_is_volatile,
    cls_is_reference,
    cls_is_lvalue_ref,
    cls_is_rvalue_ref,
    cls_is_pointer,
    cls_is_void,
    cls_is_null_pointer,
    cls_is_integral,
    cls_is_floating_point,
    cls_is_arithmetic,
    cls_is_array,
    cls_is_bounded_array,
    cls_is_unbounded_array,
    cls_is_function,
    cls_is_class,
    cls_is_enum,
    cls_is_scoped_enum,
    cls_is_union,
    cls_is_scalar,
    cls_is_object,
    cls_is_fundamental,
    cls_is_compound,
    cls_is_member_pointer,
    cls_is_member_function_pointer,
    cls_is_member_object_pointer,
    cls_is_signed,
    cls_is_unsigned,
    cls_is_empty,
    cls_is_final,
    cls_is_abstract,
    cls_is_polymorphic,
    cls_is_trivial,
    cls_is_standard_layout,
    cls_is_aggregate,
    cls_is_trivially_copyable,
    cls_is_destructible,
    cls_is_trivially_destructible,
    cls_is_nothrow_destructible,
    cls_has_virtual_destructor,
    cls_is_base_of,
    cls_is_convertible,
    cls_is_nothrow_convertible,
    cls_is_constructible,
    cls_is_trivially_constructible,
    cls_is_nothrow_constructible,
    cls_is_default_constructible,
    cls_is_trivially_default_constructible,
    cls_is_nothrow_default_constructible,
    cls_is_copy_constructible,
    cls_is_trivially_copy_constructible,
    cls_is_nothrow_copy_constructible,
    cls_is_move_constructible,
    cls_is_trivially_move_constructible,
    cls_is_nothrow_move_constructible,
    cls_is_assignable,
    cls_is_trivially_assignable,
    cls_is_nothrow_assignable,
    cls_is_copy_assignable,
    cls_is_trivially_copy_assignable,
    cls_is_nothrow_copy_assignable,
    cls_is_move_assignable,
    cls_is_trivially_move_assignable,
    cls_is_nothrow_move_assignable,
    cls_all_bools,
    cls_not,
    // Variable templates (inline constexpr bool)
    var_is_same_v,
    var_is_const_v,
    var_is_volatile_v,
    var_is_reference_v,
    var_is_lvalue_ref_v,
    var_is_rvalue_ref_v,
    var_is_pointer_v,
    var_is_void_v,
    var_is_null_pointer_v,
    var_is_integral_v,
    var_is_floating_point_v,
    var_is_arithmetic_v,
    var_is_array_v,
    var_is_bounded_array_v,
    var_is_unbounded_array_v,
    var_is_function_v,
    var_is_class_v,
    var_is_enum_v,
    var_is_scoped_enum_v,
    var_is_union_v,
    var_is_scalar_v,
    var_is_object_v,
    var_is_fundamental_v,
    var_is_compound_v,
    var_is_member_pointer_v,
    var_is_member_function_pointer_v,
    var_is_member_object_pointer_v,
    var_is_signed_v,
    var_is_unsigned_v,
    var_is_empty_v,
    var_is_final_v,
    var_is_abstract_v,
    var_is_polymorphic_v,
    var_is_trivial_v,
    var_is_standard_layout_v,
    var_is_aggregate_v,
    var_is_trivially_copyable_v,
    var_is_destructible_v,
    var_is_trivially_destructible_v,
    var_is_nothrow_destructible_v,
    var_has_virtual_destructor_v,
    var_is_base_of_v,
    var_is_convertible_v,
    var_is_nothrow_convertible_v,
    var_is_constructible_v,
    var_is_trivially_constructible_v,
    var_is_nothrow_constructible_v,
    var_is_default_constructible_v,
    var_is_trivially_default_constructible_v,
    var_is_nothrow_default_constructible_v,
    var_is_copy_constructible_v,
    var_is_trivially_copy_constructible_v,
    var_is_nothrow_copy_constructible_v,
    var_is_move_constructible_v,
    var_is_trivially_move_constructible_v,
    var_is_nothrow_move_constructible_v,
    var_is_assignable_v,
    var_is_trivially_assignable_v,
    var_is_nothrow_assignable_v,
    var_is_copy_assignable_v,
    var_is_trivially_copy_assignable_v,
    var_is_nothrow_copy_assignable_v,
    var_is_move_assignable_v,
    var_is_trivially_move_assignable_v,
    var_is_nothrow_move_assignable_v,
    var_negation_v,
    var_conjunction_v,
    var_disjunction_v,
    // Concepts
    concept_same_as,
    concept_integral,
    concept_signed_integral,
    concept_unsigned_integral,
    concept_floating_point,
};

struct const_val_t {
    i64  val         = 0;
    bool is_unsigned = false;
    bool valid       = false;
};

struct overload_res_t {
    decl_t* best      = nullptr;
    bool    ambiguous = false;
    bool    no_viable = false;
};

struct odr_probe_t {
    void* ctx = nullptr;
    bool (*is_empty)(void* ctx)                            = nullptr;
    bool (*contains)(void* ctx, u64 def_hash, std::string_view canonical_sym,
                     u64 lookup_digest, u64 dialect_flags) = nullptr;
    void (*on_skip)(void* ctx)                             = nullptr;
    u64 lookup_digest = 0u;
    u64 dialect_flags = 0u;
};

class sema_t {
public:
    sema_t(tu_t&          tu,
           interner_t&    interner,
           diag_engine_t& diag,
           undo_log_t&    undo);

    tu_t&                tu() noexcept { return m_tu; }
    type_system_t&       types() noexcept { return m_tu.types; }
    interner_t&          interner() noexcept { return m_interner; }
    diag_engine_t&       diag() noexcept { return m_diag; }
    undo_log_t&          undo() noexcept { return m_undo; }
    bool                 cpp_mode() const noexcept { return m_tu.cpp_mode; }
    const parser_syms_t& parser_syms() const noexcept { return m_parser_syms; }

    u8 kw_flags(sym_id_t s) const noexcept {
        return s < m_kw_flags.size() ? m_kw_flags[s] : 0u;
    }

    builtin_trait_kind_t builtin_trait(sym_id_t s) const noexcept {
        return s < m_builtin_trait.size()
                   ? static_cast<builtin_trait_kind_t>(m_builtin_trait[s])
                   : builtin_trait_kind_t::none;
    }

    builtin_type_xform_t builtin_type_xform(sym_id_t s) const noexcept {
        return s < m_builtin_xform.size()
                   ? static_cast<builtin_type_xform_t>(m_builtin_xform[s])
                   : builtin_type_xform_t::none;
    }

    std_fast_kind_t std_fast_kind(sym_id_t s) const noexcept {
        return s < m_std_fast_kinds.size()
                   ? static_cast<std_fast_kind_t>(m_std_fast_kinds[s])
                   : std_fast_kind_t::none;
    }

    bool in_std_fast_verify() const noexcept { return m_in_std_fast_verify; }
    void set_in_std_fast_verify(bool on) noexcept { m_in_std_fast_verify = on; }
    void set_odr_probe(odr_probe_t probe) noexcept { m_odr_probe = probe; }
    bool has_odr_probe() const noexcept { return m_odr_probe.contains != nullptr; }
    void set_shared_eval_cache(shared_tmpl_eval_cache_t* cache,
                               u64                       lookup_digest,
                               u64                       dialect_flags,
                               bool                      allow_sema_odr_skip = false) noexcept {
        m_shared_eval_cache = cache;
        m_eval_lookup_digest = lookup_digest;
        m_eval_dialect_flags = dialect_flags;
        m_allow_sema_odr_skip = allow_sema_odr_skip;
    }
    bool allow_sema_odr_skip() const noexcept { return m_allow_sema_odr_skip && m_shared_eval_cache != nullptr; }
    void publish_sema_odr_verified(decl_t* d);

    void mark_template_name(sym_id_t s) {
        if (s == sym_invalid)
            return;
        std::size_t w = static_cast<std::size_t>(s) >> 6u;
        if (w >= m_known_tmpl_bits.size())
            m_known_tmpl_bits.resize(w + 1u, 0u);
        m_known_tmpl_bits[w] |= (u64{1} << (s & 63u));
    }

    bool maybe_template_name(sym_id_t s) const noexcept {
        if (s == sym_invalid)
            return false;
        std::size_t w = static_cast<std::size_t>(s) >> 6u;
        return w < m_known_tmpl_bits.size() && ((m_known_tmpl_bits[w] >> (s & 63u)) & 1u) != 0u;
    }

    void mark_ns_decl_name(sym_id_t s) {
        if (s == sym_invalid)
            return;
        std::size_t w = static_cast<std::size_t>(s) >> 6u;
        if (w >= m_known_ns_decl_bits.size())
            m_known_ns_decl_bits.resize(w + 1u, 0u);
        m_known_ns_decl_bits[w] |= (u64{1} << (s & 63u));
    }

    bool maybe_ns_decl_name(sym_id_t s) const noexcept {
        if (s == sym_invalid)
            return false;
        std::size_t w = static_cast<std::size_t>(s) >> 6u;
        return w < m_known_ns_decl_bits.size() && ((m_known_ns_decl_bits[w] >> (s & 63u)) & 1u) != 0u;
    }

    void mark_type_name(sym_id_t s) {
        if (s == sym_invalid)
            return;
        std::size_t w = static_cast<std::size_t>(s) >> 6u;
        if (w >= m_known_type_bits.size())
            m_known_type_bits.resize(w + 1u, 0u);
        m_known_type_bits[w] |= (u64{1} << (s & 63u));
    }

    bool maybe_type_name(sym_id_t s) const noexcept {
        if (s == sym_invalid)
            return false;
        std::size_t w = static_cast<std::size_t>(s) >> 6u;
        return w < m_known_type_bits.size() && ((m_known_type_bits[w] >> (s & 63u)) & 1u) != 0u;
    }

    void push_scope();
    void pop_scope() noexcept;
    u32  scope_depth() const noexcept { return m_depth; }
    bool at_file_scope() const noexcept { return m_depth == 0; }

    // Namespaces and class contexts.
    ns_decl_t*     current_ns() const noexcept { return m_current_ns; }
    ns_decl_t*     resolve_mutable_ns(ns_decl_t* ns) const noexcept {
        if (ns == nullptr || !ns->is_frozen || m_frozen_ns_map.empty())
            return ns;
        return resolve_mutable_ns_slow(ns);
    }
    ns_decl_t*     enter_namespace(sym_id_t name, bool is_inline, bool is_anonymous, span_t sp);
    void           bind_reopened_ns_members(ns_decl_t* ns);
    void           leave_namespace() noexcept;
    void           add_ns_member(ns_decl_t* ns, sym_id_t name, decl_t* d);
    bool           is_func_defined(const decl_t* d) const noexcept;
    bool           register_friend_func(ns_decl_t* ns, decl_t* fn, bool is_def);
    void           add_ns_template(ns_decl_t* ns, sym_id_t name, template_decl_t* t);
    void           add_using_namespace(ns_decl_t* target);
    void           add_using_decl(decl_t* target, sym_id_t name);
    void           add_ns_alias(ns_decl_t* ns, sym_id_t alias, ns_decl_t* target);
    ns_decl_t*     lookup_sub_namespace(ns_decl_t* ns, sym_id_t name) const noexcept;
    decl_t*        lookup_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using = true,
                                       const ns_decl_t* skip_ns = nullptr) const noexcept;
    decl_t*        lookup_tag_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using = true,
                                           const ns_decl_t* skip_ns = nullptr) const noexcept;
    template_decl_t* lookup_template_in_namespace(ns_decl_t* ns, sym_id_t name, bool search_using = true,
                                                  const ns_decl_t* skip_ns = nullptr) const noexcept;
    void             collect_templates_in_namespace(ns_decl_t* ns, sym_id_t name,
                                                    std::vector<template_decl_t*>& out) const;
    void             collect_in_namespace(ns_decl_t* ns, sym_id_t name, std::vector<decl_t*>& out) const;
    void             collect_unqualified_decls(sym_id_t name, std::vector<decl_t*>& out) const;
    void             add_friend_tmpl_func(const record_decl_t* owner, sym_id_t name, ns_decl_t* ns) {
        if (owner != nullptr && name != sym_invalid)
            m_friend_tmpl_funcs[owner].push_back({name, ns});
    }
    void             add_using_field_access(const record_decl_t* cls, sym_id_t field_name, access_t acc) {
        if (cls != nullptr && field_name != sym_invalid)
            m_using_field_access[cls].push_back({field_name, acc});
    }
    bool             lookup_using_field_access(const record_decl_t* cls, sym_id_t field_name, access_t& out_acc) const noexcept {
        if (cls == nullptr || field_name == sym_invalid)
            return false;
        if (auto it = m_using_field_access.find(cls); it != m_using_field_access.end()) {
            for (const auto& [fn, acc] : it->second) {
                if (fn == field_name) {
                    out_acc = acc;
                    return true;
                }
            }
        }
        return false;
    }
    decl_t*        lookup_in_record(record_decl_t* rec, sym_id_t name) const noexcept;
    template_decl_t* lookup_template_in_record(record_decl_t* rec, sym_id_t name) const noexcept;

    void ensure_self_decl(record_decl_t* rec) {
        if (rec != nullptr && rec->name != sym_invalid && rec->self_decl == nullptr) {
            bump_persist_epoch();
            decl_t* d      = make_decl(decl_kind_t::record_decl, rec->name, rec->span, rec->self_type);
            d->record      = rec;
            d->parent_ns   = rec->parent_ns;
            d->parent_rec  = rec->parent_rec;
            rec->self_decl = d;
            mark_type_name(rec->name);
        }
    }
    void           push_class(record_decl_t* rec) {
        ensure_self_decl(rec);
        m_class_stack.push_back(rec);
    }
    void           add_live_nested(record_decl_t* rec, decl_t* d) {
        bump_persist_epoch();
        if (d != nullptr && (d->kind == decl_kind_t::typedef_decl
                             || d->kind == decl_kind_t::record_decl
                             || d->kind == decl_kind_t::enum_decl)) {
            mark_type_name(d->name);
        }
        m_live_nested[rec].push_back(d);
    }
    void           clear_live_nested(record_decl_t* rec) { m_live_nested.erase(rec); }
    void           add_live_member_tmpl(record_decl_t* rec, template_decl_t* mt) {
        bump_persist_epoch();
        if (mt != nullptr)
            mark_template_name(mt->name);
        auto& vec = m_live_member_tmpls[rec];
        if (mt->kind == tmpl_kind_t::func_tmpl) {
            for (template_decl_t* h : vec) {
                if (h->kind == tmpl_kind_t::func_tmpl && h->name == mt->name) {
                    template_decl_t* tail = h;
                    while (tail->next_overload != nullptr) {
                        if (tail == mt)
                            return;
                        tail = tail->next_overload;
                    }
                    if (tail != mt)
                        tail->next_overload = mt;
                    return;
                }
            }
        }
        vec.push_back(mt);
    }
    void           clear_live_member_tmpls(record_decl_t* rec) { m_live_member_tmpls.erase(rec); }
    void           add_live_ctor(record_decl_t* rec, decl_t* ctor) {
        if (rec != nullptr && ctor != nullptr) {
            bump_persist_epoch();
            m_live_ctors[rec].push_back(ctor);
        }
    }
    void           clear_live_ctors(record_decl_t* rec) { m_live_ctors.erase(rec); }
    void           add_live_field(record_decl_t* rec, const field_t& f) {
        if (rec != nullptr && f.name != sym_invalid)
            m_live_fields[rec].push_back(f);
    }
    const field_t* lookup_live_field(record_decl_t* rec, sym_id_t name) const noexcept {
        if (rec == nullptr || name == sym_invalid)
            return nullptr;
        if (auto it = m_live_fields.find(rec); it != m_live_fields.end()) {
            for (const field_t& f : it->second) {
                if (f.name == name)
                    return &f;
            }
        }
        return nullptr;
    }
    using class_stack_t = small_vec_t<record_decl_t*, 8>;

    void           clear_live_fields(record_decl_t* rec) { m_live_fields.erase(rec); }
    void           pop_class() noexcept { if (!m_class_stack.empty()) m_class_stack.pop_back(); }
    record_decl_t* current_class() const noexcept { return m_class_stack.empty() ? nullptr : m_class_stack.back(); }
    class_stack_t  swap_class_stack(record_decl_t* rec) {
        class_stack_t saved;
        if (rec == nullptr && m_class_stack.empty())
            return saved;
        saved = std::move(m_class_stack);
        m_class_stack.clear();
        if (rec != nullptr) {
            for (record_decl_t* r = rec; r != nullptr; r = r->parent_rec) {
                ensure_self_decl(r);
                m_class_stack.push_back(r);
            }
            if (m_class_stack.size() > 1u)
                std::reverse(m_class_stack.begin(), m_class_stack.end());
        }
        return saved;
    }
    void restore_class_stack(class_stack_t&& saved) noexcept {
        m_class_stack = std::move(saved);
    }

    void set_extern_c(bool on) noexcept { m_extern_c = on; }
    bool in_extern_c() const noexcept { return m_extern_c; }

    decl_t* declare_ordinary(decl_t* d);
    decl_t* declare_tag(decl_t* d);
    template_decl_t* declare_template(template_decl_t* tmpl);

    decl_t*          lookup_ordinary(sym_id_t name) const noexcept;
    decl_t*          lookup_unqualified(sym_id_t name) const noexcept;
    decl_t*          lookup_ordinary_current(sym_id_t name) const noexcept;
    decl_t*          lookup_tag(sym_id_t name) const noexcept;
    decl_t*          lookup_tag_current(sym_id_t name) const noexcept;
    decl_t*          lookup_type(sym_id_t name) const noexcept;
    template_decl_t* lookup_template(sym_id_t name) const noexcept;
    bool             has_local_template(sym_id_t name) const noexcept;
    bool             is_local_value_name(sym_id_t name) const noexcept;
    bool             is_typedef(sym_id_t name) const noexcept;
    bool             is_type_name(sym_id_t name) const noexcept;
    bool             is_namespace_name(sym_id_t name) const noexcept;
    bool             is_template_name(sym_id_t name) const noexcept;
    bool             is_concept_name(sym_id_t name) const noexcept;

    // Phase-1 lookup timestamp guard (for two-phase template lookup) & ADL.
    u32  current_decl_seq() const noexcept { return m_decl_seq; }
    u32  phase1_max_seq() const noexcept { return m_phase1_max_seq; }
    u32  phase1_inst_start() const noexcept { return m_phase1_inst_start; }
    void set_phase1_seq_guard(u32 max_seq, u32 inst_start_seq) noexcept {
        m_phase1_max_seq    = max_seq;
        m_phase1_inst_start = inst_start_seq;
    }
    bool visible_in_phase1(const decl_t* d) const noexcept {
        if (d == nullptr || m_phase1_max_seq == 0u || d->kind == decl_kind_t::param_decl)
            return true;
        return d->decl_seq <= m_phase1_max_seq || d->decl_seq >= m_phase1_inst_start;
    }
    void collect_adl_candidates(sym_id_t                       name,
                                std::span<expr_t* const>       args,
                                std::vector<decl_t*>&          out_funcs,
                                std::vector<template_decl_t*>& out_tmpls,
                                bool                           phase1_only = false) const;
    bool is_tmpl_dep_sym(sym_id_t sym) const noexcept {
        if (sym == sym_invalid || sym >= m_ord_head.size())
            return false;
        if (const binding_t* b = m_ord_head[sym]) {
            if (b->is_tmpl_dep)
                return true;
            if (b->decl != nullptr && (b->decl->flags & decl_flag_tmpl_dep) != 0u)
                return true;
        }
        return false;
    }

    // Stage E2: Frozen CoW Sema snapshot mount/capture & template CoW overlays.
    void mount_snapshot(const sema_snapshot_t& snap);
    void capture_snapshot_state(sema_snapshot_t& snap) const;
    bool snapshot_mounted() const noexcept { return m_snapshot_mounted; }
    bool snapshot_bailout() const noexcept { return m_snapshot_bailout; }
    void trigger_snapshot_bailout() noexcept { m_snapshot_bailout = true; }

    bool is_lazy_active(const decl_t* d) const noexcept {
        if (d == nullptr)
            return false;
        if ((d->flags & decl_flag_frozen) == 0)
            return (d->cxx_flags & df_lazy_active) != 0;
        return !m_frozen_lazy_active.empty() && m_frozen_lazy_active.contains(d);
    }

    void set_lazy_active(decl_t* d, bool on) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) == 0) {
            if (on)
                d->cxx_flags |= df_lazy_active;
            else
                d->cxx_flags &= ~df_lazy_active;
        } else {
            if (on)
                m_frozen_lazy_active.insert(d);
            else
                m_frozen_lazy_active.erase(d);
        }
    }

    template_inst_entry_t* tmpl_local_insts(const template_decl_t* t) const noexcept {
        if (t == nullptr)
            return nullptr;
        if (!t->is_frozen)
            return t->insts;
        const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t);
        return ext != nullptr ? ext->insts : nullptr;
    }

    template_inst_entry_t* tmpl_frozen_insts(const template_decl_t* t) const noexcept {
        return (t != nullptr && t->is_frozen) ? t->insts : nullptr;
    }

    void prepend_tmpl_inst(template_decl_t* t, template_inst_entry_t* ent);
    void pop_tmpl_inst(template_decl_t* t, template_inst_entry_t* ent) noexcept;
    template_inst_entry_t* find_tmpl_inst(const template_decl_t*          t,
                                          u64                             key,
                                          std::span<const template_arg_t> args,
                                          bool                            relax_hash,
                                          bool                            want_decl) const noexcept;

    template_spec_t* tmpl_local_specs(const template_decl_t* t) const noexcept {
        if (t == nullptr)
            return nullptr;
        if (!t->is_frozen)
            return t->specs;
        if (m_frozen_spec_count == 0u)
            return nullptr;
        const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t);
        return ext != nullptr ? ext->specs : nullptr;
    }

    template_spec_t* tmpl_frozen_specs(const template_decl_t* t) const noexcept {
        return (t != nullptr && t->is_frozen) ? t->specs : nullptr;
    }

    void prepend_tmpl_spec(template_decl_t* t, template_spec_t* sp) {
        if (t == nullptr || sp == nullptr)
            return;
        bump_tmpl_def_epoch();
        if (!t->is_frozen) {
            sp->next = t->specs;
            t->specs = sp;
        } else {
            ++m_frozen_spec_count;
            frozen_tmpl_ext_t& ext = get_or_add_frozen_tmpl_ext(t);
            sp->next               = ext.specs;
            ext.specs              = sp;
        }
    }

    template_decl_t* tmpl_local_ool_nested(const template_decl_t* t) const noexcept {
        if (t == nullptr)
            return nullptr;
        if (!t->is_frozen)
            return t->ool_nested;
        if (m_frozen_ool_count == 0u)
            return nullptr;
        const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t);
        return ext != nullptr ? ext->ool_nested : nullptr;
    }

    template_decl_t* tmpl_local_ool_methods(const template_decl_t* t) const noexcept {
        if (t == nullptr)
            return nullptr;
        if (!t->is_frozen)
            return t->ool_methods;
        if (m_frozen_ool_count == 0u)
            return nullptr;
        const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t);
        return ext != nullptr ? ext->ool_methods : nullptr;
    }

    template_decl_t* tmpl_local_ool_statics(const template_decl_t* t) const noexcept {
        if (t == nullptr)
            return nullptr;
        if (!t->is_frozen)
            return t->ool_statics;
        if (m_frozen_ool_count == 0u)
            return nullptr;
        const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t);
        return ext != nullptr ? ext->ool_statics : nullptr;
    }

    void prepend_tmpl_ool_nested(template_decl_t* t, template_decl_t* ool) {
        if (t == nullptr || ool == nullptr)
            return;
        if (!t->is_frozen) {
            ool->next_overload = t->ool_nested;
            t->ool_nested      = ool;
        } else {
            ++m_frozen_ool_count;
            frozen_tmpl_ext_t& ext = get_or_add_frozen_tmpl_ext(t);
            ool->next_overload     = ext.ool_nested;
            ext.ool_nested         = ool;
        }
    }

    void prepend_tmpl_ool_method(template_decl_t* t, template_decl_t* ool) {
        if (t == nullptr || ool == nullptr)
            return;
        if (!t->is_frozen) {
            ool->next_overload = t->ool_methods;
            t->ool_methods     = ool;
        } else {
            ++m_frozen_ool_count;
            frozen_tmpl_ext_t& ext = get_or_add_frozen_tmpl_ext(t);
            ool->next_overload     = ext.ool_methods;
            ext.ool_methods        = ool;
        }
    }

    template_decl_t* tmpl_local_guides(const template_decl_t* t) const noexcept {
        if (t == nullptr)
            return nullptr;
        if (!t->is_frozen)
            return t->guides;
        if (m_frozen_guide_count == 0u)
            return nullptr;
        const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t);
        return ext != nullptr ? ext->guides : nullptr;
    }

    template_decl_t* tmpl_frozen_guides(const template_decl_t* t) const noexcept {
        return (t != nullptr && t->is_frozen) ? t->guides : nullptr;
    }

    void prepend_tmpl_guide(template_decl_t* t, template_decl_t* gd) {
        if (t == nullptr || gd == nullptr)
            return;
        if (!t->is_frozen) {
            gd->next_overload = t->guides;
            t->guides         = gd;
        } else {
            ++m_frozen_guide_count;
            frozen_tmpl_ext_t& ext = get_or_add_frozen_tmpl_ext(t);
            gd->next_overload      = ext.guides;
            ext.guides             = gd;
        }
    }

    void prepend_tmpl_ool_static(template_decl_t* t, template_decl_t* ool) {
        if (t == nullptr || ool == nullptr)
            return;
        if (!t->is_frozen) {
            ool->next_overload = t->ool_statics;
            t->ool_statics     = ool;
        } else {
            ++m_frozen_ool_count;
            frozen_tmpl_ext_t& ext = get_or_add_frozen_tmpl_ext(t);
            ool->next_overload     = ext.ool_statics;
            ext.ool_statics        = ool;
        }
    }

    const frozen_tmpl_ext_t* lookup_frozen_tmpl_def(const template_decl_t* t) const noexcept {
        if (t == nullptr || !t->is_frozen || m_frozen_def_count == 0u)
            return nullptr;
        const frozen_tmpl_ext_t* ext = find_frozen_tmpl_ext(t);
        return (ext != nullptr && ext->has_def) ? ext : nullptr;
    }

    void set_frozen_tmpl_def(const template_decl_t* t, const template_decl_t& src) {
        if (t == nullptr)
            return;
        bump_tmpl_def_epoch();
        ++m_frozen_def_count;
        frozen_tmpl_ext_t& ext = get_or_add_frozen_tmpl_ext(t);
        ext.tok_base           = src.tok_base;
        ext.tok_len            = src.tok_len;
        ext.decl_tok_start     = src.decl_tok_start;
        ext.decl_tok_end       = src.decl_tok_end;
        ext.requires_start     = src.requires_start;
        ext.requires_end       = src.requires_end;
        ext.decl_seq           = src.decl_seq;
        ext.params             = src.params;
        ext.param_count        = src.param_count;
        ext.has_def            = true;
    }

    bool lookup_shared_concept_cache(const template_decl_t*          concept_d,
                                     std::span<const template_arg_t> args,
                                     bool&                           out_sat) const;
    void store_shared_concept_cache(const template_decl_t*          concept_d,
                                    std::span<const template_arg_t> args,
                                    bool                            sat) const;
    bool lookup_shared_alias_cache(const template_decl_t*          tmpl,
                                   std::span<const template_arg_t> args,
                                   type_t*&                        out_ty) const;
    void store_shared_alias_cache(const template_decl_t*          tmpl,
                                  std::span<const template_arg_t> args,
                                  type_t*                         res_ty) const;
    bool lookup_shared_var_cache(const template_decl_t*          tmpl,
                                 std::span<const template_arg_t> args,
                                 type_t*&                        out_ty,
                                 i64&                            out_ival,
                                 bool&                           out_unsigned) const;
    void store_shared_var_cache(const template_decl_t*          tmpl,
                                std::span<const template_arg_t> args,
                                type_t*                         ty,
                                i64                             ival,
                                bool                            is_unsigned) const;

    // Direct-mapped InstCache & ConceptCache (guarded by XF_VERIFY_MEMO).
    bool lookup_inst_cache(const template_decl_t*          tmpl,
                           std::span<const template_arg_t> args,
                           type_t*&                        out_ty,
                           decl_t*&                        out_decl) const;
    void store_inst_cache(const template_decl_t*          tmpl,
                          std::span<const template_arg_t> args,
                          type_t*                         res_ty,
                          decl_t*                         res_decl,
                          const template_inst_entry_t*    inst_ent = nullptr);
    bool lookup_raw_inst_cache(const template_decl_t*          tmpl,
                               std::span<const template_arg_t> supplied,
                               type_t*&                        out_ty) const;
    void store_raw_inst_cache(const template_decl_t*          tmpl,
                              std::span<const template_arg_t> supplied,
                              type_t*                         res_ty);
    bool lookup_concept_cache(const template_decl_t*          concept_d,
                              std::span<const template_arg_t> args,
                              bool&                           out_sat) const;
    void store_concept_cache(const template_decl_t*          concept_d,
                             std::span<const template_arg_t> args,
                             bool                            sat);
    void invalidate_overload_cache() noexcept;

    // Template instantiation callbacks (wired by active parser_t).
    void set_active_parser(parser_t* p) noexcept { m_active_parser = p; }
    parser_t* active_parser() const noexcept { return m_active_parser; }
    void ensure_lazy_defined(decl_t* d);
    bool in_tu_finalize() const noexcept { return m_in_tu_finalize; }
    void set_in_tu_finalize(bool v) noexcept { m_in_tu_finalize = v; }
    struct pending_func_tmpl_t {
        template_decl_t*            tmpl = nullptr;
        std::vector<template_arg_t> args;
        decl_t*                     fn   = nullptr;
        span_t                      sp{};
    };
    void add_pending_lazy_method(decl_t* d) { m_pending_lazy_methods.push_back(d); }
    void add_pending_func_tmpl(template_decl_t* t, std::vector<template_arg_t> a, decl_t* fn, span_t sp) {
        m_pending_func_tmpls.push_back(pending_func_tmpl_t{t, std::move(a), fn, sp});
    }
    bool has_pending_lazy_methods() const noexcept { return !m_pending_lazy_methods.empty(); }
    bool has_pending_func_tmpls() const noexcept { return !m_pending_func_tmpls.empty(); }
    std::vector<decl_t*> take_pending_lazy_methods() {
        std::vector<decl_t*> out;
        out.swap(m_pending_lazy_methods);
        return out;
    }
    std::vector<pending_func_tmpl_t> take_pending_func_tmpls() {
        std::vector<pending_func_tmpl_t> out;
        out.swap(m_pending_func_tmpls);
        return out;
    }
    bool           try_odr_skip_func(decl_t* d);
    void           materialize_odr_cached(decl_t* d);
    record_decl_t* ensure_record_complete(record_decl_t* rec, span_t sp = {}) const;

    // Synthesize defaulted C++20 `operator==` and `operator<=>`.
    void synthesize_defaulted_comparisons(record_decl_t* rec);

    void    set_current_func(decl_t* fn) noexcept {
        m_current_func     = fn;
        m_func_scope_depth = m_depth;
    }
    void    restore_current_func(decl_t* fn, u32 depth) noexcept {
        m_current_func     = fn;
        m_func_scope_depth = depth;
    }
    decl_t* current_func() const noexcept { return m_current_func; }
    u32     func_scope_depth() const noexcept { return m_func_scope_depth; }
    u32     next_scoped_anon_id(const void* scope_owner) {
        return ++m_scoped_anon_next[scope_owner];
    }
    decl_t* lookup_local_ordinary(sym_id_t name) const noexcept {
        if (name == sym_invalid || name >= m_ord_head.size() || m_current_func == nullptr)
            return nullptr;
        binding_t* b = m_ord_head[name];
        if (b != nullptr && b->depth >= m_func_scope_depth && b->depth > 0u)
            return b->decl;
        return nullptr;
    }

    void set_speculating(bool on) noexcept {
        m_speculating = on;
        if (!on)
            m_spec_had_error = false;
    }
    bool speculating() const noexcept { return m_speculating; }
    bool spec_had_error() const noexcept { return m_spec_had_error; }
    void clear_spec_error() noexcept { m_spec_had_error = false; }
    void set_spec_error(bool on) noexcept { m_spec_had_error = on; }

    u32  tmpl_def_epoch() const noexcept { return m_tmpl_def_epoch; }
    void bump_tmpl_def_epoch() noexcept {
        ++m_tmpl_def_epoch;
        if (m_tmpl_def_epoch == 0u)
            m_tmpl_def_epoch = 1u;
    }
    void mark_record_no_def(record_decl_t* r) {
        if (r == nullptr || m_speculating)
            return;
        if (!r->is_frozen)
            r->no_def_epoch = m_tmpl_def_epoch;
        else
            m_frozen_no_def_epoch[r] = m_tmpl_def_epoch;
    }
    bool is_record_no_def(const record_decl_t* r) const noexcept {
        if (r == nullptr)
            return false;
        if (!r->is_frozen)
            return r->no_def_epoch == m_tmpl_def_epoch;
        if (m_frozen_no_def_epoch.empty())
            return false;
        auto it = m_frozen_no_def_epoch.find(r);
        return it != m_frozen_no_def_epoch.end() && it->second == m_tmpl_def_epoch;
    }
    void set_in_unevaluated(bool on) noexcept { m_in_unevaluated = on; }
    bool in_unevaluated() const noexcept { return m_in_unevaluated; }
    void set_in_tmpl_bind_scope(bool on) noexcept { m_in_tmpl_bind_scope = on; }
    bool in_tmpl_bind_scope() const noexcept { return m_in_tmpl_bind_scope; }

    u32  inst_depth() const noexcept { return m_inst_depth; }
    void push_inst_depth() noexcept { ++m_inst_depth; }
    void pop_inst_depth() noexcept { if (m_inst_depth > 0u) --m_inst_depth; }

    bool has_active_inst(const template_decl_t* tmpl, u64 key) const noexcept {
        for (const auto& p : m_active_insts) {
            if (p.first == tmpl && p.second == key)
                return true;
        }
        return false;
    }
    void push_active_inst(const template_decl_t* tmpl, u64 key) { m_active_insts.emplace_back(tmpl, key); }
    void pop_active_inst() noexcept { if (!m_active_insts.empty()) m_active_insts.pop_back(); }
    u32  ns_scope_depth() const noexcept { return m_ns_scope_depth; }
    void set_ns_scope_depth(u32 d) noexcept { m_ns_scope_depth = d; }
    void set_current_ns(ns_decl_t* ns) noexcept { m_current_ns = resolve_mutable_ns(ns); }

    // Access control & class finalization.
    bool check_access(record_decl_t* owner, access_t acc, span_t sp, std::string_view what,
                      record_decl_t* naming_cls = nullptr);
    void finalize_class(record_decl_t*               rec,
                        std::span<const base_spec_t> bases,
                        std::span<const field_t>     fields,
                        std::span<decl_t* const>     methods,
                        std::span<decl_t* const>     static_members,
                        std::span<decl_t* const>     nested_decls,
                        u32                          min_align = 1u);

    struct decl_requires_t {
        const token_t* toks  = nullptr;
        u32            count = 0;
    };
    void set_decl_requires(decl_t* d, std::span<const token_t> toks) {
        if (d == nullptr || toks.empty())
            return;
        bump_persist_epoch();
        if ((d->flags & decl_flag_frozen) == 0u)
            d->flags |= decl_flag_has_requires;
        token_t* copy = m_tu.sema_arena.alloc_array<token_t>(toks.size());
        std::memcpy(copy, toks.data(), toks.size() * sizeof(token_t));
        m_decl_requires[d] = decl_requires_t{copy, static_cast<u32>(toks.size())};
    }
    std::span<const token_t> decl_requires(const decl_t* d) const noexcept {
        if (d == nullptr || (d->flags & decl_flag_has_requires) == 0u || m_decl_requires.empty())
            return {};
        auto it = m_decl_requires.find(d);
        if (it == m_decl_requires.end())
            return {};
        return std::span<const token_t>(it->second.toks, it->second.count);
    }

    // Overload resolution (with direct-mapped cache + XF_VERIFY_MEMO).
    overload_res_t resolve_overload(std::span<decl_t* const> candidates,
                                    std::span<expr_t* const> args,
                                    type_t*                  obj_ty      = nullptr,
                                    bool                     obj_is_lval = true) const;
    decl_t*        resolve_constructor(record_decl_t*           rec,
                                       std::span<expr_t* const> args,
                                       span_t                   sp,
                                       bool                     allow_explicit = true);
    decl_t*        synthesize_inherited_ctor(record_decl_t* rec, decl_t* base_ctor, span_t sp);
    expr_t*        resolve_member_call(expr_t*                  base,
                                       sym_id_t                 name,
                                       bool                     is_arrow,
                                       bool                     is_qualified,
                                       record_decl_t*           qual_cls,
                                       std::span<expr_t* const> args,
                                       span_t                   sp);

    expr_t* make_expr(expr_kind_t k, span_t sp, type_t* ty);
    stmt_t* make_stmt(stmt_kind_t k, span_t sp);
    decl_t* make_decl(decl_kind_t k, sym_id_t name, span_t sp, type_t* ty);
    decl_t* make_transient_decl(decl_kind_t k, sym_id_t name, span_t sp, type_t* ty);
    void    recycle_transient_decl(decl_t* d) noexcept {
        if (d != nullptr && (d->cxx_flags & df_transient_tparam) != 0 && d->next_overload == nullptr) {
            d->next_overload       = m_free_transient_decls;
            m_free_transient_decls = d;
        }
    }

    u64  persist_epoch() const noexcept {
        return m_persist_epoch + m_tu.types.persist_epoch() + m_tu.decls.size() + m_tu.records.size();
    }
    void bump_persist_epoch() noexcept { ++m_persist_epoch; }

    expr_t* make_int_lit(u64 val, bool is_unsigned, span_t sp, type_t* ty);
    expr_t* make_float_lit(double val, span_t sp, type_t* ty);
    expr_t* make_bool_lit(bool val, span_t sp);
    expr_t* make_nullptr_lit(span_t sp);
    expr_t* make_this_expr(span_t sp);
    expr_t* make_str_lit(sym_id_t sym, u32 byte_len, span_t sp);
    expr_t* make_decl_ref(sym_id_t name, span_t sp);
    expr_t* make_decl_ref_direct(decl_t* d, span_t sp);
    expr_t* make_derived_to_base(expr_t* operand, record_decl_t* from_cls, record_decl_t* to_cls, span_t sp);
    expr_t* make_construct_expr(record_decl_t* rec, std::span<expr_t* const> args, span_t sp,
                                bool allow_explicit = true, bool is_braced = false);
    expr_t* make_bind_temp(expr_t* operand);

    expr_t* check_unary(unary_op_t op, expr_t* operand, span_t sp);
    expr_t* check_binary(binary_op_t op, expr_t* lhs, expr_t* rhs, span_t sp);
    expr_t* check_assign(assign_op_t op, expr_t* lhs, expr_t* rhs, span_t sp);
    expr_t* check_ternary(expr_t* cond, expr_t* then_ex, expr_t* else_ex, span_t sp);
    expr_t* check_call(expr_t* callee, std::span<expr_t* const> args, span_t sp,
                       bool phase1_adl_only = false);
    expr_t* check_subscript(expr_t* base, expr_t* index, span_t sp);
    expr_t* check_member(expr_t* base, sym_id_t field_name, bool is_arrow, span_t sp);
    expr_t* check_member_ptr_op(expr_t* base, expr_t* mptr, bool is_arrow, span_t sp);
    expr_t* check_member_addr(record_decl_t* cls, sym_id_t name, span_t sp);
    expr_t* check_cast(type_t* target, expr_t* operand, span_t sp);
    expr_t* check_cxx_cast(cxx_cast_kind_t kind, type_t* target, expr_t* operand, span_t sp);
    expr_t* check_typeid(type_t* target_ty, expr_t* operand, span_t sp);
    expr_t* check_new(type_t* alloc_ty, expr_t* arr_len, expr_t* placement,
                      std::span<expr_t* const> args, expr_t* init_ex,
                      bool is_array, bool global_scope, span_t sp,
                      bool is_braced = false);
    expr_t* check_delete(expr_t* operand, bool is_array, span_t sp);
    expr_t* check_throw(expr_t* operand, span_t sp);
    expr_t* check_sizeof_type(type_t* target, span_t sp);
    expr_t* check_sizeof_expr(expr_t* operand, span_t sp);
    expr_t* check_alignof_type(type_t* target, span_t sp);

    type_t* deduce_auto_type(type_t* pattern, const expr_t* init, span_t sp);
    expr_t* implicit_convert(expr_t* src, type_t* dst, span_t sp);
    expr_t* contextual_to_bool(expr_t* src, span_t sp);

    expr_t* check_return(expr_t* value, span_t sp);
    bool check_assignable(type_t* dst, const expr_t* src, span_t sp, std::string_view context);
    bool is_null_ptr_const(const expr_t* e) const noexcept;

    const_val_t eval_const_int(const expr_t* e) const noexcept;

    void error(span_t sp, std::string_view msg);

private:
    struct binding_t {
        sym_id_t   sym           = sym_invalid;
        u32        depth         = 0;
        bool       is_tag        = false;
        bool       is_tmpl_dep   = false;
        u16        tx_depth      = 0;
        decl_t*    decl          = nullptr;
        binding_t* prev_sym      = nullptr;
        binding_t* prev_in_scope = nullptr;
    };

    struct overload_cache_entry_t {
        u64            key  = 0;
        u64            gen  = 0;
        overload_res_t res{};
    };

    struct raw_arg_t {
        tmpl_arg_kind_t kind        = tmpl_arg_kind_t::type_arg;
        bool            is_unsigned = false;
        type_t*         type        = nullptr;
        union {
            i64              ival;
            template_decl_t* tmpl;
            decl_t*          ref_decl;
        };
        raw_arg_t() noexcept : ival(0) {}
    };

    struct raw_inst_cache_entry_t {
        u64                    key      = 0;
        const template_decl_t* tmpl     = nullptr;
        type_t*                res_type = nullptr;
        u8                     argc     = 0;
        raw_arg_t              args[4]{};
    };

    static constexpr std::size_t overload_cache_size = 1024u;
    static constexpr std::size_t inst_cache_size     = 16384u;
    static constexpr std::size_t raw_inst_cache_size = 4096u;
    static constexpr std::size_t concept_cache_size  = 2048u;

    struct paged_binding_table_t {
        static constexpr std::size_t page_shift = 12u;
        static constexpr std::size_t page_size  = std::size_t{1} << page_shift;
        static constexpr std::size_t page_mask  = page_size - 1u;

        std::vector<binding_t**> pages;
        std::size_t              cap = 0u;

        void ensure(std::size_t needed, arena_t& arena) {
            if (needed <= cap)
                return;
            std::size_t need_pages = ((needed - 1u) >> page_shift) + 1u;
            while (pages.size() < need_pages) {
                binding_t** p = arena.alloc_array<binding_t*>(page_size);
                std::memset(p, 0, page_size * sizeof(binding_t*));
                pages.push_back(p);
            }
            cap = pages.size() << page_shift;
        }

        std::size_t size() const noexcept { return cap; }

        binding_t*& operator[](sym_id_t sym) noexcept {
            return pages[sym >> page_shift][sym & page_mask];
        }

        binding_t* operator[](sym_id_t sym) const noexcept {
            return pages[sym >> page_shift][sym & page_mask];
        }
    };

    static constexpr std::size_t k_scope_inline_cap = 256u;

    binding_t*& scope_head(u32 d) noexcept {
        return d < k_scope_inline_cap ? m_scope_head_inline[d] : m_scope_head_overflow[d - k_scope_inline_cap];
    }

    binding_t* scope_head(u32 d) const noexcept {
        return d < k_scope_inline_cap ? m_scope_head_inline[d] : m_scope_head_overflow[d - k_scope_inline_cap];
    }

    void       ensure_sym_slot(sym_id_t sym);
    ns_decl_t* resolve_mutable_ns_slow(ns_decl_t* ns) const noexcept;
    bool       same_param_sig(const type_t* a, const type_t* b) const noexcept;
    binding_t* alloc_binding();

    tu_t&                             m_tu;
    interner_t&                       m_interner;
    diag_engine_t&                    m_diag;
    undo_log_t&                       m_undo;
    parser_syms_t                     m_parser_syms;
    std::vector<u8>                   m_kw_flags;
    std::vector<u8>                   m_builtin_trait;
    std::vector<u8>                   m_builtin_xform;
    std::vector<u8>                   m_std_fast_kinds;
    bool                              m_in_std_fast_verify = false;
    bool                              m_in_tu_finalize     = false;
    std::vector<decl_t*>              m_pending_lazy_methods;
    std::vector<pending_func_tmpl_t>  m_pending_func_tmpls;
    std::unordered_map<const record_decl_t*, std::vector<std::pair<sym_id_t, ns_decl_t*>>> m_friend_tmpl_funcs;
    std::unordered_map<const record_decl_t*, std::vector<std::pair<sym_id_t, access_t>>>   m_using_field_access;
    std::unordered_map<const decl_t*, decl_requires_t>                                     m_decl_requires;
    std::unordered_map<const record_decl_t*, std::vector<std::pair<const decl_t*, decl_t*>>> m_inherited_ctor_cache;
    odr_probe_t                       m_odr_probe{};
    std::vector<u64>                  m_known_tmpl_bits;
    std::vector<u64>                  m_known_ns_decl_bits;
    std::vector<u64>                  m_known_type_bits;
    paged_binding_table_t             m_ord_head;
    paged_binding_table_t             m_tag_head;
    binding_t*                        m_scope_head_inline[k_scope_inline_cap]{};
    std::deque<binding_t*>            m_scope_head_overflow;
    std::vector<std::vector<ns_decl_t*>> m_using_ns_scopes;
    u32                                  m_active_using_ns_count = 0u;
    class_stack_t                     m_class_stack;
    std::unordered_map<record_decl_t*, std::vector<decl_t*>> m_live_nested;
    std::unordered_map<record_decl_t*, std::vector<template_decl_t*>> m_live_member_tmpls;
    std::unordered_map<record_decl_t*, std::vector<decl_t*>> m_live_ctors;
    std::unordered_map<record_decl_t*, std::vector<field_t>> m_live_fields;
    std::unordered_map<const void*, u32>                     m_scoped_anon_next;
    ns_decl_t*                        m_current_ns        = nullptr;
    u32                               m_depth             = 0;
    u32                               m_ns_scope_depth    = 0;
    u32                               m_func_scope_depth  = 0;
    u32                               m_decl_seq          = 1u;
    u32                               m_phase1_max_seq    = 0u;
    u32                               m_phase1_inst_start = 0u;
    decl_t*                           m_current_func      = nullptr;
    parser_t*                         m_active_parser     = nullptr;
    bool                              m_speculating       = false;
    bool                              m_spec_had_error    = false;
    bool                              m_in_unevaluated     = false;
    bool                              m_in_tmpl_bind_scope = false;
    u32                               m_inst_depth         = 0u;
    std::vector<std::pair<const template_decl_t*, u64>> m_active_insts;
    bool                              m_extern_c           = false;
    u64                               m_persist_epoch      = 0u;
    arena_t                           m_scratch_pool{arena_chunk_size};
    binding_t*                        m_free_bindings      = nullptr;
    decl_t*                           m_free_transient_decls = nullptr;

    mutable std::vector<overload_cache_entry_t> m_overload_cache;
    u64                                         m_overload_cache_gen = 1u;
    mutable std::vector<inst_cache_entry_t>     m_inst_cache;
    mutable std::vector<raw_inst_cache_entry_t> m_raw_inst_cache;
    mutable std::vector<concept_cache_entry_t>  m_concept_cache;
    struct frozen_ext_slot_t {
        const template_decl_t* key = nullptr;
        frozen_tmpl_ext_t*     val = nullptr;
    };

    frozen_tmpl_ext_t* find_frozen_tmpl_ext(const template_decl_t* t) const noexcept {
        if (m_frozen_ext_slots.empty())
            return nullptr;
        std::size_t mask = m_frozen_ext_slots.size() - 1u;
        std::size_t idx  = static_cast<std::size_t>(
                               (reinterpret_cast<uintptr_t>(t) >> 4u) * 0x9e3779b97f4a7c15ULL)
                         & mask;
        for (;;) {
            const frozen_ext_slot_t& s = m_frozen_ext_slots[idx];
            if (s.key == t)
                return s.val;
            if (s.key == nullptr)
                return nullptr;
            idx = (idx + 1u) & mask;
        }
    }

    frozen_tmpl_ext_t& get_or_add_frozen_tmpl_ext(const template_decl_t* t) {
        if (m_frozen_ext_slots.empty() || (m_frozen_ext_count + 1u) * 2u > m_frozen_ext_slots.size()) {
            std::size_t                    ncap = m_frozen_ext_slots.empty() ? 128u : m_frozen_ext_slots.size() * 2u;
            std::vector<frozen_ext_slot_t> nslots(ncap);
            std::size_t                    nmask = ncap - 1u;
            for (const frozen_ext_slot_t& old : m_frozen_ext_slots) {
                if (old.key == nullptr)
                    continue;
                std::size_t ni = static_cast<std::size_t>(
                                     (reinterpret_cast<uintptr_t>(old.key) >> 4u) * 0x9e3779b97f4a7c15ULL)
                               & nmask;
                while (nslots[ni].key != nullptr)
                    ni = (ni + 1u) & nmask;
                nslots[ni] = old;
            }
            m_frozen_ext_slots.swap(nslots);
        }
        std::size_t mask = m_frozen_ext_slots.size() - 1u;
        std::size_t idx  = static_cast<std::size_t>(
                               (reinterpret_cast<uintptr_t>(t) >> 4u) * 0x9e3779b97f4a7c15ULL)
                         & mask;
        for (;;) {
            frozen_ext_slot_t& s = m_frozen_ext_slots[idx];
            if (s.key == t)
                return *s.val;
            if (s.key == nullptr) {
                bump_persist_epoch();
                s.key = t;
                s.val = m_tu.sema_arena.make<frozen_tmpl_ext_t>();
                ++m_frozen_ext_count;
                return *s.val;
            }
            idx = (idx + 1u) & mask;
        }
    }

    const sema_snapshot_t*                                m_mounted_snap        = nullptr;
    shared_tmpl_eval_cache_t*                             m_shared_eval_cache   = nullptr;
    u64                                                   m_eval_lookup_digest  = 0u;
    u64                                                   m_eval_dialect_flags  = 0u;
    bool                                                  m_allow_sema_odr_skip = false;
    bool                                                  m_snapshot_mounted    = false;
    bool                                                  m_snapshot_bailout   = false;
    std::unordered_map<const ns_decl_t*, ns_decl_t*>      m_frozen_ns_map;
    std::vector<frozen_ext_slot_t>                        m_frozen_ext_slots;
    std::size_t                                           m_frozen_ext_count   = 0u;
    u32                                                   m_frozen_spec_count  = 0u;
    u32                                                   m_frozen_def_count   = 0u;
    u32                                                   m_frozen_ool_count   = 0u;
    u32                                                   m_frozen_guide_count = 0u;
    std::unordered_set<const decl_t*>                     m_frozen_lazy_active;
    u32                                                   m_tmpl_def_epoch     = 1u;
    mutable std::unordered_map<const record_decl_t*, u32> m_frozen_no_def_epoch;
};

} // namespace xf
