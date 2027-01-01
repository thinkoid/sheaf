#pragma once

#include <span>
#include <string_view>
#include <vector>

#include "xf/front/ast.hh"
#include "xf/lex/token.hh"
#include "xf/support/types.hh"

namespace xf {

class sema_t;
class parser_t;

enum class tmpl_param_kind_t : u8 {
    type_param = 0,
    nontype_param,
    template_param,
};

enum class tmpl_arg_kind_t : u8 {
    type_arg = 0,
    value_arg,
    template_arg,
    pack_arg,
    default_arg,
};

enum class tmpl_kind_t : u8 {
    class_tmpl = 0,
    func_tmpl,
    var_tmpl,
    alias_tmpl,
    concept_decl,
    deduction_guide,
};

struct template_param_t {
    tmpl_param_kind_t kind                 = tmpl_param_kind_t::type_param;
    bool              is_pack              = false;
    bool              has_default          = false;
    bool              has_constraint       = false;
    sym_id_t          name                 = sym_invalid;
    u32               index                = 0;
    u32               type_tok_start       = 0;
    u32               type_tok_end         = 0;
    u32               constraint_tok_start = 0;
    u32               constraint_tok_end   = 0;
    u32               default_tok_start    = 0;
    u32               default_tok_end      = 0;
};

struct template_arg_t {
    tmpl_arg_kind_t       kind        = tmpl_arg_kind_t::type_arg;
    bool                  is_unsigned = false;
    type_t*               type        = nullptr; // type_arg type, or value_arg type
    i64                   ival        = 0;       // value_arg value
    template_decl_t*      tmpl        = nullptr; // template_arg target
    const template_arg_t* pack_items  = nullptr; // pack_arg elements (in sema_arena)
    u32                   pack_count  = 0;
    decl_t*               ref_decl    = nullptr; // function/object pointer NTTP target
};

struct template_inst_info_t {
    template_decl_t* primary               = nullptr;
    template_arg_t*  args                  = nullptr;
    u32              arg_count             = 0;
    bool             is_ool_nested_nontmpl = false;
    // For function template specializations, map parameter index (0..N-1) -> template param idx (-1 if non-dependent).
    i32*             param_tidx = nullptr;
    u32              param_cnt  = 0;
    i32              ret_tidx   = -1;
};

struct lazy_method_env_t {
    const token_t*          tok_base         = nullptr;
    u32                     tok_len          = 0;
    u32                     decl_seq         = 0;
    record_decl_t*          rec              = nullptr;
    ns_decl_t*              ns               = nullptr;
    const template_param_t* params           = nullptr;
    u32                     param_count      = 0;
    const template_arg_t*   args             = nullptr;
    u32                     arg_count        = 0;
    const sym_id_t*         synth_syms       = nullptr;
    const template_arg_t*   synth_args       = nullptr;
    u32                     synth_count      = 0;
    const template_param_t* enclosing_params = nullptr;
    u32                     enclosing_pc     = 0;
    const template_arg_t*   enclosing_args   = nullptr;
    u32                     enclosing_argc   = 0;
};

struct template_spec_t {
    bool              is_explicit     = false;
    template_param_t* params          = nullptr;
    u32               param_count     = 0;
    u32               spec_args_start = 0;
    u32               spec_args_end   = 0;
    u32               qual_tok_start  = 0;
    u32               qual_tok_end    = 0;
    u32               requires_start  = 0;
    u32               requires_end    = 0;
    u32               decl_tok_start  = 0;
    u32               decl_tok_end    = 0;
    u32               decl_seq        = 0;
    const token_t*    tok_base        = nullptr;
    u32               tok_len         = 0;
    template_arg_t*   explicit_args   = nullptr;
    u32               explicit_argc   = 0;
    template_spec_t*  next            = nullptr;
};

struct template_inst_entry_t {
    u64                    key_hash    = 0;
    template_arg_t*        args        = nullptr;
    u32                    arg_count   = 0;
    type_t*                res_type    = nullptr;
    decl_t*                res_decl    = nullptr;
    bool                   in_progress = false;
    template_inst_entry_t* next        = nullptr;
};

struct template_decl_t {
    tmpl_kind_t            kind             = tmpl_kind_t::class_tmpl;
    sym_id_t               name             = sym_invalid;
    u32                    decl_seq         = 0; // Phase-1 lookup timestamp
    span_t                 span{};
    ns_decl_t*             parent_ns        = nullptr;
    record_decl_t*         parent_rec       = nullptr;
    record_decl_t*         friend_of_rec    = nullptr;
    access_t               access           = access_t::pub;
    bool                   is_member        = false;
    bool                   is_friend        = false;
    bool                   is_static_member = false;
    bool                   is_ctor          = false;
    bool                   is_conv_op       = false;
    bool                   is_tmpl_param    = false;
    cxx_op_t               op_kind          = cxx_op_t::none;

    template_param_t*      params           = nullptr;
    u32                    param_count      = 0;
    u32                    requires_start   = 0;
    u32                    requires_end     = 0;
    u32                    decl_tok_start   = 0;
    u32                    decl_tok_end     = 0;
    const token_t*         tok_base         = nullptr;
    u32                    tok_len          = 0;

    template_decl_t*       next_overload    = nullptr;
    template_decl_t*       alias_target     = nullptr;
    template_spec_t*       specs            = nullptr;
    template_decl_t*       guides           = nullptr;
    template_inst_entry_t*  insts           = nullptr;
    template_inst_entry_t** inst_hash_slots = nullptr;
    u32                     inst_hash_cap   = 0;
    u32                     inst_count      = 0;
    template_decl_t*        ool_nested      = nullptr;
    template_decl_t*        ool_methods     = nullptr;
    template_decl_t*        ool_statics     = nullptr;
    sym_id_t                ool_nested_rec  = sym_invalid;
    u32                     ool_lparen      = 0;
    u32                     ool_eq_pos      = 0;
    u32                     ool_spec_start  = 0;
    u32                     ool_spec_end    = 0;
    u32                     deduce_lp_off       = 0; // offset from decl_tok_start + 1 (0 = uncached)
    u32                     deduce_rp_off       = 0;
    u16                     deduce_min_args     = 0;
    u16                     deduce_max_args     = 0xFFFFu;
    mutable u64             odr_def_hash        = 0; // cached hash_token_spellings for decl_tok range
    mutable u64             odr_cls_sample_hash = 0; // cached hash_token_spellings for 64-tok class prefix
    bool                    ool_is_dtor         = false;
    bool                    is_frozen       = false;

    // Captured enclosing template bindings for member templates inside class templates.
    template_param_t*      enclosing_params = nullptr;
    u32                    enclosing_pc     = 0;
    template_arg_t*        enclosing_args   = nullptr;
    u32                    enclosing_argc   = 0;
};

static_assert(std::is_trivially_destructible_v<template_param_t>);
static_assert(std::is_trivially_destructible_v<template_arg_t>);
static_assert(std::is_trivially_destructible_v<template_decl_t>);

// Constraint normalization / subsumption (C++20 [temp.constr.order]).
struct constraint_atom_t {
    const token_t* tok_base = nullptr;
    u32            tok_start = 0;
    u32            tok_end   = 0;
    u64            identity  = 0; // canonical atom hash (concept def + mapped args, or raw expr span)
};

// DNF: disjunction of conjunctions of atomic constraints.
struct constraint_conj_t {
    std::vector<constraint_atom_t> atoms;
};

struct constraint_dnf_t {
    std::vector<constraint_conj_t> clauses;
};

// Canonical hashing & equality for template argument lists.
u64  hash_template_args(const template_decl_t* tmpl, std::span<const template_arg_t> args) noexcept;
bool same_template_arg(const type_system_t& ts, const template_arg_t& a, const template_arg_t& b) noexcept;
bool same_template_args(const type_system_t& ts,
                        std::span<const template_arg_t> a,
                        std::span<const template_arg_t> b) noexcept;

// Direct-mapped caches (guarded by XF_VERIFY_MEMO).
struct inst_cache_entry_t {
    u64                          key      = 0;
    const template_decl_t*       tmpl     = nullptr;
    const template_inst_entry_t* inst_ent = nullptr;
    type_t*                      res_type = nullptr;
    decl_t*                      res_decl = nullptr;
};

struct concept_cache_entry_t {
    u64                    key       = 0;
    const template_decl_t* concept_d = nullptr;
    bool                   satisfied = false;
};

// Pack expansion over a token slice given concrete template parameter bindings.
std::vector<token_t> expand_template_packs(std::span<const token_t>           src,
                                           std::span<const template_param_t>  params,
                                           std::span<const template_arg_t>    args,
                                           sema_t&                            sema,
                                           std::vector<std::pair<sym_id_t, template_arg_t>>& out_synth_binds);

// Constraint subsumption: returns true if `a` subsumes `b` (C++20 [temp.constr.order]).
bool constraint_subsumes(const constraint_dnf_t& a, const constraint_dnf_t& b) noexcept;

// Normalize a constraint token slice (expanding named concepts recursively) into DNF.
constraint_dnf_t normalize_constraint(std::span<const token_t> toks,
                                      const sema_t&            sema,
                                      u32                      depth     = 0u,
                                      ns_decl_t*               lookup_ns = nullptr);

} // namespace xf
