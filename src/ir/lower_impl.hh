#pragma once

#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/front/ast.hh"
#include "xf/front/mangle.hh"
#include "xf/front/odr_hash.hh"
#include "xf/ir/abi.hh"
#include "xf/ir/ir.hh"
#include "xf/ir/lower.hh"
#include "xf/ir/odr_cache.hh"

namespace xf::ir::detail {

std::vector<u8> decode_c_string(std::string_view lit);
val_ty_t        int_ty_for_size(u64 bytes) noexcept;
u32             int_bits(val_ty_t t) noexcept;

class lowerer_t {
public:
    lowerer_t(tu_t& tu, interner_t& interner, target_spec_t target,
              odr_cache_t* odr_cache = nullptr,
              u64 odr_lookup_digest = 0u,
              u64 odr_dialect_flags = 0u);

    module_t run();

    const std::unordered_map<u32, odr_key_t>& odr_cand_keys() const noexcept { return m_odr_cand_keys; }
    void verify_odr_cache_hits(const module_t& mod) const;

private:
    struct lval_t {
        u32            addr      = invalid_id;
        type_t*        type      = nullptr;
        const field_t* bitfield  = nullptr;
        bool           is_global = false;
    };

    struct switch_ctx_t {
        u32                        switch_inst = invalid_id;
        u32                        default_bb  = invalid_id;
        std::vector<switch_case_t> cases;
    };

    struct cleanup_item_t {
        enum class kind_t : u8 {
            dtor_obj = 0,
            catch_end,
            guard_abort,
            free_exn,
        };

        kind_t  kind        = kind_t::dtor_obj;
        u32     obj_ptr     = invalid_id;
        decl_t* dtor_decl   = nullptr;
        u32     scope_depth      = 0u;
        bool    eh_only          = false;
        bool    is_temp          = false;
        u32     eh_cleanup_bb    = invalid_id;
        u32     eh_next_bb       = invalid_id;
        u32     eh_lpad_bb       = invalid_id;
        u32     eh_lpad_frame    = ~u32{0};
        u32     eh_lpad_target   = invalid_id;
    };

    struct eh_frame_t {
        u32              scope_depth       = 0u;
        u32              catch_dispatch_bb = invalid_id;
        u32              eh_lpad_bb        = invalid_id;
        std::vector<u32> catch_globals;
    };

    struct pending_func_t {
        enum class kind_t : u8 {
            normal = 0,
            ctor_c1,
            ctor_c2,
            dtor_d1,
            dtor_d2,
            dtor_d0,
        };

        decl_t* decl = nullptr;
        kind_t  kind = kind_t::normal;
    };

    bool type_is_signed(const type_t* ty) const noexcept;
    bool is_cpp() const noexcept { return m_tu.cpp_mode; }

    // Symbols, functions, globals, and ODR-root classification.
    bool        is_root_func(const decl_t* d) const noexcept;
    bool        is_root_global(const decl_t* d) const;
    void        enqueue_root_func(decl_t* d);
    void        init_global_decl(decl_t* d);
    std::string decl_symbol_name(decl_t* d) const;
    abi_sig_t   classify_decl_sig(decl_t* d) const;
    abi_sig_t   classify_method_type_sig(const type_t* fn_ty, bool has_vtt = false) const;
    u32         ensure_func(decl_t* d);
    u32         ensure_ctor(decl_t* d, ctor_kind_t k);
    u32         ensure_dtor(decl_t* d, dtor_kind_t k);
    u32         ensure_global(decl_t* d);
    u32         intern_string_global(sym_id_t sym);

    // Itanium C++ ABI runtime & metadata (src/ir/lower_cxx.cc).
    u32  ensure_rt_func(const std::string& name, abi_sig_t sig);
    u32  ensure_rt_global(const std::string& name, bool is_const, u64 size, u32 align,
                          visibility_t vis = visibility_t::default_vis);
    u32  ensure_personality();
    u32  ensure_rtti(const type_t* ty);
    u32  ensure_vtable(record_decl_t* rec);
    u32  ensure_vtt(record_decl_t* rec);
    u32  ensure_ctor_vtable(record_decl_t* derived, u64 base_off, record_decl_t* base);
    u32  ensure_nv_thunk(const vslot_t& slot);
    u32  ensure_v_thunk(const vslot_t& slot);
    void emit_root_record_abi();
    void emit_global_ctors();

    bool is_key_func_defined_here(const record_decl_t* rec) const noexcept;
    bool should_emit_record_metadata(const record_decl_t* rec) const noexcept;
    linkage_t record_metadata_linkage(const record_decl_t* rec, std::string& out_comdat,
                                      const std::string& sym) const;

    // Constant evaluation & global initializers.
    bool eval_const_scalar(const expr_t* e, u64& out_u64, double& out_f64, bool& is_fp) const;
    bool is_const_reloc_expr(const expr_t* e) const;
    bool eval_const_reloc(const expr_t* e, bool& is_func, u32& target_id, i64& addend);
    bool is_const_init_expr(const type_t* ty, const expr_t* init) const;
    void write_const_at(u32 gid, u64 off, type_t* ty, const expr_t* init);
    void fill_global_init(u32 gid, type_t* ty, const expr_t* init);

    // Per-function IR builder helpers.
    func_t& cur_fn() noexcept { return m_mod.funcs[m_cur_fn]; }
    void    add_op(inst_t& ins, u32 val) { cur_fn().add_op(ins, val); }
    bool    cur_bb_terminated() const noexcept;
    u32     emit(inst_t ins);
    u32     emit_entry_alloca(u64 size, u32 align);
    u32     emit_const_int(val_ty_t ty, u64 val);
    u32     emit_const_float(val_ty_t ty, double val);
    u32     emit_null_ptr();
    u32     emit_unop(op_t op, val_ty_t ty, u32 a);
    u32     emit_binop(op_t op, val_ty_t ty, u32 a, u32 b);
    u32     emit_load(val_ty_t ty, u32 addr, u32 align, bool is_vol = false);
    void    emit_store(u32 val, u32 addr, u32 align, bool is_vol = false);
    u32     emit_gep_bytes(u32 base_ptr, u32 byte_off_i64);
    void    emit_memcpy(u32 dst_ptr, u32 src_ptr, u32 len_i64, u32 align);
    void    emit_memset(u32 dst_ptr, u32 byte_val_i8, u32 len_i64, u32 align);
    void    emit_br(u32 target_bb);
    void    emit_cond_br(u32 cond_i1, u32 true_bb, u32 false_bb);
    u32     emit_cast(u32 val, const type_t* from_ty, const type_t* to_ty);
    u32     emit_to_bool(u32 val, const type_t* ty);

    // EH & RAII cleanup helpers (src/ir/lower_cxx.cc).
    bool need_eh_invoke() const noexcept { return !m_eh_frames.empty() || !m_cleanups.empty(); }
    void ensure_eh_slots();
    u32  emit_call_or_invoke(inst_t call_ins, bool can_throw = true);
    u32  create_landingpad_bb();
    void run_cleanup_item(const cleanup_item_t& item);
    void emit_cleanups_to_depth(u32 target_depth, bool is_eh);
    void emit_temp_cleanups();
    void push_obj_cleanup(u32 obj_ptr, record_decl_t* rec, bool eh_only = false, bool is_temp = false);

    // Value / lvalue / expression / statement lowering.
    u32    load_lval(const lval_t& lv);
    u32    store_lval(const lval_t& lv, u32 val, const type_t* val_ty);
    lval_t lower_lval(const expr_t* e);
    u32    lower_ref_init_addr(const expr_t* init, type_t* ref_ty);
    void   lower_local_init(u32 dst_ptr, type_t* ty, const expr_t* init);
    void   lower_local_static_cxx(decl_t* d);
    void   lower_local_tls_cxx(decl_t* d);
    u32    lower_builtin_call(std::string_view name, const expr_t* e);
    u32    lower_call(const expr_t* e, u32 ret_slot_override = invalid_id);
    u32    lower_expr(const expr_t* e);

    // C++ expression & statement lowering (src/ir/lower_cxx.cc).
    u32    lower_cxx_expr(const expr_t* e);
    u32    try_lower_std_container_fast(const expr_t* e, u32 this_ptr, std::span<const u32> arg_vals);
    u32    lower_member_call(const expr_t* e, u32 ret_slot_override = invalid_id);
    u32    lower_member_ptr_call(const expr_t* mpop, std::span<expr_t* const> args, const type_t* fn_ty);
    u32    lower_construct_at(u32 dst_ptr, decl_t* ctor, std::span<expr_t* const> args, bool is_base = false, u32 vtt_ptr = invalid_id);
    u32    lower_derived_to_base_ptr(u32 ptr_val, record_decl_t* from_cls, record_decl_t* to_cls, bool is_virt);
    u32    lower_dynamic_cast(const expr_t* e);
    u32    lower_typeid(const expr_t* e);
    u32    lower_new_expr(const expr_t* e);
    u32    lower_delete_expr(const expr_t* e);
    u32    lower_throw_expr(const expr_t* e);
    void   lower_try_stmt(const stmt_t* s);

    u32  get_or_create_label_bb(sym_id_t lbl);
    void lower_stmt(const stmt_t* s);
    void lower_func_body(decl_t* d);
    void lower_ctor_variant(decl_t* ctor, ctor_kind_t kind);
    void lower_dtor_variant(decl_t* dtor, dtor_kind_t kind);
    bool try_use_odr_cache(u32 fid, const decl_t* d);
    void install_odr_entry(u32 fid, const odr_entry_t& ent);
    void reset_fn_state(u32 fid, type_t* ret_ty);
    void finish_fn_blocks();

    tu_t&                                m_tu;
    interner_t&                          m_interner;
    module_t                             m_mod;
    odr_cache_t*                         m_odr_cache         = nullptr;
    u64                                  m_odr_lookup_digest = 0u;
    u64                                  m_odr_dialect_flags = 0u;
    std::unordered_map<u32, odr_key_t>   m_odr_cand_keys;
    std::unordered_map<u32, std::shared_ptr<const odr_entry_t>> m_odr_verify_targets;
    std::unordered_map<decl_t*, u32>                 m_func_map;
    std::unordered_map<std::string, u32>             m_func_by_name;
    std::unordered_set<u32>                          m_lowered_funcs;
    std::vector<pending_func_t>                      m_pending_funcs;
    std::unordered_map<sym_id_t, std::vector<decl_t*>> m_defined_funcs_by_sym;
    std::unordered_map<decl_t*, u32>                 m_global_map;
    std::unordered_map<std::string, u32>             m_global_by_name;
    std::unordered_set<u32>                          m_inited_globals;
    std::vector<decl_t*>                             m_pending_globals;
    std::unordered_map<sym_id_t, std::vector<decl_t*>> m_defined_globals_by_sym;
    std::unordered_map<sym_id_t, u32>    m_str_globals;
    std::unordered_map<std::string, u32> m_rtti_map;
    std::unordered_map<const record_decl_t*, u32> m_vtable_map;
    std::unordered_map<const record_decl_t*, u32> m_vtt_map;
    // Map (derived, base_off, base) -> sub-VTT word index inside _ZTT<derived>.
    std::unordered_map<const record_decl_t*, std::unordered_map<u64, u32>> m_vtt_sub_idx;
    mutable std::unordered_map<const decl_t*, const char*>                 m_frozen_mangled;
    std::vector<decl_t*>                 m_dyn_init_globals;
    u32                                  m_str_counter    = 0u;
    u32                                  m_static_counter = 0u;

    // Active function state.
    u32                               m_cur_fn       = invalid_id;
    u32                               m_cur_bb       = invalid_id;
    type_t*                           m_cur_ret_ty   = nullptr;
    u32                               m_sret_param   = invalid_id;
    u32                               m_this_val     = invalid_id;
    u32                               m_vtt_val      = invalid_id;
    u32                               m_exn_slot       = invalid_id;
    u32                               m_sel_slot       = invalid_id;
    u32                               m_eh_resume_bb   = invalid_id;
    u32                               m_scope_depth  = 0u;
    std::unordered_map<decl_t*, u32>  m_local_slots;
    std::unordered_map<sym_id_t, u32> m_label_bbs;
    std::vector<std::pair<u32, u32>>  m_break_stack; // (target_bb, scope_depth)
    std::vector<std::pair<u32, u32>>  m_cont_stack;  // (target_bb, scope_depth)
    std::vector<switch_ctx_t>         m_switch_stack;
    std::vector<cleanup_item_t>       m_cleanups;
    std::vector<eh_frame_t>           m_eh_frames;
};

} // namespace xf::ir::detail
