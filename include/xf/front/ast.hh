#pragma once

#include <cstddef>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/front/type.hh"
#include "xf/support/arena.hh"
#include "xf/support/source_map.hh"
#include "xf/support/types.hh"

namespace xf {

struct expr_t;
struct stmt_t;
struct decl_t;
struct token_t;

enum class expr_kind_t : u8 {
    error_ex = 0,
    int_lit,
    float_lit,
    char_lit,
    str_lit,
    bool_lit,
    nullptr_lit,
    this_ex,
    decl_ref,
    unary,
    binary,
    assign,
    ternary,
    call,
    member_call,
    construct_ex,
    subscript,
    member,
    member_ptr_op,
    member_addr,
    cast,
    cxx_cast,
    derived_to_base,
    base_to_derived,
    typeid_ex,
    new_ex,
    delete_ex,
    throw_ex,
    bind_temp,
    lambda_ex,
    sizeof_type,
    sizeof_expr,
    alignof_type,
    offsetof_ex,
    noexcept_ex,
    bit_cast_ex,
    init_list,
    designated_init,
    compound_lit,
    generic_ex,
    stmt_expr,
    va_arg,
};

enum class cxx_cast_kind_t : u8 {
    static_c = 0,
    const_c,
    reinterpret_c,
    dynamic_c,
};

enum class unary_op_t : u8 {
    plus = 0,
    minus,
    bit_not,
    log_not,
    deref,
    addr_of,
    pre_inc,
    pre_dec,
    post_inc,
    post_dec,
};

enum class binary_op_t : u8 {
    mul = 0,
    div,
    mod,
    add,
    sub,
    shl,
    shr,
    lt,
    le,
    gt,
    ge,
    spaceship,
    eq,
    ne,
    bit_and,
    bit_xor,
    bit_or,
    log_and,
    log_or,
    comma,
};

enum class assign_op_t : u8 {
    simple = 0,
    mul,
    div,
    mod,
    add,
    sub,
    shl,
    shr,
    bit_and,
    bit_xor,
    bit_or,
};

enum expr_flag_t : u8 {
    ef_none      = 0,
    ef_lvalue    = 1u << 0,
    ef_implicit  = 1u << 1,
    ef_paren     = 1u << 2,
    ef_unsigned  = 1u << 3,
    ef_arrow     = 1u << 4,
    ef_idx_des   = 1u << 5,
    ef_xvalue    = 1u << 6,
    ef_qualified = 1u << 7,
};

struct new_expr_data_t {
    type_t*  alloc_ty     = nullptr;
    expr_t*  array_len    = nullptr;
    expr_t*  placement    = nullptr;
    decl_t*  ctor         = nullptr;
    expr_t** args         = nullptr;
    u32      arg_count    = 0;
    expr_t*  init_expr    = nullptr;
    bool     is_array     = false;
    bool     global_scope = false;
};

struct lambda_data_t {
    record_decl_t* closure_rec   = nullptr;
    expr_t**       capture_inits = nullptr;
    u32            capture_count = 0;
};

struct expr_t {
    expr_kind_t kind  = expr_kind_t::error_ex;
    u8          op    = 0;
    u8          flags = ef_none;
    u8          pad0  = 0;
    u32         aux   = 0;
    span_t      span{};
    type_t*     type  = nullptr;

    struct str_lit_data_t {
        sym_id_t sym;
        u32      byte_len;
    };

    struct ref_data_t {
        decl_t*  decl;
        sym_id_t sym;
    };

    struct unary_data_t {
        expr_t* operand;
    };

    struct binary_data_t {
        expr_t* lhs;
        expr_t* rhs;
    };

    struct ternary_data_t {
        expr_t* cond;
        expr_t* then_ex;
        expr_t* else_ex;
    };

    struct call_data_t {
        expr_t*  callee;
        expr_t** args;
    };

    struct mcall_data_t {
        expr_t*  base;
        decl_t*  method;
        expr_t** args;
        u32      arg_count;
    };

    struct ctor_data_t {
        decl_t*  ctor;
        expr_t** args;
        u32      arg_count;
    };

    struct member_data_t {
        expr_t*  base;
        field_t* field;
        sym_id_t name;
        u32      byte_offset;
    };

    struct maddr_data_t {
        record_decl_t* cls;
        decl_t*        decl;
        field_t*       field;
        u32            byte_offset;
    };

    struct cast_data_t {
        expr_t* operand;
        type_t* target;
    };

    struct base_conv_data_t {
        expr_t*        operand;
        record_decl_t* from_cls;
        record_decl_t* to_cls;
        i64            offset;
    };

    struct bind_temp_data_t {
        expr_t* operand;
        decl_t* dtor;
    };

    struct init_list_data_t {
        expr_t** items;
        type_t*  target;
    };

    struct designated_data_t {
        expr_t*  value;
        sym_id_t field;
        u64      index;
    };

    struct stmt_ex_data_t {
        stmt_t* body;
    };

    union {
        u64               uval;
        double            fval;
        str_lit_data_t    str_lit;
        ref_data_t        ref;
        unary_data_t      unary;
        binary_data_t     binary;
        ternary_data_t    ternary;
        call_data_t       call;
        mcall_data_t      mcall;
        ctor_data_t       ctor;
        member_data_t     member;
        maddr_data_t      maddr;
        cast_data_t       cast;
        base_conv_data_t  base_conv;
        bind_temp_data_t  bind_temp;
        init_list_data_t  init_list;
        designated_data_t designated;
        stmt_ex_data_t    stmt_ex;
        new_expr_data_t*  new_ex;
        lambda_data_t*    lambda_ex;
    };

    bool is_lvalue() const noexcept { return (flags & ef_lvalue) != 0; }
    bool is_xvalue() const noexcept { return (flags & ef_xvalue) != 0; }
    bool is_glvalue() const noexcept { return is_lvalue() || is_xvalue(); }
    bool is_unsigned_lit() const noexcept { return (flags & ef_unsigned) != 0; }
};

static_assert(sizeof(expr_t) <= 64, "expr_t must fit within one 64-byte cache line");
static_assert(std::is_trivially_copyable_v<expr_t>);

enum class stmt_kind_t : u8 {
    empty_st = 0,
    compound_st,
    expr_st,
    decl_st,
    if_st,
    if_consteval_st,
    while_st,
    do_while_st,
    for_st,
    switch_st,
    case_st,
    default_st,
    label_st,
    goto_st,
    break_st,
    continue_st,
    return_st,
    try_st,
    asm_st,
};

struct catch_handler_t {
    decl_t* param        = nullptr;
    type_t* catch_type   = nullptr;
    stmt_t* body         = nullptr;
    bool    is_catch_all = false;
    span_t  span{};
};

struct try_stmt_data_t {
    stmt_t*          try_body      = nullptr;
    catch_handler_t* handlers      = nullptr;
    u32              handler_count = 0;
};

struct stmt_t {
    stmt_kind_t kind  = stmt_kind_t::empty_st;
    u8          flags = 0;
    u16         aux   = 0;
    u32         count = 0;
    span_t      span{};

    struct if_data_t {
        expr_t* cond;
        stmt_t* then_st;
        stmt_t* else_st;
    };

    struct loop_data_t {
        expr_t* cond;
        stmt_t* body;
    };

    struct for_data_t {
        stmt_t* init;
        expr_t* cond;
        expr_t* step;
        stmt_t* body;
    };

    struct case_data_t {
        i64     lo;
        i64     hi;
        stmt_t* body;
    };

    struct label_data_t {
        sym_id_t label;
        stmt_t*  body;
    };

    union {
        stmt_t**         items;
        decl_t**         decls;
        expr_t*          expr;
        if_data_t        if_s;
        loop_data_t      loop_s;
        for_data_t       for_s;
        case_data_t      case_s;
        label_data_t     label_s;
        try_stmt_data_t* try_s;
    };
};

static_assert(sizeof(stmt_t) <= 56, "stmt_t must fit within 56 bytes");
static_assert(std::is_trivially_copyable_v<stmt_t>);

enum class decl_kind_t : u8 {
    var_decl = 0,
    param_decl,
    func_decl,
    typedef_decl,
    record_decl,
    enum_decl,
    enum_const_decl,
    static_assert_decl,
    namespace_decl,
    using_decl,
    using_directive,
    structured_binding_decl,
    template_decl,
    concept_decl,
};

enum storage_class_t : u16 {
    sc_none         = 0,
    sc_extern       = 1u << 0,
    sc_static       = 1u << 1,
    sc_typedef      = 1u << 2,
    sc_inline       = 1u << 3,
    sc_register     = 1u << 4,
    sc_auto         = 1u << 5,
    sc_thread_local = 1u << 6,
    sc_noreturn     = 1u << 7,
    sc_mutable      = 1u << 8,
};

enum decl_flag_t : u32 {
    df_none             = 0,
    df_virtual          = 1u << 0,
    df_pure             = 1u << 1,
    df_override         = 1u << 2,
    df_final            = 1u << 3,
    df_ctor             = 1u << 4,
    df_dtor             = 1u << 5,
    df_conv_op          = 1u << 6,
    df_operator         = 1u << 7,
    df_deleted          = 1u << 8,
    df_defaulted        = 1u << 9,
    df_implicit         = 1u << 10,
    df_constexpr        = 1u << 11,
    df_consteval        = 1u << 12,
    df_constinit        = 1u << 13,
    df_explicit         = 1u << 14,
    df_extern_c         = 1u << 15,
    df_static_member    = 1u << 16,
    df_is_method        = 1u << 17,
    df_is_defined       = 1u << 18,
    df_in_class_defined = 1u << 19,
    df_is_local_static  = 1u << 20,
    df_has_dynamic_init = 1u << 21,
    df_ref_binding      = 1u << 22,
    df_explicit_obj     = 1u << 23, // C++23 deducing this (`this Self&& self`)
    df_is_template_inst = 1u << 24,
    df_consteval_if_neg = 1u << 25,
    df_lazy_active      = 1u << 26,
    df_odr_cached       = 1u << 27,
    df_constrained      = 1u << 28,
    df_transient_tparam = 1u << 29,
    df_has_def_p1       = 1u << 30,
    df_explicit_inst    = 1u << 31,
};

enum class cxx_op_t : u8 {
    none = 0,
    plus,
    minus,
    mul,
    div,
    mod,
    bit_xor,
    bit_and,
    bit_or,
    bit_not,
    log_not,
    assign,
    lt,
    gt,
    plus_eq,
    minus_eq,
    mul_eq,
    div_eq,
    mod_eq,
    bit_xor_eq,
    bit_and_eq,
    bit_or_eq,
    shl,
    shr,
    shl_eq,
    shr_eq,
    eq,
    ne,
    le,
    ge,
    spaceship,
    log_and,
    log_or,
    inc,
    dec,
    comma,
    arrow_star,
    arrow,
    call,
    subscript,
    op_new,
    op_new_arr,
    op_delete,
    op_delete_arr,
    conv,
};

struct ctor_init_t {
    bool           is_base       = false;
    bool           is_delegating = false;
    bool           is_inherited  = false;
    record_decl_t* base_cls      = nullptr;
    field_t*       field         = nullptr;
    expr_t**       args          = nullptr;
    u32            arg_count     = 0;
    expr_t*        init_expr     = nullptr;
    span_t         span{};
};

struct ns_member_t {
    sym_id_t         name   = sym_invalid;
    decl_t*          decl   = nullptr;
    ns_decl_t*       sub_ns = nullptr;
    template_decl_t* tmpl   = nullptr;
    ns_member_t*     next   = nullptr;
};

struct ns_hash_slot_t {
    sym_id_t         name   = sym_invalid;
    decl_t*          decl   = nullptr;
    decl_t*          tag    = nullptr;
    ns_decl_t*       sub_ns = nullptr;
    template_decl_t* tmpl   = nullptr;
};

struct ns_decl_t {
    sym_id_t        name           = sym_invalid;
    ns_decl_t*      parent         = nullptr;
    bool            is_inline      = false;
    bool            is_anonymous   = false;
    bool            is_frozen      = false;
    span_t          span{};
    ns_member_t*    members        = nullptr;
    ns_hash_slot_t* hash_slots     = nullptr;
    u32             hash_cap       = 0;
    u32             hash_count     = 0;
    ns_decl_t**      using_ns       = nullptr;
    u32              using_ns_count = 0;
    u32              using_ns_cap   = 0;
    const ns_decl_t* frozen_base    = nullptr;
};

struct structured_binding_data_t {
    decl_t*  backing_var   = nullptr;
    decl_t** bindings      = nullptr;
    u32      binding_count = 0;
    bool     is_ref        = false;
    bool     is_const      = false;
};

inline constexpr u8 decl_flag_frozen       = 1u << 7;
inline constexpr u8 decl_flag_has_requires = 1u << 6;
inline constexpr u8 decl_flag_tmpl_dep     = 1u << 5;

struct decl_t {
    decl_kind_t    kind           = decl_kind_t::var_decl;
    access_t       access         = access_t::pub;
    cxx_op_t       op_kind        = cxx_op_t::none;
    u8             flags          = 0;
    u16            storage        = sc_none;
    u16            pad0           = 0;
    u32            cxx_flags      = df_none;
    u32            decl_seq       = 0;
    sym_id_t       name           = sym_invalid;
    sym_id_t       asm_name       = sym_invalid;
    u32            align_override = 0;
    u32            vslot_index    = ~u32{0};
    span_t         span{};
    type_t*        type           = nullptr;
    ns_decl_t*     parent_ns      = nullptr;
    record_decl_t* parent_rec     = nullptr;
    decl_t*        parent_func    = nullptr;
    decl_t*               next_overload = nullptr;
    const char*           mangled_name  = nullptr;
    template_inst_info_t* tmpl_info     = nullptr;

    struct fn_decl_data_t {
        decl_t**           params;
        stmt_t*            body;
        expr_t**           default_args;
        ctor_init_t*       ctor_inits;
        lazy_method_env_t* lazy_env;
        u32                param_count;
        u32                ctor_init_count;
        u32                body_tok_start;
        u32                body_tok_end;
        u32                init_tok_start;
        u32                init_tok_end;
    };

    union {
        expr_t*                    init;
        record_decl_t*             record;
        enum_decl_t*               enm;
        ns_decl_t*                 ns;
        decl_t*                    using_target;
        structured_binding_data_t* sbind;
        template_decl_t*           tmpl;
        i64                        enum_value;
        fn_decl_data_t             fn;
    };

    bool is_virtual() const noexcept { return (cxx_flags & df_virtual) != 0; }
    bool is_pure() const noexcept { return (cxx_flags & df_pure) != 0; }
    bool is_ctor() const noexcept { return (cxx_flags & df_ctor) != 0; }
    bool is_dtor() const noexcept { return (cxx_flags & df_dtor) != 0; }
    bool is_method() const noexcept { return (cxx_flags & df_is_method) != 0; }
    bool is_deleted() const noexcept { return (cxx_flags & df_deleted) != 0; }
    bool is_defaulted() const noexcept { return (cxx_flags & df_defaulted) != 0; }
    bool is_constexpr() const noexcept { return (cxx_flags & df_constexpr) != 0; }
    bool is_consteval() const noexcept { return (cxx_flags & df_consteval) != 0; }
    bool is_extern_c() const noexcept { return (cxx_flags & df_extern_c) != 0; }
    bool has_explicit_obj() const noexcept { return (cxx_flags & df_explicit_obj) != 0; }
};

static_assert(std::is_trivially_destructible_v<decl_t>);

struct tu_t {
    struct frozen_fn_def_t {
        stmt_t*      body            = nullptr;
        decl_t**     params          = nullptr;
        u32          param_count     = 0;
        ctor_init_t* ctor_inits      = nullptr;
        u32          ctor_init_count = 0;
        u32          cxx_flags_or    = 0;
        type_t*      deduced_type    = nullptr;
    };

    struct extern_tmpl_decl_t {
        const token_t* tok_base  = nullptr;
        u32            tok_len   = 0;
        u32            tok_start = 0;
        u32            tok_end   = 0;
        ns_decl_t*     ns        = nullptr;
    };

    arena_t                     sema_arena;
    arena_t                     ast_arena;
    type_system_t               types;
    bool                        cpp_mode     = false;
    bool                        has_snapshot = false;
    ns_decl_t*                  global_ns = nullptr;
    std::vector<decl_t*>        decls;
    std::vector<record_decl_t*> records;
    std::unordered_map<const decl_t*, frozen_fn_def_t> frozen_fn_defs;
    std::unordered_map<const decl_t*, expr_t*>         frozen_var_inits;
    std::unordered_map<const decl_t*, u16>             frozen_var_storage;
    std::unordered_map<const record_decl_t*, decl_t*>  frozen_default_ctors;
    std::unordered_set<const record_decl_t*>           extern_tmpl_records;
    std::unordered_set<const decl_t*>                  extern_tmpl_funcs;
    std::vector<extern_tmpl_decl_t>                    extern_tmpl_decls;

    void mark_extern_tmpl_record(const record_decl_t* r) {
        if (r != nullptr) {
            extern_tmpl_records.insert(r);
            if (r->frozen_orig != nullptr)
                extern_tmpl_records.insert(r->frozen_orig);
        }
    }

    bool is_extern_tmpl_record(const record_decl_t* r) const noexcept {
        if (r == nullptr || extern_tmpl_records.empty())
            return false;
        if (extern_tmpl_records.contains(r))
            return true;
        return r->frozen_orig != nullptr && extern_tmpl_records.contains(r->frozen_orig);
    }

    void mark_extern_tmpl_func(const decl_t* d) {
        if (d != nullptr)
            extern_tmpl_funcs.insert(d);
    }

    bool is_extern_tmpl_func(const decl_t* d) const noexcept {
        return d != nullptr && !extern_tmpl_funcs.empty() && extern_tmpl_funcs.contains(d);
    }

    explicit tu_t(bool char_is_signed = false, bool is_cpp = false)
        : types(sema_arena, char_is_signed),
          cpp_mode(is_cpp) {
        global_ns = sema_arena.make<ns_decl_t>();
    }

    tu_t(const tu_t&)            = delete;
    tu_t& operator=(const tu_t&) = delete;
    tu_t(tu_t&&)                 = delete;
    tu_t& operator=(tu_t&&)      = delete;

    stmt_t* fn_body(const decl_t* d) const noexcept {
        if (d == nullptr)
            return nullptr;
        if (d->fn.body != nullptr)
            return d->fn.body;
        if ((d->flags & decl_flag_frozen) == 0 || frozen_fn_defs.empty())
            return nullptr;
        auto it = frozen_fn_defs.find(d);
        return it != frozen_fn_defs.end() ? it->second.body : nullptr;
    }

    decl_t** fn_params(const decl_t* d) const noexcept {
        if (d == nullptr)
            return nullptr;
        if ((d->flags & decl_flag_frozen) != 0 && !frozen_fn_defs.empty()) {
            auto it = frozen_fn_defs.find(d);
            if (it != frozen_fn_defs.end() && it->second.params != nullptr)
                return it->second.params;
        }
        return d->fn.params;
    }

    u32 fn_param_count(const decl_t* d) const noexcept {
        if (d == nullptr)
            return 0u;
        if ((d->flags & decl_flag_frozen) != 0 && !frozen_fn_defs.empty()) {
            auto it = frozen_fn_defs.find(d);
            if (it != frozen_fn_defs.end() && it->second.params != nullptr)
                return it->second.param_count;
        }
        return d->fn.param_count;
    }

    ctor_init_t* fn_ctor_inits(const decl_t* d) const noexcept {
        if (d == nullptr)
            return nullptr;
        if (d->fn.ctor_inits != nullptr)
            return d->fn.ctor_inits;
        if ((d->flags & decl_flag_frozen) == 0 || frozen_fn_defs.empty())
            return nullptr;
        auto it = frozen_fn_defs.find(d);
        return it != frozen_fn_defs.end() ? it->second.ctor_inits : nullptr;
    }

    u32 fn_ctor_init_count(const decl_t* d) const noexcept {
        if (d == nullptr)
            return 0u;
        if (d->fn.ctor_init_count != 0u)
            return d->fn.ctor_init_count;
        if ((d->flags & decl_flag_frozen) == 0 || frozen_fn_defs.empty())
            return 0u;
        auto it = frozen_fn_defs.find(d);
        return it != frozen_fn_defs.end() ? it->second.ctor_init_count : 0u;
    }

    u32 fn_cxx_flags(const decl_t* d) const noexcept {
        if (d == nullptr)
            return 0u;
        u32 fl = d->cxx_flags;
        if ((d->flags & decl_flag_frozen) != 0 && !frozen_fn_defs.empty()) {
            auto it = frozen_fn_defs.find(d);
            if (it != frozen_fn_defs.end())
                fl |= it->second.cxx_flags_or;
        }
        return fl;
    }

    type_t* fn_type(const decl_t* d) const noexcept {
        if (d == nullptr)
            return nullptr;
        if ((d->flags & decl_flag_frozen) != 0 && !frozen_fn_defs.empty()) {
            auto it = frozen_fn_defs.find(d);
            if (it != frozen_fn_defs.end() && it->second.deduced_type != nullptr)
                return it->second.deduced_type;
        }
        return d->type;
    }

    u16 decl_storage(const decl_t* d) const noexcept {
        if (d == nullptr)
            return 0u;
        if ((d->flags & decl_flag_frozen) != 0 && !frozen_var_storage.empty()) {
            auto it = frozen_var_storage.find(d);
            if (it != frozen_var_storage.end())
                return it->second;
        }
        return d->storage;
    }

    expr_t* var_init(const decl_t* d) const noexcept {
        if (d == nullptr)
            return nullptr;
        if (d->init != nullptr)
            return d->init;
        if ((d->flags & decl_flag_frozen) == 0 || frozen_var_inits.empty())
            return nullptr;
        auto it = frozen_var_inits.find(d);
        return it != frozen_var_inits.end() ? it->second : nullptr;
    }

    void set_fn_body(decl_t* d, stmt_t* body) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0)
            frozen_fn_defs[d].body = body;
        else
            d->fn.body = body;
    }

    void set_fn_params(decl_t* d, decl_t** params, u32 count) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0) {
            auto& e       = frozen_fn_defs[d];
            e.params      = params;
            e.param_count = count;
        } else {
            d->fn.params      = params;
            d->fn.param_count = count;
        }
    }

    void set_fn_ctor_inits(decl_t* d, ctor_init_t* inits, u32 count) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0) {
            auto& e           = frozen_fn_defs[d];
            e.ctor_inits      = inits;
            e.ctor_init_count = count;
        } else {
            d->fn.ctor_inits      = inits;
            d->fn.ctor_init_count = count;
        }
    }

    void add_fn_cxx_flags(decl_t* d, u32 flags) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0)
            frozen_fn_defs[d].cxx_flags_or |= flags;
        else
            d->cxx_flags |= flags;
    }

    void clear_fn_cxx_flags(decl_t* d, u32 flags) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0) {
            if (auto it = frozen_fn_defs.find(d); it != frozen_fn_defs.end())
                it->second.cxx_flags_or &= ~flags;
        } else {
            d->cxx_flags &= ~flags;
        }
    }

    void set_fn_type(decl_t* d, type_t* ty) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0)
            frozen_fn_defs[d].deduced_type = ty;
        else
            d->type = ty;
    }

    void set_decl_storage(decl_t* d, u16 st) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0)
            frozen_var_storage[d] = st;
        else
            d->storage = st;
    }

    decl_t* record_default_ctor(const record_decl_t* r) const noexcept {
        if (r == nullptr)
            return nullptr;
        r = types.resolve_record(r);
        if (r->default_ctor != nullptr)
            return r->default_ctor;
        if (!r->is_frozen || frozen_default_ctors.empty())
            return nullptr;
        auto it = frozen_default_ctors.find(r);
        return it != frozen_default_ctors.end() ? it->second : nullptr;
    }

    void set_record_default_ctor(record_decl_t* r, decl_t* c) {
        if (r == nullptr)
            return;
        if (r->is_frozen)
            frozen_default_ctors[r] = c;
        else
            r->default_ctor = c;
    }

    void set_var_init(decl_t* d, expr_t* init) {
        if (d == nullptr)
            return;
        if ((d->flags & decl_flag_frozen) != 0)
            frozen_var_inits[d] = init;
        else
            d->init = init;
    }

    void release_ast() noexcept { ast_arena.release(); }

    std::size_t ast_bytes() const noexcept { return ast_arena.bytes_allocated(); }
    std::size_t sema_bytes() const noexcept { return sema_arena.bytes_allocated(); }
};

} // namespace xf
