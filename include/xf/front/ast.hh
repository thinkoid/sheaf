#pragma once

#include <cstddef>
#include <type_traits>
#include <vector>

#include "xf/front/type.hh"
#include "xf/support/arena.hh"
#include "xf/support/source_map.hh"
#include "xf/support/types.hh"

namespace xf {

struct expr_t;
struct stmt_t;
struct decl_t;

enum class expr_kind_t : u8 {
    error_ex = 0,
    int_lit,
    float_lit,
    char_lit,
    str_lit,
    decl_ref,
    unary,
    binary,
    assign,
    ternary,
    call,
    subscript,
    member,
    cast,
    sizeof_type,
    sizeof_expr,
    alignof_type,
    offsetof_ex,
    init_list,
    designated_init,
    compound_lit,
    generic_ex,
    stmt_expr,
    va_arg,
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
    ef_none     = 0,
    ef_lvalue   = 1u << 0,
    ef_implicit = 1u << 1,
    ef_paren    = 1u << 2,
    ef_unsigned = 1u << 3,
    ef_arrow    = 1u << 4,
    ef_idx_des  = 1u << 5,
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

    struct member_data_t {
        expr_t*  base;
        field_t* field;
        sym_id_t name;
        u32      byte_offset;
    };

    struct cast_data_t {
        expr_t* operand;
        type_t* target;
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
        member_data_t     member;
        cast_data_t       cast;
        init_list_data_t  init_list;
        designated_data_t designated;
        stmt_ex_data_t    stmt_ex;
    };

    bool is_lvalue() const noexcept { return (flags & ef_lvalue) != 0; }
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
    asm_st,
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
        stmt_t**     items;
        decl_t**     decls;
        expr_t*      expr;
        if_data_t    if_s;
        loop_data_t  loop_s;
        for_data_t   for_s;
        case_data_t  case_s;
        label_data_t label_s;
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
};

struct decl_t {
    decl_kind_t kind           = decl_kind_t::var_decl;
    u8          flags          = 0;
    u16         storage        = sc_none;
    u32         decl_seq       = 0;
    sym_id_t    name           = sym_invalid;
    u32         align_override = 0;
    span_t      span{};
    type_t*     type           = nullptr;

    struct fn_decl_data_t {
        decl_t** params;
        u32      param_count;
        stmt_t*  body;
    };

    union {
        expr_t*        init;
        record_decl_t* record;
        enum_decl_t*   enm;
        i64            enum_value;
        fn_decl_data_t fn;
    };
};

static_assert(std::is_trivially_destructible_v<decl_t>);

struct tu_t {
    arena_t              sema_arena;
    arena_t              ast_arena;
    type_system_t        types;
    std::vector<decl_t*> decls;

    explicit tu_t(bool char_is_signed = false)
        : types(sema_arena, char_is_signed) {}

    tu_t(const tu_t&)            = delete;
    tu_t& operator=(const tu_t&) = delete;
    tu_t(tu_t&&)                 = delete;
    tu_t& operator=(tu_t&&)      = delete;

    void release_ast() noexcept { ast_arena.release(); }

    std::size_t ast_bytes() const noexcept { return ast_arena.bytes_allocated(); }
    std::size_t sema_bytes() const noexcept { return sema_arena.bytes_allocated(); }
};

} // namespace xf
