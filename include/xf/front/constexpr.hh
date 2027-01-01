#pragma once

#include <string>
#include <vector>

#include "xf/front/ast.hh"
#include "xf/support/interner.hh"

namespace xf {

class sema_t;

struct constexpr_result_t {
    bool        ok          = false;
    bool        is_float    = false;
    bool        is_unsigned = false;
    i64         ival        = 0;
    double      fval        = 0.0;
    std::string error;
};

// Evaluate a C++23 constexpr/consteval expression (functions, methods, ctors,
// lambdas, loops, locals, references, aggregates, bitfields).
constexpr_result_t eval_constexpr(const expr_t* e, const tu_t& tu, const interner_t& interner,
                                  sema_t* sema = nullptr);

// Evaluate a constexpr/constinit variable initializer into raw little-endian bytes
// suitable for static `.rodata` / `.data` emission (returns false if non-constant
// or if the result contains non-null pointers requiring relocation).
bool eval_constexpr_bytes(const type_t* ty, const expr_t* init, const tu_t& tu,
                          const interner_t& interner, std::vector<u8>& out_bytes,
                          sema_t* sema = nullptr);

} // namespace xf
