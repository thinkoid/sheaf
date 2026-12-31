#pragma once

#include <string>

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

} // namespace xf
