#include "xf/ir/lower.hh"

#include <algorithm>
#include <cassert>
#include <cctype>
#include <cstring>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "xf/ir/abi.hh"

namespace xf::ir {

namespace {

std::vector<u8> decode_c_string(std::string_view lit) {
    std::vector<u8> bytes;
    std::size_t     q0 = lit.find('"');
    std::size_t     q1 = lit.rfind('"');
    if (q0 == std::string_view::npos || q1 <= q0) {
        bytes.push_back(0u);
        return bytes;
    }

    bytes.reserve(q1 - q0);
    for (std::size_t i = q0 + 1u; i < q1; ++i) {
        if (lit[i] == '\\' && i + 1u < q1) {
            ++i;
            char e = lit[i];
            switch (e) {
            case 'n':  bytes.push_back('\n'); break;
            case 'r':  bytes.push_back('\r'); break;
            case 't':  bytes.push_back('\t'); break;
            case 'v':  bytes.push_back('\v'); break;
            case 'f':  bytes.push_back('\f'); break;
            case 'a':  bytes.push_back('\a'); break;
            case 'b':  bytes.push_back('\b'); break;
            case '\\': bytes.push_back('\\'); break;
            case '\'': bytes.push_back('\''); break;
            case '"':  bytes.push_back('"'); break;
            case '?':  bytes.push_back('?'); break;
            case 'x': {
                u32 v = 0u;
                while (i + 1u < q1 && std::isxdigit(static_cast<unsigned char>(lit[i + 1u]))) {
                    char c = lit[++i];
                    u32  d = (c >= '0' && c <= '9')
                                 ? static_cast<u32>(c - '0')
                                 : static_cast<u32>(10 + std::tolower(static_cast<unsigned char>(c)) - 'a');
                    v      = (v << 4) | d;
                }
                bytes.push_back(static_cast<u8>(v & 0xffu));
                break;
            }
            default:
                if (e >= '0' && e <= '7') {
                    u32 v = static_cast<u32>(e - '0');
                    for (int k = 0; k < 2 && i + 1u < q1 && lit[i + 1u] >= '0' && lit[i + 1u] <= '7'; ++k)
                        v = (v << 3) | static_cast<u32>(lit[++i] - '0');
                    bytes.push_back(static_cast<u8>(v & 0xffu));
                } else {
                    bytes.push_back(static_cast<u8>(e));
                }
                break;
            }
        } else {
            bytes.push_back(static_cast<u8>(lit[i]));
        }
    }

    bytes.push_back(0u);

    return bytes;
}

val_ty_t int_ty_for_size(u64 bytes) noexcept {
    if (bytes <= 1u) return val_ty_t::i8;
    if (bytes <= 2u) return val_ty_t::i16;
    if (bytes <= 4u) return val_ty_t::i32;

    return val_ty_t::i64;
}

u32 int_bits(val_ty_t t) noexcept {
    switch (t) {
    case val_ty_t::i1:  return 1u;
    case val_ty_t::i8:  return 8u;
    case val_ty_t::i16: return 16u;
    case val_ty_t::i32: return 32u;
    case val_ty_t::i64: return 64u;
    default:            return 64u;
    }
}

class lowerer_t {
public:
    lowerer_t(tu_t& tu, interner_t& interner, target_spec_t target)
        : m_tu(tu),
          m_interner(interner) {
        m_mod.target = target;
    }

    module_t run() {
        // Pass 1: register all top-level functions and globals so forward references resolve.
        for (decl_t* d : m_tu.decls) {
            if (d == nullptr)
                continue;

            if (d->kind == decl_kind_t::func_decl)
                ensure_func(d);
            else if (d->kind == decl_kind_t::var_decl)
                ensure_global(d);
        }

        // Pass 2: populate global initializers and lower function bodies.
        for (decl_t* d : m_tu.decls) {
            if (d == nullptr)
                continue;

            if (d->kind == decl_kind_t::var_decl) {
                u32 gid = ensure_global(d);
                if (d->init != nullptr && m_inited_globals.insert(gid).second)
                    fill_global_init(m_mod.globals[gid], d->type, d->init);
            } else if (d->kind == decl_kind_t::func_decl && d->fn.body != nullptr) {
                u32 fid = ensure_func(d);
                if (m_lowered_funcs.insert(fid).second)
                    lower_func_body(d);
            }
        }

        return std::move(m_mod);
    }

private:
    struct lval_t {
        u32            addr       = invalid_id; // ptr SSA value
        type_t*        type       = nullptr;
        const field_t* bitfield   = nullptr;
        bool           is_global  = false;
    };

    struct switch_ctx_t {
        u32                        switch_inst = invalid_id;
        u32                        default_bb  = invalid_id;
        std::vector<switch_case_t> cases;
    };

    bool type_is_signed(const type_t* ty) const noexcept {
        if (ty == nullptr)
            return true;
        if (ty->kind == type_kind_t::char_ty)
            return m_tu.types.char_is_signed();

        return ty->is_signed();
    }

    u32 ensure_func(decl_t* d) {
        auto it = m_func_map.find(d);
        if (it != m_func_map.end())
            return it->second;

        std::string name = d->name != sym_invalid ? std::string(m_interner.view(d->name)) : "__xf_anon_fn";
        auto        nit  = m_func_by_name.find(name);
        if (nit != m_func_by_name.end()) {
            u32 fid = nit->second;
            if (d->fn.body != nullptr) {
                m_mod.funcs[fid].is_declaration = false;
                m_mod.funcs[fid].sig            = classify_func_sig(d->type, m_mod.target, m_tu.types.char_is_signed());
                if ((d->storage & sc_static) != 0)
                    m_mod.funcs[fid].linkage = linkage_t::internal;
            }
            m_func_map[d] = fid;
            return fid;
        }

        func_t fn;
        fn.name           = name;
        fn.linkage        = (d->storage & sc_static) != 0 ? linkage_t::internal : linkage_t::external;
        fn.is_declaration = (d->fn.body == nullptr);
        fn.sig            = classify_func_sig(d->type, m_mod.target, m_tu.types.char_is_signed());

        u32 fid              = m_mod.add_func(std::move(fn));
        m_func_map[d]        = fid;
        m_func_by_name[name] = fid;

        return fid;
    }

    u32 ensure_global(decl_t* d) {
        auto it = m_global_map.find(d);
        if (it != m_global_map.end())
            return it->second;

        std::string name = d->name != sym_invalid ? std::string(m_interner.view(d->name)) : "__xf_anon_g";
        auto        nit  = m_global_by_name.find(name);
        if (nit != m_global_by_name.end()) {
            u32 gid = nit->second;
            if ((d->storage & sc_extern) == 0 || d->init != nullptr) {
                m_mod.globals[gid].is_declaration = false;
                if (d->type->size > m_mod.globals[gid].byte_size)
                    m_mod.globals[gid].byte_size = d->type->size;
            }
            m_global_map[d] = gid;
            return gid;
        }

        global_t g;
        g.name           = name;
        g.linkage        = (d->storage & sc_static) != 0 ? linkage_t::internal : linkage_t::external;
        g.is_const       = d->type != nullptr && d->type->is_const();
        g.is_declaration = (d->storage & sc_extern) != 0 && d->init == nullptr;
        g.byte_size      = d->type != nullptr ? std::max<u64>(1u, d->type->size) : 8u;
        g.align          = d->align_override > 0
                               ? d->align_override
                               : (d->type != nullptr ? std::max<u32>(1u, d->type->align) : 8u);

        u32 gid                = m_mod.add_global(std::move(g));
        m_global_map[d]        = gid;
        m_global_by_name[name] = gid;

        return gid;
    }

    u32 intern_string_global(sym_id_t sym) {
        auto it = m_str_globals.find(sym);
        if (it != m_str_globals.end())
            return it->second;

        std::vector<u8> bytes = decode_c_string(m_interner.view(sym));

        global_t g;
        g.name         = ".xf.str." + std::to_string(m_str_counter++);
        g.linkage      = linkage_t::internal;
        g.is_const     = true;
        g.unnamed_addr = true;
        g.align        = 1u;
        g.byte_size    = bytes.size();
        g.init_bytes   = std::move(bytes);

        u32 gid            = m_mod.add_global(std::move(g));
        m_str_globals[sym] = gid;

        return gid;
    }

    // Evaluate a constant integer expression (for global initializers).
    bool eval_const_scalar(const expr_t* e, u64& out_u64, double& out_f64, bool& is_fp) {
        is_fp   = false;
        out_u64 = 0u;
        out_f64 = 0.0;
        if (e == nullptr)
            return false;

        if (e->kind == expr_kind_t::float_lit) {
            is_fp   = true;
            out_f64 = e->fval;
            return true;
        }

        if (e->kind == expr_kind_t::int_lit || e->kind == expr_kind_t::char_lit
            || e->kind == expr_kind_t::offsetof_ex) {
            out_u64 = e->uval;
            return true;
        }

        if (e->kind == expr_kind_t::decl_ref && e->ref.decl != nullptr
            && e->ref.decl->kind == decl_kind_t::enum_const_decl) {
            out_u64 = static_cast<u64>(e->ref.decl->enum_value);
            return true;
        }

        if (e->kind == expr_kind_t::sizeof_type || e->kind == expr_kind_t::sizeof_expr) {
            out_u64 = e->cast.target != nullptr ? e->cast.target->size : 0u;
            return true;
        }

        if (e->kind == expr_kind_t::alignof_type) {
            out_u64 = e->cast.target != nullptr ? e->cast.target->align : 1u;
            return true;
        }

        if (e->kind == expr_kind_t::unary) {
            u64    sub_u = 0;
            double sub_f = 0.0;
            bool   sub_p = false;
            if (!eval_const_scalar(e->unary.operand, sub_u, sub_f, sub_p))
                return false;

            auto op = static_cast<unary_op_t>(e->op);
            if (sub_p) {
                is_fp   = true;
                out_f64 = (op == unary_op_t::minus) ? -sub_f : sub_f;
                return true;
            }
            if (op == unary_op_t::minus)        out_u64 = static_cast<u64>(-static_cast<i64>(sub_u));
            else if (op == unary_op_t::plus)    out_u64 = sub_u;
            else if (op == unary_op_t::bit_not) out_u64 = ~sub_u;
            else if (op == unary_op_t::log_not) out_u64 = (sub_u == 0) ? 1u : 0u;
            else return false;
            return true;
        }

        if (e->kind == expr_kind_t::cast) {
            u64    sub_u = 0;
            double sub_f = 0.0;
            bool   sub_p = false;
            if (!eval_const_scalar(e->cast.operand, sub_u, sub_f, sub_p))
                return false;

            if (e->type != nullptr && e->type->is_floating()) {
                is_fp   = true;
                out_f64 = sub_p ? sub_f : (type_is_signed(e->cast.operand->type)
                                               ? static_cast<double>(static_cast<i64>(sub_u))
                                               : static_cast<double>(sub_u));
                return true;
            }
            out_u64 = sub_p ? static_cast<u64>(static_cast<i64>(sub_f)) : sub_u;
            return true;
        }

        if (e->kind == expr_kind_t::binary) {
            u64    lu = 0, ru = 0;
            double lf = 0.0, rf = 0.0;
            bool   lp = false, rp = false;
            if (!eval_const_scalar(e->binary.lhs, lu, lf, lp)
                || !eval_const_scalar(e->binary.rhs, ru, rf, rp)) {
                return false;
            }
            auto op = static_cast<binary_op_t>(e->op);
            if (lp || rp) {
                double a = lp ? lf : static_cast<double>(static_cast<i64>(lu));
                double b = rp ? rf : static_cast<double>(static_cast<i64>(ru));
                is_fp    = true;
                if (op == binary_op_t::add)      out_f64 = a + b;
                else if (op == binary_op_t::sub) out_f64 = a - b;
                else if (op == binary_op_t::mul) out_f64 = a * b;
                else if (op == binary_op_t::div) out_f64 = a / b;
                else return false;
                return true;
            }
            if (op == binary_op_t::add)          out_u64 = lu + ru;
            else if (op == binary_op_t::sub)     out_u64 = lu - ru;
            else if (op == binary_op_t::mul)     out_u64 = lu * ru;
            else if (op == binary_op_t::div && ru != 0) out_u64 = static_cast<u64>(static_cast<i64>(lu) / static_cast<i64>(ru));
            else if (op == binary_op_t::mod && ru != 0) out_u64 = static_cast<u64>(static_cast<i64>(lu) % static_cast<i64>(ru));
            else if (op == binary_op_t::shl)     out_u64 = lu << (ru & 63u);
            else if (op == binary_op_t::shr)     out_u64 = lu >> (ru & 63u);
            else if (op == binary_op_t::bit_and) out_u64 = lu & ru;
            else if (op == binary_op_t::bit_or)  out_u64 = lu | ru;
            else if (op == binary_op_t::bit_xor) out_u64 = lu ^ ru;
            else if (op == binary_op_t::eq)      out_u64 = lu == ru ? 1u : 0u;
            else if (op == binary_op_t::ne)      out_u64 = lu != ru ? 1u : 0u;
            else return false;
            return true;
        }

        if (e->kind == expr_kind_t::ternary) {
            u64    cu = 0;
            double cf = 0.0;
            bool   cp = false;
            if (!eval_const_scalar(e->ternary.cond, cu, cf, cp))
                return false;
            bool truth = cp ? (cf != 0.0) : (cu != 0u);
            return eval_const_scalar(truth ? e->ternary.then_ex : e->ternary.else_ex, out_u64, out_f64, is_fp);
        }

        return false;
    }

    // Evaluate a constant address expression (for global relocations).
    bool eval_const_reloc(const expr_t* e, bool& is_func, u32& target_id, i64& addend) {
        if (e == nullptr)
            return false;

        if (e->kind == expr_kind_t::cast)
            return eval_const_reloc(e->cast.operand, is_func, target_id, addend);

        if (e->kind == expr_kind_t::str_lit) {
            is_func   = false;
            target_id = intern_string_global(e->str_lit.sym);
            addend    = 0;
            return true;
        }

        if (e->kind == expr_kind_t::decl_ref && e->ref.decl != nullptr) {
            if (e->ref.decl->kind == decl_kind_t::func_decl) {
                is_func   = true;
                target_id = ensure_func(e->ref.decl);
                addend    = 0;
                return true;
            }
            if (e->ref.decl->kind == decl_kind_t::var_decl && e->ref.decl->type->is_array()) {
                is_func   = false;
                target_id = ensure_global(e->ref.decl);
                addend    = 0;
                return true;
            }
        }

        if (e->kind == expr_kind_t::unary && static_cast<unary_op_t>(e->op) == unary_op_t::addr_of) {
            const expr_t* op = e->unary.operand;
            if (op->kind == expr_kind_t::decl_ref && op->ref.decl != nullptr) {
                if (op->ref.decl->kind == decl_kind_t::func_decl) {
                    is_func   = true;
                    target_id = ensure_func(op->ref.decl);
                    addend    = 0;
                    return true;
                }
                if (op->ref.decl->kind == decl_kind_t::var_decl) {
                    is_func   = false;
                    target_id = ensure_global(op->ref.decl);
                    addend    = 0;
                    return true;
                }
            }
            if (op->kind == expr_kind_t::member) {
                expr_t fake_addr{};
                fake_addr.kind          = expr_kind_t::unary;
                fake_addr.op            = static_cast<u8>(unary_op_t::addr_of);
                fake_addr.unary.operand = op->member.base;
                if (eval_const_reloc(&fake_addr, is_func, target_id, addend)) {
                    addend += static_cast<i64>(op->member.byte_offset);
                    return true;
                }
            }
            if (op->kind == expr_kind_t::subscript) {
                u64    idx = 0;
                double f   = 0.0;
                bool   fp  = false;
                if (eval_const_reloc(op->binary.lhs, is_func, target_id, addend)
                    && eval_const_scalar(op->binary.rhs, idx, f, fp) && !fp) {
                    addend += static_cast<i64>(idx * op->type->size);
                    return true;
                }
            }
        }

        if (e->kind == expr_kind_t::binary) {
            auto   op = static_cast<binary_op_t>(e->op);
            u64    off = 0;
            double f   = 0.0;
            bool   fp  = false;
            if ((op == binary_op_t::add || op == binary_op_t::sub)
                && eval_const_reloc(e->binary.lhs, is_func, target_id, addend)
                && eval_const_scalar(e->binary.rhs, off, f, fp) && !fp) {
                u64 stride = (e->binary.lhs->type != nullptr && e->binary.lhs->type->is_pointer()
                              && e->binary.lhs->type->pointee->size > 0)
                                 ? e->binary.lhs->type->pointee->size
                                 : 1u;
                addend += (op == binary_op_t::add ? 1 : -1) * static_cast<i64>(off * stride);
                return true;
            }
        }

        return false;
    }

    void write_const_at(global_t& g, u64 off, type_t* ty, const expr_t* init) {
        if (ty == nullptr || init == nullptr)
            return;

        if (g.init_bytes.size() < g.byte_size)
            g.init_bytes.resize(static_cast<std::size_t>(g.byte_size), 0u);

        if (init->kind == expr_kind_t::str_lit && ty->is_array()) {
            std::vector<u8> sbytes = decode_c_string(m_interner.view(init->str_lit.sym));
            std::size_t     n      = std::min<std::size_t>(sbytes.size(), static_cast<std::size_t>(ty->size));
            if (off + n <= g.init_bytes.size())
                std::memcpy(g.init_bytes.data() + off, sbytes.data(), n);
            return;
        }

        if (init->kind == expr_kind_t::init_list || init->kind == expr_kind_t::compound_lit) {
            u32 count = init->aux;
            if (ty->is_array()) {
                u64 elem_sz = ty->arr.elem->size;
                u64 cur_idx = 0u;
                for (u32 i = 0; i < count; ++i) {
                    const expr_t* item = init->init_list.items[i];
                    if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) != 0) {
                        cur_idx = item->designated.index;
                        item    = item->designated.value;
                    }
                    if (cur_idx < ty->arr.count)
                        write_const_at(g, off + cur_idx * elem_sz, ty->arr.elem, item);
                    ++cur_idx;
                }
                return;
            }
            if (ty->is_record() && ty->record != nullptr) {
                record_decl_t* rec = ty->record;
                u32            fi  = 0u;
                for (u32 i = 0; i < count; ++i) {
                    const expr_t* item = init->init_list.items[i];
                    if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) == 0) {
                        field_lookup_t lk = m_tu.types.lookup_field(rec, item->designated.field);
                        if (lk.found()) {
                            write_const_at(g, off + lk.byte_offset, lk.field->type, item->designated.value);
                            for (u32 k = 0; k < rec->field_count; ++k) {
                                if (&rec->fields[k] == lk.field) {
                                    fi = k + 1u;
                                    break;
                                }
                            }
                        }
                        continue;
                    }
                    while (fi < rec->field_count && rec->fields[fi].is_bitfield && rec->fields[fi].name == sym_invalid)
                        ++fi;
                    if (fi >= rec->field_count)
                        break;
                    const field_t& f = rec->fields[fi++];
                    if (f.is_bitfield) {
                        u64    uv = 0;
                        double fv = 0.0;
                        bool   fp = false;
                        if (eval_const_scalar(item, uv, fv, fp) && !fp && off + f.byte_offset + f.type->size <= g.init_bytes.size()) {
                            u64 unit = 0u;
                            std::memcpy(&unit, g.init_bytes.data() + off + f.byte_offset, f.type->size);
                            u64 mask = f.bit_width >= 64u ? ~u64{0} : ((u64{1} << f.bit_width) - 1u);
                            unit     = (unit & ~(mask << f.bit_offset)) | ((uv & mask) << f.bit_offset);
                            std::memcpy(g.init_bytes.data() + off + f.byte_offset, &unit, f.type->size);
                        }
                    } else {
                        write_const_at(g, off + f.byte_offset, f.type, item);
                    }
                    if (rec->is_union)
                        break;
                }
                return;
            }
            if (count > 0)
                write_const_at(g, off, ty, init->init_list.items[0]);
            return;
        }

        // Relocation (pointer to global/function/string).
        if (ty->is_pointer()) {
            bool is_fn = false;
            u32  tid   = invalid_id;
            i64  add   = 0;
            if (eval_const_reloc(init, is_fn, tid, add)) {
                g.relocs.push_back(reloc_t{off, is_fn, tid, add});
                return;
            }
        }

        // Scalar constant bytes.
        u64    uv = 0u;
        double fv = 0.0;
        bool   fp = false;
        if (!eval_const_scalar(init, uv, fv, fp))
            return;

        if (ty->kind == type_kind_t::float_ty) {
            float v = fp ? static_cast<float>(fv) : static_cast<float>(static_cast<i64>(uv));
            if (off + 4u <= g.init_bytes.size())
                std::memcpy(g.init_bytes.data() + off, &v, 4u);
        } else if (ty->is_floating()) {
            double v = fp ? fv : static_cast<double>(static_cast<i64>(uv));
            if (off + 8u <= g.init_bytes.size())
                std::memcpy(g.init_bytes.data() + off, &v, 8u);
        } else {
            u64 v = fp ? static_cast<u64>(static_cast<i64>(fv)) : uv;
            if (ty->is_bool())
                v = (v != 0u) ? 1u : 0u;
            std::size_t n = std::min<std::size_t>(static_cast<std::size_t>(ty->size), 8u);
            if (off + n <= g.init_bytes.size())
                std::memcpy(g.init_bytes.data() + off, &v, n);
        }
    }

    void fill_global_init(global_t& g, type_t* ty, const expr_t* init) {
        g.is_declaration = false;
        g.init_bytes.assign(static_cast<std::size_t>(g.byte_size), 0u);
        write_const_at(g, 0u, ty, init);
    }

    // ------------------------------------------------------------------
    // Per-function IR building helpers
    // ------------------------------------------------------------------

    func_t& cur_fn() noexcept { return m_mod.funcs[m_cur_fn]; }

    bool cur_bb_terminated() const noexcept {
        const block_t& b = m_mod.funcs[m_cur_fn].blocks[m_cur_bb];

        return !b.insts.empty() && is_terminator(m_mod.funcs[m_cur_fn].insts[b.insts.back()].op);
    }

    u32 emit(inst_t ins) {
        return cur_fn().append_inst(m_cur_bb, std::move(ins));
    }

    u32 emit_entry_alloca(u64 size, u32 align) {
        inst_t ins;
        ins.op      = op_t::alloca_op;
        ins.ty      = val_ty_t::ptr;
        ins.imm_u64 = std::max<u64>(1u, size);
        ins.align   = std::max<u32>(1u, align);

        // Insert right at the top of entry block (before any terminator!).
        func_t&  fn  = cur_fn();
        u32      iid = static_cast<u32>(fn.insts.size());
        ins.id       = iid;
        ins.block_id = 0u;
        fn.insts.push_back(std::move(ins));

        auto& eb = fn.blocks[0u].insts;
        if (!eb.empty() && is_terminator(fn.insts[eb.back()].op))
            eb.insert(eb.end() - 1, iid);
        else
            eb.push_back(iid);

        return iid;
    }

    u32 emit_const_int(val_ty_t ty, u64 val) {
        inst_t ins;
        ins.op      = op_t::const_int;
        ins.ty      = ty;
        ins.imm_u64 = val;

        return emit(std::move(ins));
    }

    u32 emit_const_float(val_ty_t ty, double val) {
        inst_t ins;
        ins.op      = op_t::const_float;
        ins.ty      = ty;
        ins.imm_f64 = val;

        return emit(std::move(ins));
    }

    u32 emit_null_ptr() {
        inst_t ins;
        ins.op = op_t::const_null;
        ins.ty = val_ty_t::ptr;

        return emit(std::move(ins));
    }

    u32 emit_unop(op_t op, val_ty_t ty, u32 a) {
        inst_t ins;
        ins.op = op;
        ins.ty = ty;
        ins.ops.push_back(a);

        return emit(std::move(ins));
    }

    u32 emit_binop(op_t op, val_ty_t ty, u32 a, u32 b) {
        inst_t ins;
        ins.op = op;
        ins.ty = ty;
        ins.ops.push_back(a);
        ins.ops.push_back(b);

        return emit(std::move(ins));
    }

    u32 emit_load(val_ty_t ty, u32 addr, u32 align, bool is_vol = false) {
        inst_t ins;
        ins.op    = op_t::load;
        ins.ty    = ty;
        ins.align = std::max<u32>(1u, align);
        ins.flags = is_vol ? 1u : 0u;
        ins.ops.push_back(addr);

        return emit(std::move(ins));
    }

    void emit_store(u32 val, u32 addr, u32 align, bool is_vol = false) {
        inst_t ins;
        ins.op    = op_t::store;
        ins.ty    = val_ty_t::void_ty;
        ins.align = std::max<u32>(1u, align);
        ins.flags = is_vol ? 1u : 0u;
        ins.ops.push_back(val);
        ins.ops.push_back(addr);
        emit(std::move(ins));
    }

    u32 emit_gep_bytes(u32 base_ptr, u32 byte_off_i64) {
        inst_t ins;
        ins.op = op_t::gep_bytes;
        ins.ty = val_ty_t::ptr;
        ins.ops.push_back(base_ptr);
        ins.ops.push_back(byte_off_i64);

        return emit(std::move(ins));
    }

    void emit_memcpy(u32 dst_ptr, u32 src_ptr, u32 len_i64, u32 align) {
        inst_t ins;
        ins.op    = op_t::memcpy_op;
        ins.ty    = val_ty_t::void_ty;
        ins.align = std::max<u32>(1u, align);
        ins.ops.push_back(dst_ptr);
        ins.ops.push_back(src_ptr);
        ins.ops.push_back(len_i64);
        emit(std::move(ins));
    }

    void emit_memset(u32 dst_ptr, u32 byte_val_i8, u32 len_i64, u32 align) {
        inst_t ins;
        ins.op    = op_t::memset_op;
        ins.ty    = val_ty_t::void_ty;
        ins.align = std::max<u32>(1u, align);
        ins.ops.push_back(dst_ptr);
        ins.ops.push_back(byte_val_i8);
        ins.ops.push_back(len_i64);
        emit(std::move(ins));
    }

    void emit_br(u32 target_bb) {
        if (cur_bb_terminated())
            return;

        inst_t ins;
        ins.op      = op_t::br;
        ins.ty      = val_ty_t::void_ty;
        ins.bb_true = target_bb;
        emit(std::move(ins));
    }

    void emit_cond_br(u32 cond_i1, u32 true_bb, u32 false_bb) {
        if (cur_bb_terminated())
            return;

        inst_t ins;
        ins.op       = op_t::cond_br;
        ins.ty       = val_ty_t::void_ty;
        ins.bb_true  = true_bb;
        ins.bb_false = false_bb;
        ins.ops.push_back(cond_i1);
        emit(std::move(ins));
    }

    // Cast SSA value `val` of C type `from_ty` into C type `to_ty`.
    u32 emit_cast(u32 val, const type_t* from_ty, const type_t* to_ty) {
        if (to_ty == nullptr || to_ty->is_void())
            return val;

        val_ty_t src_vt = cur_fn().insts[val].ty;
        val_ty_t dst_vt = lower_scalar_type(to_ty);

        if (to_ty->is_bool()) {
            u32 cond = emit_to_bool(val, from_ty);
            return emit_unop(op_t::zext, val_ty_t::i8, cond);
        }

        if (src_vt == dst_vt)
            return val;

        if (is_int_ty(src_vt) && is_int_ty(dst_vt)) {
            u32 sb = int_bits(src_vt);
            u32 db = int_bits(dst_vt);
            if (db < sb)
                return emit_unop(op_t::trunc, dst_vt, val);
            bool sgn = type_is_signed(from_ty);
            return emit_unop(sgn ? op_t::sext : op_t::zext, dst_vt, val);
        }

        if (is_float_ty(src_vt) && is_float_ty(dst_vt)) {
            return emit_unop(dst_vt == val_ty_t::f32 ? op_t::fptrunc : op_t::fpext, dst_vt, val);
        }

        if (is_int_ty(src_vt) && is_float_ty(dst_vt)) {
            bool sgn = type_is_signed(from_ty);
            return emit_unop(sgn ? op_t::sitofp : op_t::uitofp, dst_vt, val);
        }

        if (is_float_ty(src_vt) && is_int_ty(dst_vt)) {
            bool sgn = type_is_signed(to_ty);
            return emit_unop(sgn ? op_t::fptosi : op_t::fptoui, dst_vt, val);
        }

        if (src_vt == val_ty_t::ptr && is_int_ty(dst_vt)) {
            u32 as_i64 = emit_unop(op_t::ptrtoint, val_ty_t::i64, val);
            if (dst_vt == val_ty_t::i64)
                return as_i64;
            return emit_unop(op_t::trunc, dst_vt, as_i64);
        }

        if (is_int_ty(src_vt) && dst_vt == val_ty_t::ptr) {
            u32 as_i64 = val;
            if (src_vt != val_ty_t::i64)
                as_i64 = emit_unop(type_is_signed(from_ty) ? op_t::sext : op_t::zext, val_ty_t::i64, val);
            return emit_unop(op_t::inttoptr, val_ty_t::ptr, as_i64);
        }

        return val;
    }

    // Convert any scalar SSA value into an `i1` boolean.
    u32 emit_to_bool(u32 val, const type_t* ty) {
        val_ty_t vt = cur_fn().insts[val].ty;
        if (vt == val_ty_t::i1)
            return val;

        if (vt == val_ty_t::ptr)
            return emit_binop(op_t::icmp_ne, val_ty_t::i1, val, emit_null_ptr());

        if (is_float_ty(vt))
            return emit_binop(op_t::fcmp_one, val_ty_t::i1, val, emit_const_float(vt, 0.0));

        (void)ty;

        return emit_binop(op_t::icmp_ne, val_ty_t::i1, val, emit_const_int(vt, 0u));
    }

    u32 load_lval(const lval_t& lv) {
        if (lv.type == nullptr)
            return emit_const_int(val_ty_t::i32, 0u);

        // Arrays and functions decay to pointers.
        if (lv.type->is_array() || lv.type->is_func() || lv.type->is_record()
            || lv.type->kind == type_kind_t::va_list_ty) {
            return lv.addr;
        }

        if (lv.bitfield != nullptr) {
            const field_t* f      = lv.bitfield;
            val_ty_t       unit_t = int_ty_for_size(f->type->size);
            u32            raw    = emit_load(unit_t, lv.addr, f->type->align, lv.type->is_volatile());
            u32            u64v   = (unit_t == val_ty_t::i64)
                                        ? raw
                                        : emit_unop(op_t::zext, val_ty_t::i64, raw);
            u32            shl_c  = emit_const_int(val_ty_t::i64, 64u - f->bit_offset - f->bit_width);
            u32            shr_c  = emit_const_int(val_ty_t::i64, 64u - f->bit_width);
            u32            hi     = emit_binop(op_t::shl, val_ty_t::i64, u64v, shl_c);
            u32            ext    = emit_binop(type_is_signed(f->type) ? op_t::ashr : op_t::lshr,
                                               val_ty_t::i64, hi, shr_c);
            val_ty_t       dst_t  = lower_scalar_type(f->type);
            if (dst_t == val_ty_t::i64)
                return ext;
            return emit_unop(op_t::trunc, dst_t, ext);
        }

        return emit_load(lower_scalar_type(lv.type), lv.addr, lv.type->align, lv.type->is_volatile());
    }

    u32 store_lval(const lval_t& lv, u32 val, const type_t* val_ty) {
        if (lv.type->is_record() || lv.type->kind == type_kind_t::va_list_ty) {
            emit_memcpy(lv.addr, val, emit_const_int(val_ty_t::i64, lv.type->size), lv.type->align);
            return lv.addr;
        }

        if (lv.bitfield != nullptr) {
            const field_t* f      = lv.bitfield;
            val_ty_t       unit_t = int_ty_for_size(f->type->size);
            u32            casted = emit_cast(val, val_ty, f->type);
            u32            v64    = (cur_fn().insts[casted].ty == val_ty_t::i64)
                                        ? casted
                                        : emit_unop(op_t::zext, val_ty_t::i64, casted);
            u64            mask   = f->bit_width >= 64u ? ~u64{0} : ((u64{1} << f->bit_width) - 1u);
            u32            masked = emit_binop(op_t::and_op, val_ty_t::i64, v64,
                                               emit_const_int(val_ty_t::i64, mask));
            u32            shf    = emit_binop(op_t::shl, val_ty_t::i64, masked,
                                               emit_const_int(val_ty_t::i64, f->bit_offset));

            u32 old_u = emit_load(unit_t, lv.addr, f->type->align, lv.type->is_volatile());
            u32 old64 = (unit_t == val_ty_t::i64)
                            ? old_u
                            : emit_unop(op_t::zext, val_ty_t::i64, old_u);
            u32 clr   = emit_binop(op_t::and_op, val_ty_t::i64, old64,
                                   emit_const_int(val_ty_t::i64, ~(mask << f->bit_offset)));
            u32 comb  = emit_binop(op_t::or_op, val_ty_t::i64, clr, shf);
            u32 out_u = (unit_t == val_ty_t::i64) ? comb : emit_unop(op_t::trunc, unit_t, comb);
            emit_store(out_u, lv.addr, f->type->align, lv.type->is_volatile());
            return casted;
        }

        u32 casted = emit_cast(val, val_ty, lv.type);
        emit_store(casted, lv.addr, lv.type->align, lv.type->is_volatile());

        return casted;
    }

    lval_t lower_lval(const expr_t* e) {
        if (e == nullptr)
            return {};

        switch (e->kind) {
        case expr_kind_t::decl_ref: {
            decl_t* d = e->ref.decl;
            if (d == nullptr)
                return {};

            if (d->kind == decl_kind_t::func_decl) {
                inst_t ins;
                ins.op        = op_t::func_addr;
                ins.ty        = val_ty_t::ptr;
                ins.target_id = ensure_func(d);
                return lval_t{emit(std::move(ins)), d->type, nullptr, true};
            }

            auto lit = m_local_slots.find(d);
            if (lit != m_local_slots.end())
                return lval_t{lit->second, d->type, nullptr, false};

            inst_t ins;
            ins.op        = op_t::global_addr;
            ins.ty        = val_ty_t::ptr;
            ins.target_id = ensure_global(d);
            return lval_t{emit(std::move(ins)), d->type, nullptr, true};
        }

        case expr_kind_t::str_lit: {
            inst_t ins;
            ins.op        = op_t::global_addr;
            ins.ty        = val_ty_t::ptr;
            ins.target_id = intern_string_global(e->str_lit.sym);
            return lval_t{emit(std::move(ins)), e->type, nullptr, true};
        }

        case expr_kind_t::unary:
            if (static_cast<unary_op_t>(e->op) == unary_op_t::deref) {
                u32 p = lower_expr(e->unary.operand);
                return lval_t{p, e->type, nullptr, false};
            }
            break;

        case expr_kind_t::subscript: {
            const expr_t* lhs = e->binary.lhs;
            const expr_t* rhs = e->binary.rhs;
            bool          lhs_ptr = lhs->type->is_pointer() || lhs->type->is_array();
            const expr_t* ptr_e   = lhs_ptr ? lhs : rhs;
            const expr_t* idx_e   = lhs_ptr ? rhs : lhs;

            u32 base_p = lower_expr(ptr_e);
            u32 idx_v  = lower_expr(idx_e);
            u32 idx64  = emit_cast(idx_v, idx_e->type, m_tu.types.long_ty());
            u32 byte_o = emit_binop(op_t::mul, val_ty_t::i64, idx64,
                                    emit_const_int(val_ty_t::i64, std::max<u64>(1u, e->type->size)));
            u32 elem_p = emit_gep_bytes(base_p, byte_o);
            return lval_t{elem_p, e->type, nullptr, false};
        }

        case expr_kind_t::member: {
            bool is_arrow = (e->flags & ef_arrow) != 0;
            u32  base_p   = is_arrow ? lower_expr(e->member.base) : lower_lval(e->member.base).addr;
            u32  addr     = (e->member.byte_offset == 0u)
                                ? base_p
                                : emit_gep_bytes(base_p, emit_const_int(val_ty_t::i64, e->member.byte_offset));
            const field_t* bf = (e->member.field != nullptr && e->member.field->is_bitfield)
                                    ? e->member.field
                                    : nullptr;
            return lval_t{addr, e->type, bf, false};
        }

        case expr_kind_t::compound_lit: {
            u32 slot = emit_entry_alloca(e->type->size, e->type->align);
            lower_local_init(slot, e->type, e);
            return lval_t{slot, e->type, nullptr, false};
        }

        default:
            break;
        }

        // Fallback: materialize rvalue struct into a temp slot.
        u32 v = lower_expr(e);
        if (e->type != nullptr && e->type->is_record())
            return lval_t{v, e->type, nullptr, false};

        u32 slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), e->type->align);
        emit_store(v, slot, e->type->align);

        return lval_t{slot, e->type, nullptr, false};
    }

    void lower_local_init(u32 dst_ptr, type_t* ty, const expr_t* init) {
        if (ty == nullptr || init == nullptr)
            return;

        if (init->kind == expr_kind_t::str_lit && ty->is_array()) {
            std::vector<u8> bytes = decode_c_string(m_interner.view(init->str_lit.sym));
            u32             sg    = intern_string_global(init->str_lit.sym);
            inst_t          ga;
            ga.op        = op_t::global_addr;
            ga.ty        = val_ty_t::ptr;
            ga.target_id = sg;
            u32 src_p    = emit(std::move(ga));
            u64 copy_n   = std::min<u64>(bytes.size(), ty->size);

            if (copy_n < ty->size)
                emit_memset(dst_ptr, emit_const_int(val_ty_t::i8, 0u),
                            emit_const_int(val_ty_t::i64, ty->size), ty->align);
            emit_memcpy(dst_ptr, src_p, emit_const_int(val_ty_t::i64, copy_n), ty->align);
            return;
        }

        if (init->kind == expr_kind_t::init_list || init->kind == expr_kind_t::compound_lit) {
            // Zero-initialize entire aggregate first (ISO C guarantees unspecified members are 0).
            emit_memset(dst_ptr, emit_const_int(val_ty_t::i8, 0u),
                        emit_const_int(val_ty_t::i64, std::max<u64>(1u, ty->size)), ty->align);

            u32 count = init->aux;
            if (ty->is_array()) {
                u64 elem_sz = ty->arr.elem->size;
                u64 cur_idx = 0u;
                for (u32 i = 0; i < count; ++i) {
                    const expr_t* item = init->init_list.items[i];
                    if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) != 0) {
                        cur_idx = item->designated.index;
                        item    = item->designated.value;
                    }
                    u32 ep = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, cur_idx * elem_sz));
                    lower_local_init(ep, ty->arr.elem, item);
                    ++cur_idx;
                }
                return;
            }

            if (ty->is_record() && ty->record != nullptr) {
                record_decl_t* rec = ty->record;
                u32            fi  = 0u;
                for (u32 i = 0; i < count; ++i) {
                    const expr_t* item = init->init_list.items[i];
                    if (item->kind == expr_kind_t::designated_init && (item->flags & ef_idx_des) == 0) {
                        field_lookup_t lk = m_tu.types.lookup_field(rec, item->designated.field);
                        if (lk.found()) {
                            u32 fp = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, lk.byte_offset));
                            if (lk.field->is_bitfield) {
                                u32 v = lower_expr(item->designated.value);
                                store_lval(lval_t{fp, lk.field->type, lk.field, false}, v, item->designated.value->type);
                            } else {
                                lower_local_init(fp, lk.field->type, item->designated.value);
                            }
                            for (u32 k = 0; k < rec->field_count; ++k) {
                                if (&rec->fields[k] == lk.field) {
                                    fi = k + 1u;
                                    break;
                                }
                            }
                        }
                        continue;
                    }
                    while (fi < rec->field_count && rec->fields[fi].is_bitfield && rec->fields[fi].name == sym_invalid)
                        ++fi;
                    if (fi >= rec->field_count)
                        break;
                    const field_t& f  = rec->fields[fi++];
                    u32            fp = emit_gep_bytes(dst_ptr, emit_const_int(val_ty_t::i64, f.byte_offset));
                    if (f.is_bitfield) {
                        u32 v = lower_expr(item);
                        store_lval(lval_t{fp, f.type, &f, false}, v, item->type);
                    } else {
                        lower_local_init(fp, f.type, item);
                    }
                    if (rec->is_union)
                        break;
                }
                return;
            }

            if (count > 0)
                lower_local_init(dst_ptr, ty, init->init_list.items[0]);
            return;
        }

        u32 v = lower_expr(init);
        store_lval(lval_t{dst_ptr, ty, nullptr, false}, v, init->type);
    }

    u32 lower_builtin_call(std::string_view name, const expr_t* e) {
        u32      argc = e->aux;
        expr_t** args = e->call.args;

        if ((name == "__builtin_va_start" || name == "__builtin_c23_va_start") && argc >= 1u) {
            u32    ap = lower_lval(args[0]).addr;
            inst_t ins;
            ins.op = op_t::va_start;
            ins.ty = val_ty_t::void_ty;
            ins.ops.push_back(ap);
            emit(std::move(ins));
            return emit_const_int(val_ty_t::i32, 0u);
        }

        if (name == "__builtin_va_end" && argc >= 1u) {
            u32    ap = lower_lval(args[0]).addr;
            inst_t ins;
            ins.op = op_t::va_end;
            ins.ty = val_ty_t::void_ty;
            ins.ops.push_back(ap);
            emit(std::move(ins));
            return emit_const_int(val_ty_t::i32, 0u);
        }

        if (name == "__builtin_va_copy" && argc >= 2u) {
            u32    dst = lower_lval(args[0]).addr;
            u32    src = lower_lval(args[1]).addr;
            inst_t ins;
            ins.op = op_t::va_copy;
            ins.ty = val_ty_t::void_ty;
            ins.ops.push_back(dst);
            ins.ops.push_back(src);
            emit(std::move(ins));
            return emit_const_int(val_ty_t::i32, 0u);
        }

        if (name == "__builtin_expect" && argc >= 1u)
            return emit_cast(lower_expr(args[0]), args[0]->type, m_tu.types.long_ty());

        if (name == "__builtin_unreachable") {
            inst_t ins;
            ins.op = op_t::unreachable;
            ins.ty = val_ty_t::void_ty;
            emit(std::move(ins));
            m_cur_bb = cur_fn().add_block("after_unreach");
            return emit_const_int(val_ty_t::i32, 0u);
        }

        if (name == "__builtin_trap") {
            inst_t ins;
            ins.op = op_t::trap;
            ins.ty = val_ty_t::void_ty;
            emit(std::move(ins));
            return emit_const_int(val_ty_t::i32, 0u);
        }

        if (name == "__builtin_memcpy" && argc >= 3u) {
            u32 dst = lower_expr(args[0]);
            u32 src = lower_expr(args[1]);
            u32 len = emit_cast(lower_expr(args[2]), args[2]->type, m_tu.types.ulong_ty());
            emit_memcpy(dst, src, len, 1u);
            return dst;
        }

        if (name == "__builtin_memset" && argc >= 3u) {
            u32 dst = lower_expr(args[0]);
            u32 val = emit_cast(lower_expr(args[1]), args[1]->type, m_tu.types.uchar_ty());
            u32 len = emit_cast(lower_expr(args[2]), args[2]->type, m_tu.types.ulong_ty());
            emit_memset(dst, val, len, 1u);
            return dst;
        }

        return invalid_id;
    }

    u32 lower_call(const expr_t* e) {
        const expr_t* callee = e->call.callee;

        // Intercept compiler builtins before normal call lowering.
        if (callee->kind == expr_kind_t::decl_ref && callee->ref.decl != nullptr
            && callee->ref.decl->name != sym_invalid) {
            std::string_view cname = m_interner.view(callee->ref.decl->name);
            if (cname.starts_with("__builtin_")) {
                u32 res = lower_builtin_call(cname, e);
                if (res != invalid_id)
                    return res;
            }
        }

        type_t* fn_ty = callee->type->is_func() ? callee->type : callee->type->pointee;
        abi_sig_t sig = classify_func_sig(fn_ty, m_mod.target, m_tu.types.char_is_signed());
        u32       sid = m_mod.add_sig(sig);

        inst_t call_ins;
        call_ins.op     = op_t::call;
        call_ins.sig_id = sid;

        if (callee->kind == expr_kind_t::decl_ref && callee->ref.decl != nullptr
            && callee->ref.decl->kind == decl_kind_t::func_decl) {
            call_ins.target_id = ensure_func(callee->ref.decl);
        } else {
            call_ins.target_id = invalid_id;
            call_ins.ops.push_back(lower_expr(callee));
        }

        // If returning aggregate (sret OR coerce), allocate caller temp slot and pass as first arg.
        u32 ret_slot = invalid_id;
        if (sig.ret.kind == abi_kind_t::sret || sig.ret.kind == abi_kind_t::coerce) {
            ret_slot    = emit_entry_alloca(sig.ret.size, sig.ret.align);
            call_ins.ty = val_ty_t::void_ty;
            call_ins.ops.push_back(ret_slot);
        } else if (sig.ret.kind == abi_kind_t::direct) {
            call_ins.ty = sig.ret.direct_ty;
        } else {
            call_ins.ty = val_ty_t::void_ty;
        }

        u32 argc = e->aux;
        for (u32 i = 0; i < argc; ++i) {
            const expr_t* arg = e->call.args[i];
            if (i < sig.params.size()) {
                const abi_arg_t& pa  = sig.params[i];
                type_t*          pty = fn_ty->fn.params[i];
                if (pa.kind == abi_kind_t::direct) {
                    u32 v = lower_expr(arg);
                    call_ins.ops.push_back(emit_cast(v, arg->type, pty));
                } else if (pa.kind == abi_kind_t::coerce || pa.kind == abi_kind_t::byval
                           || pa.kind == abi_kind_t::indirect) {
                    u32 src_p = lower_expr(arg);
                    if (pa.kind == abi_kind_t::indirect || pa.kind == abi_kind_t::byval) {
                        // Caller owns copy for AAPCS64 indirect / SysV byval.
                        u32 tmp = emit_entry_alloca(pa.size, pa.align);
                        emit_memcpy(tmp, src_p, emit_const_int(val_ty_t::i64, pa.size), pa.align);
                        call_ins.ops.push_back(tmp);
                    } else {
                        call_ins.ops.push_back(src_p);
                    }
                }
            } else {
                // Variadic / K&R default argument promotions: < int -> int, float -> double.
                u32     v   = lower_expr(arg);
                type_t* aty = m_tu.types.decay(arg->type);
                if (aty->is_integer() && aty->integer_rank() < m_tu.types.int_ty()->integer_rank()) {
                    v = emit_cast(v, aty, m_tu.types.int_ty());
                } else if (aty->kind == type_kind_t::float_ty) {
                    v = emit_cast(v, aty, m_tu.types.double_ty());
                }
                call_ins.ops.push_back(v);
            }
        }

        u32 res = emit(std::move(call_ins));

        return ret_slot != invalid_id ? ret_slot : res;
    }

    u32 lower_expr(const expr_t* e) {
        if (e == nullptr)
            return emit_const_int(val_ty_t::i32, 0u);

        switch (e->kind) {
        case expr_kind_t::int_lit:
        case expr_kind_t::char_lit:
        case expr_kind_t::offsetof_ex:
            if (e->type != nullptr && e->type->is_pointer())
                return e->uval == 0u ? emit_null_ptr()
                                     : emit_unop(op_t::inttoptr, val_ty_t::ptr,
                                                 emit_const_int(val_ty_t::i64, e->uval));
            return emit_const_int(lower_scalar_type(e->type), e->uval);

        case expr_kind_t::float_lit:
            return emit_const_float(lower_scalar_type(e->type), e->fval);

        case expr_kind_t::str_lit:
            return lower_lval(e).addr;

        case expr_kind_t::decl_ref:
            if (e->ref.decl != nullptr && e->ref.decl->kind == decl_kind_t::enum_const_decl)
                return emit_const_int(val_ty_t::i32, static_cast<u64>(e->ref.decl->enum_value));
            return load_lval(lower_lval(e));

        case expr_kind_t::sizeof_type:
        case expr_kind_t::sizeof_expr:
            return emit_const_int(val_ty_t::i64, e->cast.target != nullptr ? e->cast.target->size : 0u);

        case expr_kind_t::alignof_type:
            return emit_const_int(val_ty_t::i64, e->cast.target != nullptr ? e->cast.target->align : 1u);

        case expr_kind_t::subscript:
        case expr_kind_t::member:
        case expr_kind_t::compound_lit:
            return load_lval(lower_lval(e));

        case expr_kind_t::cast: {
            u32 v = lower_expr(e->cast.operand);
            return emit_cast(v, e->cast.operand->type, e->type);
        }

        case expr_kind_t::va_arg: {
            u32    ap = lower_lval(e->cast.operand).addr;
            inst_t ins;
            ins.op = op_t::va_arg;
            ins.ty = lower_scalar_type(e->type);
            ins.ops.push_back(ap);
            return emit(std::move(ins));
        }

        case expr_kind_t::call:
            return lower_call(e);

        case expr_kind_t::stmt_expr: {
            stmt_t* body = e->stmt_ex.body;
            if (body == nullptr || body->count == 0u)
                return emit_const_int(val_ty_t::i32, 0u);

            for (u32 i = 0; i + 1u < body->count; ++i)
                lower_stmt(body->items[i]);

            stmt_t* last = body->items[body->count - 1u];
            if (last->kind == stmt_kind_t::expr_st)
                return lower_expr(last->expr);
            lower_stmt(last);
            return emit_const_int(val_ty_t::i32, 0u);
        }

        case expr_kind_t::unary: {
            auto op = static_cast<unary_op_t>(e->op);
            if (op == unary_op_t::addr_of)
                return lower_lval(e->unary.operand).addr;
            if (op == unary_op_t::deref)
                return load_lval(lower_lval(e));

            if (op == unary_op_t::pre_inc || op == unary_op_t::pre_dec
                || op == unary_op_t::post_inc || op == unary_op_t::post_dec) {
                lval_t lv   = lower_lval(e->unary.operand);
                u32    oldv = load_lval(lv);
                bool   inc  = (op == unary_op_t::pre_inc || op == unary_op_t::post_inc);
                u32    newv = invalid_id;

                if (lv.type->is_pointer()) {
                    i64 stride = static_cast<i64>(std::max<u64>(1u, lv.type->pointee->size));
                    newv       = emit_gep_bytes(oldv, emit_const_int(val_ty_t::i64,
                                                                     static_cast<u64>(inc ? stride : -stride)));
                } else if (lv.type->is_floating()) {
                    val_ty_t vt = lower_scalar_type(lv.type);
                    newv        = emit_binop(inc ? op_t::fadd : op_t::fsub, vt, oldv, emit_const_float(vt, 1.0));
                } else {
                    val_ty_t vt = lower_scalar_type(lv.type);
                    newv        = emit_binop(inc ? op_t::add : op_t::sub, vt, oldv, emit_const_int(vt, 1u));
                }

                u32 stored = store_lval(lv, newv, lv.type);
                return (op == unary_op_t::pre_inc || op == unary_op_t::pre_dec) ? stored : oldv;
            }

            u32 v = lower_expr(e->unary.operand);
            if (op == unary_op_t::plus)
                return emit_cast(v, e->unary.operand->type, e->type);

            if (op == unary_op_t::minus) {
                u32      cv = emit_cast(v, e->unary.operand->type, e->type);
                val_ty_t vt = lower_scalar_type(e->type);
                if (is_float_ty(vt))
                    return emit_unop(op_t::fneg, vt, cv);
                return emit_binop(op_t::sub, vt, emit_const_int(vt, 0u), cv);
            }

            if (op == unary_op_t::bit_not) {
                u32      cv = emit_cast(v, e->unary.operand->type, e->type);
                val_ty_t vt = lower_scalar_type(e->type);
                return emit_binop(op_t::xor_op, vt, cv, emit_const_int(vt, ~u64{0}));
            }

            if (op == unary_op_t::log_not) {
                u32 b  = emit_to_bool(v, e->unary.operand->type);
                u32 nb = emit_binop(op_t::xor_op, val_ty_t::i1, b, emit_const_int(val_ty_t::i1, 1u));
                return emit_unop(op_t::zext, val_ty_t::i32, nb);
            }
            return v;
        }

        case expr_kind_t::assign: {
            auto   aop = static_cast<assign_op_t>(e->op);
            lval_t lv  = lower_lval(e->binary.lhs);

            if (aop == assign_op_t::simple) {
                u32 rv = lower_expr(e->binary.rhs);
                return store_lval(lv, rv, e->binary.rhs->type);
            }

            u32 oldv = load_lval(lv);
            u32 rv   = lower_expr(e->binary.rhs);

            if (lv.type->is_pointer()) {
                u32 idx64  = emit_cast(rv, e->binary.rhs->type, m_tu.types.long_ty());
                u32 stride = emit_const_int(val_ty_t::i64, std::max<u64>(1u, lv.type->pointee->size));
                u32 bytes  = emit_binop(op_t::mul, val_ty_t::i64, idx64, stride);
                if (aop == assign_op_t::sub)
                    bytes = emit_binop(op_t::sub, val_ty_t::i64, emit_const_int(val_ty_t::i64, 0u), bytes);
                u32 res = emit_gep_bytes(oldv, bytes);
                return store_lval(lv, res, lv.type);
            }

            type_t*  common = (aop == assign_op_t::shl || aop == assign_op_t::shr)
                                  ? m_tu.types.integer_promote(lv.type)
                                  : m_tu.types.usual_arithmetic(lv.type, e->binary.rhs->type);
            u32      lv_c   = emit_cast(oldv, lv.type, common);
            u32      rv_c   = emit_cast(rv, e->binary.rhs->type, common);
            val_ty_t vt     = lower_scalar_type(common);
            bool     sgn    = type_is_signed(common);
            op_t     irop   = op_t::add;

            switch (aop) {
            case assign_op_t::add:     irop = is_float_ty(vt) ? op_t::fadd : op_t::add; break;
            case assign_op_t::sub:     irop = is_float_ty(vt) ? op_t::fsub : op_t::sub; break;
            case assign_op_t::mul:     irop = is_float_ty(vt) ? op_t::fmul : op_t::mul; break;
            case assign_op_t::div:     irop = is_float_ty(vt) ? op_t::fdiv : (sgn ? op_t::sdiv : op_t::udiv); break;
            case assign_op_t::mod:     irop = sgn ? op_t::srem : op_t::urem; break;
            case assign_op_t::shl:     irop = op_t::shl; break;
            case assign_op_t::shr:     irop = sgn ? op_t::ashr : op_t::lshr; break;
            case assign_op_t::bit_and: irop = op_t::and_op; break;
            case assign_op_t::bit_xor: irop = op_t::xor_op; break;
            case assign_op_t::bit_or:  irop = op_t::or_op; break;
            default: break;
            }

            u32 res = emit_binop(irop, vt, lv_c, rv_c);
            return store_lval(lv, res, common);
        }

        case expr_kind_t::binary: {
            auto op = static_cast<binary_op_t>(e->op);

            if (op == binary_op_t::comma) {
                lower_expr(e->binary.lhs);
                return lower_expr(e->binary.rhs);
            }

            // Short-circuit && and ||.
            if (op == binary_op_t::log_and || op == binary_op_t::log_or) {
                u32 slot   = emit_entry_alloca(4u, 4u);
                u32 lv     = lower_expr(e->binary.lhs);
                u32 lbool  = emit_to_bool(lv, e->binary.lhs->type);
                u32 rhs_bb = cur_fn().add_block("sc_rhs");
                u32 end_bb = cur_fn().add_block("sc_end");

                emit_store(emit_const_int(val_ty_t::i32, op == binary_op_t::log_or ? 1u : 0u), slot, 4u);
                if (op == binary_op_t::log_and)
                    emit_cond_br(lbool, rhs_bb, end_bb);
                else
                    emit_cond_br(lbool, end_bb, rhs_bb);

                m_cur_bb   = rhs_bb;
                u32 rv     = lower_expr(e->binary.rhs);
                u32 rbool  = emit_to_bool(rv, e->binary.rhs->type);
                u32 r32    = emit_unop(op_t::zext, val_ty_t::i32, rbool);
                emit_store(r32, slot, 4u);
                emit_br(end_bb);

                m_cur_bb = end_bb;
                return emit_load(val_ty_t::i32, slot, 4u);
            }

            type_t* lt = m_tu.types.decay(e->binary.lhs->type);
            type_t* rt = m_tu.types.decay(e->binary.rhs->type);
            u32     lv = lower_expr(e->binary.lhs);
            u32     rv = lower_expr(e->binary.rhs);

            // Pointer arithmetic.
            if (op == binary_op_t::add && (lt->is_pointer() || rt->is_pointer())) {
                bool    lp     = lt->is_pointer();
                u32     ptr_v  = lp ? lv : rv;
                u32     int_v  = lp ? rv : lv;
                type_t* ptr_ty = lp ? lt : rt;
                type_t* int_ty = lp ? rt : lt;
                u32     idx64  = emit_cast(int_v, int_ty, m_tu.types.long_ty());
                u32     bytes  = emit_binop(op_t::mul, val_ty_t::i64, idx64,
                                            emit_const_int(val_ty_t::i64, std::max<u64>(1u, ptr_ty->pointee->size)));
                return emit_gep_bytes(ptr_v, bytes);
            }

            if (op == binary_op_t::sub && lt->is_pointer()) {
                u64 elem_sz = std::max<u64>(1u, lt->pointee->size);
                if (rt->is_pointer()) {
                    u32 li   = emit_unop(op_t::ptrtoint, val_ty_t::i64, lv);
                    u32 ri   = emit_unop(op_t::ptrtoint, val_ty_t::i64, rv);
                    u32 diff = emit_binop(op_t::sub, val_ty_t::i64, li, ri);
                    if (elem_sz == 1u)
                        return diff;
                    return emit_binop(op_t::sdiv, val_ty_t::i64, diff, emit_const_int(val_ty_t::i64, elem_sz));
                }
                u32 idx64 = emit_cast(rv, rt, m_tu.types.long_ty());
                u32 neg   = emit_binop(op_t::sub, val_ty_t::i64, emit_const_int(val_ty_t::i64, 0u), idx64);
                u32 bytes = emit_binop(op_t::mul, val_ty_t::i64, neg, emit_const_int(val_ty_t::i64, elem_sz));
                return emit_gep_bytes(lv, bytes);
            }

            // Comparisons.
            if (op == binary_op_t::eq || op == binary_op_t::ne || op == binary_op_t::lt
                || op == binary_op_t::le || op == binary_op_t::gt || op == binary_op_t::ge) {
                u32 cmp_i1 = invalid_id;

                if (lt->is_pointer() || rt->is_pointer()) {
                    u32  lp = lt->is_pointer() ? lv : emit_cast(lv, lt, rt);
                    u32  rp = rt->is_pointer() ? rv : emit_cast(rv, rt, lt);
                    op_t co = op_t::icmp_eq;
                    switch (op) {
                    case binary_op_t::eq: co = op_t::icmp_eq; break;
                    case binary_op_t::ne: co = op_t::icmp_ne; break;
                    case binary_op_t::lt: co = op_t::icmp_ult; break;
                    case binary_op_t::le: co = op_t::icmp_ule; break;
                    case binary_op_t::gt: co = op_t::icmp_ugt; break;
                    case binary_op_t::ge: co = op_t::icmp_uge; break;
                    default: break;
                    }
                    cmp_i1 = emit_binop(co, val_ty_t::i1, lp, rp);
                } else {
                    type_t*  common = m_tu.types.usual_arithmetic(lt, rt);
                    u32      lc     = emit_cast(lv, lt, common);
                    u32      rc     = emit_cast(rv, rt, common);
                    bool     fp     = common->is_floating();
                    bool     sgn    = type_is_signed(common);
                    op_t     co     = op_t::icmp_eq;
                    switch (op) {
                    case binary_op_t::eq: co = fp ? op_t::fcmp_oeq : op_t::icmp_eq; break;
                    case binary_op_t::ne: co = fp ? op_t::fcmp_one : op_t::icmp_ne; break;
                    case binary_op_t::lt: co = fp ? op_t::fcmp_olt : (sgn ? op_t::icmp_slt : op_t::icmp_ult); break;
                    case binary_op_t::le: co = fp ? op_t::fcmp_ole : (sgn ? op_t::icmp_sle : op_t::icmp_ule); break;
                    case binary_op_t::gt: co = fp ? op_t::fcmp_ogt : (sgn ? op_t::icmp_sgt : op_t::icmp_ugt); break;
                    case binary_op_t::ge: co = fp ? op_t::fcmp_oge : (sgn ? op_t::icmp_sge : op_t::icmp_uge); break;
                    default: break;
                    }
                    cmp_i1 = emit_binop(co, val_ty_t::i1, lc, rc);
                }

                return emit_unop(op_t::zext, val_ty_t::i32, cmp_i1);
            }

            // Arithmetic / bitwise / shifts.
            type_t*  res_ty = e->type;
            u32      lc     = emit_cast(lv, lt, res_ty);
            u32      rc     = emit_cast(rv, rt, res_ty);
            val_ty_t vt     = lower_scalar_type(res_ty);
            bool     fp     = is_float_ty(vt);
            bool     sgn    = type_is_signed(res_ty);
            op_t     irop   = op_t::add;

            switch (op) {
            case binary_op_t::add:     irop = fp ? op_t::fadd : op_t::add; break;
            case binary_op_t::sub:     irop = fp ? op_t::fsub : op_t::sub; break;
            case binary_op_t::mul:     irop = fp ? op_t::fmul : op_t::mul; break;
            case binary_op_t::div:     irop = fp ? op_t::fdiv : (sgn ? op_t::sdiv : op_t::udiv); break;
            case binary_op_t::mod:     irop = sgn ? op_t::srem : op_t::urem; break;
            case binary_op_t::shl:     irop = op_t::shl; break;
            case binary_op_t::shr:     irop = sgn ? op_t::ashr : op_t::lshr; break;
            case binary_op_t::bit_and: irop = op_t::and_op; break;
            case binary_op_t::bit_xor: irop = op_t::xor_op; break;
            case binary_op_t::bit_or:  irop = op_t::or_op; break;
            default: break;
            }

            return emit_binop(irop, vt, lc, rc);
        }

        case expr_kind_t::ternary: {
            u32 cond_v  = lower_expr(e->ternary.cond);
            u32 cond_i1 = emit_to_bool(cond_v, e->ternary.cond->type);
            u32 t_bb    = cur_fn().add_block("tern_t");
            u32 f_bb    = cur_fn().add_block("tern_f");
            u32 m_bb    = cur_fn().add_block("tern_m");

            bool is_void = e->type == nullptr || e->type->is_void();
            u32  slot    = invalid_id;
            if (!is_void)
                slot = emit_entry_alloca(std::max<u64>(1u, e->type->size), e->type->align);

            emit_cond_br(cond_i1, t_bb, f_bb);

            m_cur_bb = t_bb;
            u32 tv   = lower_expr(e->ternary.then_ex);
            if (!is_void)
                store_lval(lval_t{slot, e->type, nullptr, false}, tv, e->ternary.then_ex->type);
            emit_br(m_bb);

            m_cur_bb = f_bb;
            u32 fv   = lower_expr(e->ternary.else_ex);
            if (!is_void)
                store_lval(lval_t{slot, e->type, nullptr, false}, fv, e->ternary.else_ex->type);
            emit_br(m_bb);

            m_cur_bb = m_bb;
            if (is_void)
                return emit_const_int(val_ty_t::i32, 0u);
            return load_lval(lval_t{slot, e->type, nullptr, false});
        }

        default:
            return emit_const_int(val_ty_t::i32, 0u);
        }
    }

    u32 get_or_create_label_bb(sym_id_t lbl) {
        auto it = m_label_bbs.find(lbl);
        if (it != m_label_bbs.end())
            return it->second;

        u32 bid         = cur_fn().add_block("lbl_" + std::string(m_interner.view(lbl)));
        m_label_bbs[lbl] = bid;

        return bid;
    }

    void lower_stmt(const stmt_t* s) {
        if (s == nullptr)
            return;

        switch (s->kind) {
        case stmt_kind_t::empty_st:
        case stmt_kind_t::asm_st:
            return;

        case stmt_kind_t::compound_st:
            for (u32 i = 0; i < s->count; ++i)
                lower_stmt(s->items[i]);
            return;

        case stmt_kind_t::expr_st:
            lower_expr(s->expr);
            return;

        case stmt_kind_t::decl_st:
            for (u32 i = 0; i < s->count; ++i) {
                decl_t* d = s->decls[i];
                if (d == nullptr || d->kind != decl_kind_t::var_decl)
                    continue;

                if ((d->storage & sc_extern) != 0) {
                    ensure_global(d);
                    continue;
                }

                if ((d->storage & sc_static) != 0) {
                    // Local static lowered as internal-linkage global.
                    global_t g;
                    g.name      = cur_fn().name + "." + std::string(m_interner.view(d->name))
                                + "." + std::to_string(m_static_counter++);
                    g.linkage   = linkage_t::internal;
                    g.is_const  = d->type->is_const();
                    g.byte_size = std::max<u64>(1u, d->type->size);
                    g.align     = d->align_override > 0 ? d->align_override : std::max<u32>(1u, d->type->align);
                    u32 gid     = m_mod.add_global(std::move(g));
                    m_global_map[d] = gid;
                    if (d->init != nullptr)
                        fill_global_init(m_mod.globals[gid], d->type, d->init);
                    continue;
                }

                u32 aln  = d->align_override > 0 ? d->align_override : std::max<u32>(1u, d->type->align);
                u32 slot = emit_entry_alloca(std::max<u64>(1u, d->type->size), aln);
                m_local_slots[d] = slot;

                if (d->init != nullptr)
                    lower_local_init(slot, d->type, d->init);
            }
            return;

        case stmt_kind_t::if_st: {
            u32 cond_v  = lower_expr(s->if_s.cond);
            u32 cond_i1 = emit_to_bool(cond_v, s->if_s.cond->type);
            u32 then_bb = cur_fn().add_block("if_then");
            u32 end_bb  = cur_fn().add_block("if_end");
            u32 else_bb = s->if_s.else_st != nullptr ? cur_fn().add_block("if_else") : end_bb;

            emit_cond_br(cond_i1, then_bb, else_bb);

            m_cur_bb = then_bb;
            lower_stmt(s->if_s.then_st);
            emit_br(end_bb);

            if (s->if_s.else_st != nullptr) {
                m_cur_bb = else_bb;
                lower_stmt(s->if_s.else_st);
                emit_br(end_bb);
            }

            m_cur_bb = end_bb;
            return;
        }

        case stmt_kind_t::while_st: {
            u32 cond_bb = cur_fn().add_block("while_cond");
            u32 body_bb = cur_fn().add_block("while_body");
            u32 end_bb  = cur_fn().add_block("while_end");

            emit_br(cond_bb);
            m_cur_bb    = cond_bb;
            u32 cond_v  = lower_expr(s->loop_s.cond);
            u32 cond_i1 = emit_to_bool(cond_v, s->loop_s.cond->type);
            emit_cond_br(cond_i1, body_bb, end_bb);

            m_break_stack.push_back(end_bb);
            m_cont_stack.push_back(cond_bb);
            m_cur_bb = body_bb;
            lower_stmt(s->loop_s.body);
            emit_br(cond_bb);
            m_cont_stack.pop_back();
            m_break_stack.pop_back();

            m_cur_bb = end_bb;
            return;
        }

        case stmt_kind_t::do_while_st: {
            u32 body_bb = cur_fn().add_block("do_body");
            u32 cond_bb = cur_fn().add_block("do_cond");
            u32 end_bb  = cur_fn().add_block("do_end");

            emit_br(body_bb);

            m_break_stack.push_back(end_bb);
            m_cont_stack.push_back(cond_bb);
            m_cur_bb = body_bb;
            lower_stmt(s->loop_s.body);
            emit_br(cond_bb);
            m_cont_stack.pop_back();
            m_break_stack.pop_back();

            m_cur_bb    = cond_bb;
            u32 cond_v  = lower_expr(s->loop_s.cond);
            u32 cond_i1 = emit_to_bool(cond_v, s->loop_s.cond->type);
            emit_cond_br(cond_i1, body_bb, end_bb);

            m_cur_bb = end_bb;
            return;
        }

        case stmt_kind_t::for_st: {
            if (s->for_s.init != nullptr)
                lower_stmt(s->for_s.init);

            u32 cond_bb = cur_fn().add_block("for_cond");
            u32 body_bb = cur_fn().add_block("for_body");
            u32 step_bb = cur_fn().add_block("for_step");
            u32 end_bb  = cur_fn().add_block("for_end");

            emit_br(cond_bb);
            m_cur_bb = cond_bb;
            if (s->for_s.cond != nullptr) {
                u32 cv = lower_expr(s->for_s.cond);
                emit_cond_br(emit_to_bool(cv, s->for_s.cond->type), body_bb, end_bb);
            } else {
                emit_br(body_bb);
            }

            m_break_stack.push_back(end_bb);
            m_cont_stack.push_back(step_bb);
            m_cur_bb = body_bb;
            lower_stmt(s->for_s.body);
            emit_br(step_bb);
            m_cont_stack.pop_back();
            m_break_stack.pop_back();

            m_cur_bb = step_bb;
            if (s->for_s.step != nullptr)
                lower_expr(s->for_s.step);
            emit_br(cond_bb);

            m_cur_bb = end_bb;
            return;
        }

        case stmt_kind_t::switch_st: {
            u32 val    = lower_expr(s->loop_s.cond);
            u32 val64  = emit_cast(val, s->loop_s.cond->type, m_tu.types.long_ty());
            u32 end_bb = cur_fn().add_block("sw_end");

            inst_t sw;
            sw.op      = op_t::switch_op;
            sw.ty      = val_ty_t::void_ty;
            sw.bb_true = end_bb;
            sw.ops.push_back(val64);
            u32 sw_id = emit(std::move(sw));

            u32 body_bb = cur_fn().add_block("sw_body");
            m_cur_bb    = body_bb;

            m_break_stack.push_back(end_bb);
            m_switch_stack.push_back(switch_ctx_t{sw_id, end_bb, {}});

            lower_stmt(s->loop_s.body);
            emit_br(end_bb);

            switch_ctx_t ctx = std::move(m_switch_stack.back());
            m_switch_stack.pop_back();
            m_break_stack.pop_back();

            cur_fn().insts[ctx.switch_inst].bb_true = ctx.default_bb;
            cur_fn().insts[ctx.switch_inst].cases   = std::move(ctx.cases);

            m_cur_bb = end_bb;
            return;
        }

        case stmt_kind_t::case_st: {
            u32 cbb = cur_fn().add_block("sw_case");
            emit_br(cbb);
            m_cur_bb = cbb;

            if (!m_switch_stack.empty()) {
                for (i64 v = s->case_s.lo; v <= s->case_s.hi; ++v)
                    m_switch_stack.back().cases.push_back(switch_case_t{v, cbb});
            }

            lower_stmt(s->case_s.body);
            return;
        }

        case stmt_kind_t::default_st: {
            u32 dbb = cur_fn().add_block("sw_default");
            emit_br(dbb);
            m_cur_bb = dbb;

            if (!m_switch_stack.empty())
                m_switch_stack.back().default_bb = dbb;

            lower_stmt(s->case_s.body);
            return;
        }

        case stmt_kind_t::label_st: {
            u32 lbb = get_or_create_label_bb(s->label_s.label);
            emit_br(lbb);
            m_cur_bb = lbb;
            lower_stmt(s->label_s.body);
            return;
        }

        case stmt_kind_t::goto_st: {
            if (s->label_s.label != sym_invalid)
                emit_br(get_or_create_label_bb(s->label_s.label));
            m_cur_bb = cur_fn().add_block("after_goto");
            return;
        }

        case stmt_kind_t::break_st: {
            if (!m_break_stack.empty())
                emit_br(m_break_stack.back());
            m_cur_bb = cur_fn().add_block("after_break");
            return;
        }

        case stmt_kind_t::continue_st: {
            if (!m_cont_stack.empty())
                emit_br(m_cont_stack.back());
            m_cur_bb = cur_fn().add_block("after_cont");
            return;
        }

        case stmt_kind_t::return_st: {
            const abi_arg_t& ret_abi = cur_fn().sig.ret;
            inst_t           ret_ins;
            ret_ins.op = op_t::ret;
            ret_ins.ty = val_ty_t::void_ty;

            if (s->expr != nullptr && ret_abi.kind != abi_kind_t::ignore) {
                u32 rv = lower_expr(s->expr);
                if (ret_abi.kind == abi_kind_t::direct) {
                    ret_ins.ops.push_back(emit_cast(rv, s->expr->type, m_cur_ret_ty));
                } else if (ret_abi.kind == abi_kind_t::coerce) {
                    ret_ins.ops.push_back(rv); // ptr to return aggregate
                } else if (ret_abi.kind == abi_kind_t::sret) {
                    emit_memcpy(m_sret_param, rv,
                                emit_const_int(val_ty_t::i64, ret_abi.size), ret_abi.align);
                }
            }

            emit(std::move(ret_ins));
            m_cur_bb = cur_fn().add_block("after_ret");
            return;
        }
        }
    }

    void lower_func_body(decl_t* d) {
        u32 fid        = ensure_func(d);
        m_cur_fn       = fid;
        m_cur_ret_ty   = d->type->fn.ret;
        m_sret_param   = invalid_id;
        m_local_slots.clear();
        m_label_bbs.clear();
        m_break_stack.clear();
        m_cont_stack.clear();
        m_switch_stack.clear();

        func_t& fn    = cur_fn();
        fn.blocks.clear();
        fn.insts.clear();
        m_cur_bb      = fn.add_block("entry");

        u32 p_index = 0u;
        if (fn.sig.ret.kind == abi_kind_t::sret) {
            inst_t p;
            p.op        = op_t::param;
            p.ty        = val_ty_t::ptr;
            p.target_id = p_index++;
            m_sret_param = emit(std::move(p));
        }

        // Bind incoming parameters to addressable local slots.
        for (u32 i = 0; i < d->fn.param_count; ++i) {
            decl_t* pd = d->fn.params[i];
            if (pd == nullptr || i >= fn.sig.params.size())
                continue;

            const abi_arg_t& pa = fn.sig.params[i];
            if (pa.kind == abi_kind_t::direct) {
                inst_t p;
                p.op        = op_t::param;
                p.ty        = pa.direct_ty;
                p.target_id = p_index++;
                u32 pv      = emit(std::move(p));

                u32 slot = emit_entry_alloca(std::max<u64>(1u, pd->type->size),
                                             std::max<u32>(1u, pd->type->align));
                emit_store(pv, slot, pd->type->align);
                m_local_slots[pd] = slot;
            } else if (pa.kind == abi_kind_t::coerce || pa.kind == abi_kind_t::byval
                       || pa.kind == abi_kind_t::indirect) {
                inst_t p;
                p.op        = op_t::param;
                p.ty        = val_ty_t::ptr;
                p.target_id = p_index++;
                u32 p_ptr   = emit(std::move(p));
                m_local_slots[pd] = p_ptr;
            }
        }

        lower_stmt(d->fn.body);

        // Ensure fallthrough exit block terminates cleanly.
        if (!cur_bb_terminated()) {
            const abi_arg_t& ret_abi = fn.sig.ret;
            inst_t           ret_ins;
            ret_ins.op = op_t::ret;
            ret_ins.ty = val_ty_t::void_ty;

            if (ret_abi.kind == abi_kind_t::direct) {
                if (is_float_ty(ret_abi.direct_ty))
                    ret_ins.ops.push_back(emit_const_float(ret_abi.direct_ty, 0.0));
                else if (ret_abi.direct_ty == val_ty_t::ptr)
                    ret_ins.ops.push_back(emit_null_ptr());
                else
                    ret_ins.ops.push_back(emit_const_int(ret_abi.direct_ty, 0u));
            } else if (ret_abi.kind == abi_kind_t::coerce) {
                u32 z = emit_entry_alloca(ret_abi.size, ret_abi.align);
                emit_memset(z, emit_const_int(val_ty_t::i8, 0u),
                            emit_const_int(val_ty_t::i64, ret_abi.size), ret_abi.align);
                ret_ins.ops.push_back(z);
            }

            emit(std::move(ret_ins));
        }

        // Prune empty unreachable trailing blocks created after return/break/goto.
        for (block_t& b : fn.blocks) {
            if (b.insts.empty()) {
                inst_t u;
                u.op = op_t::unreachable;
                u.ty = val_ty_t::void_ty;
                fn.append_inst(b.id, std::move(u));
            }
        }
    }

    tu_t&                                m_tu;
    interner_t&                          m_interner;
    module_t                             m_mod;
    std::unordered_map<decl_t*, u32>     m_func_map;
    std::unordered_map<std::string, u32> m_func_by_name;
    std::unordered_set<u32>              m_lowered_funcs;
    std::unordered_map<decl_t*, u32>     m_global_map;
    std::unordered_map<std::string, u32> m_global_by_name;
    std::unordered_set<u32>              m_inited_globals;
    std::unordered_map<sym_id_t, u32>    m_str_globals;
    u32                                 m_str_counter    = 0u;
    u32                                 m_static_counter = 0u;

    // Active function state.
    u32                               m_cur_fn     = invalid_id;
    u32                               m_cur_bb     = invalid_id;
    type_t*                           m_cur_ret_ty = nullptr;
    u32                               m_sret_param = invalid_id;
    std::unordered_map<decl_t*, u32>  m_local_slots;
    std::unordered_map<sym_id_t, u32> m_label_bbs;
    std::vector<u32>                  m_break_stack;
    std::vector<u32>                  m_cont_stack;
    std::vector<switch_ctx_t>         m_switch_stack;
};

} // namespace

module_t lower_tu(tu_t&           tu,
                  interner_t&     interner,
                  diag_engine_t&  diag,
                  lower_options_t opts) {
    lowerer_t lowerer(tu, interner, opts.target);
    module_t  mod = lowerer.run();

    if (opts.release_ast_after)
        tu.release_ast();

    verify_result_t vr = verify(mod);
    if (!vr.ok)
        diag.fatal(span_t{}, "IR verification failed: " + vr.error);

    return mod;
}

} // namespace xf::ir
