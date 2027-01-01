#include "xf/backend/llvm_emit.hh"

#include <algorithm>
#include <cstdio>
#include <cstring>
#include <set>
#include <sstream>
#include <string>
#include <vector>

#include "xf/ir/abi.hh"

namespace xf::backend {

namespace {

using namespace xf::ir;

std::string llvm_val_ty(val_ty_t t) {
    switch (t) {
    case val_ty_t::void_ty: return "void";
    case val_ty_t::i1:      return "i1";
    case val_ty_t::i8:      return "i8";
    case val_ty_t::i16:     return "i16";
    case val_ty_t::i32:     return "i32";
    case val_ty_t::i64:     return "i64";
    case val_ty_t::i128:    return "i128";
    case val_ty_t::ptr:     return "ptr";
    case val_ty_t::f32:     return "float";
    case val_ty_t::f64:     return "double";
    case val_ty_t::v64:     return "<8 x i8>";
    case val_ty_t::v128:    return "<16 x i8>";
    case val_ty_t::v256:    return "<32 x i8>";
    }

    return "void";
}

std::string llvm_coerce_ty(const abi_arg_t& a) {
    if (a.coerce_tys.empty())
        return "void";

    if (a.coerce_tys.size() == 1u)
        return llvm_val_ty(a.coerce_tys[0]);

    bool all_same = true;
    for (std::size_t i = 1u; i < a.coerce_tys.size(); ++i) {
        if (a.coerce_tys[i] != a.coerce_tys[0]) {
            all_same = false;
            break;
        }
    }

    if (all_same) {
        return "[" + std::to_string(a.coerce_tys.size()) + " x "
             + llvm_val_ty(a.coerce_tys[0]) + "]";
    }

    std::string out = "{ ";
    for (std::size_t i = 0u; i < a.coerce_tys.size(); ++i) {
        if (i > 0u) out += ", ";
        out += llvm_val_ty(a.coerce_tys[i]);
    }
    out += " }";

    return out;
}

std::string llvm_ret_ty(const abi_arg_t& r) {
    switch (r.kind) {
    case abi_kind_t::ignore:
    case abi_kind_t::sret:
        return "void";
    case abi_kind_t::direct: {
        std::string prefix;
        if (r.zext) prefix = "zeroext ";
        else if (r.sext) prefix = "signext ";
        return prefix + llvm_val_ty(r.direct_ty);
    }
    case abi_kind_t::coerce:
        return llvm_coerce_ty(r);
    default:
        return "ptr";
    }
}

std::string llvm_ret_ty_bare(const abi_arg_t& r) {
    switch (r.kind) {
    case abi_kind_t::ignore:
    case abi_kind_t::sret:   return "void";
    case abi_kind_t::direct: return llvm_val_ty(r.direct_ty);
    case abi_kind_t::coerce: return llvm_coerce_ty(r);
    default:                 return "ptr";
    }
}

std::string llvm_param_ty(const abi_arg_t& p, bool with_attrs) {
    switch (p.kind) {
    case abi_kind_t::direct: {
        std::string s = llvm_val_ty(p.direct_ty);
        if (with_attrs) {
            if (p.zext) s += " zeroext";
            else if (p.sext) s += " signext";
        }
        return s;
    }
    case abi_kind_t::coerce:
        return llvm_coerce_ty(p);
    case abi_kind_t::byval:
        if (with_attrs)
            return "ptr byval([" + std::to_string(p.size) + " x i8]) align " + std::to_string(p.align);
        return "ptr";
    case abi_kind_t::indirect:
        return "ptr";
    case abi_kind_t::sret:
        if (with_attrs)
            return "ptr sret([" + std::to_string(p.size) + " x i8]) align " + std::to_string(p.align);
        return "ptr";
    default:
        return "ptr";
    }
}

std::string llvm_linkage(linkage_t l, bool is_decl) {
    if (is_decl) {
        if (l == linkage_t::external_weak)
            return "extern_weak ";
        return "";
    }

    switch (l) {
    case linkage_t::external:             return "";
    case linkage_t::internal:             return "internal ";
    case linkage_t::linkonce_odr:         return "linkonce_odr ";
    case linkage_t::weak_odr:             return "weak_odr ";
    case linkage_t::weak_any:             return "weak ";
    case linkage_t::common:               return "common ";
    case linkage_t::available_externally: return "available_externally ";
    case linkage_t::external_weak:        return "extern_weak ";
    }

    return "";
}

std::string llvm_visibility(visibility_t v) {
    switch (v) {
    case visibility_t::default_vis:   return "";
    case visibility_t::hidden_vis:    return "hidden ";
    case visibility_t::protected_vis: return "protected ";
    }

    return "";
}

std::string llvm_float_hex(val_ty_t ty, double val) {
    double exact = val;
    if (ty == val_ty_t::f32)
        exact = static_cast<double>(static_cast<float>(val));

    u64 bits = 0u;
    std::memcpy(&bits, &exact, sizeof(bits));

    char buf[32];
    std::snprintf(buf, sizeof(buf), "0x%016llX", static_cast<unsigned long long>(bits));

    return std::string(buf);
}

std::string escape_llvm_bytes(const u8* data, std::size_t n) {
    std::string out;
    out.reserve(n * 2u + 4u);
    out.push_back('c');
    out.push_back('"');

    static constexpr char hex[] = "0123456789ABCDEF";
    for (std::size_t i = 0u; i < n; ++i) {
        u8 b = data[i];
        if (b >= 32u && b < 127u && b != '"' && b != '\\') {
            out.push_back(static_cast<char>(b));
        } else {
            out.push_back('\\');
            out.push_back(hex[(b >> 4) & 0xfu]);
            out.push_back(hex[b & 0xfu]);
        }
    }

    out.push_back('"');

    return out;
}

std::string llvm_order(mem_order_t ord) {
    switch (ord) {
    case mem_order_t::unordered: return "unordered";
    case mem_order_t::relaxed:   return "monotonic";
    case mem_order_t::acquire:   return "acquire";
    case mem_order_t::release:   return "release";
    case mem_order_t::acq_rel:   return "acq_rel";
    case mem_order_t::seq_cst:   return "seq_cst";
    }

    return "seq_cst";
}

class llvm_emitter_t {
public:
    explicit llvm_emitter_t(const module_t& mod)
        : m_mod(mod) {}

    std::string emit() {
        std::ostringstream body;

        for (const global_t& g : m_mod.globals) {
            if (!g.is_declaration && !g.comdat.empty())
                m_comdats.insert(g.comdat);
        }
        for (const func_t& fn : m_mod.funcs) {
            if (!fn.is_declaration && !fn.comdat.empty())
                m_comdats.insert(fn.comdat);
        }

        for (const std::string& c : m_comdats)
            body << "$" << c << " = comdat any\n";
        if (!m_comdats.empty())
            body << "\n";

        for (const global_t& g : m_mod.globals)
            emit_global(body, g);

        if (!m_mod.global_ctors.empty()) {
            body << "@llvm.global_ctors = appending global [" << m_mod.global_ctors.size()
                 << " x { i32, ptr, ptr }] [";
            for (std::size_t i = 0; i < m_mod.global_ctors.size(); ++i) {
                if (i > 0u) body << ", ";
                body << "{ i32, ptr, ptr } { i32 65535, ptr @"
                     << m_mod.funcs[m_mod.global_ctors[i]].name << ", ptr null }";
            }
            body << "]\n";
        }

        if (!m_mod.globals.empty() || !m_mod.global_ctors.empty())
            body << "\n";

        for (const func_t& fn : m_mod.funcs) {
            emit_func(body, fn);
            body << "\n";
        }

        std::ostringstream out;
        out << "target datalayout = \"" << m_mod.target.data_layout() << "\"\n";
        out << "target triple = \"" << m_mod.target.triple() << "\"\n\n";

        if (m_need_memcpy)
            out << "declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)\n";
        if (m_need_memset)
            out << "declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg)\n";
        if (m_need_va_start)
            out << "declare void @llvm.va_start.p0(ptr)\n";
        if (m_need_va_end)
            out << "declare void @llvm.va_end.p0(ptr)\n";
        if (m_need_va_copy)
            out << "declare void @llvm.va_copy.p0(ptr, ptr)\n";
        if (m_need_trap)
            out << "declare void @llvm.trap()\n";
        if (m_need_eh_typeid)
            out << "declare i32 @llvm.eh.typeid.for.p0(ptr)\n";
        if (m_need_sqrt_f32)
            out << "declare float @llvm.sqrt.f32(float)\n";
        if (m_need_sqrt_f64)
            out << "declare double @llvm.sqrt.f64(double)\n";

        if (m_need_memcpy || m_need_memset || m_need_va_start || m_need_va_end
            || m_need_va_copy || m_need_trap || m_need_eh_typeid
            || m_need_sqrt_f32 || m_need_sqrt_f64) {
            out << "\n";
        }

        out << body.str();

        return out.str();
    }

private:
    void emit_global(std::ostringstream& os, const global_t& g) {
        os << "@" << g.name << " = ";
        if (g.is_declaration) {
            os << llvm_linkage(g.linkage, true) << "external " << llvm_visibility(g.visibility)
               << (g.tls != tls_model_t::none ? "thread_local " : "")
               << (g.is_const ? "constant " : "global ");
            if (g.byte_size == 0u)
                os << "ptr";
            else
                os << "[" << g.byte_size << " x i8]";
            if (g.align > 0u)
                os << ", align " << g.align;
            os << "\n";
            return;
        }

        os << llvm_linkage(g.linkage, false) << llvm_visibility(g.visibility)
           << (g.tls != tls_model_t::none ? "thread_local " : "")
           << (g.unnamed_addr ? "unnamed_addr " : "")
           << (g.is_const ? "constant " : "global ");

        auto emit_global_tail = [&]() {
            if (!g.section.empty())
                os << ", section \"" << g.section << "\"";
            if (!g.comdat.empty())
                os << ", comdat($" << g.comdat << ")";
            os << ", align " << std::max<u32>(1u, g.align) << "\n";
        };

        if (g.relocs.empty()) {
            os << "[" << g.byte_size << " x i8] ";
            if (g.init_bytes.empty()) {
                os << "zeroinitializer";
            } else {
                std::vector<u8> bytes = g.init_bytes;
                if (bytes.size() < g.byte_size)
                    bytes.resize(static_cast<std::size_t>(g.byte_size), 0u);
                os << escape_llvm_bytes(bytes.data(), static_cast<std::size_t>(g.byte_size));
            }
            emit_global_tail();
            return;
        }

        // Packed struct initializer interleaving raw byte slices and 8-byte pointer relocations.
        std::vector<reloc_t> rels = g.relocs;
        std::sort(rels.begin(), rels.end(), [](const reloc_t& a, const reloc_t& b) {
            return a.byte_offset < b.byte_offset;
        });

        std::vector<u8> bytes = g.init_bytes;
        if (bytes.size() < g.byte_size)
            bytes.resize(static_cast<std::size_t>(g.byte_size), 0u);

        std::vector<std::string> field_tys;
        std::vector<std::string> field_vals;
        u64                      cur = 0u;

        for (const reloc_t& r : rels) {
            if (r.byte_offset > cur) {
                u64 len = r.byte_offset - cur;
                field_tys.push_back("[" + std::to_string(len) + " x i8]");
                field_vals.push_back("[" + std::to_string(len) + " x i8] "
                                     + escape_llvm_bytes(bytes.data() + cur, static_cast<std::size_t>(len)));
                cur = r.byte_offset;
            }
            std::string sym = r.is_func ? ("@" + m_mod.funcs[r.target_id].name)
                                        : ("@" + m_mod.globals[r.target_id].name);
            field_tys.push_back("ptr");
            if (r.addend == 0) {
                field_vals.push_back("ptr " + sym);
            } else {
                field_vals.push_back("ptr getelementptr (i8, ptr " + sym + ", i64 "
                                     + std::to_string(r.addend) + ")");
            }
            cur += 8u;
        }

        if (cur < g.byte_size) {
            u64 len = g.byte_size - cur;
            field_tys.push_back("[" + std::to_string(len) + " x i8]");
            field_vals.push_back("[" + std::to_string(len) + " x i8] "
                                 + escape_llvm_bytes(bytes.data() + cur, static_cast<std::size_t>(len)));
        }

        os << "<{ ";
        for (std::size_t i = 0u; i < field_tys.size(); ++i) {
            if (i > 0u) os << ", ";
            os << field_tys[i];
        }
        os << " }> <{ ";
        for (std::size_t i = 0u; i < field_vals.size(); ++i) {
            if (i > 0u) os << ", ";
            os << field_vals[i];
        }
        os << " }>";
        emit_global_tail();
    }

    std::string val_ref(const func_t& fn, u32 iid, const std::vector<std::string>& param_names) const {
        const inst_t& ins = fn.insts[iid];

        switch (ins.op) {
        case op_t::const_int:
            if (is_vec_ty(ins.ty))
                return "zeroinitializer";
            return std::to_string(static_cast<i64>(ins.imm_u64()));
        case op_t::const_float:
            return llvm_float_hex(ins.ty, ins.imm_f64());
        case op_t::const_null:
            return "null";
        case op_t::undef:
            return "undef";
        case op_t::global_addr:
            return "@" + m_mod.globals[ins.target_id].name;
        case op_t::func_addr:
            return "@" + m_mod.funcs[ins.target_id].name;
        case op_t::param:
            return param_names[ins.target_id];
        case op_t::eh_selector:
            return "%sel" + std::to_string(fn.inst_op(ins, 0u));
        default:
            return "%v" + std::to_string(iid);
        }
    }

    void emit_func(std::ostringstream& os, const func_t& fn) {
        os << (fn.is_declaration ? "declare " : "define ")
           << llvm_linkage(fn.linkage, fn.is_declaration)
           << llvm_visibility(fn.visibility)
           << llvm_ret_ty(fn.sig.ret) << " @" << fn.name << "(";

        std::vector<std::string> param_names;
        u32                      p_idx = 0u;
        bool                     first = true;

        auto add_param = [&](const abi_arg_t& a) {
            if (!first) os << ", ";
            first = false;
            os << llvm_param_ty(a, true);
            if (!fn.is_declaration) {
                std::string pname = "%p" + std::to_string(p_idx);
                os << " " << pname;
                if (a.kind == abi_kind_t::coerce)
                    param_names.push_back("%pslot" + std::to_string(p_idx));
                else
                    param_names.push_back(pname);
            }
            ++p_idx;
        };

        if (fn.sig.ret.kind == abi_kind_t::sret)
            add_param(fn.sig.ret);

        for (const abi_arg_t& p : fn.sig.params) {
            if (p.kind != abi_kind_t::ignore)
                add_param(p);
        }

        if (fn.sig.is_variadic) {
            if (!first) os << ", ";
            os << "...";
        }
        os << ")";

        if (fn.is_declaration) {
            os << "\n";
            return;
        }

        if (!fn.section.empty())
            os << " section \"" << fn.section << "\"";
        if (!fn.comdat.empty())
            os << " comdat($" << fn.comdat << ")";
        if (fn.personality_fn != invalid_id)
            os << " personality ptr @" << m_mod.funcs[fn.personality_fn].name;

        os << " {\n";

        // Compute max ABI staging buffer needed for coerce arg/ret marshalling.
        u32 max_abi_tmp = 0u;
        if (fn.sig.ret.kind == abi_kind_t::coerce)
            max_abi_tmp = std::max(max_abi_tmp, std::max(fn.sig.ret.size, coerce_byte_size(fn.sig.ret)));

        for (const inst_t& ins : fn.insts) {
            if ((ins.op == op_t::call || ins.op == op_t::invoke)
                && (ins.sig_id != invalid_id || ins.target_id != invalid_id)) {
                const abi_sig_t& csig = ins.sig_id != invalid_id
                                            ? m_mod.sigs[ins.sig_id]
                                            : m_mod.funcs[ins.target_id].sig;
                if (csig.ret.kind == abi_kind_t::coerce)
                    max_abi_tmp = std::max(max_abi_tmp, std::max(csig.ret.size, coerce_byte_size(csig.ret)));
                for (const abi_arg_t& pa : csig.params) {
                    if (pa.kind == abi_kind_t::coerce)
                        max_abi_tmp = std::max(max_abi_tmp, std::max(pa.size, coerce_byte_size(pa)));
                }
            }
        }

        u32 tmp_id = 0u;

        // Precompute final LLVM block label per xf::ir block (va_arg and coerce-invoke expand into sub-blocks).
        std::vector<std::string> block_exit_label(fn.blocks.size());
        for (const block_t& b : fn.blocks) {
            std::string lbl = "b" + std::to_string(b.id);
            for (u32 iid : b.insts) {
                const inst_t& ii = fn.insts[iid];
                if (ii.op == op_t::va_arg) {
                    lbl = "b" + std::to_string(b.id) + "_va" + std::to_string(iid) + "_end";
                } else if (ii.op == op_t::invoke) {
                    const abi_sig_t& csig = ii.sig_id != invalid_id
                                                ? m_mod.sigs[ii.sig_id]
                                                : m_mod.funcs[ii.target_id].sig;
                    if (csig.ret.kind == abi_kind_t::coerce)
                        lbl = "b" + std::to_string(b.id) + "_inv" + std::to_string(iid) + "_norm";
                }
            }
            block_exit_label[b.id] = std::move(lbl);
        }

        for (std::size_t bi = 0u; bi < fn.blocks.size(); ++bi) {
            const block_t& b = fn.blocks[bi];
            os << "b" << b.id << ":\n";

            if (bi == 0u) {
                if (max_abi_tmp > 0u)
                    os << "  %__xf_abi_tmp = alloca [" << max_abi_tmp << " x i8], align 16\n";

                // Spill coerced register parameters into addressable local slots.
                u32 pi = (fn.sig.ret.kind == abi_kind_t::sret) ? 1u : 0u;
                for (const abi_arg_t& pa : fn.sig.params) {
                    if (pa.kind == abi_kind_t::ignore)
                        continue;
                    if (pa.kind == abi_kind_t::coerce) {
                        u32 slot_sz = std::max(pa.size, coerce_byte_size(pa));
                        u32 aln     = std::max<u32>(8u, pa.align);
                        os << "  %pslot" << pi << " = alloca [" << slot_sz << " x i8], align " << aln << "\n";
                        os << "  store " << llvm_coerce_ty(pa) << " %p" << pi
                           << ", ptr %pslot" << pi << ", align " << aln << "\n";
                    }
                    ++pi;
                }
            }

            for (u32 iid : b.insts) {
                const inst_t& ins = fn.insts[iid];

                // Pure constants / addresses / params / eh_selector are inlined directly at use sites.
                if (ins.op == op_t::const_int || ins.op == op_t::const_float
                    || ins.op == op_t::const_null || ins.op == op_t::undef
                    || ins.op == op_t::global_addr || ins.op == op_t::func_addr
                    || ins.op == op_t::param || ins.op == op_t::eh_selector) {
                    continue;
                }

                auto ops    = fn.inst_ops(ins);
                auto op_ref = [&](std::size_t idx) -> std::string {
                    return val_ref(fn, ops[idx], param_names);
                };

                auto op_ty = [&](std::size_t idx) -> std::string {
                    return llvm_val_ty(fn.insts[ops[idx]].ty);
                };

                std::string res_ty = llvm_val_ty(ins.ty);
                std::string dst    = "%v" + std::to_string(iid);

                switch (ins.op) {
                case op_t::alloca_op:
                    os << "  " << dst << " = alloca [" << ins.imm_u64() << " x i8], align "
                       << std::max<u32>(1u, ins.align) << "\n";
                    break;

                case op_t::add:    os << "  " << dst << " = add " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::sub:    os << "  " << dst << " = sub " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::mul:    os << "  " << dst << " = mul " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::sdiv:   os << "  " << dst << " = sdiv " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::udiv:   os << "  " << dst << " = udiv " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::srem:   os << "  " << dst << " = srem " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::urem:   os << "  " << dst << " = urem " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::shl:    os << "  " << dst << " = shl " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::lshr:   os << "  " << dst << " = lshr " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::ashr:   os << "  " << dst << " = ashr " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::and_op: os << "  " << dst << " = and " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::or_op:  os << "  " << dst << " = or " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::xor_op: os << "  " << dst << " = xor " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fadd:   os << "  " << dst << " = fadd " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fsub:   os << "  " << dst << " = fsub " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fmul:   os << "  " << dst << " = fmul " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fdiv:   os << "  " << dst << " = fdiv " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fneg:   os << "  " << dst << " = fneg " << res_ty << " " << op_ref(0) << "\n"; break;

                case op_t::icmp_eq:  os << "  " << dst << " = icmp eq " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_ne:  os << "  " << dst << " = icmp ne " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_slt: os << "  " << dst << " = icmp slt " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_sle: os << "  " << dst << " = icmp sle " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_sgt: os << "  " << dst << " = icmp sgt " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_sge: os << "  " << dst << " = icmp sge " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_ult: os << "  " << dst << " = icmp ult " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_ule: os << "  " << dst << " = icmp ule " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_ugt: os << "  " << dst << " = icmp ugt " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::icmp_uge: os << "  " << dst << " = icmp uge " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;

                case op_t::fcmp_oeq: os << "  " << dst << " = fcmp oeq " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fcmp_one: os << "  " << dst << " = fcmp one " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fcmp_une: os << "  " << dst << " = fcmp une " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fcmp_olt: os << "  " << dst << " = fcmp olt " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fcmp_ole: os << "  " << dst << " = fcmp ole " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fcmp_ogt: os << "  " << dst << " = fcmp ogt " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;
                case op_t::fcmp_oge: os << "  " << dst << " = fcmp oge " << op_ty(0) << " " << op_ref(0) << ", " << op_ref(1) << "\n"; break;

                case op_t::trunc:    os << "  " << dst << " = trunc " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::zext:     os << "  " << dst << " = zext " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::sext:     os << "  " << dst << " = sext " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::fptrunc:  os << "  " << dst << " = fptrunc " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::fpext:    os << "  " << dst << " = fpext " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::sitofp:   os << "  " << dst << " = sitofp " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::uitofp:   os << "  " << dst << " = uitofp " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::fptosi:   os << "  " << dst << " = fptosi " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::fptoui:   os << "  " << dst << " = fptoui " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::ptrtoint: os << "  " << dst << " = ptrtoint ptr " << op_ref(0) << " to " << res_ty << "\n"; break;
                case op_t::inttoptr: os << "  " << dst << " = inttoptr " << op_ty(0) << " " << op_ref(0) << " to ptr\n"; break;
                case op_t::bitcast:  os << "  " << dst << " = bitcast " << op_ty(0) << " " << op_ref(0) << " to " << res_ty << "\n"; break;

                case op_t::load:
                    os << "  " << dst << " = load " << (ins.is_volatile() ? "volatile " : "")
                       << res_ty << ", ptr " << op_ref(0) << ", align " << std::max<u32>(1u, ins.align) << "\n";
                    break;

                case op_t::store:
                    os << "  store " << (ins.is_volatile() ? "volatile " : "")
                       << op_ty(0) << " " << op_ref(0) << ", ptr " << op_ref(1)
                       << ", align " << std::max<u32>(1u, ins.align) << "\n";
                    break;

                case op_t::gep_bytes:
                    os << "  " << dst << " = getelementptr i8, ptr " << op_ref(0)
                       << ", " << op_ty(1) << " " << op_ref(1) << "\n";
                    break;

                case op_t::memcpy_op:
                    m_need_memcpy = true;
                    os << "  call void @llvm.memcpy.p0.p0.i64(ptr " << op_ref(0)
                       << ", ptr " << op_ref(1) << ", i64 " << op_ref(2) << ", i1 false)\n";
                    break;

                case op_t::memset_op:
                    m_need_memset = true;
                    os << "  call void @llvm.memset.p0.i64(ptr " << op_ref(0)
                       << ", i8 " << op_ref(1) << ", i64 " << op_ref(2) << ", i1 false)\n";
                    break;

                case op_t::atomic_load:
                    os << "  " << dst << " = load atomic " << res_ty << ", ptr " << op_ref(0)
                       << " " << llvm_order(ins.order()) << ", align " << std::max<u32>(1u, ins.align) << "\n";
                    break;

                case op_t::atomic_store:
                    os << "  store atomic " << op_ty(0) << " " << op_ref(0) << ", ptr " << op_ref(1)
                       << " " << llvm_order(ins.order()) << ", align " << std::max<u32>(1u, ins.align) << "\n";
                    break;

                case op_t::atomic_rmw: {
                    const char* rop = "add";
                    switch (ins.rmw()) {
                    case rmw_op_t::xchg:   rop = "xchg"; break;
                    case rmw_op_t::add:    rop = "add";  break;
                    case rmw_op_t::sub:    rop = "sub";  break;
                    case rmw_op_t::and_op: rop = "and";  break;
                    case rmw_op_t::or_op:  rop = "or";   break;
                    case rmw_op_t::xor_op: rop = "xor";  break;
                    }
                    os << "  " << dst << " = atomicrmw " << rop << " ptr " << op_ref(0)
                       << ", " << op_ty(1) << " " << op_ref(1) << " " << llvm_order(ins.order())
                       << ", align " << std::max<u32>(1u, ins.align) << "\n";
                    break;
                }

                case op_t::atomic_cas: {
                    std::string cmpx = "%cmpx" + std::to_string(iid);
                    os << "  " << cmpx << " = cmpxchg ptr " << op_ref(0) << ", " << op_ty(1) << " " << op_ref(1)
                       << ", " << op_ty(2) << " " << op_ref(2) << " " << llvm_order(ins.order()) << " monotonic\n";
                    int field_idx = (ins.ty == val_ty_t::i1) ? 1 : 0;
                    os << "  " << dst << " = extractvalue { " << op_ty(1) << ", i1 } " << cmpx
                       << ", " << field_idx << "\n";
                    break;
                }

                case op_t::fence:
                    os << "  fence " << llvm_order(ins.order()) << "\n";
                    break;

                case op_t::trap:
                    m_need_trap = true;
                    os << "  call void @llvm.trap()\n";
                    break;

                case op_t::va_start:
                    m_need_va_start = true;
                    os << "  call void @llvm.va_start.p0(ptr " << op_ref(0) << ")\n";
                    break;

                case op_t::va_end:
                    m_need_va_end = true;
                    os << "  call void @llvm.va_end.p0(ptr " << op_ref(0) << ")\n";
                    break;

                case op_t::va_copy:
                    m_need_va_copy = true;
                    os << "  call void @llvm.va_copy.p0(ptr " << op_ref(0) << ", ptr " << op_ref(1) << ")\n";
                    break;

                case op_t::va_arg: {
                    std::string ap      = op_ref(0);
                    std::string pfx     = "b" + std::to_string(b.id) + "_va" + std::to_string(iid);
                    std::string l_inreg = pfx + "_reg";
                    std::string l_stk   = pfx + "_stk";
                    std::string l_end   = pfx + "_end";
                    bool        is_fp   = is_float_ty(ins.ty);

                    if (m_mod.target.arch == arch_t::aarch64) {
                        // AAPCS64 Linux struct __va_list:
                        //   0: ptr __stack, 8: ptr __gr_top, 16: ptr __vr_top,
                        //  24: i32 __gr_offs, 28: i32 __vr_offs
                        std::string l_chk    = pfx + "_chk";
                        u32         top_off  = is_fp ? 16u : 8u;
                        u32         offs_off = is_fp ? 28u : 24u;
                        u32         step     = is_fp ? 16u : 8u;

                        std::string r_optr   = "%t" + std::to_string(tmp_id++);
                        std::string r_offs   = "%t" + std::to_string(tmp_id++);
                        std::string r_neg    = "%t" + std::to_string(tmp_id++);
                        std::string r_noffs  = "%t" + std::to_string(tmp_id++);
                        std::string r_fit    = "%t" + std::to_string(tmp_id++);
                        std::string r_tptr   = "%t" + std::to_string(tmp_id++);
                        std::string r_top    = "%t" + std::to_string(tmp_id++);
                        std::string r_off64  = "%t" + std::to_string(tmp_id++);
                        std::string r_raddr  = "%t" + std::to_string(tmp_id++);
                        std::string r_saddr  = "%t" + std::to_string(tmp_id++);
                        std::string r_snext  = "%t" + std::to_string(tmp_id++);
                        std::string r_addr   = "%t" + std::to_string(tmp_id++);

                        os << "  " << r_optr << " = getelementptr i8, ptr " << ap << ", i64 " << offs_off << "\n";
                        os << "  " << r_offs << " = load i32, ptr " << r_optr << ", align 4\n";
                        os << "  " << r_neg << " = icmp slt i32 " << r_offs << ", 0\n";
                        os << "  br i1 " << r_neg << ", label %" << l_chk << ", label %" << l_stk << "\n";

                        os << l_chk << ":\n";
                        os << "  " << r_noffs << " = add i32 " << r_offs << ", " << step << "\n";
                        os << "  store i32 " << r_noffs << ", ptr " << r_optr << ", align 4\n";
                        os << "  " << r_fit << " = icmp sle i32 " << r_noffs << ", 0\n";
                        os << "  br i1 " << r_fit << ", label %" << l_inreg << ", label %" << l_stk << "\n";

                        os << l_inreg << ":\n";
                        os << "  " << r_tptr << " = getelementptr i8, ptr " << ap << ", i64 " << top_off << "\n";
                        os << "  " << r_top << " = load ptr, ptr " << r_tptr << ", align 8\n";
                        os << "  " << r_off64 << " = sext i32 " << r_offs << " to i64\n";
                        os << "  " << r_raddr << " = getelementptr i8, ptr " << r_top << ", i64 " << r_off64 << "\n";
                        os << "  br label %" << l_end << "\n";

                        os << l_stk << ":\n";
                        os << "  " << r_saddr << " = load ptr, ptr " << ap << ", align 8\n";
                        os << "  " << r_snext << " = getelementptr i8, ptr " << r_saddr << ", i64 8\n";
                        os << "  store ptr " << r_snext << ", ptr " << ap << ", align 8\n";
                        os << "  br label %" << l_end << "\n";

                        os << l_end << ":\n";
                        os << "  " << r_addr << " = phi ptr [ " << r_raddr << ", %" << l_inreg
                           << " ], [ " << r_saddr << ", %" << l_stk << " ]\n";
                        os << "  " << dst << " = load " << res_ty << ", ptr " << r_addr << ", align 1\n";
                    } else {
                        // System V AMD64 struct __va_list_tag:
                        //   0: i32 gp_offset, 4: i32 fp_offset,
                        //   8: ptr overflow_arg_area, 16: ptr reg_save_area
                        u32         offs_off = is_fp ? 4u : 0u;
                        u32         max_off  = is_fp ? 160u : 40u;
                        u32         step     = is_fp ? 16u : 8u;

                        std::string r_optr   = "%t" + std::to_string(tmp_id++);
                        std::string r_offs   = "%t" + std::to_string(tmp_id++);
                        std::string r_inreg  = "%t" + std::to_string(tmp_id++);
                        std::string r_rsaptr = "%t" + std::to_string(tmp_id++);
                        std::string r_rsa    = "%t" + std::to_string(tmp_id++);
                        std::string r_off64  = "%t" + std::to_string(tmp_id++);
                        std::string r_raddr  = "%t" + std::to_string(tmp_id++);
                        std::string r_noffs  = "%t" + std::to_string(tmp_id++);
                        std::string r_ovfptr = "%t" + std::to_string(tmp_id++);
                        std::string r_saddr  = "%t" + std::to_string(tmp_id++);
                        std::string r_snext  = "%t" + std::to_string(tmp_id++);
                        std::string r_addr   = "%t" + std::to_string(tmp_id++);

                        os << "  " << r_optr << " = getelementptr i8, ptr " << ap << ", i64 " << offs_off << "\n";
                        os << "  " << r_offs << " = load i32, ptr " << r_optr << ", align 4\n";
                        os << "  " << r_inreg << " = icmp ule i32 " << r_offs << ", " << max_off << "\n";
                        os << "  br i1 " << r_inreg << ", label %" << l_inreg << ", label %" << l_stk << "\n";

                        os << l_inreg << ":\n";
                        os << "  " << r_rsaptr << " = getelementptr i8, ptr " << ap << ", i64 16\n";
                        os << "  " << r_rsa << " = load ptr, ptr " << r_rsaptr << ", align 8\n";
                        os << "  " << r_off64 << " = zext i32 " << r_offs << " to i64\n";
                        os << "  " << r_raddr << " = getelementptr i8, ptr " << r_rsa << ", i64 " << r_off64 << "\n";
                        os << "  " << r_noffs << " = add i32 " << r_offs << ", " << step << "\n";
                        os << "  store i32 " << r_noffs << ", ptr " << r_optr << ", align 4\n";
                        os << "  br label %" << l_end << "\n";

                        os << l_stk << ":\n";
                        os << "  " << r_ovfptr << " = getelementptr i8, ptr " << ap << ", i64 8\n";
                        os << "  " << r_saddr << " = load ptr, ptr " << r_ovfptr << ", align 8\n";
                        os << "  " << r_snext << " = getelementptr i8, ptr " << r_saddr << ", i64 8\n";
                        os << "  store ptr " << r_snext << ", ptr " << r_ovfptr << ", align 8\n";
                        os << "  br label %" << l_end << "\n";

                        os << l_end << ":\n";
                        os << "  " << r_addr << " = phi ptr [ " << r_raddr << ", %" << l_inreg
                           << " ], [ " << r_saddr << ", %" << l_stk << " ]\n";
                        os << "  " << dst << " = load " << res_ty << ", ptr " << r_addr << ", align 1\n";
                    }
                    break;
                }

                case op_t::simd: {
                    auto lane_info = [](simd_lane_t ln, std::string& ety, u32& ebytes, bool& is_fp, bool& is_u) {
                        is_fp = false;
                        is_u  = false;
                        switch (ln) {
                        case simd_lane_t::u8:  ety = "i8";     ebytes = 1u; is_u  = true; break;
                        case simd_lane_t::s8:  ety = "i8";     ebytes = 1u; break;
                        case simd_lane_t::u16: ety = "i16";    ebytes = 2u; is_u  = true; break;
                        case simd_lane_t::s16: ety = "i16";    ebytes = 2u; break;
                        case simd_lane_t::u32: ety = "i32";    ebytes = 4u; is_u  = true; break;
                        case simd_lane_t::s32: ety = "i32";    ebytes = 4u; break;
                        case simd_lane_t::u64: ety = "i64";    ebytes = 8u; is_u  = true; break;
                        case simd_lane_t::s64: ety = "i64";    ebytes = 8u; break;
                        case simd_lane_t::f32: ety = "float";  ebytes = 4u; is_fp = true; break;
                        case simd_lane_t::f64: ety = "double"; ebytes = 8u; is_fp = true; break;
                        }
                    };
                    std::string ety;
                    u32         ebytes = 1u;
                    bool        is_fp  = false;
                    bool        is_u   = false;
                    simd_op_t   sop    = ins.simd_op();
                    simd_lane_t ln     = ins.simd_lane();
                    u16         imm    = ins.simd_imm();
                    lane_info(ln, ety, ebytes, is_fp, is_u);

                    auto raw_ty_of = [](val_ty_t t) -> std::string {
                        return t == val_ty_t::v64 ? "<8 x i8>" : "<16 x i8>";
                    };
                    auto vty_str = [&](u32 total_bytes, std::string_view el) -> std::string {
                        return "<" + std::to_string(total_bytes / ebytes) + " x " + std::string(el) + ">";
                    };
                    auto cast_in = [&](u32 idx, const std::string& target_vty) -> std::string {
                        std::string raw = raw_ty_of(fn.insts[fn.inst_op(ins, idx)].ty);
                        if (raw == target_vty)
                            return op_ref(idx);
                        std::string t = "%t" + std::to_string(tmp_id++);
                        os << "  " << t << " = bitcast " << raw << " " << op_ref(idx) << " to " << target_vty << "\n";
                        return t;
                    };
                    auto cast_out = [&](const std::string& val, const std::string& from_vty) {
                        if (from_vty == res_ty) {
                            // Alias via select/bitcast identity to bind `dst`.
                            os << "  " << dst << " = bitcast " << from_vty << " " << val << " to " << res_ty << "\n";
                        } else {
                            os << "  " << dst << " = bitcast " << from_vty << " " << val << " to " << res_ty << "\n";
                        }
                    };

                    u32         vbytes = is_vec_ty(ins.ty) ? val_ty_bytes(ins.ty)
                                                           : val_ty_bytes(fn.insts[fn.inst_op(ins, 0)].ty);
                    u32         nlanes = vbytes / ebytes;
                    std::string vty    = vty_str(vbytes, ety);
                    std::string shuf_z = "<" + std::to_string(nlanes) + " x i32> zeroinitializer";

                    switch (sop) {
                    case simd_op_t::dup: {
                        std::string t1 = "%t" + std::to_string(tmp_id++);
                        std::string t2 = "%t" + std::to_string(tmp_id++);
                        os << "  " << t1 << " = insertelement " << vty << " poison, " << ety << " " << op_ref(0) << ", i32 0\n";
                        os << "  " << t2 << " = shufflevector " << vty << " " << t1 << ", " << vty << " poison, " << shuf_z << "\n";
                        cast_out(t2, vty);
                        break;
                    }
                    case simd_op_t::add:
                    case simd_op_t::sub:
                    case simd_op_t::mul:
                    case simd_op_t::div: {
                        std::string a  = cast_in(0, vty);
                        std::string b  = cast_in(1, vty);
                        std::string t  = "%t" + std::to_string(tmp_id++);
                        const char* op = (sop == simd_op_t::add) ? (is_fp ? "fadd" : "add")
                                       : (sop == simd_op_t::sub) ? (is_fp ? "fsub" : "sub")
                                       : (sop == simd_op_t::mul) ? (is_fp ? "fmul" : "mul")
                                                                 : (is_fp ? "fdiv" : (is_u ? "udiv" : "sdiv"));
                        os << "  " << t << " = " << op << " " << vty << " " << a << ", " << b << "\n";
                        cast_out(t, vty);
                        break;
                    }
                    case simd_op_t::and_op:
                    case simd_op_t::or_op:
                    case simd_op_t::xor_op: {
                        const char* op = (sop == simd_op_t::and_op) ? "and"
                                       : (sop == simd_op_t::or_op)  ? "or" : "xor";
                        os << "  " << dst << " = " << op << " " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n";
                        break;
                    }
                    case simd_op_t::bic: {
                        std::string inv = "%t" + std::to_string(tmp_id++);
                        os << "  " << inv << " = xor " << res_ty << " " << op_ref(1) << ", <";
                        for (u32 k = 0u; k < vbytes; ++k) os << (k ? ", " : "") << "i8 -1";
                        os << ">\n";
                        os << "  " << dst << " = and " << res_ty << " " << op_ref(0) << ", " << inv << "\n";
                        break;
                    }
                    case simd_op_t::not_op: {
                        os << "  " << dst << " = xor " << res_ty << " " << op_ref(0) << ", <";
                        for (u32 k = 0u; k < vbytes; ++k) os << (k ? ", " : "") << "i8 -1";
                        os << ">\n";
                        break;
                    }
                    case simd_op_t::bsl: {
                        std::string inv = "%t" + std::to_string(tmp_id++);
                        std::string t1  = "%t" + std::to_string(tmp_id++);
                        std::string t2  = "%t" + std::to_string(tmp_id++);
                        os << "  " << inv << " = xor " << res_ty << " " << op_ref(0) << ", <";
                        for (u32 k = 0u; k < vbytes; ++k) os << (k ? ", " : "") << "i8 -1";
                        os << ">\n";
                        os << "  " << t1 << " = and " << res_ty << " " << op_ref(0) << ", " << op_ref(1) << "\n";
                        os << "  " << t2 << " = and " << res_ty << " " << inv << ", " << op_ref(2) << "\n";
                        os << "  " << dst << " = or " << res_ty << " " << t1 << ", " << t2 << "\n";
                        break;
                    }
                    case simd_op_t::ceq:
                    case simd_op_t::cgt:
                    case simd_op_t::cge:
                    case simd_op_t::clt:
                    case simd_op_t::cle:
                    case simd_op_t::tst: {
                        std::string a    = cast_in(0, vty);
                        std::string b    = cast_in(1, vty);
                        std::string mty  = "<" + std::to_string(nlanes) + " x i" + std::to_string(ebytes * 8u) + ">";
                        std::string bty  = "<" + std::to_string(nlanes) + " x i1>";
                        std::string cmp  = "%t" + std::to_string(tmp_id++);
                        std::string ext  = "%t" + std::to_string(tmp_id++);
                        if (sop == simd_op_t::tst) {
                            std::string av = "%t" + std::to_string(tmp_id++);
                            os << "  " << av << " = and " << vty << " " << a << ", " << b << "\n";
                            os << "  " << cmp << " = icmp ne " << vty << " " << av << ", zeroinitializer\n";
                        } else if (is_fp) {
                            const char* pr = (sop == simd_op_t::ceq) ? "oeq"
                                           : (sop == simd_op_t::cgt) ? "ogt"
                                           : (sop == simd_op_t::cge) ? "oge"
                                           : (sop == simd_op_t::clt) ? "olt" : "ole";
                            os << "  " << cmp << " = fcmp " << pr << " " << vty << " " << a << ", " << b << "\n";
                        } else {
                            const char* pr = (sop == simd_op_t::ceq) ? "eq"
                                           : (sop == simd_op_t::cgt) ? (is_u ? "ugt" : "sgt")
                                           : (sop == simd_op_t::cge) ? (is_u ? "uge" : "sge")
                                           : (sop == simd_op_t::clt) ? (is_u ? "ult" : "slt")
                                                                     : (is_u ? "ule" : "sle");
                            os << "  " << cmp << " = icmp " << pr << " " << vty << " " << a << ", " << b << "\n";
                        }
                        os << "  " << ext << " = sext " << bty << " " << cmp << " to " << mty << "\n";
                        cast_out(ext, mty);
                        break;
                    }
                    case simd_op_t::min_op:
                    case simd_op_t::max_op: {
                        std::string a   = cast_in(0, vty);
                        std::string b   = cast_in(1, vty);
                        std::string cmp = "%t" + std::to_string(tmp_id++);
                        std::string sel = "%t" + std::to_string(tmp_id++);
                        bool        gt  = (sop == simd_op_t::max_op);
                        if (is_fp)
                            os << "  " << cmp << " = fcmp " << (gt ? "ogt" : "olt") << " " << vty << " " << a << ", " << b << "\n";
                        else
                            os << "  " << cmp << " = icmp " << (gt ? (is_u ? "ugt" : "sgt") : (is_u ? "ult" : "slt"))
                               << " " << vty << " " << a << ", " << b << "\n";
                        os << "  " << sel << " = select <" << nlanes << " x i1> " << cmp << ", " << vty << " " << a << ", " << vty << " " << b << "\n";
                        cast_out(sel, vty);
                        break;
                    }
                    case simd_op_t::neg: {
                        std::string a = cast_in(0, vty);
                        std::string t = "%t" + std::to_string(tmp_id++);
                        if (is_fp)
                            os << "  " << t << " = fneg " << vty << " " << a << "\n";
                        else
                            os << "  " << t << " = sub " << vty << " zeroinitializer, " << a << "\n";
                        cast_out(t, vty);
                        break;
                    }
                    case simd_op_t::abs: {
                        std::string a   = cast_in(0, vty);
                        std::string neg = "%t" + std::to_string(tmp_id++);
                        std::string cmp = "%t" + std::to_string(tmp_id++);
                        std::string sel = "%t" + std::to_string(tmp_id++);
                        if (is_fp) {
                            os << "  " << neg << " = fneg " << vty << " " << a << "\n";
                            os << "  " << cmp << " = fcmp olt " << vty << " " << a << ", zeroinitializer\n";
                        } else {
                            os << "  " << neg << " = sub " << vty << " zeroinitializer, " << a << "\n";
                            os << "  " << cmp << " = icmp slt " << vty << " " << a << ", zeroinitializer\n";
                        }
                        os << "  " << sel << " = select <" << nlanes << " x i1> " << cmp << ", " << vty << " " << neg << ", " << vty << " " << a << "\n";
                        cast_out(sel, vty);
                        break;
                    }
                    case simd_op_t::sqrt: {
                        if (ebytes == 4u) m_need_sqrt_f32 = true;
                        else              m_need_sqrt_f64 = true;
                        std::string a = cast_in(0, vty);
                        std::string cur = "poison";
                        for (u32 k = 0u; k < nlanes; ++k) {
                            std::string e0 = "%t" + std::to_string(tmp_id++);
                            std::string s0 = "%t" + std::to_string(tmp_id++);
                            std::string nx = "%t" + std::to_string(tmp_id++);
                            os << "  " << e0 << " = extractelement " << vty << " " << a << ", i32 " << k << "\n";
                            os << "  " << s0 << " = call " << ety << " @llvm.sqrt." << (ebytes == 4u ? "f32" : "f64") << "(" << ety << " " << e0 << ")\n";
                            os << "  " << nx << " = insertelement " << vty << " " << cur << ", " << ety << " " << s0 << ", i32 " << k << "\n";
                            cur = nx;
                        }
                        cast_out(cur, vty);
                        break;
                    }
                    case simd_op_t::fma: {
                        std::string a = cast_in(0, vty);
                        std::string b = cast_in(1, vty);
                        std::string c = cast_in(2, vty);
                        std::string m = "%t" + std::to_string(tmp_id++);
                        std::string r = "%t" + std::to_string(tmp_id++);
                        os << "  " << m << " = " << (is_fp ? "fmul" : "mul") << " " << vty << " " << b << ", " << c << "\n";
                        os << "  " << r << " = " << (is_fp ? "fadd" : "add") << " " << vty << " " << a << ", " << m << "\n";
                        cast_out(r, vty);
                        break;
                    }
                    case simd_op_t::shl_n:
                    case simd_op_t::shr_n: {
                        std::string a  = cast_in(0, vty);
                        std::string t  = "%t" + std::to_string(tmp_id++);
                        const char* op = (sop == simd_op_t::shl_n) ? "shl" : (is_u ? "lshr" : "ashr");
                        os << "  " << t << " = " << op << " " << vty << " " << a << ", <";
                        for (u32 k = 0u; k < nlanes; ++k) os << (k ? ", " : "") << ety << " " << imm;
                        os << ">\n";
                        cast_out(t, vty);
                        break;
                    }
                    case simd_op_t::shrn_n: {
                        u32         src_bytes = val_ty_bytes(fn.insts[fn.inst_op(ins, 0)].ty);
                        u32         slanes    = src_bytes / ebytes;
                        std::string svty      = "<" + std::to_string(slanes) + " x " + ety + ">";
                        std::string nety      = "i" + std::to_string(ebytes * 4u);
                        std::string nvty      = "<" + std::to_string(slanes) + " x " + nety + ">";
                        std::string a         = cast_in(0, svty);
                        std::string sh        = "%t" + std::to_string(tmp_id++);
                        std::string tr        = "%t" + std::to_string(tmp_id++);
                        os << "  " << sh << " = " << (is_u ? "lshr" : "ashr") << " " << svty << " " << a << ", <";
                        for (u32 k = 0u; k < slanes; ++k) os << (k ? ", " : "") << ety << " " << imm;
                        os << ">\n";
                        os << "  " << tr << " = trunc " << svty << " " << sh << " to " << nvty << "\n";
                        cast_out(tr, nvty);
                        break;
                    }
                    case simd_op_t::zip1:
                    case simd_op_t::zip2:
                    case simd_op_t::uzp1:
                    case simd_op_t::uzp2:
                    case simd_op_t::trn1:
                    case simd_op_t::trn2: {
                        std::string a = cast_in(0, vty);
                        std::string b = cast_in(1, vty);
                        std::string t = "%t" + std::to_string(tmp_id++);
                        os << "  " << t << " = shufflevector " << vty << " " << a << ", " << vty << " " << b << ", <"
                           << nlanes << " x i32> <";
                        for (u32 k = 0u; k < nlanes; ++k) {
                            u32 idx = 0u;
                            if (sop == simd_op_t::zip1)      idx = (k & 1u) ? (nlanes + k / 2u) : (k / 2u);
                            else if (sop == simd_op_t::zip2) idx = (k & 1u) ? (nlanes + nlanes / 2u + k / 2u) : (nlanes / 2u + k / 2u);
                            else if (sop == simd_op_t::uzp1) idx = k * 2u;
                            else if (sop == simd_op_t::uzp2) idx = k * 2u + 1u;
                            else if (sop == simd_op_t::trn1) idx = (k & 1u) ? (nlanes + k - 1u) : k;
                            else                             idx = (k & 1u) ? (nlanes + k) : (k + 1u);
                            os << (k ? ", " : "") << "i32 " << idx;
                        }
                        os << ">\n";
                        cast_out(t, vty);
                        break;
                    }
                    case simd_op_t::ext: {
                        std::string a = cast_in(0, vty);
                        std::string b = cast_in(1, vty);
                        std::string t = "%t" + std::to_string(tmp_id++);
                        os << "  " << t << " = shufflevector " << vty << " " << a << ", " << vty << " " << b << ", <"
                           << nlanes << " x i32> <";
                        for (u32 k = 0u; k < nlanes; ++k)
                            os << (k ? ", " : "") << "i32 " << ((imm + k) % (2u * nlanes));
                        os << ">\n";
                        cast_out(t, vty);
                        break;
                    }
                    case simd_op_t::rev16:
                    case simd_op_t::rev32:
                    case simd_op_t::rev64: {
                        u32 grp = (sop == simd_op_t::rev16 ? 2u : (sop == simd_op_t::rev32 ? 4u : 8u)) / ebytes;
                        if (grp < 1u) grp = 1u;
                        std::string a = cast_in(0, vty);
                        std::string t = "%t" + std::to_string(tmp_id++);
                        os << "  " << t << " = shufflevector " << vty << " " << a << ", " << vty << " poison, <"
                           << nlanes << " x i32> <";
                        for (u32 k = 0u; k < nlanes; ++k) {
                            u32 base = (k / grp) * grp;
                            u32 idx  = base + (grp - 1u - (k % grp));
                            os << (k ? ", " : "") << "i32 " << idx;
                        }
                        os << ">\n";
                        cast_out(t, vty);
                        break;
                    }
                    case simd_op_t::combine: {
                        os << "  " << dst << " = shufflevector <8 x i8> " << op_ref(0) << ", <8 x i8> " << op_ref(1)
                           << ", <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, "
                              "i32 8, i32 9, i32 10, i32 11, i32 12, i32 13, i32 14, i32 15>\n";
                        break;
                    }
                    case simd_op_t::get_low: {
                        os << "  " << dst << " = shufflevector <16 x i8> " << op_ref(0)
                           << ", <16 x i8> poison, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7>\n";
                        break;
                    }
                    case simd_op_t::get_high: {
                        os << "  " << dst << " = shufflevector <16 x i8> " << op_ref(0)
                           << ", <16 x i8> poison, <8 x i32> <i32 8, i32 9, i32 10, i32 11, i32 12, i32 13, i32 14, i32 15>\n";
                        break;
                    }
                    case simd_op_t::get_lane: {
                        std::string a = cast_in(0, vty);
                        os << "  " << dst << " = extractelement " << vty << " " << a << ", i32 " << imm << "\n";
                        break;
                    }
                    case simd_op_t::set_lane: {
                        std::string a = cast_in(0, vty);
                        std::string t = "%t" + std::to_string(tmp_id++);
                        os << "  " << t << " = insertelement " << vty << " " << a << ", " << ety << " " << op_ref(1)
                           << ", i32 " << imm << "\n";
                        cast_out(t, vty);
                        break;
                    }
                    case simd_op_t::addv:
                    case simd_op_t::maxv:
                    case simd_op_t::minv: {
                        std::string a   = cast_in(0, vty);
                        std::string acc = "%t" + std::to_string(tmp_id++);
                        os << "  " << acc << " = extractelement " << vty << " " << a << ", i32 0\n";
                        for (u32 k = 1u; k < nlanes; ++k) {
                            std::string el = "%t" + std::to_string(tmp_id++);
                            std::string nx = "%t" + std::to_string(tmp_id++);
                            os << "  " << el << " = extractelement " << vty << " " << a << ", i32 " << k << "\n";
                            if (sop == simd_op_t::addv) {
                                os << "  " << nx << " = " << (is_fp ? "fadd" : "add") << " " << ety << " " << acc << ", " << el << "\n";
                            } else {
                                std::string c = "%t" + std::to_string(tmp_id++);
                                bool        g = (sop == simd_op_t::maxv);
                                if (is_fp)
                                    os << "  " << c << " = fcmp " << (g ? "ogt" : "olt") << " " << ety << " " << el << ", " << acc << "\n";
                                else
                                    os << "  " << c << " = icmp " << (g ? (is_u ? "ugt" : "sgt") : (is_u ? "ult" : "slt"))
                                       << " " << ety << " " << el << ", " << acc << "\n";
                                os << "  " << nx << " = select i1 " << c << ", " << ety << " " << el << ", " << ety << " " << acc << "\n";
                            }
                            acc = nx;
                        }
                        if (is_fp)
                            os << "  " << dst << " = fadd " << ety << " " << acc << ", 0.0\n";
                        else
                            os << "  " << dst << " = add " << ety << " " << acc << ", 0\n";
                        break;
                    }
                    case simd_op_t::padd: {
                        std::string a  = cast_in(0, vty);
                        std::string b  = cast_in(1, vty);
                        std::string ev = "%t" + std::to_string(tmp_id++);
                        std::string od = "%t" + std::to_string(tmp_id++);
                        std::string r  = "%t" + std::to_string(tmp_id++);
                        os << "  " << ev << " = shufflevector " << vty << " " << a << ", " << vty << " " << b << ", <" << nlanes << " x i32> <";
                        for (u32 k = 0u; k < nlanes; ++k) os << (k ? ", " : "") << "i32 " << (k * 2u);
                        os << ">\n";
                        os << "  " << od << " = shufflevector " << vty << " " << a << ", " << vty << " " << b << ", <" << nlanes << " x i32> <";
                        for (u32 k = 0u; k < nlanes; ++k) os << (k ? ", " : "") << "i32 " << (k * 2u + 1u);
                        os << ">\n";
                        os << "  " << r << " = " << (is_fp ? "fadd" : "add") << " " << vty << " " << ev << ", " << od << "\n";
                        cast_out(r, vty);
                        break;
                    }
                    case simd_op_t::paddl: {
                        std::string a    = cast_in(0, vty);
                        u32         half = nlanes / 2u;
                        std::string hvty = "<" + std::to_string(half) + " x " + ety + ">";
                        std::string wety = "i" + std::to_string(ebytes * 16u);
                        std::string wvty = "<" + std::to_string(half) + " x " + wety + ">";
                        std::string ev   = "%t" + std::to_string(tmp_id++);
                        std::string od   = "%t" + std::to_string(tmp_id++);
                        std::string evw  = "%t" + std::to_string(tmp_id++);
                        std::string odw  = "%t" + std::to_string(tmp_id++);
                        std::string r    = "%t" + std::to_string(tmp_id++);
                        os << "  " << ev << " = shufflevector " << vty << " " << a << ", " << vty << " poison, <" << half << " x i32> <";
                        for (u32 k = 0u; k < half; ++k) os << (k ? ", " : "") << "i32 " << (k * 2u);
                        os << ">\n";
                        os << "  " << od << " = shufflevector " << vty << " " << a << ", " << vty << " poison, <" << half << " x i32> <";
                        for (u32 k = 0u; k < half; ++k) os << (k ? ", " : "") << "i32 " << (k * 2u + 1u);
                        os << ">\n";
                        os << "  " << evw << " = " << (is_u ? "zext" : "sext") << " " << hvty << " " << ev << " to " << wvty << "\n";
                        os << "  " << odw << " = " << (is_u ? "zext" : "sext") << " " << hvty << " " << od << " to " << wvty << "\n";
                        os << "  " << r << " = add " << wvty << " " << evw << ", " << odw << "\n";
                        cast_out(r, wvty);
                        break;
                    }
                    }
                    break;
                }

                case op_t::select:
                    os << "  " << dst << " = select i1 " << op_ref(0) << ", " << res_ty << " "
                       << op_ref(1) << ", " << res_ty << " " << op_ref(2) << "\n";
                    break;

                case op_t::phi: {
                    os << "  " << dst << " = phi " << res_ty << " ";
                    auto pins = fn.phi_in(ins);
                    for (std::size_t k = 0u; k < pins.size(); ++k) {
                        if (k > 0u) os << ", ";
                        os << "[ " << val_ref(fn, pins[k].val_id, param_names)
                           << ", %" << block_exit_label[pins[k].block_id] << " ]";
                    }
                    os << "\n";
                    break;
                }

                case op_t::call:
                case op_t::invoke: {
                    bool             is_inv = (ins.op == op_t::invoke);
                    const abi_sig_t& csig   = ins.sig_id != invalid_id
                                                  ? m_mod.sigs[ins.sig_id]
                                                  : m_mod.funcs[ins.target_id].sig;

                    std::size_t arg_off    = 0u;
                    std::string callee_str;
                    if (ins.target_id != invalid_id) {
                        callee_str = "@" + m_mod.funcs[ins.target_id].name;
                    } else {
                        callee_str = op_ref(0);
                        arg_off    = 1u;
                    }

                    std::string ret_dst_ptr;
                    if (csig.ret.kind == abi_kind_t::sret || csig.ret.kind == abi_kind_t::coerce)
                        ret_dst_ptr = op_ref(arg_off++);

                    std::vector<std::string> call_args;
                    std::vector<std::string> fn_param_tys;

                    if (csig.ret.kind == abi_kind_t::sret) {
                        fn_param_tys.push_back("ptr");
                        call_args.push_back(llvm_param_ty(csig.ret, true) + " " + ret_dst_ptr);
                    }

                    for (std::size_t pi = 0u; pi < csig.params.size(); ++pi) {
                        const abi_arg_t& pa = csig.params[pi];
                        if (pa.kind == abi_kind_t::ignore)
                            continue;
                        fn_param_tys.push_back(llvm_param_ty(pa, false));

                        std::string aval = op_ref(arg_off++);
                        if (pa.kind == abi_kind_t::coerce) {
                            u32         cbytes = coerce_byte_size(pa);
                            std::string cty    = llvm_coerce_ty(pa);
                            std::string carg   = "%t" + std::to_string(tmp_id++);
                            if (pa.size < cbytes) {
                                m_need_memset = true;
                                m_need_memcpy = true;
                                os << "  call void @llvm.memset.p0.i64(ptr %__xf_abi_tmp, i8 0, i64 "
                                   << cbytes << ", i1 false)\n";
                                os << "  call void @llvm.memcpy.p0.p0.i64(ptr %__xf_abi_tmp, ptr "
                                   << aval << ", i64 " << pa.size << ", i1 false)\n";
                                os << "  " << carg << " = load " << cty << ", ptr %__xf_abi_tmp, align 8\n";
                            } else {
                                os << "  " << carg << " = load " << cty << ", ptr " << aval << ", align 1\n";
                            }
                            call_args.push_back(cty + " " + carg);
                        } else {
                            call_args.push_back(llvm_param_ty(pa, true) + " " + aval);
                        }
                    }

                    while (arg_off < ops.size()) {
                        std::string vty  = op_ty(arg_off);
                        std::string vval = op_ref(arg_off);
                        call_args.push_back(vty + " " + vval);
                        ++arg_off;
                    }

                    std::string fnty_sig;
                    if (csig.is_variadic || ins.target_id == invalid_id) {
                        fnty_sig = llvm_ret_ty_bare(csig.ret) + " (";
                        for (std::size_t k = 0u; k < fn_param_tys.size(); ++k) {
                            if (k > 0u) fnty_sig += ", ";
                            fnty_sig += fn_param_tys[k];
                        }
                        if (csig.is_variadic) {
                            if (!fn_param_tys.empty()) fnty_sig += ", ";
                            fnty_sig += "...";
                        }
                        fnty_sig += ")";
                    } else {
                        fnty_sig = llvm_ret_ty(csig.ret);
                    }

                    std::string kw = is_inv ? "invoke " : "call ";
                    std::string call_res;
                    if (csig.ret.kind == abi_kind_t::direct) {
                        os << "  " << dst << " = " << kw << fnty_sig << " " << callee_str << "(";
                    } else if (csig.ret.kind == abi_kind_t::coerce) {
                        call_res = "%t" + std::to_string(tmp_id++);
                        os << "  " << call_res << " = " << kw << fnty_sig << " " << callee_str << "(";
                    } else {
                        os << "  " << kw << fnty_sig << " " << callee_str << "(";
                    }

                    for (std::size_t k = 0u; k < call_args.size(); ++k) {
                        if (k > 0u) os << ", ";
                        os << call_args[k];
                    }
                    os << ")";

                    if (is_inv) {
                        std::string norm_lbl = (csig.ret.kind == abi_kind_t::coerce)
                                                   ? ("b" + std::to_string(b.id) + "_inv" + std::to_string(iid) + "_norm")
                                                   : ("b" + std::to_string(ins.bb_true()));
                        os << " to label %" << norm_lbl << " unwind label %b" << ins.bb_false() << "\n";
                        if (csig.ret.kind == abi_kind_t::coerce)
                            os << norm_lbl << ":\n";
                    } else {
                        os << "\n";
                    }

                    if (csig.ret.kind == abi_kind_t::coerce) {
                        u32         cbytes = coerce_byte_size(csig.ret);
                        std::string cty    = llvm_coerce_ty(csig.ret);
                        if (csig.ret.size < cbytes) {
                            m_need_memcpy = true;
                            os << "  store " << cty << " " << call_res << ", ptr %__xf_abi_tmp, align 8\n";
                            os << "  call void @llvm.memcpy.p0.p0.i64(ptr " << ret_dst_ptr
                               << ", ptr %__xf_abi_tmp, i64 " << csig.ret.size << ", i1 false)\n";
                        } else {
                            os << "  store " << cty << " " << call_res << ", ptr " << ret_dst_ptr
                               << ", align 1\n";
                        }
                        if (is_inv)
                            os << "  br label %b" << ins.bb_true() << "\n";
                    }
                    break;
                }

                case op_t::landingpad: {
                    std::string lp = "%lp" + std::to_string(iid);
                    os << "  " << lp << " = landingpad { ptr, i32 }\n";
                    if (ins.lp_cleanup())
                        os << "    cleanup\n";
                    for (u32 cg : fn.catch_globals(ins)) {
                        if (cg == invalid_id)
                            os << "    catch ptr null\n";
                        else
                            os << "    catch ptr @" << m_mod.globals[cg].name << "\n";
                    }
                    os << "  " << dst << " = extractvalue { ptr, i32 } " << lp << ", 0\n";
                    os << "  %sel" << iid << " = extractvalue { ptr, i32 } " << lp << ", 1\n";
                    break;
                }

                case op_t::eh_typeid:
                    m_need_eh_typeid = true;
                    os << "  " << dst << " = call i32 @llvm.eh.typeid.for.p0(ptr @"
                       << m_mod.globals[ins.target_id].name << ")\n";
                    break;

                case op_t::resume: {
                    std::string r0 = "%t" + std::to_string(tmp_id++);
                    std::string r1 = "%t" + std::to_string(tmp_id++);
                    os << "  " << r0 << " = insertvalue { ptr, i32 } poison, ptr " << op_ref(0) << ", 0\n";
                    os << "  " << r1 << " = insertvalue { ptr, i32 } " << r0 << ", i32 " << op_ref(1) << ", 1\n";
                    os << "  resume { ptr, i32 } " << r1 << "\n";
                    break;
                }

                case op_t::br:
                    os << "  br label %b" << ins.bb_true() << "\n";
                    break;

                case op_t::cond_br:
                    os << "  br i1 " << op_ref(0) << ", label %b" << ins.bb_true()
                       << ", label %b" << ins.bb_false() << "\n";
                    break;

                case op_t::switch_op:
                    os << "  switch " << op_ty(0) << " " << op_ref(0)
                       << ", label %b" << ins.bb_true() << " [\n";
                    for (const auto& c : fn.switch_cases(ins))
                        os << "    " << op_ty(0) << " " << c.value << ", label %b" << c.block_id << "\n";
                    os << "  ]\n";
                    break;

                case op_t::ret:
                    if (fn.sig.ret.kind == abi_kind_t::ignore || fn.sig.ret.kind == abi_kind_t::sret) {
                        os << "  ret void\n";
                    } else if (fn.sig.ret.kind == abi_kind_t::direct) {
                        os << "  ret " << llvm_val_ty(fn.sig.ret.direct_ty) << " " << op_ref(0) << "\n";
                    } else if (fn.sig.ret.kind == abi_kind_t::coerce) {
                        u32         cbytes = coerce_byte_size(fn.sig.ret);
                        std::string cty    = llvm_coerce_ty(fn.sig.ret);
                        std::string rval   = "%t" + std::to_string(tmp_id++);
                        if (fn.sig.ret.size < cbytes) {
                            m_need_memset = true;
                            m_need_memcpy = true;
                            os << "  call void @llvm.memset.p0.i64(ptr %__xf_abi_tmp, i8 0, i64 "
                               << cbytes << ", i1 false)\n";
                            os << "  call void @llvm.memcpy.p0.p0.i64(ptr %__xf_abi_tmp, ptr "
                               << op_ref(0) << ", i64 " << fn.sig.ret.size << ", i1 false)\n";
                            os << "  " << rval << " = load " << cty << ", ptr %__xf_abi_tmp, align 8\n";
                        } else {
                            os << "  " << rval << " = load " << cty << ", ptr " << op_ref(0) << ", align 1\n";
                        }
                        os << "  ret " << cty << " " << rval << "\n";
                    }
                    break;

                case op_t::unreachable:
                    os << "  unreachable\n";
                    break;

                default:
                    os << "  unreachable\n";
                    break;
                }
            }
        }

        os << "}\n";
    }

    const module_t&       m_mod;
    std::set<std::string> m_comdats;
    bool                  m_need_memcpy    = false;
    bool                  m_need_memset    = false;
    bool                  m_need_va_start  = false;
    bool                  m_need_va_end    = false;
    bool                  m_need_va_copy   = false;
    bool                  m_need_trap      = false;
    bool                  m_need_eh_typeid = false;
    bool                  m_need_sqrt_f32  = false;
    bool                  m_need_sqrt_f64  = false;
};

} // namespace

std::string emit_llvm_ir(const ir::module_t& mod) {
    llvm_emitter_t emitter(mod);

    return emitter.emit();
}

} // namespace xf::backend
