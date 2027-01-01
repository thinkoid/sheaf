#include "xf/ir/ir.hh"

#include <charconv>
#include <cstdlib>
#include <iomanip>
#include <sstream>
#include <unordered_map>

namespace xf::ir {

namespace {

std::string_view ty_name(val_ty_t t) noexcept {
    switch (t) {
    case val_ty_t::void_ty: return "void";
    case val_ty_t::i1:      return "i1";
    case val_ty_t::i8:      return "i8";
    case val_ty_t::i16:     return "i16";
    case val_ty_t::i32:     return "i32";
    case val_ty_t::i64:     return "i64";
    case val_ty_t::i128:    return "i128";
    case val_ty_t::ptr:     return "ptr";
    case val_ty_t::f32:     return "f32";
    case val_ty_t::f64:     return "f64";
    case val_ty_t::v64:     return "v64";
    case val_ty_t::v128:    return "v128";
    case val_ty_t::v256:    return "v256";
    }

    return "void";
}

bool parse_ty_name(std::string_view s, val_ty_t& out) noexcept {
    if (s == "void") { out = val_ty_t::void_ty; return true; }
    if (s == "i1")   { out = val_ty_t::i1;      return true; }
    if (s == "i8")   { out = val_ty_t::i8;      return true; }
    if (s == "i16")  { out = val_ty_t::i16;     return true; }
    if (s == "i32")  { out = val_ty_t::i32;     return true; }
    if (s == "i64")  { out = val_ty_t::i64;     return true; }
    if (s == "i128") { out = val_ty_t::i128;    return true; }
    if (s == "ptr")  { out = val_ty_t::ptr;     return true; }
    if (s == "f32")  { out = val_ty_t::f32;     return true; }
    if (s == "f64")  { out = val_ty_t::f64;     return true; }
    if (s == "v64")  { out = val_ty_t::v64;     return true; }
    if (s == "v128") { out = val_ty_t::v128;    return true; }
    if (s == "v256") { out = val_ty_t::v256;    return true; }

    return false;
}

std::string_view op_name(op_t op) noexcept {
    switch (op) {
    case op_t::const_int:    return "const_int";
    case op_t::const_float:  return "const_float";
    case op_t::const_null:   return "const_null";
    case op_t::undef:        return "undef";
    case op_t::param:        return "param";
    case op_t::global_addr:  return "global_addr";
    case op_t::func_addr:    return "func_addr";
    case op_t::alloca_op:    return "alloca";
    case op_t::add:          return "add";
    case op_t::sub:          return "sub";
    case op_t::mul:          return "mul";
    case op_t::sdiv:         return "sdiv";
    case op_t::udiv:         return "udiv";
    case op_t::srem:         return "srem";
    case op_t::urem:         return "urem";
    case op_t::shl:          return "shl";
    case op_t::lshr:         return "lshr";
    case op_t::ashr:         return "ashr";
    case op_t::and_op:       return "and";
    case op_t::or_op:        return "or";
    case op_t::xor_op:       return "xor";
    case op_t::fadd:         return "fadd";
    case op_t::fsub:         return "fsub";
    case op_t::fmul:         return "fmul";
    case op_t::fdiv:         return "fdiv";
    case op_t::fneg:         return "fneg";
    case op_t::icmp_eq:      return "icmp_eq";
    case op_t::icmp_ne:      return "icmp_ne";
    case op_t::icmp_slt:     return "icmp_slt";
    case op_t::icmp_sle:     return "icmp_sle";
    case op_t::icmp_sgt:     return "icmp_sgt";
    case op_t::icmp_sge:     return "icmp_sge";
    case op_t::icmp_ult:     return "icmp_ult";
    case op_t::icmp_ule:     return "icmp_ule";
    case op_t::icmp_ugt:     return "icmp_ugt";
    case op_t::icmp_uge:     return "icmp_uge";
    case op_t::fcmp_oeq:     return "fcmp_oeq";
    case op_t::fcmp_one:     return "fcmp_one";
    case op_t::fcmp_une:     return "fcmp_une";
    case op_t::fcmp_olt:     return "fcmp_olt";
    case op_t::fcmp_ole:     return "fcmp_ole";
    case op_t::fcmp_ogt:     return "fcmp_ogt";
    case op_t::fcmp_oge:     return "fcmp_oge";
    case op_t::trunc:        return "trunc";
    case op_t::zext:         return "zext";
    case op_t::sext:         return "sext";
    case op_t::fptrunc:      return "fptrunc";
    case op_t::fpext:        return "fpext";
    case op_t::sitofp:       return "sitofp";
    case op_t::uitofp:       return "uitofp";
    case op_t::fptosi:       return "fptosi";
    case op_t::fptoui:       return "fptoui";
    case op_t::ptrtoint:     return "ptrtoint";
    case op_t::inttoptr:     return "inttoptr";
    case op_t::bitcast:      return "bitcast";
    case op_t::load:         return "load";
    case op_t::store:        return "store";
    case op_t::gep_bytes:    return "gep_bytes";
    case op_t::memcpy_op:    return "memcpy";
    case op_t::memset_op:    return "memset";
    case op_t::atomic_load:  return "atomic_load";
    case op_t::atomic_store: return "atomic_store";
    case op_t::atomic_rmw:   return "atomic_rmw";
    case op_t::atomic_cas:   return "atomic_cas";
    case op_t::fence:        return "fence";
    case op_t::trap:         return "trap";
    case op_t::va_start:     return "va_start";
    case op_t::va_copy:      return "va_copy";
    case op_t::va_end:       return "va_end";
    case op_t::va_arg:       return "va_arg";
    case op_t::simd:         return "simd";
    case op_t::select:       return "select";
    case op_t::phi:          return "phi";
    case op_t::call:         return "call";
    case op_t::invoke:       return "invoke";
    case op_t::landingpad:   return "landingpad";
    case op_t::eh_selector:  return "eh_selector";
    case op_t::eh_typeid:    return "eh_typeid";
    case op_t::resume:       return "resume";
    case op_t::br:           return "br";
    case op_t::cond_br:      return "cond_br";
    case op_t::switch_op:    return "switch";
    case op_t::ret:          return "ret";
    case op_t::unreachable:  return "unreachable";
    }

    return "unreachable";
}

bool parse_op_name(std::string_view s, op_t& out) noexcept {
    static const std::unordered_map<std::string_view, op_t> map = {
        {"const_int", op_t::const_int},       {"const_float", op_t::const_float},
        {"const_null", op_t::const_null},     {"undef", op_t::undef},
        {"param", op_t::param},               {"global_addr", op_t::global_addr},
        {"func_addr", op_t::func_addr},       {"alloca", op_t::alloca_op},
        {"add", op_t::add},                   {"sub", op_t::sub},
        {"mul", op_t::mul},                   {"sdiv", op_t::sdiv},
        {"udiv", op_t::udiv},                 {"srem", op_t::srem},
        {"urem", op_t::urem},                 {"shl", op_t::shl},
        {"lshr", op_t::lshr},                 {"ashr", op_t::ashr},
        {"and", op_t::and_op},                {"or", op_t::or_op},
        {"xor", op_t::xor_op},                {"fadd", op_t::fadd},
        {"fsub", op_t::fsub},                 {"fmul", op_t::fmul},
        {"fdiv", op_t::fdiv},                 {"fneg", op_t::fneg},
        {"icmp_eq", op_t::icmp_eq},           {"icmp_ne", op_t::icmp_ne},
        {"icmp_slt", op_t::icmp_slt},         {"icmp_sle", op_t::icmp_sle},
        {"icmp_sgt", op_t::icmp_sgt},         {"icmp_sge", op_t::icmp_sge},
        {"icmp_ult", op_t::icmp_ult},         {"icmp_ule", op_t::icmp_ule},
        {"icmp_ugt", op_t::icmp_ugt},         {"icmp_uge", op_t::icmp_uge},
        {"fcmp_oeq", op_t::fcmp_oeq},         {"fcmp_one", op_t::fcmp_one},
        {"fcmp_une", op_t::fcmp_une},         {"fcmp_olt", op_t::fcmp_olt},
        {"fcmp_ole", op_t::fcmp_ole},         {"fcmp_ogt", op_t::fcmp_ogt},
        {"fcmp_oge", op_t::fcmp_oge},
        {"trunc", op_t::trunc},               {"zext", op_t::zext},
        {"sext", op_t::sext},                 {"fptrunc", op_t::fptrunc},
        {"fpext", op_t::fpext},               {"sitofp", op_t::sitofp},
        {"uitofp", op_t::uitofp},             {"fptosi", op_t::fptosi},
        {"fptoui", op_t::fptoui},             {"ptrtoint", op_t::ptrtoint},
        {"inttoptr", op_t::inttoptr},         {"bitcast", op_t::bitcast},
        {"load", op_t::load},                 {"store", op_t::store},
        {"gep_bytes", op_t::gep_bytes},       {"memcpy", op_t::memcpy_op},
        {"memset", op_t::memset_op},          {"atomic_load", op_t::atomic_load},
        {"atomic_store", op_t::atomic_store}, {"atomic_rmw", op_t::atomic_rmw},
        {"atomic_cas", op_t::atomic_cas},     {"fence", op_t::fence},
        {"trap", op_t::trap},                 {"va_start", op_t::va_start},
        {"va_copy", op_t::va_copy},           {"va_end", op_t::va_end},
        {"va_arg", op_t::va_arg},             {"simd", op_t::simd},
        {"select", op_t::select},
        {"phi", op_t::phi},                   {"call", op_t::call},
        {"invoke", op_t::invoke},             {"landingpad", op_t::landingpad},
        {"eh_selector", op_t::eh_selector},   {"eh_typeid", op_t::eh_typeid},
        {"resume", op_t::resume},             {"br", op_t::br},
        {"cond_br", op_t::cond_br},           {"switch", op_t::switch_op},
        {"ret", op_t::ret},                   {"unreachable", op_t::unreachable},
    };

    auto it = map.find(s);
    if (it == map.end())
        return false;

    out = it->second;

    return true;
}

std::string_view linkage_name(linkage_t l) noexcept {
    switch (l) {
    case linkage_t::external:             return "external";
    case linkage_t::internal:             return "internal";
    case linkage_t::linkonce_odr:         return "linkonce_odr";
    case linkage_t::weak_odr:             return "weak_odr";
    case linkage_t::weak_any:             return "weak_any";
    case linkage_t::common:               return "common";
    case linkage_t::available_externally: return "available_externally";
    case linkage_t::external_weak:        return "external_weak";
    }

    return "external";
}

linkage_t parse_linkage_name(std::string_view s) noexcept {
    if (s == "internal")             return linkage_t::internal;
    if (s == "linkonce_odr")         return linkage_t::linkonce_odr;
    if (s == "weak_odr")             return linkage_t::weak_odr;
    if (s == "weak_any")             return linkage_t::weak_any;
    if (s == "common")               return linkage_t::common;
    if (s == "available_externally") return linkage_t::available_externally;
    if (s == "external_weak")        return linkage_t::external_weak;

    return linkage_t::external;
}

void print_abi_arg(std::ostringstream& os, const abi_arg_t& a) {
    switch (a.kind) {
    case abi_kind_t::ignore:
        os << "void";
        break;
    case abi_kind_t::direct:
        os << ty_name(a.direct_ty);
        if (a.zext) os << ":zext";
        if (a.sext) os << ":sext";
        break;
    case abi_kind_t::coerce:
        os << "coerce{";
        for (std::size_t i = 0; i < a.coerce_tys.size(); ++i) {
            if (i > 0) os << ",";
            os << ty_name(a.coerce_tys[i]);
        }
        os << "}";
        break;
    case abi_kind_t::byval:
        os << "byval(" << a.size << "," << a.align << ")";
        break;
    case abi_kind_t::indirect:
        os << "indirect(" << a.size << "," << a.align << ")";
        break;
    case abi_kind_t::sret:
        os << "sret(" << a.size << "," << a.align << ")";
        break;
    }
}

abi_arg_t parse_abi_arg(std::string_view tok) {
    abi_arg_t a;
    if (tok == "void") {
        a.kind = abi_kind_t::ignore;
        return a;
    }

    if (tok.starts_with("coerce{") && tok.ends_with("}")) {
        a.kind               = abi_kind_t::coerce;
        std::string_view sub = tok.substr(7u, tok.size() - 8u);
        while (!sub.empty()) {
            std::size_t      c = sub.find(',');
            std::string_view p = c == std::string_view::npos ? sub : sub.substr(0, c);
            val_ty_t         t = val_ty_t::i64;
            parse_ty_name(p, t);
            a.coerce_tys.push_back(t);
            if (c == std::string_view::npos)
                break;
            sub.remove_prefix(c + 1u);
        }
        return a;
    }

    auto parse_pair = [&](std::string_view prefix, abi_kind_t k) -> bool {
        if (!tok.starts_with(prefix) || !tok.ends_with(")"))
            return false;
        a.kind               = k;
        std::string_view sub = tok.substr(prefix.size(), tok.size() - prefix.size() - 1u);
        std::size_t      c   = sub.find(',');
        if (c != std::string_view::npos) {
            a.size  = static_cast<u32>(std::strtoul(std::string(sub.substr(0, c)).c_str(), nullptr, 10));
            a.align = static_cast<u32>(std::strtoul(std::string(sub.substr(c + 1u)).c_str(), nullptr, 10));
        }
        return true;
    };

    if (parse_pair("byval(", abi_kind_t::byval))       return a;
    if (parse_pair("indirect(", abi_kind_t::indirect)) return a;
    if (parse_pair("sret(", abi_kind_t::sret))         return a;

    a.kind            = abi_kind_t::direct;
    std::size_t colon = tok.find(':');
    std::string_view tpart = colon == std::string_view::npos ? tok : tok.substr(0, colon);
    parse_ty_name(tpart, a.direct_ty);
    if (colon != std::string_view::npos) {
        std::string_view ext = tok.substr(colon + 1u);
        if (ext == "zext") a.zext = true;
        if (ext == "sext") a.sext = true;
    }

    return a;
}

std::vector<std::string> split_ws(std::string_view line) {
    std::vector<std::string> parts;
    std::size_t              i = 0u;

    while (i < line.size()) {
        while (i < line.size() && (line[i] == ' ' || line[i] == '\t' || line[i] == '\r'))
            ++i;
        if (i >= line.size() || line[i] == ';')
            break;

        std::size_t start = i;
        while (i < line.size() && line[i] != ' ' && line[i] != '\t' && line[i] != '\r')
            ++i;
        parts.emplace_back(line.substr(start, i - start));
    }

    return parts;
}

u32 parse_u32_prefixed(std::string_view s) {
    if (!s.empty() && (s[0] == '%' || s[0] == '@' || s[0] == 'b' || s[0] == 's' || s[0] == 'g' || s[0] == 'f'))
        s.remove_prefix(1u);

    return static_cast<u32>(std::strtoul(std::string(s).c_str(), nullptr, 10));
}

} // namespace

std::string print_module(const module_t& mod) {
    std::ostringstream os;

    os << "target " << (mod.target.arch == arch_t::aarch64 ? "aarch64" : "x86_64") << "\n";

    for (const global_t& g : mod.globals) {
        os << "global " << linkage_name(g.linkage) << " @" << g.name
           << " size=" << g.byte_size << " align=" << g.align
           << (g.is_const ? " const" : "")
           << (g.is_declaration ? " decl" : "") << "\n";
    }

    for (const func_t& fn : mod.funcs) {
        os << (fn.is_declaration ? "declare " : "define ")
           << linkage_name(fn.linkage) << " ";
        print_abi_arg(os, fn.sig.ret);
        os << " @" << fn.name << " (";
        for (std::size_t i = 0; i < fn.sig.params.size(); ++i) {
            if (i > 0) os << " ";
            print_abi_arg(os, fn.sig.params[i]);
        }
        if (fn.sig.is_variadic) {
            if (!fn.sig.params.empty()) os << " ";
            os << "...";
        }
        os << ")";

        if (fn.is_declaration) {
            os << "\n";
            continue;
        }

        os << " {\n";
        for (const block_t& b : fn.blocks) {
            os << "b" << b.id << ":\n";
            for (u32 iid : b.insts) {
                const inst_t& ins = fn.insts[iid];
                os << "  ";
                if (ins.ty != val_ty_t::void_ty)
                    os << "%" << ins.id << " = ";
                os << op_name(ins.op) << " " << ty_name(ins.ty);

                if (ins.op == op_t::const_int) {
                    os << " " << ins.imm_u64();
                } else if (ins.op == op_t::const_float) {
                    os << " " << std::setprecision(17) << ins.imm_f64();
                } else if (ins.op == op_t::alloca_op) {
                    os << " size=" << ins.imm_u64() << " align=" << ins.align;
                } else if (ins.op == op_t::param) {
                    os << " #" << ins.target_id;
                } else if (ins.op == op_t::global_addr) {
                    os << " g" << ins.target_id;
                } else if (ins.op == op_t::func_addr) {
                    os << " f" << ins.target_id;
                } else if (ins.op == op_t::br) {
                    os << " b" << ins.bb_true();
                } else if (ins.op == op_t::cond_br) {
                    os << " %" << fn.inst_op(ins, 0u) << " b" << ins.bb_true() << " b" << ins.bb_false();
                } else if (ins.op == op_t::switch_op) {
                    os << " %" << fn.inst_op(ins, 0u) << " default=b" << ins.bb_true();
                    for (const auto& c : fn.switch_cases(ins))
                        os << " " << c.value << ":b" << c.block_id;
                } else if (ins.op == op_t::phi) {
                    for (const auto& inc : fn.phi_in(ins))
                        os << " b" << inc.block_id << ":%" << inc.val_id;
                } else if (ins.op == op_t::call) {
                    if (ins.target_id != invalid_id)
                        os << " f" << ins.target_id;
                    else
                        os << " indirect";
                    for (u32 op_id : fn.inst_ops(ins))
                        os << " %" << op_id;
                } else {
                    for (u32 op_id : fn.inst_ops(ins))
                        os << " %" << op_id;
                }

                os << "\n";
            }
        }
        os << "}\n";
    }

    return os.str();
}

std::expected<module_t, std::string> parse_module(std::string_view text) {
    module_t           mod;
    std::istringstream iss{std::string(text)};
    std::string        line;

    bool in_func = false;
    u32  cur_fn  = invalid_id;
    u32  cur_bb  = invalid_id;

    while (std::getline(iss, line)) {
        auto toks = split_ws(line);
        if (toks.empty())
            continue;

        if (!in_func) {
            if (toks[0] == "target" && toks.size() >= 2u) {
                mod.target.arch = (toks[1] == "x86_64") ? arch_t::x86_64 : arch_t::aarch64;
                continue;
            }

            if (toks[0] == "global" && toks.size() >= 3u) {
                global_t g;
                g.linkage = parse_linkage_name(toks[1]);
                g.name    = toks[2].starts_with("@") ? toks[2].substr(1u) : toks[2];
                for (std::size_t i = 3u; i < toks.size(); ++i) {
                    if (toks[i].starts_with("size="))
                        g.byte_size = std::strtoull(toks[i].c_str() + 5, nullptr, 10);
                    else if (toks[i].starts_with("align="))
                        g.align = static_cast<u32>(std::strtoul(toks[i].c_str() + 6, nullptr, 10));
                    else if (toks[i] == "const")
                        g.is_const = true;
                    else if (toks[i] == "decl")
                        g.is_declaration = true;
                }
                mod.add_global(std::move(g));
                continue;
            }

            if ((toks[0] == "define" || toks[0] == "declare") && toks.size() >= 4u) {
                func_t fn;
                fn.is_declaration = (toks[0] == "declare");
                fn.linkage        = parse_linkage_name(toks[1]);
                fn.sig.ret        = parse_abi_arg(toks[2]);
                fn.name           = toks[3].starts_with("@") ? toks[3].substr(1u) : toks[3];

                // Parse parameter list between '(' and ')'.
                bool in_params = false;
                for (std::size_t i = 4u; i < toks.size(); ++i) {
                    std::string t = toks[i];
                    if (t == "{")
                        break;
                    if (t.starts_with("(")) {
                        in_params = true;
                        t.erase(0, 1u);
                    }
                    bool ends = false;
                    if (!t.empty() && t.back() == ')') {
                        ends = true;
                        t.pop_back();
                    }
                    if (in_params && !t.empty()) {
                        if (t == "...")
                            fn.sig.is_variadic = true;
                        else
                            fn.sig.params.push_back(parse_abi_arg(t));
                    }
                    if (ends)
                        in_params = false;
                }
                fn.sig.fixed_params = static_cast<u32>(fn.sig.params.size());

                cur_fn = mod.add_func(std::move(fn));
                if (!mod.funcs[cur_fn].is_declaration)
                    in_func = true;
                continue;
            }

            return std::unexpected("unexpected top-level token in .xir: " + toks[0]);
        }

        if (toks[0] == "}") {
            in_func = false;
            cur_fn  = invalid_id;
            cur_bb  = invalid_id;
            continue;
        }

        if (toks[0].back() == ':') {
            std::string bname = toks[0].substr(0, toks[0].size() - 1u);
            cur_bb            = mod.funcs[cur_fn].add_block(bname);
            continue;
        }

        if (cur_bb == invalid_id)
            return std::unexpected("instruction outside basic block in .xir");

        std::size_t idx = 0u;
        if (toks[0].starts_with("%") && toks.size() >= 3u && toks[1] == "=")
            idx = 2u;

        if (idx + 1u >= toks.size())
            return std::unexpected("malformed instruction in .xir: " + line);

        inst_t ins;
        if (!parse_op_name(toks[idx], ins.op))
            return std::unexpected("unknown opcode in .xir: " + toks[idx]);
        if (!parse_ty_name(toks[idx + 1u], ins.ty))
            return std::unexpected("unknown type in .xir: " + toks[idx + 1u]);

        func_t&     fn    = mod.funcs[cur_fn];
        std::size_t arg_i = idx + 2u;
        if (ins.op == op_t::const_int && arg_i < toks.size()) {
            ins.set_imm_u64(std::strtoull(toks[arg_i].c_str(), nullptr, 10));
        } else if (ins.op == op_t::const_float && arg_i < toks.size()) {
            ins.set_imm_f64(std::strtod(toks[arg_i].c_str(), nullptr));
        } else if (ins.op == op_t::alloca_op) {
            for (std::size_t k = arg_i; k < toks.size(); ++k) {
                if (toks[k].starts_with("size="))
                    ins.set_imm_u64(std::strtoull(toks[k].c_str() + 5, nullptr, 10));
                else if (toks[k].starts_with("align="))
                    ins.align = static_cast<u32>(std::strtoul(toks[k].c_str() + 6, nullptr, 10));
            }
        } else if (ins.op == op_t::param && arg_i < toks.size()) {
            ins.target_id = static_cast<u32>(std::strtoul(toks[arg_i].c_str() + 1, nullptr, 10));
        } else if ((ins.op == op_t::global_addr || ins.op == op_t::func_addr) && arg_i < toks.size()) {
            ins.target_id = parse_u32_prefixed(toks[arg_i]);
        } else if (ins.op == op_t::br && arg_i < toks.size()) {
            ins.set_bb_true(parse_u32_prefixed(toks[arg_i]));
        } else if (ins.op == op_t::cond_br && arg_i + 2u < toks.size()) {
            ins.add_inline_op(parse_u32_prefixed(toks[arg_i]));
            ins.set_bbs(parse_u32_prefixed(toks[arg_i + 1u]),
                        parse_u32_prefixed(toks[arg_i + 2u]));
        } else if (ins.op == op_t::switch_op && arg_i + 1u < toks.size()) {
            ins.add_inline_op(parse_u32_prefixed(toks[arg_i]));
            if (toks[arg_i + 1u].starts_with("default="))
                ins.set_bb_true(parse_u32_prefixed(toks[arg_i + 1u].substr(8u)));
            for (std::size_t k = arg_i + 2u; k < toks.size(); ++k) {
                std::size_t col = toks[k].find(':');
                if (col != std::string::npos) {
                    i64 v  = std::strtoll(toks[k].substr(0, col).c_str(), nullptr, 10);
                    u32 bb = parse_u32_prefixed(toks[k].substr(col + 1u));
                    fn.add_switch_case(ins, switch_case_t{v, bb});
                }
            }
        } else if (ins.op == op_t::phi) {
            for (std::size_t k = arg_i; k < toks.size(); ++k) {
                std::size_t col = toks[k].find(':');
                if (col != std::string::npos) {
                    u32 bb  = parse_u32_prefixed(toks[k].substr(0, col));
                    u32 val = parse_u32_prefixed(toks[k].substr(col + 1u));
                    fn.add_phi_in(ins, phi_incoming_t{bb, val});
                }
            }
        } else if (ins.op == op_t::call && arg_i < toks.size()) {
            if (toks[arg_i] != "indirect")
                ins.target_id = parse_u32_prefixed(toks[arg_i]);
            for (std::size_t k = arg_i + 1u; k < toks.size(); ++k)
                fn.add_op(ins, parse_u32_prefixed(toks[k]));
        } else {
            for (std::size_t k = arg_i; k < toks.size(); ++k)
                fn.add_op(ins, parse_u32_prefixed(toks[k]));
        }

        fn.append_inst(cur_bb, ins);
    }

    return mod;
}

} // namespace xf::ir
