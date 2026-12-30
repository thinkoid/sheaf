#include "xf/ir/odr_cache.hh"

#include <charconv>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <mutex>
#include <sstream>
#include <unordered_set>
#include <unistd.h>

#include "xf/support/hash.hh"

namespace xf::ir {

namespace {

void append_hex(std::string& out, u64 v) {
    char buf[16];
    auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v, 16);
    if (ec == std::errc())
        out.append(buf, static_cast<std::size_t>(ptr - buf));
}

void dump_abi_arg(std::ostringstream& os, const abi_arg_t& a) {
    os << static_cast<u32>(a.kind) << ':' << static_cast<u32>(a.direct_ty) << ":[";
    for (std::size_t i = 0u; i < a.coerce_tys.size(); ++i) {
        if (i > 0u)
            os << ',';
        os << static_cast<u32>(a.coerce_tys[i]);
    }
    os << "]:" << a.size << ':' << a.align << ':'
       << (a.zext ? 1 : 0) << (a.sext ? 1 : 0);
}

void dump_abi_arg(std::ostringstream& os, const odr_abi_arg_t& a) {
    os << static_cast<u32>(a.kind) << ':' << static_cast<u32>(a.direct_ty) << ":[";
    for (std::size_t i = 0u; i < a.coerce_tys.size(); ++i) {
        if (i > 0u)
            os << ',';
        os << static_cast<u32>(a.coerce_tys[i]);
    }
    os << "]:" << a.size << ':' << a.align << ':'
       << (a.zext ? 1 : 0) << (a.sext ? 1 : 0);
}

template <typename SigT>
void dump_abi_sig(std::ostringstream& os, const SigT& s) {
    dump_abi_arg(os, s.ret);
    os << '(';
    for (std::size_t i = 0u; i < s.params.size(); ++i) {
        if (i > 0u)
            os << ',';
        dump_abi_arg(os, s.params[i]);
    }
    os << ")v=" << (s.is_variadic ? 1 : 0) << "f=" << s.fixed_params;
}

odr_abi_arg_t to_odr_abi_arg(const abi_arg_t& a) {
    odr_abi_arg_t r;
    r.kind      = a.kind;
    r.direct_ty = a.direct_ty;
    r.coerce_tys.assign(a.coerce_tys.begin(), a.coerce_tys.end());
    r.size      = a.size;
    r.align     = a.align;
    r.zext      = a.zext;
    r.sext      = a.sext;
    return r;
}

odr_abi_sig_t to_odr_abi_sig(const abi_sig_t& s) {
    odr_abi_sig_t r;
    r.ret          = to_odr_abi_arg(s.ret);
    r.is_variadic  = s.is_variadic;
    r.fixed_params = s.fixed_params;
    r.params.reserve(s.params.size());
    for (const abi_arg_t& p : s.params)
        r.params.push_back(to_odr_abi_arg(p));
    return r;
}

odr_func_t to_odr_func(const func_t& f) {
    odr_func_t r;
    r.name           = f.name;
    r.linkage        = f.linkage;
    r.visibility     = f.visibility;
    r.comdat         = f.comdat;
    r.section        = f.section;
    r.is_declaration = f.is_declaration;
    r.dso_local      = f.dso_local;
    r.personality_fn = f.personality_fn;
    r.sig            = to_odr_abi_sig(f.sig);
    r.blocks         = f.blocks;
    r.insts.reserve(f.insts.size());
    for (const inst_t& ins : f.insts) {
        odr_inst_t oi;
        oi.id            = ins.id;
        oi.op            = ins.op;
        oi.ty            = ins.ty;
        oi.flags         = ins.flags;
        oi.align         = ins.align;
        oi.block_id      = ins.block_id;
        oi.order         = ins.order;
        oi.rmw           = ins.rmw;
        oi.ops.assign(ins.ops.begin(), ins.ops.end());
        oi.imm_u64       = ins.imm_u64;
        oi.imm_f64       = ins.imm_f64;
        oi.target_id     = ins.target_id;
        oi.bb_true       = ins.bb_true;
        oi.bb_false      = ins.bb_false;
        oi.sig_id        = ins.sig_id;
        oi.phi_in        = ins.phi_in;
        oi.cases         = ins.cases;
        oi.catch_globals = ins.catch_globals;
        oi.lp_cleanup    = ins.lp_cleanup;
        r.insts.push_back(std::move(oi));
    }
    return r;
}

template <typename FuncT, typename ResolveFunc, typename ResolveGlobal, typename ResolveSig>
std::string dump_func_impl(const FuncT&    fn,
                           ResolveFunc&&   resolve_fn,
                           ResolveGlobal&& resolve_gl,
                           ResolveSig&&    resolve_sig) {
    std::ostringstream os;
    os << fn.name << "|L" << static_cast<u32>(fn.linkage)
       << "|V" << static_cast<u32>(fn.visibility)
       << "|C" << fn.comdat
       << "|P" << (fn.personality_fn != invalid_id ? resolve_fn(fn.personality_fn) : std::string_view{})
       << "|S";
    dump_abi_sig(os, fn.sig);
    os << "\n";

    for (const block_t& bb : fn.blocks) {
        os << "bb" << bb.id << ":\n";
        for (u32 iid : bb.insts) {
            const auto& ins = fn.insts[iid];
            os << "  %" << ins.id << "=" << static_cast<u32>(ins.op)
               << ":" << static_cast<u32>(ins.ty)
               << " f=" << ins.flags << " a=" << ins.align
               << " o=" << static_cast<u32>(ins.order) << " r=" << static_cast<u32>(ins.rmw);
            for (u32 opv : ins.ops)
                os << " %" << opv;
            if (ins.op == op_t::const_int || ins.op == op_t::alloca_op)
                os << " i=" << ins.imm_u64;
            if (ins.op == op_t::const_float)
                os << " fp=" << ins.imm_f64;
            if (ins.op == op_t::param)
                os << " p=" << ins.target_id;
            else if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                     && ins.target_id != invalid_id) {
                os << " fn@" << resolve_fn(ins.target_id);
            } else if ((ins.op == op_t::global_addr || ins.op == op_t::eh_typeid)
                       && ins.target_id != invalid_id) {
                os << " gl@" << resolve_gl(ins.target_id);
            }
            if (ins.sig_id != invalid_id) {
                os << " sig=";
                dump_abi_sig(os, resolve_sig(ins.sig_id));
            }
            if (ins.bb_true != invalid_id)
                os << " t=" << ins.bb_true;
            if (ins.bb_false != invalid_id)
                os << " f=" << ins.bb_false;
            for (const phi_incoming_t& pi : ins.phi_in)
                os << " [%" << pi.val_id << ",bb" << pi.block_id << "]";
            for (const switch_case_t& sc : ins.cases)
                os << " (" << sc.value << "->bb" << sc.block_id << ")";
            if (ins.op == op_t::landingpad) {
                os << " lp=" << (ins.lp_cleanup ? 1 : 0);
                for (u32 cg : ins.catch_globals)
                    os << " c@" << resolve_gl(cg);
            }
            os << "\n";
        }
    }

    return os.str();
}

} // namespace

std::size_t odr_key_hash_t::operator()(const odr_key_t& k) const noexcept {
    u64 h = hash_u64(k.template_def_hash);
    h     = hash_u64(h ^ hash_str(k.canonical_sym));
    h     = hash_u64(h ^ k.visible_lookup_digest);
    h     = hash_u64(h ^ k.dialect_flags);

    return static_cast<std::size_t>(h);
}

std::string odr_cache_t::make_sym_key(std::string_view sym, u64 lookup_digest, u64 dialect_flags) {
    std::string out;
    out.reserve(sym.size() + 36u);
    out.append(sym);
    out.push_back('|');
    append_hex(out, lookup_digest);
    out.push_back('|');
    append_hex(out, dialect_flags);

    return out;
}

bool odr_cache_t::contains(u64 def_hash, std::string_view canonical_sym,
                           u64 lookup_digest, u64 dialect_flags) const {
    if (def_hash == 0u || canonical_sym.empty())
        return false;

    odr_key_t key{def_hash, std::string(canonical_sym), lookup_digest, dialect_flags};
    std::shared_lock lk(m_mu);

    return m_entries.find(key) != m_entries.end();
}

std::shared_ptr<const odr_entry_t> odr_cache_t::lookup(const odr_key_t& key) const {
    if (key.template_def_hash == 0u || key.canonical_sym.empty())
        return nullptr;

    std::shared_lock lk(m_mu);
    auto             it = m_entries.find(key);
    if (it == m_entries.end())
        return nullptr;

    return it->second;
}

std::shared_ptr<const odr_entry_t> odr_cache_t::lookup_by_sym(std::string_view canonical_sym,
                                                              u64              lookup_digest,
                                                              u64              dialect_flags) const {
    if (canonical_sym.empty())
        return nullptr;

    std::string      skey = make_sym_key(canonical_sym, lookup_digest, dialect_flags);
    std::shared_lock lk(m_mu);
    auto             it = m_by_sym.find(skey);
    if (it == m_by_sym.end())
        return nullptr;

    return it->second;
}

void odr_cache_t::publish_from_module(const module_t&                           mod,
                                      const std::unordered_map<u32, odr_key_t>& cand_keys) {
    if (cand_keys.empty())
        return;

    // Step 1: initial eligibility filter (no internal or non-declaration globals, no internal/non-ODR defined funcs).
    std::unordered_set<u32> eligible;
    eligible.reserve(cand_keys.size());

    for (const auto& [fid, key] : cand_keys) {
        if (fid >= mod.funcs.size() || key.template_def_hash == 0u || key.canonical_sym.empty())
            continue;
        const func_t& fn = mod.funcs[fid];
        if (fn.is_declaration)
            continue;
        if (fn.linkage != linkage_t::linkonce_odr && fn.linkage != linkage_t::weak_odr)
            continue;

        bool ok = true;
        if (fn.personality_fn != invalid_id) {
            if (fn.personality_fn >= mod.funcs.size()
                || !mod.funcs[fn.personality_fn].is_declaration
                || mod.funcs[fn.personality_fn].linkage == linkage_t::internal) {
                ok = false;
            }
        }
        for (const inst_t& ins : fn.insts) {
            if (!ok)
                break;
            if (ins.op == op_t::global_addr || ins.op == op_t::eh_typeid) {
                if (ins.target_id >= mod.globals.size()
                    || !mod.globals[ins.target_id].is_declaration
                    || mod.globals[ins.target_id].linkage == linkage_t::internal) {
                    ok = false;
                }
            } else if (ins.op == op_t::landingpad) {
                for (u32 cg : ins.catch_globals) {
                    if (cg >= mod.globals.size()
                        || !mod.globals[cg].is_declaration
                        || mod.globals[cg].linkage == linkage_t::internal) {
                        ok = false;
                        break;
                    }
                }
            } else if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                       && ins.target_id != invalid_id) {
                if (ins.target_id >= mod.funcs.size()
                    || mod.funcs[ins.target_id].linkage == linkage_t::internal) {
                    ok = false;
                }
            }
        }

        if (ok)
            eligible.insert(fid);
    }

    if (eligible.empty())
        return;

    // Step 2: fixpoint prune — every defined callee referenced by an eligible function must itself
    // be in `eligible` (or already published in the cache) so cached closures are 100% self-contained!
    std::unordered_set<std::string> already_cached_syms;
    {
        std::shared_lock lk(m_mu);
        for (u32 fid : eligible) {
            const odr_key_t& k = cand_keys.at(fid);
            for (const inst_t& ins : mod.funcs[fid].insts) {
                if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                    && ins.target_id != invalid_id && ins.target_id < mod.funcs.size()) {
                    const func_t& callee = mod.funcs[ins.target_id];
                    if (!callee.is_declaration && !eligible.contains(ins.target_id)) {
                        std::string sk = make_sym_key(callee.name, k.visible_lookup_digest, k.dialect_flags);
                        if (m_by_sym.contains(sk))
                            already_cached_syms.insert(std::move(sk));
                    }
                }
            }
        }
    }

    bool changed = true;
    while (changed) {
        changed = false;
        for (auto it = eligible.begin(); it != eligible.end();) {
            u32              fid  = *it;
            const func_t&    fn   = mod.funcs[fid];
            const odr_key_t& k    = cand_keys.at(fid);
            bool             keep = true;
            for (const inst_t& ins : fn.insts) {
                if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                    && ins.target_id != invalid_id) {
                    const func_t& callee = mod.funcs[ins.target_id];
                    if (!callee.is_declaration && !eligible.contains(ins.target_id)) {
                        std::string sk = make_sym_key(callee.name, k.visible_lookup_digest, k.dialect_flags);
                        if (!already_cached_syms.contains(sk)) {
                            keep = false;
                            break;
                        }
                    }
                }
            }
            if (!keep) {
                it      = eligible.erase(it);
                changed = true;
            } else {
                ++it;
            }
        }
    }

    if (eligible.empty())
        return;

    // Step 3: build module-independent entries outside the write lock!
    std::vector<std::shared_ptr<odr_entry_t>> built;
    built.reserve(eligible.size());

    for (u32 fid : eligible) {
        auto ent  = std::make_shared<odr_entry_t>();
        ent->key  = cand_keys.at(fid);
        ent->func = to_odr_func(mod.funcs[fid]);

        std::unordered_map<u32, u32> fn_remap;
        std::unordered_map<u32, u32> gl_remap;
        std::unordered_map<u32, u32> sig_remap;

        auto map_fn = [&](u32 old_fid) -> u32 {
            if (old_fid == invalid_id)
                return invalid_id;
            auto it = fn_remap.find(old_fid);
            if (it != fn_remap.end())
                return it->second;
            u32           nid = static_cast<u32>(ent->ref_funcs.size());
            const func_t& cf  = mod.funcs[old_fid];
            ent->ref_funcs.push_back(odr_func_ref_t{cf.name, to_odr_abi_sig(cf.sig), !cf.is_declaration});
            fn_remap[old_fid] = nid;
            return nid;
        };

        auto map_gl = [&](u32 old_gid) -> u32 {
            if (old_gid == invalid_id)
                return invalid_id;
            auto it = gl_remap.find(old_gid);
            if (it != gl_remap.end())
                return it->second;
            u32             nid = static_cast<u32>(ent->ref_globals.size());
            const global_t& cg  = mod.globals[old_gid];
            ent->ref_globals.push_back(odr_global_ref_t{cg.name, cg.is_const, cg.byte_size, cg.align, cg.visibility});
            gl_remap[old_gid] = nid;
            return nid;
        };

        auto map_sig = [&](u32 old_sid) -> u32 {
            if (old_sid == invalid_id)
                return invalid_id;
            auto it = sig_remap.find(old_sid);
            if (it != sig_remap.end())
                return it->second;
            u32 nid = static_cast<u32>(ent->ref_sigs.size());
            ent->ref_sigs.push_back(to_odr_abi_sig(mod.sigs[old_sid]));
            sig_remap[old_sid] = nid;
            return nid;
        };

        if (ent->func.personality_fn != invalid_id)
            ent->func.personality_fn = map_fn(ent->func.personality_fn);

        for (odr_inst_t& ins : ent->func.insts) {
            if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                && ins.target_id != invalid_id) {
                ins.target_id = map_fn(ins.target_id);
            } else if ((ins.op == op_t::global_addr || ins.op == op_t::eh_typeid)
                       && ins.target_id != invalid_id) {
                ins.target_id = map_gl(ins.target_id);
            } else if (ins.op == op_t::landingpad) {
                for (u32& cg : ins.catch_globals)
                    cg = map_gl(cg);
            }
            if (ins.sig_id != invalid_id)
                ins.sig_id = map_sig(ins.sig_id);
        }

        built.push_back(std::move(ent));
    }

    // Step 4: commit under a single brief unique lock.
    u64 added = 0u;
    {
        std::unique_lock lk(m_mu);
        for (auto& ent : built) {
            std::string skey = make_sym_key(ent->key.canonical_sym,
                                            ent->key.visible_lookup_digest,
                                            ent->key.dialect_flags);
            auto [it, inserted] = m_entries.emplace(ent->key, ent);
            if (inserted) {
                m_by_sym.emplace(std::move(skey), it->second);
                ++added;
            }
        }
    }
    if (added > 0u)
        m_published.fetch_add(added, std::memory_order_relaxed);
}

odr_stats_t odr_cache_t::stats() const noexcept {
    odr_stats_t st;
    {
        std::shared_lock lk(m_mu);
        st.entries = static_cast<u64>(m_entries.size());
    }
    st.sema_skips = m_sema_skips.load(std::memory_order_relaxed);
    st.ir_hits    = m_ir_hits.load(std::memory_order_relaxed);
    st.ir_misses  = m_ir_misses.load(std::memory_order_relaxed);
    st.published  = m_published.load(std::memory_order_relaxed);

    return st;
}

std::string canonical_func_dump(const func_t& fn, const module_t& mod) {
    return dump_func_impl(
        fn,
        [&](u32 fid) -> std::string_view { return mod.funcs[fid].name; },
        [&](u32 gid) -> std::string_view { return mod.globals[gid].name; },
        [&](u32 sid) -> const abi_sig_t& { return mod.sigs[sid]; });
}

std::string canonical_entry_dump(const odr_entry_t& ent) {
    return dump_func_impl(
        ent.func,
        [&](u32 fid) -> std::string_view { return ent.ref_funcs[fid].name; },
        [&](u32 gid) -> std::string_view { return ent.ref_globals[gid].name; },
        [&](u32 sid) -> const odr_abi_sig_t& { return ent.ref_sigs[sid]; });
}

abi_sig_t odr_to_abi_sig(const odr_abi_sig_t& s) {
    auto conv = [](const odr_abi_arg_t& a) -> abi_arg_t {
        abi_arg_t r;
        r.kind      = a.kind;
        r.direct_ty = a.direct_ty;
        for (val_ty_t vt : a.coerce_tys)
            r.coerce_tys.push_back(vt);
        r.size      = a.size;
        r.align     = a.align;
        r.zext      = a.zext;
        r.sext      = a.sext;
        return r;
    };

    abi_sig_t r;
    r.ret          = conv(s.ret);
    r.is_variadic  = s.is_variadic;
    r.fixed_params = s.fixed_params;
    r.params.reserve(s.params.size());
    for (const odr_abi_arg_t& p : s.params)
        r.params.push_back(conv(p));

    return r;
}

func_t odr_to_func(const odr_func_t& f, u32 fid) {
    func_t r;
    r.id             = fid;
    r.name           = f.name;
    r.linkage        = f.linkage;
    r.visibility     = f.visibility;
    r.comdat         = f.comdat;
    r.section        = f.section;
    r.is_declaration = f.is_declaration;
    r.dso_local      = f.dso_local;
    r.personality_fn = f.personality_fn;
    r.sig            = odr_to_abi_sig(f.sig);
    r.blocks         = f.blocks;
    r.insts.reserve(f.insts.size());
    for (const odr_inst_t& oi : f.insts) {
        inst_t ins;
        ins.id            = oi.id;
        ins.op            = oi.op;
        ins.ty            = oi.ty;
        ins.flags         = oi.flags;
        ins.align         = oi.align;
        ins.block_id      = oi.block_id;
        ins.order         = oi.order;
        ins.rmw           = oi.rmw;
        for (u32 opv : oi.ops)
            ins.ops.push_back(opv);
        ins.imm_u64       = oi.imm_u64;
        ins.imm_f64       = oi.imm_f64;
        ins.target_id     = oi.target_id;
        ins.bb_true       = oi.bb_true;
        ins.bb_false      = oi.bb_false;
        ins.sig_id        = oi.sig_id;
        ins.phi_in        = oi.phi_in;
        ins.cases         = oi.cases;
        ins.catch_globals = oi.catch_globals;
        ins.lp_cleanup    = oi.lp_cleanup;
        r.insts.push_back(std::move(ins));
    }

    return r;
}

namespace {

constexpr char k_odr_magic[8] = {'X', 'F', 'O', 'D', 'R', 'C', '0', '1'};
constexpr u32  k_odr_version  = 1u;

struct odr_writer_t {
    std::vector<u8> buf;

    void w_u8(u8 v) { buf.push_back(v); }
    void w_u16(u16 v) {
        u8 b[2];
        std::memcpy(b, &v, 2u);
        buf.insert(buf.end(), b, b + 2u);
    }
    void w_u32(u32 v) {
        u8 b[4];
        std::memcpy(b, &v, 4u);
        buf.insert(buf.end(), b, b + 4u);
    }
    void w_u64(u64 v) {
        u8 b[8];
        std::memcpy(b, &v, 8u);
        buf.insert(buf.end(), b, b + 8u);
    }
    void w_i64(i64 v) {
        u64 u = 0u;
        std::memcpy(&u, &v, 8u);
        w_u64(u);
    }
    void w_f64(double v) {
        u64 u = 0u;
        std::memcpy(&u, &v, 8u);
        w_u64(u);
    }
    void w_str(const std::string& s) {
        w_u32(static_cast<u32>(s.size()));
        buf.insert(buf.end(), s.begin(), s.end());
    }
    void w_abi_arg(const odr_abi_arg_t& a) {
        w_u8(static_cast<u8>(a.kind));
        w_u8(static_cast<u8>(a.direct_ty));
        w_u32(static_cast<u32>(a.coerce_tys.size()));
        for (val_ty_t vt : a.coerce_tys)
            w_u8(static_cast<u8>(vt));
        w_u32(a.size);
        w_u32(a.align);
        w_u8(a.zext ? 1u : 0u);
        w_u8(a.sext ? 1u : 0u);
    }
    void w_abi_sig(const odr_abi_sig_t& s) {
        w_abi_arg(s.ret);
        w_u32(static_cast<u32>(s.params.size()));
        for (const odr_abi_arg_t& p : s.params)
            w_abi_arg(p);
        w_u8(s.is_variadic ? 1u : 0u);
        w_u32(s.fixed_params);
    }
};

struct odr_reader_t {
    const u8*   data = nullptr;
    std::size_t len  = 0u;
    std::size_t pos  = 0u;
    bool        ok   = true;

    bool need(std::size_t n) {
        if (!ok || n > len - pos) {
            ok = false;
            return false;
        }
        return true;
    }
    u8 r_u8() {
        if (!need(1u)) return 0u;
        return data[pos++];
    }
    u16 r_u16() {
        if (!need(2u)) return 0u;
        u16 v = 0u;
        std::memcpy(&v, data + pos, 2u);
        pos += 2u;
        return v;
    }
    u32 r_u32() {
        if (!need(4u)) return 0u;
        u32 v = 0u;
        std::memcpy(&v, data + pos, 4u);
        pos += 4u;
        return v;
    }
    u64 r_u64() {
        if (!need(8u)) return 0u;
        u64 v = 0u;
        std::memcpy(&v, data + pos, 8u);
        pos += 8u;
        return v;
    }
    i64 r_i64() {
        u64 u = r_u64();
        i64 v = 0;
        std::memcpy(&v, &u, 8u);
        return v;
    }
    double r_f64() {
        u64    u = r_u64();
        double v = 0.0;
        std::memcpy(&v, &u, 8u);
        return v;
    }
    std::string r_str() {
        u32 n = r_u32();
        if (!need(n)) return {};
        std::string s(reinterpret_cast<const char*>(data + pos), n);
        pos += n;
        return s;
    }
    odr_abi_arg_t r_abi_arg() {
        odr_abi_arg_t a;
        a.kind      = static_cast<abi_kind_t>(r_u8());
        a.direct_ty = static_cast<val_ty_t>(r_u8());
        u32 cn      = r_u32();
        if (cn > 64u) { ok = false; return a; }
        a.coerce_tys.reserve(cn);
        for (u32 i = 0u; i < cn; ++i)
            a.coerce_tys.push_back(static_cast<val_ty_t>(r_u8()));
        a.size  = r_u32();
        a.align = r_u32();
        a.zext  = r_u8() != 0u;
        a.sext  = r_u8() != 0u;
        return a;
    }
    odr_abi_sig_t r_abi_sig() {
        odr_abi_sig_t s;
        s.ret = r_abi_arg();
        u32 pn = r_u32();
        if (pn > 4096u) { ok = false; return s; }
        s.params.reserve(pn);
        for (u32 i = 0u; i < pn; ++i)
            s.params.push_back(r_abi_arg());
        s.is_variadic  = r_u8() != 0u;
        s.fixed_params = r_u32();
        return s;
    }
};

} // namespace

bool odr_cache_t::save_file(const std::string& path) const {
    std::vector<std::shared_ptr<const odr_entry_t>> snap;
    {
        std::shared_lock lk(m_mu);
        snap.reserve(m_entries.size());
        for (const auto& [k, v] : m_entries)
            snap.push_back(v);
    }

    odr_writer_t w;
    w.buf.reserve(snap.size() * 512u + 32u);
    w.buf.insert(w.buf.end(), k_odr_magic, k_odr_magic + 8u);
    w.w_u32(k_odr_version);
    w.w_u32(static_cast<u32>(snap.size()));

    for (const auto& ep : snap) {
        const odr_entry_t& e = *ep;
        w.w_u64(e.key.template_def_hash);
        w.w_str(e.key.canonical_sym);
        w.w_u64(e.key.visible_lookup_digest);
        w.w_u64(e.key.dialect_flags);

        const odr_func_t& f = e.func;
        w.w_str(f.name);
        w.w_u8(static_cast<u8>(f.linkage));
        w.w_u8(static_cast<u8>(f.visibility));
        w.w_str(f.comdat);
        w.w_str(f.section);
        w.w_u8(f.is_declaration ? 1u : 0u);
        w.w_u8(f.dso_local ? 1u : 0u);
        w.w_u32(f.personality_fn);
        w.w_abi_sig(f.sig);

        w.w_u32(static_cast<u32>(f.blocks.size()));
        for (const block_t& bb : f.blocks) {
            w.w_u32(bb.id);
            w.w_str(bb.name);
            w.w_u32(static_cast<u32>(bb.insts.size()));
            for (u32 iid : bb.insts)
                w.w_u32(iid);
        }

        w.w_u32(static_cast<u32>(f.insts.size()));
        for (const odr_inst_t& ins : f.insts) {
            w.w_u32(ins.id);
            w.w_u8(static_cast<u8>(ins.op));
            w.w_u8(static_cast<u8>(ins.ty));
            w.w_u16(ins.flags);
            w.w_u32(ins.align);
            w.w_u32(ins.block_id);
            w.w_u8(static_cast<u8>(ins.order));
            w.w_u8(static_cast<u8>(ins.rmw));
            w.w_u32(static_cast<u32>(ins.ops.size()));
            for (u32 ov : ins.ops)
                w.w_u32(ov);
            w.w_u64(ins.imm_u64);
            w.w_f64(ins.imm_f64);
            w.w_u32(ins.target_id);
            w.w_u32(ins.bb_true);
            w.w_u32(ins.bb_false);
            w.w_u32(ins.sig_id);
            w.w_u32(static_cast<u32>(ins.phi_in.size()));
            for (const phi_incoming_t& pi : ins.phi_in) {
                w.w_u32(pi.val_id);
                w.w_u32(pi.block_id);
            }
            w.w_u32(static_cast<u32>(ins.cases.size()));
            for (const switch_case_t& sc : ins.cases) {
                w.w_i64(sc.value);
                w.w_u32(sc.block_id);
            }
            w.w_u32(static_cast<u32>(ins.catch_globals.size()));
            for (u32 cg : ins.catch_globals)
                w.w_u32(cg);
            w.w_u8(ins.lp_cleanup ? 1u : 0u);
        }

        w.w_u32(static_cast<u32>(e.ref_funcs.size()));
        for (const odr_func_ref_t& rf : e.ref_funcs) {
            w.w_str(rf.name);
            w.w_abi_sig(rf.sig);
            w.w_u8(rf.was_odr_def ? 1u : 0u);
        }

        w.w_u32(static_cast<u32>(e.ref_globals.size()));
        for (const odr_global_ref_t& rg : e.ref_globals) {
            w.w_str(rg.name);
            w.w_u8(rg.is_const ? 1u : 0u);
            w.w_u64(rg.byte_size);
            w.w_u32(rg.align);
            w.w_u8(static_cast<u8>(rg.visibility));
        }

        w.w_u32(static_cast<u32>(e.ref_sigs.size()));
        for (const odr_abi_sig_t& rs : e.ref_sigs)
            w.w_abi_sig(rs);
    }

    u64 cksum = hash_bytes(reinterpret_cast<const char*>(w.buf.data()), w.buf.size());
    w.w_u64(cksum);

    std::string   tmp_path = path + ".tmp." + std::to_string(static_cast<long>(::getpid()));
    std::ofstream ofs(tmp_path, std::ios::binary | std::ios::trunc);
    if (!ofs)
        return false;
    ofs.write(reinterpret_cast<const char*>(w.buf.data()), static_cast<std::streamsize>(w.buf.size()));
    ofs.close();
    if (!ofs) {
        std::remove(tmp_path.c_str());
        return false;
    }
    if (std::rename(tmp_path.c_str(), path.c_str()) != 0) {
        std::remove(tmp_path.c_str());
        return false;
    }
    return true;
}

std::size_t odr_cache_t::load_file(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs)
        return 0u;
    std::streamsize sz = ifs.tellg();
    if (sz < 24)
        return 0u;
    std::vector<u8> raw(static_cast<std::size_t>(sz));
    ifs.seekg(0);
    if (!ifs.read(reinterpret_cast<char*>(raw.data()), sz))
        return 0u;

    if (std::memcmp(raw.data(), k_odr_magic, 8u) != 0)
        return 0u;

    u64 stored_cksum = 0u;
    std::memcpy(&stored_cksum, raw.data() + raw.size() - 8u, 8u);
    if (hash_bytes(reinterpret_cast<const char*>(raw.data()), raw.size() - 8u) != stored_cksum)
        return 0u;

    odr_reader_t r{raw.data(), raw.size() - 8u, 8u, true};
    if (r.r_u32() != k_odr_version)
        return 0u;
    u32 count = r.r_u32();

    std::vector<std::shared_ptr<odr_entry_t>> loaded;
    loaded.reserve(count);

    for (u32 ei = 0u; ei < count && r.ok; ++ei) {
        auto ent = std::make_shared<odr_entry_t>();
        ent->key.template_def_hash     = r.r_u64();
        ent->key.canonical_sym         = r.r_str();
        ent->key.visible_lookup_digest = r.r_u64();
        ent->key.dialect_flags         = r.r_u64();

        odr_func_t& f     = ent->func;
        f.name            = r.r_str();
        f.linkage         = static_cast<linkage_t>(r.r_u8());
        f.visibility      = static_cast<visibility_t>(r.r_u8());
        f.comdat          = r.r_str();
        f.section         = r.r_str();
        f.is_declaration  = r.r_u8() != 0u;
        f.dso_local       = r.r_u8() != 0u;
        f.personality_fn  = r.r_u32();
        f.sig             = r.r_abi_sig();

        u32 bn = r.r_u32();
        f.blocks.reserve(bn);
        for (u32 bi = 0u; bi < bn && r.ok; ++bi) {
            block_t bb;
            bb.id   = r.r_u32();
            bb.name = r.r_str();
            u32 in  = r.r_u32();
            bb.insts.reserve(in);
            for (u32 ii = 0u; ii < in && r.ok; ++ii)
                bb.insts.push_back(r.r_u32());
            f.blocks.push_back(std::move(bb));
        }

        u32 ins_n = r.r_u32();
        f.insts.reserve(ins_n);
        for (u32 ii = 0u; ii < ins_n && r.ok; ++ii) {
            odr_inst_t ins;
            ins.id       = r.r_u32();
            ins.op       = static_cast<op_t>(r.r_u8());
            ins.ty       = static_cast<val_ty_t>(r.r_u8());
            ins.flags    = r.r_u16();
            ins.align    = r.r_u32();
            ins.block_id = r.r_u32();
            ins.order    = static_cast<mem_order_t>(r.r_u8());
            ins.rmw      = static_cast<rmw_op_t>(r.r_u8());
            u32 on       = r.r_u32();
            ins.ops.reserve(on);
            for (u32 oi = 0u; oi < on && r.ok; ++oi)
                ins.ops.push_back(r.r_u32());
            ins.imm_u64   = r.r_u64();
            ins.imm_f64   = r.r_f64();
            ins.target_id = r.r_u32();
            ins.bb_true   = r.r_u32();
            ins.bb_false  = r.r_u32();
            ins.sig_id    = r.r_u32();
            u32 phn       = r.r_u32();
            ins.phi_in.reserve(phn);
            for (u32 pi = 0u; pi < phn && r.ok; ++pi) {
                u32 vid = r.r_u32();
                u32 bid = r.r_u32();
                ins.phi_in.push_back(phi_incoming_t{vid, bid});
            }
            u32 csn = r.r_u32();
            ins.cases.reserve(csn);
            for (u32 ci = 0u; ci < csn && r.ok; ++ci) {
                i64 cv  = r.r_i64();
                u32 bid = r.r_u32();
                ins.cases.push_back(switch_case_t{cv, bid});
            }
            u32 cgn = r.r_u32();
            ins.catch_globals.reserve(cgn);
            for (u32 gi = 0u; gi < cgn && r.ok; ++gi)
                ins.catch_globals.push_back(r.r_u32());
            ins.lp_cleanup = r.r_u8() != 0u;
            f.insts.push_back(std::move(ins));
        }

        u32 rfn = r.r_u32();
        ent->ref_funcs.reserve(rfn);
        for (u32 ri = 0u; ri < rfn && r.ok; ++ri) {
            odr_func_ref_t rf;
            rf.name        = r.r_str();
            rf.sig         = r.r_abi_sig();
            rf.was_odr_def = r.r_u8() != 0u;
            ent->ref_funcs.push_back(std::move(rf));
        }

        u32 rgn = r.r_u32();
        ent->ref_globals.reserve(rgn);
        for (u32 ri = 0u; ri < rgn && r.ok; ++ri) {
            odr_global_ref_t rg;
            rg.name       = r.r_str();
            rg.is_const   = r.r_u8() != 0u;
            rg.byte_size  = r.r_u64();
            rg.align      = r.r_u32();
            rg.visibility = static_cast<visibility_t>(r.r_u8());
            ent->ref_globals.push_back(std::move(rg));
        }

        u32 rsn = r.r_u32();
        ent->ref_sigs.reserve(rsn);
        for (u32 ri = 0u; ri < rsn && r.ok; ++ri)
            ent->ref_sigs.push_back(r.r_abi_sig());

        if (r.ok && ent->key.template_def_hash != 0u && !ent->key.canonical_sym.empty())
            loaded.push_back(std::move(ent));
    }

    if (!r.ok || r.pos != r.len)
        return 0u;

    std::size_t      added = 0u;
    std::unique_lock lk(m_mu);
    for (auto& ent : loaded) {
        auto [it, inserted] = m_entries.emplace(ent->key, ent);
        if (inserted) {
            ++added;
            std::string skey = make_sym_key(ent->key.canonical_sym,
                                            ent->key.visible_lookup_digest,
                                            ent->key.dialect_flags);
            m_by_sym.emplace(std::move(skey), ent);
        }
    }
    return added;
}

} // namespace xf::ir
