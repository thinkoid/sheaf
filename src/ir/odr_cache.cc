#include "xf/ir/odr_cache.hh"

#include <cstdio>
#include <cstring>
#include <fstream>
#include <mutex>
#include <sstream>
#include <unordered_set>
#include <unistd.h>

#include "xf/support/hash.hh"
#include "xf/support/small_vec.hh"

namespace xf::ir {

namespace {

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
    r.is_nounwind    = f.is_nounwind;
    r.personality_fn = f.personality_fn;
    r.sig            = to_odr_abi_sig(f.sig);
    r.blocks         = f.blocks;
    r.insts          = f.insts;
    r.op_pool        = f.op_pool;
    r.phi_pool       = f.phi_pool;
    r.switch_pool    = f.switch_pool;
    r.catch_pool     = f.catch_pool;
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
       << "|N" << (fn.is_nounwind ? 1 : 0)
       << "|P" << (fn.personality_fn != invalid_id ? resolve_fn(fn.personality_fn) : std::string_view{})
       << "|S";
    dump_abi_sig(os, fn.sig);
    os << "\n";

    for (const block_t& bb : fn.blocks) {
        os << "bb" << bb.id << ":\n";
        for (u32 iid : bb.insts) {
            const inst_t& ins = fn.insts[iid];
            os << "  %" << ins.id << "=" << static_cast<u32>(ins.op)
               << ":" << static_cast<u32>(ins.ty)
               << " f=" << static_cast<u32>(ins.flags) << " a=" << ins.align;
            if (ins.op == op_t::atomic_load || ins.op == op_t::atomic_store
                || ins.op == op_t::atomic_rmw || ins.op == op_t::atomic_cas || ins.op == op_t::fence) {
                os << " o=" << static_cast<u32>(ins.order()) << " r=" << static_cast<u32>(ins.rmw());
            }
            for (u32 opv : fn.inst_ops(ins))
                os << " %" << opv;
            if (ins.op == op_t::const_int || ins.op == op_t::alloca_op)
                os << " i=" << ins.imm_u64();
            if (ins.op == op_t::const_float)
                os << " fp=" << ins.imm_f64();
            if (ins.op == op_t::param)
                os << " p=" << ins.target_id;
            else if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                     && ins.target_id != invalid_id) {
                os << " fn@" << resolve_fn(ins.target_id);
            } else if ((ins.op == op_t::global_addr || ins.op == op_t::eh_typeid)
                       && ins.target_id != invalid_id) {
                os << " gl@" << resolve_gl(ins.target_id);
            }
            if ((ins.op == op_t::call || ins.op == op_t::invoke) && ins.sig_id != invalid_id) {
                os << " sig=";
                dump_abi_sig(os, resolve_sig(ins.sig_id));
            }
            if (ins.op == op_t::br || ins.op == op_t::cond_br || ins.op == op_t::invoke
                || ins.op == op_t::switch_op) {
                os << " t=" << ins.bb_true();
            }
            if (ins.op == op_t::cond_br || ins.op == op_t::invoke)
                os << " f=" << ins.bb_false();
            if (ins.op == op_t::phi) {
                for (const phi_incoming_t& pi : fn.phi_in(ins))
                    os << " [%" << pi.val_id << ",bb" << pi.block_id << "]";
            }
            if (ins.op == op_t::switch_op) {
                for (const switch_case_t& sc : fn.switch_cases(ins))
                    os << " (" << sc.value << "->bb" << sc.block_id << ")";
            }
            if (ins.op == op_t::landingpad) {
                os << " lp=" << (ins.lp_cleanup() ? 1 : 0);
                for (u32 cg : fn.catch_globals(ins))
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

static u64 hash_odr_view(u64 def_hash, std::string_view sym, u64 lookup_digest, u64 dialect_flags) noexcept {
    u64 h = hash_u64(def_hash);
    h     = hash_u64(h ^ hash_str(sym));
    h     = hash_u64(h ^ lookup_digest);
    h     = hash_u64(h ^ dialect_flags);
    return h == 0u ? 1u : h;
}

static u64 hash_odr_sym(std::string_view sym, u64 lookup_digest, u64 dialect_flags) noexcept {
    u64 h = hash_str(sym);
    h     = hash_u64(h ^ lookup_digest);
    h     = hash_u64(h ^ dialect_flags);
    return h == 0u ? 1u : h;
}

bool odr_cache_t::sym_shard_t::contains_sym(u64 h, std::string_view sym,
                                            u64 lookup_digest, u64 dialect_flags) const noexcept {
    if (slots.empty())
        return false;
    std::size_t mask = slots.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h) & mask;
    for (;;) {
        const slot_t& sl = slots[idx];
        if (sl.hash == 0u)
            return false;
        if (sl.hash == h) {
            const odr_key_t& k = sl.ent->key;
            if (k.visible_lookup_digest == lookup_digest && k.dialect_flags == dialect_flags
                && k.canonical_sym == sym) {
                return true;
            }
        }
        idx = (idx + 1u) & mask;
    }
}

std::shared_ptr<const odr_entry_t> odr_cache_t::sym_shard_t::find_sym(u64 h, std::string_view sym,
                                                                      u64 lookup_digest, u64 dialect_flags) const {
    if (slots.empty())
        return nullptr;
    std::size_t mask = slots.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h) & mask;
    for (;;) {
        const slot_t& sl = slots[idx];
        if (sl.hash == 0u)
            return nullptr;
        if (sl.hash == h) {
            const odr_key_t& k = sl.ent->key;
            if (k.visible_lookup_digest == lookup_digest && k.dialect_flags == dialect_flags
                && k.canonical_sym == sym) {
                return sl.ent;
            }
        }
        idx = (idx + 1u) & mask;
    }
}

void odr_cache_t::sym_shard_t::insert_sym(u64 h, std::shared_ptr<const odr_entry_t> ent) {
    if (slots.empty() || (count + 1u) * 2u > slots.size()) {
        std::size_t         ncap = slots.empty() ? 64u : slots.size() * 2u;
        std::vector<slot_t> nslots(ncap);
        std::size_t         nmask = ncap - 1u;
        for (slot_t& old : slots) {
            if (old.hash == 0u)
                continue;
            std::size_t ni = static_cast<std::size_t>(old.hash) & nmask;
            while (nslots[ni].hash != 0u)
                ni = (ni + 1u) & nmask;
            nslots[ni] = std::move(old);
        }
        slots.swap(nslots);
    }
    std::size_t mask = slots.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h) & mask;
    for (;;) {
        slot_t& sl = slots[idx];
        if (sl.hash == 0u) {
            sl.hash = h;
            sl.ent  = std::move(ent);
            ++count;
            return;
        }
        if (sl.hash == h) {
            const odr_key_t& k  = sl.ent->key;
            const odr_key_t& nk = ent->key;
            if (k.visible_lookup_digest == nk.visible_lookup_digest && k.dialect_flags == nk.dialect_flags
                && k.canonical_sym == nk.canonical_sym) {
                return;
            }
        }
        idx = (idx + 1u) & mask;
    }
}

bool odr_cache_t::entry_shard_t::contains_view(u64 h, u64 def_hash, std::string_view sym,
                                               u64 lookup_digest, u64 dialect_flags) const noexcept {
    if (slots.empty())
        return false;
    std::size_t mask = slots.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h) & mask;
    for (;;) {
        const slot_t& sl = slots[idx];
        if (sl.hash == 0u)
            return false;
        if (sl.hash == h) {
            const odr_key_t& k = sl.ent->key;
            if (k.template_def_hash == def_hash && k.visible_lookup_digest == lookup_digest
                && k.dialect_flags == dialect_flags && k.canonical_sym == sym) {
                return true;
            }
        }
        idx = (idx + 1u) & mask;
    }
}

std::shared_ptr<const odr_entry_t> odr_cache_t::entry_shard_t::find_key(u64 h, const odr_key_t& key) const {
    if (slots.empty())
        return nullptr;
    std::size_t mask = slots.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h) & mask;
    for (;;) {
        const slot_t& sl = slots[idx];
        if (sl.hash == 0u)
            return nullptr;
        if (sl.hash == h && sl.ent->key == key)
            return sl.ent;
        idx = (idx + 1u) & mask;
    }
}

bool odr_cache_t::entry_shard_t::insert_entry(u64 h, const std::shared_ptr<const odr_entry_t>& ent) {
    if (slots.empty() || (count + 1u) * 2u > slots.size()) {
        std::size_t         ncap = slots.empty() ? 64u : slots.size() * 2u;
        std::vector<slot_t> nslots(ncap);
        std::size_t         nmask = ncap - 1u;
        for (slot_t& old : slots) {
            if (old.hash == 0u)
                continue;
            std::size_t ni = static_cast<std::size_t>(old.hash) & nmask;
            while (nslots[ni].hash != 0u)
                ni = (ni + 1u) & nmask;
            nslots[ni] = std::move(old);
        }
        slots.swap(nslots);
    }
    std::size_t mask = slots.size() - 1u;
    std::size_t idx  = static_cast<std::size_t>(h) & mask;
    for (;;) {
        slot_t& sl = slots[idx];
        if (sl.hash == 0u) {
            sl.hash = h;
            sl.ent  = ent;
            ++count;
            return true;
        }
        if (sl.hash == h && sl.ent->key == ent->key)
            return false;
        idx = (idx + 1u) & mask;
    }
}

bool odr_cache_t::contains(u64 def_hash, std::string_view canonical_sym,
                           u64 lookup_digest, u64 dialect_flags) const {
    if (empty() || def_hash == 0u || canonical_sym.empty())
        return false;

    u64                  h  = hash_odr_view(def_hash, canonical_sym, lookup_digest, dialect_flags);
    std::size_t          si = shard_of_hash(static_cast<std::size_t>(h));
    const entry_shard_t& sh = m_entry_shards[si];
    std::lock_guard      lk(sh.mu);

    return sh.contains_view(h, def_hash, canonical_sym, lookup_digest, dialect_flags);
}

std::shared_ptr<const odr_entry_t> odr_cache_t::lookup(const odr_key_t& key) const {
    if (empty() || key.template_def_hash == 0u || key.canonical_sym.empty())
        return nullptr;

    u64                  h  = hash_odr_view(key.template_def_hash, key.canonical_sym,
                                            key.visible_lookup_digest, key.dialect_flags);
    std::size_t          si = shard_of_hash(static_cast<std::size_t>(h));
    const entry_shard_t& sh = m_entry_shards[si];
    std::lock_guard      lk(sh.mu);

    return sh.find_key(h, key);
}

std::shared_ptr<const odr_entry_t> odr_cache_t::lookup_by_sym(std::string_view canonical_sym,
                                                              u64              lookup_digest,
                                                              u64              dialect_flags) const {
    if (empty() || canonical_sym.empty())
        return nullptr;

    u64                sh_h = hash_odr_sym(canonical_sym, lookup_digest, dialect_flags);
    std::size_t        si   = shard_of_hash(static_cast<std::size_t>(sh_h));
    const sym_shard_t& sh   = m_sym_shards[si];
    std::lock_guard    lk(sh.mu);

    return sh.find_sym(sh_h, canonical_sym, lookup_digest, dialect_flags);
}

void odr_cache_t::publish_from_module(const module_t&                           mod,
                                      const std::unordered_map<u32, odr_key_t>& cand_keys) {
    if (cand_keys.empty())
        return;

    // Step 1: initial eligibility filter (no internal or non-declaration globals, no internal/non-ODR defined funcs).
    std::vector<u8>  is_eligible(mod.funcs.size(), 0u);
    std::vector<u32> elig_fids;
    elig_fids.reserve(cand_keys.size());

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
                    || mod.globals[ins.target_id].linkage == linkage_t::internal
                    || mod.globals[ins.target_id].tls != tls_model_t::none) {
                    ok = false;
                }
            } else if (ins.op == op_t::landingpad) {
                for (u32 cg : fn.catch_globals(ins)) {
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

        if (ok) {
            is_eligible[fid] = 1u;
            elig_fids.push_back(fid);
        }
    }

    if (elig_fids.empty())
        return;

    // Step 2: fixpoint prune — every defined callee referenced by an eligible function must itself
    // be in `is_eligible` (or already published in the cache) so cached closures are 100% self-contained!
    std::vector<u8> callee_cached(mod.funcs.size(), 0u);
    if (!empty()) {
        std::vector<u8> callee_checked(mod.funcs.size(), 0u);
        for (u32 fid : elig_fids) {
            const odr_key_t& k = cand_keys.at(fid);
            for (const inst_t& ins : mod.funcs[fid].insts) {
                if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                    && ins.target_id != invalid_id && ins.target_id < mod.funcs.size()) {
                    const func_t& callee = mod.funcs[ins.target_id];
                    if (!callee.is_declaration && !is_eligible[ins.target_id]
                        && !callee_checked[ins.target_id]) {
                        callee_checked[ins.target_id] = 1u;
                        u64                sh_h = hash_odr_sym(callee.name, k.visible_lookup_digest, k.dialect_flags);
                        std::size_t        si   = shard_of_hash(static_cast<std::size_t>(sh_h));
                        const sym_shard_t& sh   = m_sym_shards[si];
                        std::lock_guard    lk(sh.mu);
                        if (sh.contains_sym(sh_h, callee.name, k.visible_lookup_digest, k.dialect_flags))
                            callee_cached[ins.target_id] = 1u;
                    }
                }
            }
        }
    }

    bool changed = true;
    while (changed) {
        changed = false;
        std::size_t out_n = 0u;
        for (std::size_t i = 0u; i < elig_fids.size(); ++i) {
            u32           fid  = elig_fids[i];
            const func_t& fn   = mod.funcs[fid];
            bool          keep = true;
            for (const inst_t& ins : fn.insts) {
                if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                    && ins.target_id != invalid_id) {
                    const func_t& callee = mod.funcs[ins.target_id];
                    if (!callee.is_declaration && !is_eligible[ins.target_id]
                        && !callee_cached[ins.target_id]) {
                        keep = false;
                        break;
                    }
                }
            }
            if (!keep) {
                is_eligible[fid] = 0u;
                changed          = true;
            } else {
                elig_fids[out_n++] = fid;
            }
        }
        elig_fids.resize(out_n);
    }

    if (elig_fids.empty())
        return;

    // Step 3: build module-independent entries outside write locks, skipping already-cached keys!
    std::vector<std::shared_ptr<odr_entry_t>> built;
    built.reserve(elig_fids.size());

    for (u32 fid : elig_fids) {
        const odr_key_t& k = cand_keys.at(fid);
        if (contains(k.template_def_hash, k.canonical_sym, k.visible_lookup_digest, k.dialect_flags))
            continue;

        auto ent  = std::make_shared<odr_entry_t>();
        ent->key  = k;
        ent->func = to_odr_func(mod.funcs[fid]);

        struct id_pair_t {
            u32 old_id = 0u;
            u32 new_id = 0u;
        };
        small_vec_t<id_pair_t, 16> fn_remap;
        small_vec_t<id_pair_t, 16> gl_remap;
        small_vec_t<id_pair_t, 16> sig_remap;

        auto map_fn = [&](u32 old_fid) -> u32 {
            if (old_fid == invalid_id)
                return invalid_id;
            for (const id_pair_t& kv : fn_remap) {
                if (kv.old_id == old_fid)
                    return kv.new_id;
            }
            u32           nid = static_cast<u32>(ent->ref_funcs.size());
            const func_t& cf  = mod.funcs[old_fid];
            ent->ref_funcs.push_back(odr_func_ref_t{cf.name, to_odr_abi_sig(cf.sig),
                                                    !cf.is_declaration, cf.is_nounwind});
            fn_remap.push_back(id_pair_t{old_fid, nid});
            return nid;
        };

        auto map_gl = [&](u32 old_gid) -> u32 {
            if (old_gid == invalid_id)
                return invalid_id;
            for (const id_pair_t& kv : gl_remap) {
                if (kv.old_id == old_gid)
                    return kv.new_id;
            }
            u32             nid = static_cast<u32>(ent->ref_globals.size());
            const global_t& cg  = mod.globals[old_gid];
            ent->ref_globals.push_back(odr_global_ref_t{cg.name, cg.is_const, cg.byte_size, cg.align, cg.visibility});
            gl_remap.push_back(id_pair_t{old_gid, nid});
            return nid;
        };

        auto map_sig = [&](u32 old_sid) -> u32 {
            if (old_sid == invalid_id)
                return invalid_id;
            for (const id_pair_t& kv : sig_remap) {
                if (kv.old_id == old_sid)
                    return kv.new_id;
            }
            u32 nid = static_cast<u32>(ent->ref_sigs.size());
            ent->ref_sigs.push_back(to_odr_abi_sig(mod.sigs[old_sid]));
            sig_remap.push_back(id_pair_t{old_sid, nid});
            return nid;
        };

        if (ent->func.personality_fn != invalid_id)
            ent->func.personality_fn = map_fn(ent->func.personality_fn);

        for (inst_t& ins : ent->func.insts) {
            if ((ins.op == op_t::call || ins.op == op_t::invoke || ins.op == op_t::func_addr)
                && ins.target_id != invalid_id) {
                ins.target_id = map_fn(ins.target_id);
            } else if ((ins.op == op_t::global_addr || ins.op == op_t::eh_typeid)
                       && ins.target_id != invalid_id) {
                ins.target_id = map_gl(ins.target_id);
            } else if (ins.op == op_t::landingpad) {
                for (u32& cg : ent->func.catch_globals(ins))
                    cg = map_gl(cg);
            }
            if ((ins.op == op_t::call || ins.op == op_t::invoke) && ins.sig_id != invalid_id)
                ins.sig_id = map_sig(ins.sig_id);
        }

        built.push_back(std::move(ent));
    }

    // Step 4: publish all entries into `m_sym_shards` BEFORE exposing any of them in
    // `m_entry_shards` so concurrent readers installing a caller's closure via `lookup_by_sym`
    // are guaranteed to see every transitive callee already present.
    for (const auto& ent : built) {
        u64          sh_h = hash_odr_sym(ent->key.canonical_sym,
                                         ent->key.visible_lookup_digest,
                                         ent->key.dialect_flags);
        std::size_t  si   = shard_of_hash(static_cast<std::size_t>(sh_h));
        sym_shard_t& ss   = m_sym_shards[si];
        std::lock_guard lk(ss.mu);
        ss.insert_sym(sh_h, ent);
    }

    u64 added = 0u;
    for (auto& ent : built) {
        u64            h  = hash_odr_view(ent->key.template_def_hash, ent->key.canonical_sym,
                                          ent->key.visible_lookup_digest, ent->key.dialect_flags);
        std::size_t    ei = shard_of_hash(static_cast<std::size_t>(h));
        entry_shard_t& es = m_entry_shards[ei];
        bool           inserted = false;
        {
            std::lock_guard lk(es.mu);
            inserted = es.insert_entry(h, ent);
        }
        if (inserted)
            ++added;
    }
    if (added > 0u)
        m_published.fetch_add(added, std::memory_order_relaxed);
}

odr_stats_t odr_cache_t::stats() const noexcept {
    odr_stats_t st;
    for (const entry_shard_t& es : m_entry_shards) {
        std::lock_guard lk(es.mu);
        st.entries += static_cast<u64>(es.count);
    }
    for (const cg_shard_t& cs : m_cg_shards) {
        std::lock_guard lk(cs.mu);
        st.cg_entries += static_cast<u64>(cs.compiled.size());
    }
    st.sema_skips = m_sema_skips.load(std::memory_order_relaxed);
    st.ir_hits    = m_ir_hits.load(std::memory_order_relaxed);
    st.ir_misses  = m_ir_misses.load(std::memory_order_relaxed);
    st.published  = m_published.load(std::memory_order_relaxed);
    st.cg_hits    = m_cg_hits.load(std::memory_order_relaxed);
    st.cg_misses  = m_cg_misses.load(std::memory_order_relaxed);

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
    r.is_nounwind    = f.is_nounwind;
    r.personality_fn = f.personality_fn;
    r.sig            = odr_to_abi_sig(f.sig);
    r.blocks         = f.blocks;
    r.insts          = f.insts;
    r.op_pool        = f.op_pool;
    r.phi_pool       = f.phi_pool;
    r.switch_pool    = f.switch_pool;
    r.catch_pool     = f.catch_pool;

    return r;
}

namespace {

constexpr char k_odr_magic[8] = {'X', 'F', 'O', 'D', 'R', 'C', '0', '2'};
constexpr u32  k_odr_version  = 4u;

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
    for (const entry_shard_t& es : m_entry_shards) {
        std::lock_guard lk(es.mu);
        for (const auto& sl : es.slots) {
            if (sl.hash != 0u)
                snap.push_back(sl.ent);
        }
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
        w.w_u8(f.is_nounwind ? 1u : 0u);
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
        if (!f.insts.empty()) {
            const u8* p = reinterpret_cast<const u8*>(f.insts.data());
            w.buf.insert(w.buf.end(), p, p + f.insts.size() * sizeof(inst_t));
        }
        w.w_u32(static_cast<u32>(f.op_pool.size()));
        if (!f.op_pool.empty()) {
            const u8* p = reinterpret_cast<const u8*>(f.op_pool.data());
            w.buf.insert(w.buf.end(), p, p + f.op_pool.size() * sizeof(u32));
        }
        w.w_u32(static_cast<u32>(f.phi_pool.size()));
        if (!f.phi_pool.empty()) {
            const u8* p = reinterpret_cast<const u8*>(f.phi_pool.data());
            w.buf.insert(w.buf.end(), p, p + f.phi_pool.size() * sizeof(phi_incoming_t));
        }
        w.w_u32(static_cast<u32>(f.switch_pool.size()));
        if (!f.switch_pool.empty()) {
            const u8* p = reinterpret_cast<const u8*>(f.switch_pool.data());
            w.buf.insert(w.buf.end(), p, p + f.switch_pool.size() * sizeof(switch_case_t));
        }
        w.w_u32(static_cast<u32>(f.catch_pool.size()));
        if (!f.catch_pool.empty()) {
            const u8* p = reinterpret_cast<const u8*>(f.catch_pool.data());
            w.buf.insert(w.buf.end(), p, p + f.catch_pool.size() * sizeof(u32));
        }

        w.w_u32(static_cast<u32>(e.ref_funcs.size()));
        for (const odr_func_ref_t& rf : e.ref_funcs) {
            w.w_str(rf.name);
            w.w_abi_sig(rf.sig);
            w.w_u8(rf.was_odr_def ? 1u : 0u);
            w.w_u8(rf.is_nounwind ? 1u : 0u);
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
        f.is_nounwind     = r.r_u8() != 0u;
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

        auto read_pod_vec = [&](auto& vec) {
            using elem_t = typename std::decay_t<decltype(vec)>::value_type;
            u32 n        = r.r_u32();
            std::size_t bytes = static_cast<std::size_t>(n) * sizeof(elem_t);
            if (!r.need(bytes))
                return;
            vec.resize(n);
            if (bytes > 0u)
                std::memcpy(vec.data(), r.data + r.pos, bytes);
            r.pos += bytes;
        };

        read_pod_vec(f.insts);
        read_pod_vec(f.op_pool);
        read_pod_vec(f.phi_pool);
        read_pod_vec(f.switch_pool);
        read_pod_vec(f.catch_pool);

        u32 rfn = r.r_u32();
        ent->ref_funcs.reserve(rfn);
        for (u32 ri = 0u; ri < rfn && r.ok; ++ri) {
            odr_func_ref_t rf;
            rf.name        = r.r_str();
            rf.sig         = r.r_abi_sig();
            rf.was_odr_def = r.r_u8() != 0u;
            rf.is_nounwind = r.r_u8() != 0u;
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

    std::size_t added = 0u;
    for (auto& ent : loaded) {
        u64                                h      = hash_odr_view(ent->key.template_def_hash, ent->key.canonical_sym,
                                                                  ent->key.visible_lookup_digest, ent->key.dialect_flags);
        std::size_t                        ei     = shard_of_hash(static_cast<std::size_t>(h));
        entry_shard_t&                     es     = m_entry_shards[ei];
        std::shared_ptr<const odr_entry_t> stored = ent;
        bool                               inserted = false;
        {
            std::lock_guard lk(es.mu);
            inserted = es.insert_entry(h, stored);
        }
        if (inserted) {
            ++added;
            u64          sh_h = hash_odr_sym(ent->key.canonical_sym,
                                             ent->key.visible_lookup_digest,
                                             ent->key.dialect_flags);
            std::size_t  si   = shard_of_hash(static_cast<std::size_t>(sh_h));
            sym_shard_t& ss   = m_sym_shards[si];
            std::lock_guard lk(ss.mu);
            ss.insert_sym(sh_h, std::move(stored));
        }
    }
    if (added > 0u)
        m_loaded.fetch_add(added, std::memory_order_relaxed);
    return added;
}

std::size_t odr_compiled_key_hash_t::operator()(const odr_compiled_key_t& k) const noexcept {
    u64 h = hash_str(k.canonical_sym);
    h     = hash_u64(h ^ k.ir_hash_lo);
    h     = hash_u64(h ^ k.ir_hash_hi);
    h     = hash_u64(h ^ static_cast<u64>(k.codegen_flags));

    return static_cast<std::size_t>(h);
}

std::shared_ptr<const odr_compiled_entry_t> odr_cache_t::lookup_compiled(const odr_compiled_key_t& key) const {
    if (compiled_empty() || key.canonical_sym.empty())
        return nullptr;

    std::size_t       ci = shard_of_hash(odr_compiled_key_hash_t{}(key));
    const cg_shard_t& cs = m_cg_shards[ci];
    std::lock_guard   lk(cs.mu);
    auto              it = cs.compiled.find(key);
    if (it == cs.compiled.end())
        return nullptr;

    return it->second;
}

void odr_cache_t::publish_compiled(std::vector<std::shared_ptr<odr_compiled_entry_t>>&& entries) {
    if (entries.empty())
        return;

    u64 added = 0u;
    for (auto& ep : entries) {
        if (ep != nullptr && !ep->key.canonical_sym.empty()) {
            std::size_t     ci = shard_of_hash(odr_compiled_key_hash_t{}(ep->key));
            cg_shard_t&     cs = m_cg_shards[ci];
            std::lock_guard lk(cs.mu);
            if (cs.compiled.emplace(ep->key, std::move(ep)).second)
                ++added;
        }
    }
    if (added > 0u)
        m_cg_published.fetch_add(added, std::memory_order_relaxed);
}

} // namespace xf::ir
