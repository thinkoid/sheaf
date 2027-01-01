#include "xf/front/constexpr.hh"
#include "xf/front/sema.hh"

#include <algorithm>
#include <bit>
#include <cmath>
#include <deque>
#include <unordered_map>
#include <vector>

namespace xf {

namespace {

struct ce_val_t {
    enum class kind_t : u8 {
        none = 0,
        int_v,
        float_v,
        ptr_v,
        agg_v,
    };

    kind_t kind        = kind_t::none;
    bool   is_unsigned = false;
    i64    ival        = 0;
    double fval        = 0.0;

    // Pointer value: either points to a slot inside evaluator's store (obj_id >= 0)
    // with element index, or null (obj_id < 0).
    i32                   ptr_obj   = -1;
    i64                   ptr_index = 0;
    const record_decl_t*  ptr_cls   = nullptr;
    i64                   ptr_off   = 0; // byte offset for base subobject adjustment

    // Aggregate: for array, elements[0..N-1]; for record, fields mapped by byte_offset or flat slots.
    std::vector<ce_val_t>                           elems;
    std::unordered_map<u64, std::size_t>            field_by_off; // byte_offset -> elems index
    const type_t*                                   ty = nullptr;

    bool is_truthy() const noexcept {
        switch (kind) {
        case kind_t::int_v:   return ival != 0;
        case kind_t::float_v: return fval != 0.0;
        case kind_t::ptr_v:   return ptr_obj >= 0;
        default:              return false;
        }
    }
};

struct ce_lval_t {
    bool      valid  = false;
    ce_val_t* slot   = nullptr;
    i32       obj_id = -1;
    i64       index  = 0;
    i64       byte_off = 0;
};

enum class flow_t : u8 {
    normal = 0,
    ret,
    brk,
    cont,
    err,
};

class ce_interp_t {
public:
    explicit ce_interp_t(const tu_t& tu, const interner_t& in, sema_t* sema)
        : m_tu(tu),
          m_in(in),
          m_sema(sema) {}

    constexpr_result_t eval_root(const expr_t* e) {
        ce_val_t v = eval_rval(e);
        if (!m_err.empty() || v.kind == ce_val_t::kind_t::none)
            return constexpr_result_t{false, false, false, 0, 0.0, m_err};

        constexpr_result_t res;
        res.ok = true;
        if (v.kind == ce_val_t::kind_t::float_v) {
            res.is_float = true;
            res.fval     = v.fval;
            res.ival     = static_cast<i64>(v.fval);
        } else if (v.kind == ce_val_t::kind_t::int_v) {
            res.is_unsigned = v.is_unsigned;
            res.ival        = v.ival;
            res.fval        = static_cast<double>(v.ival);
        } else if (v.kind == ce_val_t::kind_t::ptr_v) {
            res.ival = v.ptr_obj >= 0 ? 1 : 0;
        } else {
            res.ok    = false;
            res.error = "expression does not evaluate to a scalar constant";
        }

        return res;
    }

private:
    static constexpr u32 max_steps = 200000u;
    static constexpr u32 max_depth = 128u;

    struct frame_t {
        std::unordered_map<const decl_t*, i32> locals;
        i32                                    this_obj   = -1;
        i64                                    this_off   = 0;
        bool                                   ret_is_ref = false;
        ce_val_t                               ret_val;
    };

    bool tick() {
        if (++m_steps > max_steps) {
            fail("constexpr evaluation exceeded step limit");
            return false;
        }
        return m_err.empty();
    }

    void fail(std::string msg) {
        if (m_err.empty())
            m_err = std::move(msg);
    }

    i32 alloc_obj(ce_val_t init) {
        i32 id = static_cast<i32>(m_store.size());
        m_store.push_back(std::move(init));
        return id;
    }

    ce_val_t make_int(i64 v, const type_t* ty) const noexcept {
        ce_val_t r;
        r.kind = ce_val_t::kind_t::int_v;
        r.ty   = ty;

        if (ty == nullptr) {
            r.ival = v;
            return r;
        }

        const type_t* u = ty->non_ref()->unq;
        if (u->is_bool()) {
            r.ival        = v != 0 ? 1 : 0;
            r.is_unsigned = false;
            return r;
        }

        bool is_sig = (u->kind == type_kind_t::char_ty) ? m_tu.types.char_is_signed() : u->is_signed();
        u64  uv     = static_cast<u64>(v);
        if (u->size == 1u)
            uv = is_sig ? static_cast<u64>(static_cast<i64>(static_cast<i8>(uv))) : (uv & 0xffu);
        else if (u->size == 2u)
            uv = is_sig ? static_cast<u64>(static_cast<i64>(static_cast<i16>(uv))) : (uv & 0xffffu);
        else if (u->size == 4u)
            uv = is_sig ? static_cast<u64>(static_cast<i64>(static_cast<i32>(uv))) : (uv & 0xffffffffu);

        r.ival        = static_cast<i64>(uv);
        r.is_unsigned = !is_sig;

        return r;
    }

    ce_val_t make_float(double v, const type_t* ty) const noexcept {
        ce_val_t r;
        r.kind = ce_val_t::kind_t::float_v;
        r.ty   = ty;
        r.fval = (ty != nullptr && ty->non_ref()->kind == type_kind_t::float_ty)
                     ? static_cast<double>(static_cast<float>(v))
                     : v;
        return r;
    }

    ce_val_t make_zero(const type_t* ty) {
        if (ty == nullptr)
            return make_int(0, nullptr);

        const type_t* u = ty->non_ref()->unq;
        if (u->is_floating())
            return make_float(0.0, u);
        if (u->is_pointer() || u->is_nullptr()) {
            ce_val_t r;
            r.kind    = ce_val_t::kind_t::ptr_v;
            r.ptr_obj = -1;
            r.ty      = u;
            return r;
        }
        if (u->is_integer() || u->is_enum() || u->is_member_ptr())
            return make_int(0, u);

        if (u->is_array()) {
            ce_val_t r;
            r.kind = ce_val_t::kind_t::agg_v;
            r.ty   = u;
            r.elems.reserve(static_cast<std::size_t>(u->arr.count));
            for (u64 i = 0; i < u->arr.count; ++i)
                r.elems.push_back(make_zero(u->arr.elem));
            return r;
        }

        if (u->is_record() && u->record != nullptr) {
            const record_decl_t* rec = m_tu.types.resolve_record(u->record);
            ce_val_t r;
            r.kind = ce_val_t::kind_t::agg_v;
            r.ty   = rec->self_type;
            populate_record_zero(r, rec, 0u);
            return r;
        }

        return make_int(0, u);
    }

    void populate_record_zero(ce_val_t& dst, const record_decl_t* rec, u64 base_off) {
        if (rec == nullptr)
            return;
        for (u32 i = 0; i < rec->base_count; ++i) {
            if (!rec->bases[i].is_virtual && rec->bases[i].base != nullptr)
                populate_record_zero(dst, rec->bases[i].base, base_off + rec->bases[i].offset);
        }
        for (u32 i = 0; i < rec->field_count; ++i) {
            u64 off = base_off + rec->fields[i].byte_offset;
            if (!dst.field_by_off.contains(off)) {
                dst.field_by_off[off] = dst.elems.size();
                dst.elems.push_back(make_zero(rec->fields[i].type));
            }
        }
        if (base_off == 0u) {
            for (u32 vi = 0; vi < rec->vbase_count; ++vi)
                populate_record_zero(dst, rec->vbases[vi].base, rec->vbases[vi].complete_offset);
        }
    }

    ce_val_t* resolve_field_slot(ce_val_t& agg, u64 off) {
        auto it = agg.field_by_off.find(off);
        if (it != agg.field_by_off.end())
            return &agg.elems[it->second];
        return nullptr;
    }

    static bool call_returns_ref(const expr_t* e) noexcept {
        if (e == nullptr)
            return false;
        if (e->type != nullptr && e->type->is_reference())
            return true;
        if (e->kind == expr_kind_t::member_call && e->mcall.method != nullptr) {
            const type_t* ft = e->mcall.method->type;
            return ft != nullptr && ft->is_func() && ft->fn.ret != nullptr && ft->fn.ret->is_reference();
        }
        if (e->kind == expr_kind_t::call && e->call.callee != nullptr
            && e->call.callee->kind == expr_kind_t::decl_ref && e->call.callee->ref.decl != nullptr) {
            const type_t* ft = e->call.callee->ref.decl->type;
            return ft != nullptr && ft->is_func() && ft->fn.ret != nullptr && ft->fn.ret->is_reference();
        }
        return false;
    }

    ce_val_t* resolve_ptr_slot(i32 obj_id, i64 byte_off, i64 index) {
        if (obj_id < 0 || static_cast<std::size_t>(obj_id) >= m_store.size())
            return nullptr;
        ce_val_t& obj = m_store[static_cast<std::size_t>(obj_id)];
        if (obj.kind == ce_val_t::kind_t::agg_v && (obj.ty == nullptr || obj.ty->is_array())
            && byte_off == 0 && index >= 0 && static_cast<std::size_t>(index) < obj.elems.size()) {
            return &obj.elems[static_cast<std::size_t>(index)];
        }
        if (ce_val_t* f = resolve_field_slot(obj, static_cast<u64>(byte_off))) {
            if (f->kind == ce_val_t::kind_t::agg_v && f->ty != nullptr && f->ty->is_array()
                && index >= 0 && static_cast<std::size_t>(index) < f->elems.size()) {
                return &f->elems[static_cast<std::size_t>(index)];
            }
            return f;
        }
        return &obj;
    }

    ce_lval_t eval_lval(const expr_t* e) {
        ce_lval_t res;
        if (!tick() || e == nullptr)
            return res;

        switch (e->kind) {
        case expr_kind_t::ternary: {
            ce_val_t c = eval_rval(e->ternary.cond);
            if (!m_err.empty())
                return res;
            return eval_lval(c.is_truthy() ? e->ternary.then_ex : e->ternary.else_ex);
        }

        case expr_kind_t::decl_ref: {
            const decl_t* d = e->ref.decl;
            if (d == nullptr)
                return res;
            if (!m_frames.empty()) {
                auto it = m_frames.back().locals.find(d);
                if (it != m_frames.back().locals.end()) {
                    i32 oid = it->second;
                    // Dereference reference variables automatically!
                    if (d->type != nullptr && d->type->is_reference()) {
                        ce_val_t& rv = m_store[static_cast<std::size_t>(oid)];
                        if (rv.kind == ce_val_t::kind_t::ptr_v && rv.ptr_obj >= 0) {
                            res.valid    = true;
                            res.obj_id   = rv.ptr_obj;
                            res.byte_off = rv.ptr_off;
                            res.slot     = &m_store[static_cast<std::size_t>(rv.ptr_obj)];
                            if (rv.ptr_off > 0 && res.slot->kind == ce_val_t::kind_t::agg_v) {
                                if (ce_val_t* f = resolve_field_slot(*res.slot, static_cast<u64>(rv.ptr_off)))
                                    res.slot = f;
                            }
                            return res;
                        }
                        return res;
                    }
                    res.valid  = true;
                    res.obj_id = oid;
                    res.slot   = &m_store[static_cast<std::size_t>(oid)];
                    return res;
                }
            }
            // Global constexpr/const variable.
            auto git = m_globals.find(d);
            if (git != m_globals.end()) {
                res.valid  = true;
                res.obj_id = git->second;
                res.slot   = &m_store[static_cast<std::size_t>(git->second)];
                return res;
            }
            if (d->kind == decl_kind_t::var_decl && m_tu.var_init(d) != nullptr
                && (d->is_constexpr() || (d->type != nullptr && d->type->is_const()))) {
                ce_val_t v = eval_init(d->type, m_tu.var_init(d));
                if (!m_err.empty())
                    return res;
                i32 oid      = alloc_obj(std::move(v));
                m_globals[d] = oid;
                res.valid    = true;
                res.obj_id   = oid;
                res.slot     = &m_store[static_cast<std::size_t>(oid)];
                return res;
            }
            return res;
        }

        case expr_kind_t::member: {
            bool is_arrow = (e->flags & ef_arrow) != 0;
            u64  off      = e->member.byte_offset;
            if (is_arrow) {
                ce_val_t pv = eval_rval(e->member.base);
                if (pv.kind != ce_val_t::kind_t::ptr_v || pv.ptr_obj < 0)
                    return res;
                ce_val_t& obj = m_store[static_cast<std::size_t>(pv.ptr_obj)];
                u64       tot = static_cast<u64>(pv.ptr_off) + off;
                if (ce_val_t* f = resolve_field_slot(obj, tot)) {
                    res.valid    = true;
                    res.obj_id   = pv.ptr_obj;
                    res.byte_off = static_cast<i64>(tot);
                    res.slot     = f;
                }
                return res;
            }
            ce_lval_t blv = eval_lval(e->member.base);
            if (!blv.valid || blv.slot == nullptr)
                return res;
            u64 tot = static_cast<u64>(blv.byte_off) + off;
            if (ce_val_t* f = resolve_field_slot(m_store[static_cast<std::size_t>(blv.obj_id)], tot)) {
                res.valid    = true;
                res.obj_id   = blv.obj_id;
                res.byte_off = static_cast<i64>(tot);
                res.slot     = f;
            }
            return res;
        }

        case expr_kind_t::subscript: {
            ce_val_t  bv  = eval_rval(e->binary.lhs);
            ce_val_t  iv  = eval_rval(e->binary.rhs);
            if (bv.kind == ce_val_t::kind_t::ptr_v && bv.ptr_obj >= 0 && iv.kind == ce_val_t::kind_t::int_v) {
                ce_val_t* root = &m_store[static_cast<std::size_t>(bv.ptr_obj)];
                ce_val_t* arr  = root;
                if (root->ty != nullptr && !root->ty->is_array()) {
                    if (ce_val_t* f = resolve_field_slot(*root, static_cast<u64>(bv.ptr_off)))
                        arr = f;
                }
                i64 idx = bv.ptr_index + iv.ival;
                if (arr != nullptr && arr->kind == ce_val_t::kind_t::agg_v && idx >= 0
                    && static_cast<std::size_t>(idx) < arr->elems.size()) {
                    res.valid    = true;
                    res.obj_id   = bv.ptr_obj;
                    res.byte_off = bv.ptr_off;
                    res.index    = idx;
                    res.slot     = &arr->elems[static_cast<std::size_t>(idx)];
                }
            }
            return res;
        }

        case expr_kind_t::unary:
            if (static_cast<unary_op_t>(e->op) == unary_op_t::deref) {
                ce_val_t pv = eval_rval(e->unary.operand);
                if (pv.kind == ce_val_t::kind_t::ptr_v && pv.ptr_obj >= 0) {
                    ce_val_t& obj = m_store[static_cast<std::size_t>(pv.ptr_obj)];
                    res.valid     = true;
                    res.obj_id    = pv.ptr_obj;
                    res.byte_off  = pv.ptr_off;
                    res.index     = pv.ptr_index;
                    if (obj.kind == ce_val_t::kind_t::agg_v && pv.ptr_off == 0 && pv.ptr_index >= 0
                        && static_cast<std::size_t>(pv.ptr_index) < obj.elems.size()
                        && (obj.ty == nullptr || obj.ty->is_array())) {
                        res.slot = &obj.elems[static_cast<std::size_t>(pv.ptr_index)];
                    } else {
                        res.slot = &obj;
                    }
                }
            }
            return res;

        case expr_kind_t::derived_to_base: {
            ce_lval_t sub = eval_lval(e->base_conv.operand);
            if (sub.valid) {
                sub.byte_off += e->base_conv.offset;
                return sub;
            }
            return res;
        }

        case expr_kind_t::call:
        case expr_kind_t::member_call: {
            if (call_returns_ref(e)) {
                ce_val_t pv = eval_call_raw(e);
                if (pv.kind == ce_val_t::kind_t::ptr_v && pv.ptr_obj >= 0) {
                    res.valid    = true;
                    res.obj_id   = pv.ptr_obj;
                    res.byte_off = pv.ptr_off;
                    res.index    = pv.ptr_index;
                    res.slot     = resolve_ptr_slot(pv.ptr_obj, pv.ptr_off, pv.ptr_index);
                }
            }
            return res;
        }

        default:
            return res;
        }
    }

    ce_val_t eval_init(const type_t* target_ty, const expr_t* init) {
        if (init == nullptr)
            return make_zero(target_ty);

        if (init->kind == expr_kind_t::init_list || init->kind == expr_kind_t::compound_lit) {
            ce_val_t agg = make_zero(target_ty);
            if (target_ty != nullptr && target_ty->is_array()) {
                u32 n = std::min<u32>(init->aux, static_cast<u32>(agg.elems.size()));
                for (u32 i = 0; i < n; ++i)
                    agg.elems[i] = eval_init(target_ty->arr.elem, init->init_list.items[i]);
                return agg;
            }
            if (target_ty != nullptr && target_ty->is_record() && target_ty->record != nullptr) {
                const record_decl_t* rec = m_tu.types.resolve_record(target_ty->record);
                // Special-case `std::initializer_list<E>`: allocate backing array and populate `{ __begin_, __size_ }`.
                if (rec->name != sym_invalid && m_in.view(rec->name) == "initializer_list"
                    && rec->field_count == 2u && rec->fields[0].type != nullptr
                    && rec->fields[0].type->is_pointer() && rec->fields[0].type->pointee != nullptr) {
                    const type_t* elem_ty = rec->fields[0].type->pointee->unq;
                    i32           arr_id  = -1;
                    if (init->aux > 0u) {
                        ce_val_t arr;
                        arr.kind = ce_val_t::kind_t::agg_v;
                        arr.ty   = nullptr;
                        arr.elems.reserve(init->aux);
                        for (u32 i = 0; i < init->aux; ++i)
                            arr.elems.push_back(eval_init(elem_ty, init->init_list.items[i]));
                        arr_id = alloc_obj(std::move(arr));
                    }
                    if (ce_val_t* f0 = resolve_field_slot(agg, rec->fields[0].byte_offset)) {
                        f0->kind      = ce_val_t::kind_t::ptr_v;
                        f0->ptr_obj   = arr_id;
                        f0->ptr_index = 0;
                        f0->ptr_off   = 0;
                        f0->ty        = rec->fields[0].type;
                    }
                    if (ce_val_t* f1 = resolve_field_slot(agg, rec->fields[1].byte_offset))
                        *f1 = make_int(static_cast<i64>(init->aux), rec->fields[1].type);
                    return agg;
                }
                u32                  idx = 0u;
                for (u32 i = 0; i < init->aux; ++i) {
                    const expr_t* item = init->init_list.items[i];
                    if (item->kind == expr_kind_t::designated_init) {
                        for (u32 fi = 0; fi < rec->field_count; ++fi) {
                            if (rec->fields[fi].name == item->designated.field) {
                                if (ce_val_t* slot = resolve_field_slot(agg, rec->fields[fi].byte_offset))
                                    *slot = eval_init(rec->fields[fi].type, item->designated.value);
                                idx = fi + 1u;
                                break;
                            }
                        }
                    } else if (idx < rec->field_count) {
                        const field_t& f = rec->fields[idx];
                        if (f.type != nullptr && f.type->is_array() && f.type->arr.elem != nullptr
                            && !rec->is_union
                            && ((item->kind != expr_kind_t::init_list && item->kind != expr_kind_t::compound_lit
                                 && !(item->kind == expr_kind_t::str_lit && f.type->arr.elem->is_integer()
                                      && f.type->arr.elem->size == 1u))
                                || (rec->field_count == 1u && init->aux > 1u))) {
                            if (ce_val_t* slot = resolve_field_slot(agg, f.byte_offset)) {
                                u32 k = 0u;
                                while (k < slot->elems.size() && i + k < init->aux) {
                                    const expr_t* sub = init->init_list.items[i + k];
                                    if (k > 0u && sub->kind == expr_kind_t::designated_init)
                                        break;
                                    slot->elems[k] = eval_init(f.type->arr.elem, sub);
                                    ++k;
                                }
                                if (k > 0u)
                                    i += (k - 1u);
                            }
                        } else if (ce_val_t* slot = resolve_field_slot(agg, f.byte_offset)) {
                            *slot = eval_init(f.type, item);
                        }
                        ++idx;
                    }
                }
                return agg;
            }
            if (init->aux >= 1u)
                return eval_rval(init->init_list.items[0]);
            return make_zero(target_ty);
        }

        if (init->kind == expr_kind_t::construct_ex)
            return eval_construct(init);

        ce_val_t v = eval_rval(init);
        if (target_ty != nullptr && target_ty->is_integer() && v.kind == ce_val_t::kind_t::int_v)
            return make_int(v.ival, target_ty);
        if (target_ty != nullptr && target_ty->is_floating()) {
            double d = v.kind == ce_val_t::kind_t::float_v ? v.fval : static_cast<double>(v.ival);
            return make_float(d, target_ty);
        }

        return v;
    }

    ce_val_t eval_construct(const expr_t* e) {
        const decl_t* ctor = e->ctor.ctor;
        ce_val_t      obj  = make_zero(e->type);
        if (ctor == nullptr)
            return obj;

        i32 oid = alloc_obj(std::move(obj));
        std::vector<ce_val_t> args;
        args.reserve(e->ctor.arg_count);
        for (u32 i = 0; i < e->ctor.arg_count; ++i)
            args.push_back(eval_rval(e->ctor.args[i]));
        if (!m_err.empty())
            return {};

        invoke_ctor(ctor, oid, 0, args);
        if (!m_err.empty())
            return {};

        return m_store[static_cast<std::size_t>(oid)];
    }

    void invoke_ctor(const decl_t* ctor, i32 this_obj, i64 this_off, const std::vector<ce_val_t>& args) {
        if (ctor == nullptr)
            return;
        stmt_t* ctor_body = m_tu.fn_body(ctor);
        if (ctor_body == nullptr && (m_tu.fn_cxx_flags(ctor) & df_odr_cached) != 0 && m_sema != nullptr) {
            m_sema->materialize_odr_cached(const_cast<decl_t*>(ctor));
            ctor_body = m_tu.fn_body(ctor);
        }
        if (m_frames.size() >= max_depth) {
            fail("constexpr call depth exceeded");
            return;
        }

        const ctor_init_t* ctor_inits      = m_tu.fn_ctor_inits(ctor);
        u32                ctor_init_count = m_tu.fn_ctor_init_count(ctor);

        // Implicit/defaulted copy ctor.
        if (ctor->is_defaulted() && ctor_body == nullptr && ctor_init_count == 0u) {
            if (args.size() == 1u && args[0].kind == ce_val_t::kind_t::agg_v) {
                if (this_off == 0)
                    m_store[static_cast<std::size_t>(this_obj)] = args[0];
            } else if (ctor->parent_rec != nullptr) {
                // Apply default member initializers.
                for (u32 i = 0; i < ctor->parent_rec->field_count; ++i) {
                    const field_t& f = ctor->parent_rec->fields[i];
                    if (f.default_init != nullptr) {
                        ce_val_t fv = eval_init(f.type, f.default_init);
                        if (ce_val_t* s = resolve_field_slot(m_store[static_cast<std::size_t>(this_obj)],
                                                             static_cast<u64>(this_off) + f.byte_offset)) {
                            *s = std::move(fv);
                        }
                    }
                }
            }
            return;
        }

        frame_t fr;
        fr.this_obj = this_obj;
        fr.this_off = this_off;
        decl_t** ctor_params      = m_tu.fn_params(ctor);
        u32      ctor_param_count = m_tu.fn_param_count(ctor);
        for (u32 i = 0; i < ctor_param_count && i < args.size(); ++i) {
            const decl_t* pd = ctor_params != nullptr ? ctor_params[i] : nullptr;
            if (pd != nullptr) {
                if (pd->type != nullptr && pd->type->is_reference()) {
                    if (pd->type->pointee != nullptr && pd->type->pointee->is_array()
                        && args[i].kind == ce_val_t::kind_t::ptr_v && args[i].ptr_obj >= 0) {
                        fr.locals[pd] = alloc_obj(args[i]);
                    } else {
                        ce_val_t rv;
                        rv.kind       = ce_val_t::kind_t::ptr_v;
                        rv.ptr_obj    = alloc_obj(args[i]);
                        fr.locals[pd] = alloc_obj(std::move(rv));
                    }
                } else {
                    fr.locals[pd] = alloc_obj(args[i]);
                }
            }
        }

        m_frames.push_back(std::move(fr));

        // Run base and member initializers.
        for (u32 i = 0; i < ctor_init_count && m_err.empty(); ++i) {
            const ctor_init_t& ci = ctor_inits[i];
            if (ci.is_base && ci.base_cls != nullptr) {
                u64 boff = 0u;
                if (ctor->parent_rec != nullptr) {
                    base_path_t bp = m_tu.types.find_base_path(ctor->parent_rec, ci.base_cls);
                    boff           = bp.offset;
                }
                if (ci.init_expr != nullptr && ci.init_expr->kind == expr_kind_t::construct_ex) {
                    std::vector<ce_val_t> bargs;
                    for (u32 ai = 0; ai < ci.init_expr->ctor.arg_count; ++ai)
                        bargs.push_back(eval_rval(ci.init_expr->ctor.args[ai]));
                    invoke_ctor(ci.init_expr->ctor.ctor, this_obj, this_off + static_cast<i64>(boff), bargs);
                }
            } else if (ci.field != nullptr) {
                ce_val_t fv = ci.init_expr != nullptr
                                  ? eval_init(ci.field->type, ci.init_expr)
                                  : (ci.arg_count > 0u ? eval_init(ci.field->type, ci.args[0])
                                                       : make_zero(ci.field->type));
                if (ce_val_t* s = resolve_field_slot(m_store[static_cast<std::size_t>(this_obj)],
                                                     static_cast<u64>(this_off) + ci.field->byte_offset)) {
                    *s = std::move(fv);
                }
            }
        }

        // Default member initializers for unmentioned fields.
        if (ctor->parent_rec != nullptr) {
            for (u32 fi = 0; fi < ctor->parent_rec->field_count && m_err.empty(); ++fi) {
                const field_t& f = ctor->parent_rec->fields[fi];
                if (f.default_init == nullptr)
                    continue;
                bool mentioned = false;
                for (u32 i = 0; i < ctor_init_count; ++i) {
                    if (ctor_inits[i].field == &f) {
                        mentioned = true;
                        break;
                    }
                }
                if (!mentioned) {
                    ce_val_t fv = eval_init(f.type, f.default_init);
                    if (ce_val_t* s = resolve_field_slot(m_store[static_cast<std::size_t>(this_obj)],
                                                         static_cast<u64>(this_off) + f.byte_offset)) {
                        *s = std::move(fv);
                    }
                }
            }
        }

        if (ctor_body != nullptr && m_err.empty())
            exec_stmt(ctor_body);

        m_frames.pop_back();
    }

    ce_val_t invoke_func(const decl_t* fn, i32 this_obj, i64 this_off, const std::vector<ce_val_t>& args) {
        stmt_t* fn_body = fn != nullptr ? m_tu.fn_body(fn) : nullptr;
        if (fn != nullptr && fn_body == nullptr && (m_tu.fn_cxx_flags(fn) & df_odr_cached) != 0 && m_sema != nullptr) {
            m_sema->materialize_odr_cached(const_cast<decl_t*>(fn));
            fn_body = m_tu.fn_body(fn);
        }
        if (fn == nullptr || fn_body == nullptr) {
            fail("cannot evaluate function without definition in constexpr context");
            return {};
        }
        if (!fn->is_constexpr() && !fn->is_consteval()) {
            fail("call to non-constexpr function in constant expression");
            return {};
        }
        if (m_frames.size() >= max_depth) {
            fail("constexpr call depth exceeded");
            return {};
        }

        frame_t fr;
        fr.this_obj   = this_obj;
        fr.this_off   = this_off;
        fr.ret_is_ref = (fn->type != nullptr && fn->type->is_func()
                         && fn->type->fn.ret != nullptr && fn->type->fn.ret->is_reference());
        decl_t** fn_params      = m_tu.fn_params(fn);
        u32      fn_param_count = m_tu.fn_param_count(fn);
        for (u32 i = 0; i < fn_param_count && i < args.size(); ++i) {
            const decl_t* pd = fn_params != nullptr ? fn_params[i] : nullptr;
            if (pd != nullptr) {
                if (pd->type != nullptr && pd->type->is_reference()) {
                    if (pd->type->pointee != nullptr && pd->type->pointee->is_array()
                        && args[i].kind == ce_val_t::kind_t::ptr_v && args[i].ptr_obj >= 0) {
                        fr.locals[pd] = alloc_obj(args[i]);
                    } else {
                        ce_val_t rv;
                        rv.kind       = ce_val_t::kind_t::ptr_v;
                        rv.ptr_obj    = alloc_obj(args[i]);
                        fr.locals[pd] = alloc_obj(std::move(rv));
                    }
                } else {
                    fr.locals[pd] = alloc_obj(args[i]);
                }
            }
        }

        m_frames.push_back(std::move(fr));
        flow_t fl = exec_stmt(fn_body);
        ce_val_t r = m_frames.back().ret_val;
        m_frames.pop_back();

        if (fl == flow_t::err || !m_err.empty())
            return {};
        if (fl == flow_t::ret)
            return r;

        return make_zero(fn->type != nullptr && fn->type->is_func() ? fn->type->fn.ret : nullptr);
    }

    flow_t exec_stmt(const stmt_t* s) {
        if (!tick() || s == nullptr)
            return m_err.empty() ? flow_t::normal : flow_t::err;

        switch (s->kind) {
        case stmt_kind_t::empty_st:
            return flow_t::normal;

        case stmt_kind_t::compound_st:
            for (u32 i = 0; i < s->count; ++i) {
                flow_t fl = exec_stmt(s->items[i]);
                if (fl != flow_t::normal)
                    return fl;
            }
            return flow_t::normal;

        case stmt_kind_t::expr_st:
            if (s->expr != nullptr)
                eval_rval(s->expr);
            return m_err.empty() ? flow_t::normal : flow_t::err;

        case stmt_kind_t::decl_st:
            for (u32 i = 0; i < s->count; ++i) {
                const decl_t* d = s->decls[i];
                if (d == nullptr)
                    continue;
                if (d->kind == decl_kind_t::var_decl) {
                    if (d->type != nullptr && d->type->is_reference()) {
                        ce_lval_t lv = eval_lval(d->init);
                        ce_val_t  rv;
                        rv.kind    = ce_val_t::kind_t::ptr_v;
                        rv.ptr_obj = lv.valid ? lv.obj_id : alloc_obj(eval_rval(d->init));
                        rv.ptr_off = lv.valid ? lv.byte_off : 0;
                        m_frames.back().locals[d] = alloc_obj(std::move(rv));
                    } else {
                        ce_val_t v                = eval_init(d->type, d->init);
                        m_frames.back().locals[d] = alloc_obj(std::move(v));
                    }
                    if (!m_err.empty())
                        return flow_t::err;
                } else if (d->kind == decl_kind_t::structured_binding_decl && d->sbind != nullptr) {
                    const decl_t* bv = d->sbind->backing_var;
                    ce_val_t      v  = eval_init(bv->type, bv->init);
                    i32           bo = alloc_obj(std::move(v));
                    m_frames.back().locals[bv] = bo;
                    for (u32 bi = 0; bi < d->sbind->binding_count; ++bi) {
                        const decl_t* bd = d->sbind->bindings[bi];
                        ce_val_t      ev = eval_rval(bd->init);
                        m_frames.back().locals[bd] = alloc_obj(std::move(ev));
                    }
                }
            }
            return flow_t::normal;

        case stmt_kind_t::if_st: {
            ce_val_t c = eval_rval(s->if_s.cond);
            if (!m_err.empty())
                return flow_t::err;
            if (c.is_truthy())
                return exec_stmt(s->if_s.then_st);
            if (s->if_s.else_st != nullptr)
                return exec_stmt(s->if_s.else_st);
            return flow_t::normal;
        }

        case stmt_kind_t::if_consteval_st: {
            bool is_neg = (s->flags & 1u) != 0u;
            if (!is_neg)
                return exec_stmt(s->if_s.then_st);
            if (s->if_s.else_st != nullptr)
                return exec_stmt(s->if_s.else_st);
            return flow_t::normal;
        }

        case stmt_kind_t::while_st:
            while (tick()) {
                ce_val_t c = eval_rval(s->loop_s.cond);
                if (!m_err.empty())
                    return flow_t::err;
                if (!c.is_truthy())
                    break;
                flow_t fl = exec_stmt(s->loop_s.body);
                if (fl == flow_t::brk)
                    break;
                if (fl == flow_t::ret || fl == flow_t::err)
                    return fl;
            }
            return m_err.empty() ? flow_t::normal : flow_t::err;

        case stmt_kind_t::do_while_st:
            do {
                if (!tick())
                    return flow_t::err;
                flow_t fl = exec_stmt(s->loop_s.body);
                if (fl == flow_t::brk)
                    break;
                if (fl == flow_t::ret || fl == flow_t::err)
                    return fl;
                ce_val_t c = eval_rval(s->loop_s.cond);
                if (!m_err.empty())
                    return flow_t::err;
                if (!c.is_truthy())
                    break;
            } while (true);
            return flow_t::normal;

        case stmt_kind_t::for_st:
            if (s->for_s.init != nullptr) {
                flow_t fl = exec_stmt(s->for_s.init);
                if (fl != flow_t::normal)
                    return fl;
            }
            while (tick()) {
                if (s->for_s.cond != nullptr) {
                    ce_val_t c = eval_rval(s->for_s.cond);
                    if (!m_err.empty())
                        return flow_t::err;
                    if (!c.is_truthy())
                        break;
                }
                flow_t fl = exec_stmt(s->for_s.body);
                if (fl == flow_t::brk)
                    break;
                if (fl == flow_t::ret || fl == flow_t::err)
                    return fl;
                if (s->for_s.step != nullptr) {
                    eval_rval(s->for_s.step);
                    if (!m_err.empty())
                        return flow_t::err;
                }
            }
            return m_err.empty() ? flow_t::normal : flow_t::err;

        case stmt_kind_t::switch_st: {
            ce_val_t sv = eval_rval(s->loop_s.cond);
            if (!m_err.empty() || sv.kind != ce_val_t::kind_t::int_v)
                return flow_t::err;
            const stmt_t* body = s->loop_s.body;
            if (body != nullptr && body->kind == stmt_kind_t::compound_st) {
                i32 match_idx   = -1;
                i32 default_idx = -1;
                for (u32 i = 0; i < body->count; ++i) {
                    const stmt_t* st = body->items[i];
                    if (st->kind == stmt_kind_t::case_st && sv.ival >= st->case_s.lo && sv.ival <= st->case_s.hi) {
                        match_idx = static_cast<i32>(i);
                        break;
                    }
                    if (st->kind == stmt_kind_t::default_st)
                        default_idx = static_cast<i32>(i);
                }
                i32 start = match_idx >= 0 ? match_idx : default_idx;
                if (start >= 0) {
                    for (u32 i = static_cast<u32>(start); i < body->count; ++i) {
                        flow_t fl = exec_stmt(body->items[i]);
                        if (fl == flow_t::brk)
                            break;
                        if (fl != flow_t::normal)
                            return fl;
                    }
                }
            }
            return flow_t::normal;
        }

        case stmt_kind_t::case_st:
            return exec_stmt(s->case_s.body);

        case stmt_kind_t::default_st:
            return exec_stmt(s->label_s.body);

        case stmt_kind_t::break_st:
            return flow_t::brk;

        case stmt_kind_t::continue_st:
            return flow_t::cont;

        case stmt_kind_t::return_st:
            if (s->expr != nullptr) {
                if (m_frames.back().ret_is_ref) {
                    ce_lval_t lv = eval_lval(s->expr);
                    if (lv.valid && lv.obj_id >= 0) {
                        ce_val_t rv;
                        rv.kind      = ce_val_t::kind_t::ptr_v;
                        rv.ptr_obj   = lv.obj_id;
                        rv.ptr_off   = lv.byte_off;
                        rv.ptr_index = lv.index;
                        m_frames.back().ret_val = std::move(rv);
                    } else {
                        m_frames.back().ret_val = eval_rval(s->expr);
                    }
                } else {
                    m_frames.back().ret_val = eval_rval(s->expr);
                }
                if (!m_err.empty())
                    return flow_t::err;
            }
            return flow_t::ret;

        default:
            fail("unsupported statement in constexpr function");
            return flow_t::err;
        }
    }

    ce_val_t eval_rval(const expr_t* e) {
        if (!tick() || e == nullptr)
            return {};

        switch (e->kind) {
        case expr_kind_t::int_lit:
        case expr_kind_t::char_lit:
        case expr_kind_t::offsetof_ex:
            return make_int(static_cast<i64>(e->uval), e->type);

        case expr_kind_t::bool_lit:
        case expr_kind_t::noexcept_ex:
            return make_int(e->uval != 0u ? 1 : 0, e->type);

        case expr_kind_t::bit_cast_ex: {
            ce_val_t sv = eval_rval(e->cast.operand);
            if (!m_err.empty())
                return {};
            if (e->type != nullptr && e->type->is_integer() && sv.kind == ce_val_t::kind_t::float_v) {
                if (e->type->size == 4u) {
                    float f = static_cast<float>(sv.fval);
                    u32   u = 0u;
                    std::memcpy(&u, &f, 4u);
                    return make_int(static_cast<i64>(u), e->type);
                }
                u64 u = 0u;
                std::memcpy(&u, &sv.fval, 8u);
                return make_int(static_cast<i64>(u), e->type);
            }
            if (e->type != nullptr && e->type->is_floating() && sv.kind == ce_val_t::kind_t::int_v) {
                if (e->type->kind == type_kind_t::float_ty) {
                    u32   u = static_cast<u32>(sv.ival);
                    float f = 0.0f;
                    std::memcpy(&f, &u, 4u);
                    return make_float(static_cast<double>(f), e->type);
                }
                u64    u = static_cast<u64>(sv.ival);
                double d = 0.0;
                std::memcpy(&d, &u, 8u);
                return make_float(d, e->type);
            }
            return make_int(sv.ival, e->type);
        }

        case expr_kind_t::float_lit:
            return make_float(e->fval, e->type);

        case expr_kind_t::nullptr_lit: {
            ce_val_t r;
            r.kind    = ce_val_t::kind_t::ptr_v;
            r.ptr_obj = -1;
            r.ty      = e->type;
            return r;
        }

        case expr_kind_t::str_lit: {
            std::string_view lit = m_in.view(e->str_lit.sym);
            u32 unit_bytes = 1u;
            if (lit.starts_with("U\"") || lit.starts_with("UR\"")
                || lit.starts_with("L\"") || lit.starts_with("LR\""))
                unit_bytes = 4u;
            else if (lit.starts_with("u\"") || lit.starts_with("uR\""))
                unit_bytes = 2u;

            std::vector<u32> units;
            auto decode_utf8 = [&](std::size_t& idx, std::size_t end) -> u32 {
                u8 b0 = static_cast<u8>(lit[idx]);
                if (unit_bytes == 1u || b0 < 0x80u)
                    return b0;
                if ((b0 & 0xe0u) == 0xc0u && idx + 1u < end) {
                    u32 cp = (static_cast<u32>(b0 & 0x1fu) << 6) | static_cast<u32>(static_cast<u8>(lit[idx + 1u]) & 0x3fu);
                    idx += 1u;
                    return cp;
                }
                if ((b0 & 0xf0u) == 0xe0u && idx + 2u < end) {
                    u32 cp = (static_cast<u32>(b0 & 0x0fu) << 12)
                           | (static_cast<u32>(static_cast<u8>(lit[idx + 1u]) & 0x3fu) << 6)
                           | static_cast<u32>(static_cast<u8>(lit[idx + 2u]) & 0x3fu);
                    idx += 2u;
                    return cp;
                }
                if ((b0 & 0xf8u) == 0xf0u && idx + 3u < end) {
                    u32 cp = (static_cast<u32>(b0 & 0x07u) << 18)
                           | (static_cast<u32>(static_cast<u8>(lit[idx + 1u]) & 0x3fu) << 12)
                           | (static_cast<u32>(static_cast<u8>(lit[idx + 2u]) & 0x3fu) << 6)
                           | static_cast<u32>(static_cast<u8>(lit[idx + 3u]) & 0x3fu);
                    idx += 3u;
                    return cp;
                }
                return b0;
            };
            auto push_cp = [&](u32 cp) {
                if (unit_bytes == 4u) {
                    units.push_back(cp);
                } else if (unit_bytes == 2u) {
                    if (cp <= 0xffffu) {
                        units.push_back(cp);
                    } else {
                        u32 v = cp - 0x10000u;
                        units.push_back(0xd800u | (v >> 10));
                        units.push_back(0xdc00u | (v & 0x3ffu));
                    }
                } else {
                    if (cp < 0x80u) {
                        units.push_back(cp);
                    } else if (cp < 0x800u) {
                        units.push_back(0xc0u | (cp >> 6));
                        units.push_back(0x80u | (cp & 0x3fu));
                    } else if (cp < 0x10000u) {
                        units.push_back(0xe0u | (cp >> 12));
                        units.push_back(0x80u | ((cp >> 6) & 0x3fu));
                        units.push_back(0x80u | (cp & 0x3fu));
                    } else {
                        units.push_back(0xf0u | (cp >> 18));
                        units.push_back(0x80u | ((cp >> 12) & 0x3fu));
                        units.push_back(0x80u | ((cp >> 6) & 0x3fu));
                        units.push_back(0x80u | (cp & 0x3fu));
                    }
                }
            };

            std::size_t q0 = lit.find('"');
            std::size_t q1 = lit.rfind('"');
            if (q0 != std::string_view::npos && q1 > q0) {
                if (q0 > 0u && lit[q0 - 1u] == 'R') {
                    std::size_t lp = lit.find('(', q0 + 1u);
                    if (lp != std::string_view::npos && lp < q1) {
                        std::size_t dlen = lp - (q0 + 1u);
                        if (q1 >= lp + 1u + dlen + 1u && lit[q1 - dlen - 1u] == ')') {
                            std::size_t end = q1 - dlen - 1u;
                            for (std::size_t i = lp + 1u; i < end; ++i) {
                                if (unit_bytes == 1u)
                                    units.push_back(static_cast<u8>(lit[i]));
                                else
                                    push_cp(decode_utf8(i, end));
                            }
                        }
                    }
                } else {
                    for (std::size_t i = q0 + 1u; i < q1; ++i) {
                        if (lit[i] == '\\' && i + 1u < q1) {
                            char ch = lit[++i];
                            switch (ch) {
                            case 'n':  units.push_back('\n'); break;
                            case 'r':  units.push_back('\r'); break;
                            case 't':  units.push_back('\t'); break;
                            case 'v':  units.push_back('\v'); break;
                            case 'f':  units.push_back('\f'); break;
                            case 'a':  units.push_back('\a'); break;
                            case 'b':  units.push_back('\b'); break;
                            case '\\': units.push_back('\\'); break;
                            case '\'': units.push_back('\''); break;
                            case '"':  units.push_back('"'); break;
                            case '?':  units.push_back('?'); break;
                            case 'x': {
                                u32 v = 0u;
                                while (i + 1u < q1 && std::isxdigit(static_cast<unsigned char>(lit[i + 1u]))) {
                                    char c = lit[++i];
                                    u32  d = (c >= '0' && c <= '9')
                                                 ? static_cast<u32>(c - '0')
                                                 : static_cast<u32>(10 + std::tolower(static_cast<unsigned char>(c)) - 'a');
                                    v      = (v << 4) | d;
                                }
                                units.push_back(unit_bytes == 1u ? (v & 0xffu) : v);
                                break;
                            }
                            case 'u':
                            case 'U': {
                                u32 nhex = (ch == 'u') ? 4u : 8u;
                                u32 cp   = 0u;
                                for (u32 k = 0; k < nhex && i + 1u < q1
                                                && std::isxdigit(static_cast<unsigned char>(lit[i + 1u])); ++k) {
                                    char c = lit[++i];
                                    u32  d = (c >= '0' && c <= '9')
                                                 ? static_cast<u32>(c - '0')
                                                 : static_cast<u32>(10 + std::tolower(static_cast<unsigned char>(c)) - 'a');
                                    cp     = (cp << 4) | d;
                                }
                                push_cp(cp);
                                break;
                            }
                            default:
                                if (ch >= '0' && ch <= '7') {
                                    u32 v = static_cast<u32>(ch - '0');
                                    for (int k = 0; k < 2 && i + 1u < q1 && lit[i + 1u] >= '0' && lit[i + 1u] <= '7'; ++k)
                                        v = (v << 3) | static_cast<u32>(lit[++i] - '0');
                                    units.push_back(v);
                                } else {
                                    units.push_back(static_cast<u8>(ch));
                                }
                                break;
                            }
                        } else if (unit_bytes == 1u) {
                            units.push_back(static_cast<u8>(lit[i]));
                        } else {
                            push_cp(decode_utf8(i, q1));
                        }
                    }
                }
            }
            units.push_back(0u);
            type_t*  elem_ty = (e->type != nullptr && e->type->is_array()) ? e->type->arr.elem : nullptr;
            ce_val_t arr;
            arr.kind = ce_val_t::kind_t::agg_v;
            arr.ty   = e->type;
            arr.elems.reserve(units.size());
            for (u32 u : units)
                arr.elems.push_back(make_int(static_cast<i64>(u), elem_ty));
            i32 oid = static_cast<i32>(m_store.size());
            m_store.push_back(std::move(arr));
            ce_val_t p;
            p.kind      = ce_val_t::kind_t::ptr_v;
            p.ty        = e->type;
            p.ptr_obj   = oid;
            p.ptr_index = 0;
            return p;
        }

        case expr_kind_t::this_ex: {
            if (m_frames.empty() || m_frames.back().this_obj < 0) {
                fail("'this' is not available in constant expression");
                return {};
            }
            ce_val_t r;
            r.kind    = ce_val_t::kind_t::ptr_v;
            r.ptr_obj = m_frames.back().this_obj;
            r.ptr_off = m_frames.back().this_off;
            r.ty      = e->type;
            return r;
        }

        case expr_kind_t::sizeof_type:
        case expr_kind_t::sizeof_expr:
            return make_int(static_cast<i64>(e->cast.target != nullptr ? e->cast.target->size : 0u), e->type);

        case expr_kind_t::alignof_type:
            return make_int(static_cast<i64>(e->cast.target != nullptr ? e->cast.target->align : 1u), e->type);

        case expr_kind_t::decl_ref: {
            const decl_t* d = e->ref.decl;
            if (d == nullptr)
                return {};
            if (d->kind == decl_kind_t::enum_const_decl)
                return make_int(d->enum_value, e->type);
            ce_lval_t lv = eval_lval(e);
            if (lv.valid && lv.slot != nullptr) {
                // Array decays to pointer to element 0.
                if (e->type != nullptr && e->type->is_array()) {
                    ce_val_t p;
                    p.kind      = ce_val_t::kind_t::ptr_v;
                    p.ptr_obj   = lv.obj_id;
                    p.ptr_index = 0;
                    p.ty        = e->type;
                    return p;
                }
                return *lv.slot;
            }
            fail("cannot read non-constant variable in constexpr");
            return {};
        }

        case expr_kind_t::member: {
            if ((e->flags & ef_arrow) == 0 && !e->member.base->is_lvalue()) {
                ce_val_t bv = eval_rval(e->member.base);
                if (ce_val_t* f = resolve_field_slot(bv, e->member.byte_offset))
                    return *f;
                fail("field not found in constexpr prvalue");
                return {};
            }
            ce_lval_t lv = eval_lval(e);
            if (lv.valid && lv.slot != nullptr) {
                if (e->type != nullptr && e->type->is_array()) {
                    ce_val_t p;
                    p.kind      = ce_val_t::kind_t::ptr_v;
                    p.ptr_obj   = lv.obj_id;
                    p.ptr_off   = lv.byte_off;
                    p.ptr_index = 0;
                    return p;
                }
                return *lv.slot;
            }
            fail("cannot read member in constexpr");
            return {};
        }

        case expr_kind_t::subscript: {
            ce_lval_t lv = eval_lval(e);
            if (lv.valid && lv.slot != nullptr)
                return *lv.slot;
            fail("invalid subscript in constexpr");
            return {};
        }

        case expr_kind_t::bind_temp:
            return eval_rval(e->bind_temp.operand);

        case expr_kind_t::compound_lit:
        case expr_kind_t::init_list:
            return eval_init(e->type, e);

        case expr_kind_t::construct_ex:
            return eval_construct(e);

        case expr_kind_t::lambda_ex: {
            ce_val_t agg = make_zero(e->type);
            if (e->lambda_ex != nullptr && e->lambda_ex->closure_rec != nullptr) {
                const record_decl_t* crec = e->lambda_ex->closure_rec;
                u32                  n    = std::min(e->lambda_ex->capture_count, crec->field_count);
                for (u32 i = 0; i < n; ++i) {
                    if (ce_val_t* s = resolve_field_slot(agg, crec->fields[i].byte_offset))
                        *s = eval_init(crec->fields[i].type, e->lambda_ex->capture_inits[i]);
                }
            }
            return agg;
        }

        case expr_kind_t::cast:
        case expr_kind_t::cxx_cast: {
            ce_val_t sub = eval_rval(e->cast.operand);
            if (!m_err.empty())
                return {};
            const type_t* dst = e->cast.target != nullptr ? e->cast.target->non_ref()->unq : nullptr;
            if (dst == nullptr)
                return sub;
            if (dst->is_floating()) {
                double d = sub.kind == ce_val_t::kind_t::float_v ? sub.fval
                                                                 : (sub.is_unsigned ? static_cast<double>(static_cast<u64>(sub.ival))
                                                                                    : static_cast<double>(sub.ival));
                return make_float(d, dst);
            }
            if (dst->is_bool())
                return make_int(sub.is_truthy() ? 1 : 0, dst);
            if (dst->is_integer() || dst->is_enum()) {
                i64 v = sub.kind == ce_val_t::kind_t::float_v ? static_cast<i64>(sub.fval) : sub.ival;
                return make_int(v, dst);
            }
            return sub;
        }

        case expr_kind_t::derived_to_base: {
            ce_val_t sub = eval_rval(e->base_conv.operand);
            if (sub.kind == ce_val_t::kind_t::ptr_v && sub.ptr_obj >= 0) {
                sub.ptr_off += e->base_conv.offset;
                return sub;
            }
            return sub;
        }

        case expr_kind_t::unary: {
            auto op = static_cast<unary_op_t>(e->op);
            if (op == unary_op_t::addr_of) {
                ce_lval_t lv = eval_lval(e->unary.operand);
                if (!lv.valid) {
                    fail("cannot take address in constexpr");
                    return {};
                }
                ce_val_t p;
                p.kind      = ce_val_t::kind_t::ptr_v;
                p.ptr_obj   = lv.obj_id;
                p.ptr_index = lv.index;
                p.ptr_off   = lv.byte_off;
                p.ty        = e->type;
                return p;
            }
            if (op == unary_op_t::deref) {
                ce_lval_t lv = eval_lval(e);
                if (lv.valid && lv.slot != nullptr)
                    return *lv.slot;
                fail("cannot dereference pointer in constexpr");
                return {};
            }
            if (op == unary_op_t::pre_inc || op == unary_op_t::pre_dec
                || op == unary_op_t::post_inc || op == unary_op_t::post_dec) {
                ce_lval_t lv = eval_lval(e->unary.operand);
                if (!lv.valid || lv.slot == nullptr) {
                    fail("cannot mutate non-lvalue in constexpr");
                    return {};
                }
                ce_val_t old = *lv.slot;
                i64      d   = (op == unary_op_t::pre_inc || op == unary_op_t::post_inc) ? 1 : -1;
                if (lv.slot->kind == ce_val_t::kind_t::int_v)
                    *lv.slot = make_int(lv.slot->ival + d, e->type);
                else if (lv.slot->kind == ce_val_t::kind_t::float_v)
                    *lv.slot = make_float(lv.slot->fval + static_cast<double>(d), e->type);
                else if (lv.slot->kind == ce_val_t::kind_t::ptr_v)
                    lv.slot->ptr_index += d;
                return (op == unary_op_t::post_inc || op == unary_op_t::post_dec) ? old : *lv.slot;
            }

            ce_val_t sub = eval_rval(e->unary.operand);
            if (!m_err.empty())
                return {};
            if (op == unary_op_t::log_not)
                return make_int(sub.is_truthy() ? 0 : 1, e->type);
            if (sub.kind == ce_val_t::kind_t::float_v)
                return make_float(op == unary_op_t::minus ? -sub.fval : sub.fval, e->type);
            if (op == unary_op_t::plus)
                return make_int(sub.ival, e->type);
            if (op == unary_op_t::minus)
                return make_int(static_cast<i64>(-static_cast<u64>(sub.ival)), e->type);
            if (op == unary_op_t::bit_not)
                return make_int(static_cast<i64>(~static_cast<u64>(sub.ival)), e->type);
            return {};
        }

        case expr_kind_t::assign: {
            ce_lval_t lv = eval_lval(e->binary.lhs);
            if (!lv.valid || lv.slot == nullptr) {
                fail("cannot assign in constexpr");
                return {};
            }
            ce_val_t rv = eval_rval(e->binary.rhs);
            if (!m_err.empty())
                return {};
            // Re-resolve slot in case eval_rval(rhs) grew m_store.
            if (lv.obj_id >= 0) {
                if (ce_val_t* fresh = resolve_ptr_slot(lv.obj_id, lv.byte_off, lv.index))
                    lv.slot = fresh;
            }
            auto op = static_cast<assign_op_t>(e->op);
            if (op == assign_op_t::simple) {
                if (e->type != nullptr && e->type->is_integer() && rv.kind == ce_val_t::kind_t::int_v)
                    *lv.slot = make_int(rv.ival, e->type);
                else if (e->type != nullptr && e->type->is_floating())
                    *lv.slot = make_float(rv.kind == ce_val_t::kind_t::float_v ? rv.fval : static_cast<double>(rv.ival), e->type);
                else
                    *lv.slot = rv;
                return *lv.slot;
            }
            binary_op_t bop = binary_op_t::add;
            switch (op) {
            case assign_op_t::mul:     bop = binary_op_t::mul;     break;
            case assign_op_t::div:     bop = binary_op_t::div;     break;
            case assign_op_t::mod:     bop = binary_op_t::mod;     break;
            case assign_op_t::add:     bop = binary_op_t::add;     break;
            case assign_op_t::sub:     bop = binary_op_t::sub;     break;
            case assign_op_t::shl:     bop = binary_op_t::shl;     break;
            case assign_op_t::shr:     bop = binary_op_t::shr;     break;
            case assign_op_t::bit_and: bop = binary_op_t::bit_and; break;
            case assign_op_t::bit_xor: bop = binary_op_t::bit_xor; break;
            case assign_op_t::bit_or:  bop = binary_op_t::bit_or;  break;
            default:                   break;
            }
            *lv.slot = eval_binary_vals(bop, *lv.slot, rv, e->type);
            return *lv.slot;
        }

        case expr_kind_t::ternary: {
            ce_val_t c = eval_rval(e->ternary.cond);
            if (!m_err.empty())
                return {};
            return eval_rval(c.is_truthy() ? e->ternary.then_ex : e->ternary.else_ex);
        }

        case expr_kind_t::binary: {
            auto     op = static_cast<binary_op_t>(e->op);
            ce_val_t l  = eval_rval(e->binary.lhs);
            if (!m_err.empty())
                return {};
            if (op == binary_op_t::log_and) {
                if (!l.is_truthy())
                    return make_int(0, e->type);
                ce_val_t r = eval_rval(e->binary.rhs);
                return make_int(r.is_truthy() ? 1 : 0, e->type);
            }
            if (op == binary_op_t::log_or) {
                if (l.is_truthy())
                    return make_int(1, e->type);
                ce_val_t r = eval_rval(e->binary.rhs);
                return make_int(r.is_truthy() ? 1 : 0, e->type);
            }
            if (op == binary_op_t::comma)
                return eval_rval(e->binary.rhs);

            ce_val_t r = eval_rval(e->binary.rhs);
            if (!m_err.empty())
                return {};
            return eval_binary_vals(op, l, r, e->type);
        }

        case expr_kind_t::call:
        case expr_kind_t::member_call: {
            ce_val_t v = eval_call_raw(e);
            if (!m_err.empty())
                return {};
            if (call_returns_ref(e) && v.kind == ce_val_t::kind_t::ptr_v && v.ptr_obj >= 0) {
                if (ce_val_t* s = resolve_ptr_slot(v.ptr_obj, v.ptr_off, v.ptr_index))
                    return *s;
            }
            return v;
        }

        default:
            fail("expression is not a constant expression");
            return {};
        }
    }

    ce_val_t eval_call_raw(const expr_t* e) {
        switch (e->kind) {
        case expr_kind_t::call: {
            if (e->call.callee->kind != expr_kind_t::decl_ref || e->call.callee->ref.decl == nullptr) {
                fail("indirect call not supported in constexpr");
                return {};
            }
            const decl_t* fn = e->call.callee->ref.decl;
            if (fn->name != sym_invalid) {
                std::string_view fnm = m_in.view(fn->name);
                if (fnm == "__builtin_is_constant_evaluated")
                    return make_int(1, m_tu.types.bool_ty());
                if (fnm == "__builtin_constant_p" && e->aux >= 1u) {
                    std::string saved_err = m_err;
                    m_err.clear();
                    eval_rval(e->call.args[0]);
                    bool ok = m_err.empty();
                    m_err   = std::move(saved_err);
                    return make_int(ok ? 1 : 0, m_tu.types.int_ty());
                }
                if (e->aux >= 3u && (fnm == "__builtin_add_overflow" || fnm == "__builtin_sub_overflow"
                                     || fnm == "__builtin_mul_overflow")) {
                    ce_val_t av = eval_rval(e->call.args[0]);
                    ce_val_t bv = eval_rval(e->call.args[1]);
                    ce_val_t pv = eval_rval(e->call.args[2]);
                    if (!m_err.empty()) return {};
                    type_t* dst_ty = e->call.args[2]->type->non_ref()->is_pointer()
                                         ? e->call.args[2]->type->non_ref()->pointee->unq
                                         : m_tu.types.llong_ty();
                    bool dst_u = !dst_ty->is_signed();
                    u64  au    = static_cast<u64>(av.ival);
                    u64  bu    = static_cast<u64>(bv.ival);
                    u64  ru    = fnm == "__builtin_add_overflow" ? (au + bu)
                                 : (fnm == "__builtin_sub_overflow" ? (au - bu) : (au * bu));
                    bool ovf   = false;
                    if (dst_u) {
                        if (fnm == "__builtin_add_overflow")      ovf = (ru < au);
                        else if (fnm == "__builtin_sub_overflow") ovf = (au < bu);
                        else                                      ovf = (au != 0u && (ru / au) != bu);
                        if (dst_ty->size < 8u && (ru >> (dst_ty->size * 8u)) != 0u)
                            ovf = true;
                    } else {
                        i64 ai = av.ival;
                        i64 bi = bv.ival;
                        i64 ri = static_cast<i64>(ru);
                        if (fnm == "__builtin_add_overflow")
                            ovf = ((ai > 0 && bi > 0 && ri < 0) || (ai < 0 && bi < 0 && ri >= 0));
                        else if (fnm == "__builtin_sub_overflow")
                            ovf = ((ai >= 0 && bi < 0 && ri < 0) || (ai < 0 && bi > 0 && ri >= 0));
                        else
                            ovf = (ai != 0 && ((bi == (-9223372036854775807LL - 1LL) && ai == -1)
                                               || (ri / ai) != bi));
                    }
                    ce_val_t rv = make_int(static_cast<i64>(ru), dst_ty);
                    if (pv.kind == ce_val_t::kind_t::ptr_v && pv.ptr_obj >= 0
                        && static_cast<std::size_t>(pv.ptr_obj) < m_store.size()) {
                        m_store[static_cast<std::size_t>(pv.ptr_obj)] = rv;
                    }
                    return make_int(ovf ? 1 : 0, m_tu.types.bool_ty());
                }
                if (e->aux >= 1u && (fnm == "__builtin_popcount" || fnm == "__builtin_popcountl"
                                     || fnm == "__builtin_popcountll" || fnm == "__builtin_popcountg")) {
                    ce_val_t av = eval_rval(e->call.args[0]);
                    if (!m_err.empty()) return {};
                    u64 bits = static_cast<u64>(av.ival);
                    u32 w    = e->call.args[0]->type != nullptr ? static_cast<u32>(e->call.args[0]->type->size * 8u) : 64u;
                    if (w < 64u)
                        bits &= ((u64{1} << w) - 1u);
                    return make_int(std::popcount(bits), m_tu.types.int_ty());
                }
                if (e->aux >= 1u && (fnm == "__builtin_clz" || fnm == "__builtin_clzl"
                                     || fnm == "__builtin_clzll" || fnm == "__builtin_clzg")) {
                    ce_val_t av = eval_rval(e->call.args[0]);
                    if (!m_err.empty()) return {};
                    u64 bits = static_cast<u64>(av.ival);
                    u32 w    = e->call.args[0]->type != nullptr ? static_cast<u32>(e->call.args[0]->type->size * 8u) : 64u;
                    if (w < 64u)
                        bits &= ((u64{1} << w) - 1u);
                    int r = bits == 0u ? (e->aux >= 2u ? static_cast<int>(eval_rval(e->call.args[1]).ival) : static_cast<int>(w))
                                       : (std::countl_zero(bits) - static_cast<int>(64u - w));
                    return make_int(r, m_tu.types.int_ty());
                }
                if (e->aux >= 1u && (fnm == "__builtin_ctz" || fnm == "__builtin_ctzl"
                                     || fnm == "__builtin_ctzll" || fnm == "__builtin_ctzg")) {
                    ce_val_t av = eval_rval(e->call.args[0]);
                    if (!m_err.empty()) return {};
                    u64 bits = static_cast<u64>(av.ival);
                    u32 w    = e->call.args[0]->type != nullptr ? static_cast<u32>(e->call.args[0]->type->size * 8u) : 64u;
                    if (w < 64u)
                        bits &= ((u64{1} << w) - 1u);
                    int r = bits == 0u ? (e->aux >= 2u ? static_cast<int>(eval_rval(e->call.args[1]).ival) : static_cast<int>(w))
                                       : std::countr_zero(bits);
                    return make_int(r, m_tu.types.int_ty());
                }
                if (e->aux >= 1u && fnm == "__builtin_expect")
                    return eval_rval(e->call.args[0]);
                if (e->aux >= 1u && fnm == "__atomic_always_lock_free") {
                    ce_val_t sz = eval_rval(e->call.args[0]);
                    if (!m_err.empty()) return {};
                    bool lf = (sz.ival == 1 || sz.ival == 2 || sz.ival == 4 || sz.ival == 8);
                    return make_int(lf ? 1 : 0, m_tu.types.bool_ty());
                }
            }
            std::vector<ce_val_t> args;
            args.reserve(e->aux);
            for (u32 i = 0; i < e->aux; ++i)
                args.push_back(eval_rval(e->call.args[i]));
            if (!m_err.empty())
                return {};
            return invoke_func(fn, -1, 0, args);
        }

        case expr_kind_t::member_call: {
            const decl_t* fn = e->mcall.method;
            i32           toid = -1;
            i64           toff = 0;
            if ((fn->cxx_flags & df_static_member) == 0) {
                if ((e->flags & ef_arrow) != 0) {
                    ce_val_t pv = eval_rval(e->mcall.base);
                    toid        = pv.ptr_obj;
                    toff        = pv.ptr_off;
                } else {
                    ce_lval_t lv = eval_lval(e->mcall.base);
                    if (lv.valid) {
                        toid = lv.obj_id;
                        toff = lv.byte_off;
                    } else {
                        toid = alloc_obj(eval_rval(e->mcall.base));
                        toff = 0;
                    }
                }
            }
            std::vector<ce_val_t> args;
            args.reserve(e->mcall.arg_count);
            for (u32 i = 0; i < e->mcall.arg_count; ++i)
                args.push_back(eval_rval(e->mcall.args[i]));
            if (!m_err.empty())
                return {};
            return invoke_func(fn, toid, toff, args);
        }

        default:
            fail("expression is not a constant expression");
            return {};
        }
    }

    ce_val_t eval_binary_vals(binary_op_t op, const ce_val_t& l, const ce_val_t& r, const type_t* res_ty) {
        if (l.kind == ce_val_t::kind_t::ptr_v && r.kind == ce_val_t::kind_t::int_v) {
            ce_val_t p = l;
            if (op == binary_op_t::add)
                p.ptr_index += r.ival;
            else if (op == binary_op_t::sub)
                p.ptr_index -= r.ival;
            return p;
        }
        if (l.kind == ce_val_t::kind_t::ptr_v && r.kind == ce_val_t::kind_t::ptr_v) {
            if (op == binary_op_t::sub)
                return make_int(l.ptr_index - r.ptr_index, res_ty);
            if (op == binary_op_t::eq)
                return make_int((l.ptr_obj == r.ptr_obj && l.ptr_index == r.ptr_index && l.ptr_off == r.ptr_off) ? 1 : 0, res_ty);
            if (op == binary_op_t::ne)
                return make_int((l.ptr_obj != r.ptr_obj || l.ptr_index != r.ptr_index || l.ptr_off != r.ptr_off) ? 1 : 0, res_ty);
        }

        if (l.kind == ce_val_t::kind_t::float_v || r.kind == ce_val_t::kind_t::float_v) {
            double lv = l.kind == ce_val_t::kind_t::float_v ? l.fval : static_cast<double>(l.ival);
            double rv = r.kind == ce_val_t::kind_t::float_v ? r.fval : static_cast<double>(r.ival);
            switch (op) {
            case binary_op_t::add: return make_float(lv + rv, res_ty);
            case binary_op_t::sub: return make_float(lv - rv, res_ty);
            case binary_op_t::mul: return make_float(lv * rv, res_ty);
            case binary_op_t::div: return make_float(lv / rv, res_ty);
            case binary_op_t::lt:  return make_int(lv < rv ? 1 : 0, res_ty);
            case binary_op_t::le:  return make_int(lv <= rv ? 1 : 0, res_ty);
            case binary_op_t::gt:  return make_int(lv > rv ? 1 : 0, res_ty);
            case binary_op_t::ge:  return make_int(lv >= rv ? 1 : 0, res_ty);
            case binary_op_t::eq:  return make_int(lv == rv ? 1 : 0, res_ty);
            case binary_op_t::ne:  return make_int(lv != rv ? 1 : 0, res_ty);
            default:               return {};
            }
        }

        bool uns = l.is_unsigned || r.is_unsigned;
        u64  lu  = static_cast<u64>(l.ival);
        u64  ru  = static_cast<u64>(r.ival);

        switch (op) {
        case binary_op_t::mul:     return make_int(static_cast<i64>(lu * ru), res_ty);
        case binary_op_t::div:
            if (ru == 0u) { fail("division by zero in constexpr"); return {}; }
            return make_int(uns ? static_cast<i64>(lu / ru) : (l.ival == INT64_MIN && r.ival == -1 ? INT64_MIN : l.ival / r.ival), res_ty);
        case binary_op_t::mod:
            if (ru == 0u) { fail("modulo by zero in constexpr"); return {}; }
            return make_int(uns ? static_cast<i64>(lu % ru) : (l.ival == INT64_MIN && r.ival == -1 ? 0 : l.ival % r.ival), res_ty);
        case binary_op_t::add:     return make_int(static_cast<i64>(lu + ru), res_ty);
        case binary_op_t::sub:     return make_int(static_cast<i64>(lu - ru), res_ty);
        case binary_op_t::shl:     return make_int(static_cast<i64>(lu << (ru & 63u)), res_ty);
        case binary_op_t::shr:     return make_int(l.is_unsigned ? static_cast<i64>(lu >> (ru & 63u)) : (l.ival >> (ru & 63u)), res_ty);
        case binary_op_t::bit_and: return make_int(static_cast<i64>(lu & ru), res_ty);
        case binary_op_t::bit_xor: return make_int(static_cast<i64>(lu ^ ru), res_ty);
        case binary_op_t::bit_or:  return make_int(static_cast<i64>(lu | ru), res_ty);
        case binary_op_t::lt:        return make_int((uns ? (lu < ru) : (l.ival < r.ival)) ? 1 : 0, res_ty);
        case binary_op_t::le:        return make_int((uns ? (lu <= ru) : (l.ival <= r.ival)) ? 1 : 0, res_ty);
        case binary_op_t::gt:        return make_int((uns ? (lu > ru) : (l.ival > r.ival)) ? 1 : 0, res_ty);
        case binary_op_t::ge:        return make_int((uns ? (lu >= ru) : (l.ival >= r.ival)) ? 1 : 0, res_ty);
        case binary_op_t::spaceship: {
            bool less = uns ? (lu < ru) : (l.ival < r.ival);
            bool eq   = (lu == ru);
            i64  ord  = less ? -1 : (eq ? 0 : 1);
            if (res_ty != nullptr && res_ty->is_record() && res_ty->record != nullptr
                && res_ty->record->field_count == 1u) {
                ce_val_t agg;
                agg.kind = ce_val_t::kind_t::agg_v;
                agg.ty   = res_ty;
                const field_t& f0 = res_ty->record->fields[0];
                agg.elems.push_back(make_int(ord, f0.type));
                agg.field_by_off[f0.byte_offset] = 0u;
                return agg;
            }
            return make_int(ord, res_ty);
        }
        case binary_op_t::eq:        return make_int((lu == ru) ? 1 : 0, res_ty);
        case binary_op_t::ne:      return make_int((lu != ru) ? 1 : 0, res_ty);
        default:                   return {};
        }
    }

public:
    bool eval_root_bytes(const type_t* ty, const expr_t* init, std::vector<u8>& out_bytes) {
        if (ty == nullptr || init == nullptr || ty->size == 0u || ty->size > (1u << 20))
            return false;
        ce_val_t v = eval_init(ty, init);
        if (!m_err.empty() || v.kind == ce_val_t::kind_t::none)
            return false;
        out_bytes.assign(static_cast<std::size_t>(ty->size), 0u);
        return serialize_val(v, ty, 0u, out_bytes);
    }

private:

    bool serialize_val(const ce_val_t& v, const type_t* ty, u64 off, std::vector<u8>& buf) const {
        if (ty == nullptr)
            return false;
        const type_t* u = ty->non_ref()->unq;
        if (v.kind == ce_val_t::kind_t::int_v) {
            u64 sz = u->size;
            if (sz == 0u || sz > 8u || off + sz > buf.size())
                return false;
            u64 uv = static_cast<u64>(v.ival);
            std::memcpy(buf.data() + off, &uv, static_cast<std::size_t>(sz));
            return true;
        }
        if (v.kind == ce_val_t::kind_t::float_v) {
            if (u->kind == type_kind_t::float_ty && off + 4u <= buf.size()) {
                float fv = static_cast<float>(v.fval);
                std::memcpy(buf.data() + off, &fv, 4u);
                return true;
            }
            if (u->size == 8u && off + 8u <= buf.size()) {
                double dv = v.fval;
                std::memcpy(buf.data() + off, &dv, 8u);
                return true;
            }
            return false;
        }
        if (v.kind == ce_val_t::kind_t::ptr_v) {
            if (v.ptr_obj >= 0)
                return false; // non-null pointer requires relocation
            return off + 8u <= buf.size();
        }
        if (v.kind == ce_val_t::kind_t::agg_v) {
            if (u->is_array()) {
                u64 elem_sz = u->arr.elem ? u->arr.elem->size : 0u;
                for (u64 i = 0u; i < u->arr.count && i < v.elems.size(); ++i) {
                    if (!serialize_val(v.elems[static_cast<std::size_t>(i)], u->arr.elem, off + i * elem_sz, buf))
                        return false;
                }
                return true;
            }
            if (u->is_record() && u->record != nullptr) {
                auto ser_rec = [&](auto&& self, const record_decl_t* r, u64 rec_off) -> bool {
                    r = m_tu.types.resolve_record(r);
                    if (r == nullptr)
                        return true;
                    if (r->vbase_count > 0u || r->is_polymorphic)
                        return false;
                    for (u32 bi = 0u; bi < r->base_count; ++bi) {
                        if (r->bases[bi].is_virtual)
                            return false;
                        if (!self(self, r->bases[bi].base, rec_off + r->bases[bi].offset))
                            return false;
                    }
                    for (u32 fi = 0u; fi < r->field_count; ++fi) {
                        const field_t& f   = r->fields[fi];
                        u64            fo  = rec_off + f.byte_offset;
                        auto           fit = v.field_by_off.find(fo);
                        if (fit == v.field_by_off.end())
                            continue;
                        const ce_val_t& fv = v.elems[fit->second];
                        if (f.is_bitfield) {
                            if (fv.kind != ce_val_t::kind_t::int_v || f.type == nullptr
                                || f.type->size == 0u || f.type->size > 8u || off + fo + f.type->size > buf.size()) {
                                return false;
                            }
                            u64 unit = 0u;
                            std::memcpy(&unit, buf.data() + off + fo, static_cast<std::size_t>(f.type->size));
                            u64 mask = f.bit_width >= 64u ? ~u64{0} : ((u64{1} << f.bit_width) - 1u);
                            unit     = (unit & ~(mask << f.bit_offset))
                                     | ((static_cast<u64>(fv.ival) & mask) << f.bit_offset);
                            std::memcpy(buf.data() + off + fo, &unit, static_cast<std::size_t>(f.type->size));
                        } else if (!serialize_val(fv, f.type, off + fo, buf)) {
                            return false;
                        }
                    }
                    return true;
                };
                return ser_rec(ser_rec, u->record, 0u);
            }
        }
        return false;
    }

    const tu_t&                            m_tu;
    const interner_t&                      m_in;
    sema_t*                                m_sema = nullptr;
    std::deque<ce_val_t>                   m_store;
    std::vector<frame_t>                   m_frames;
    std::unordered_map<const decl_t*, i32> m_globals;
    u32                                    m_steps = 0u;
    std::string                            m_err;
};

} // namespace

constexpr_result_t eval_constexpr(const expr_t* e, const tu_t& tu, const interner_t& interner, sema_t* sema) {
    ce_interp_t interp(tu, interner, sema);

    return interp.eval_root(e);
}

bool eval_constexpr_bytes(const type_t* ty, const expr_t* init, const tu_t& tu,
                          const interner_t& interner, std::vector<u8>& out_bytes,
                          sema_t* sema) {
    ce_interp_t interp(tu, interner, sema);

    return interp.eval_root_bytes(ty, init, out_bytes);
}

} // namespace xf
