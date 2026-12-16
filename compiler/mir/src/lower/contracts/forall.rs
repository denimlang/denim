//! Element-wise `forall` loop predicate extraction and instantiation (`K3(d)`, item 19).
//!
//! Trust-base assumption source: `certify/` trusts `EntryAssume` facts emitted here.
//! Recognizes strictly one pure `fn P(params...) -> bool` shape:
//!   - zero or more leading `if <pure_cond> { return false }` guards
//!   - one `for i in 0..xs.len { if <bad> { return false } }` loop where `xs` is a parameter
//!     and `<bad>` is a `||`-chain of pure atomic comparisons (no `&&`, calls, or mutation)
//!   - final `return true`
//!
//! Instantiates `!(bad)` as prover-only `EntryAssume` checks inside an `entry_assume_region`
//! only when every argument is an immutable, non-dirty, non-mutably-lent place
//! and the index has a dominating bounds-checked read on `xs`.

use denim_sema::hir::{HirExpr, HirExprKind, HirField, HirFn, HirForKind, HirStmt, HirStmtKind};
use denim_sema::{BinaryOp, FnId, IntKind, LocalId, ParamMode, Span, Type};

use crate::ir::{
    AssertOrigin, CheckFact, CheckKind, LenContainer, MirLocalId, MirType, Operand, Place,
    PlaceBase, Projection, Rvalue, Terminator,
};

use super::super::FnBuilder;
use super::dirty::place_root_and_leading_fields;
use super::structs::expr_has_call;

/// Recognized pure element-wise `forall` loop predicate.
#[derive(Clone)]
pub(in crate::lower) struct ForallPred {
    pub(super) callee_id: FnId,
    pub(super) loop_var: LocalId,
    /// Parameter index of `xs` in `for i in 0..xs.len`.
    pub(super) range_param: usize,
    /// Atomic comparison conjuncts implied for every `loop_var` in `0..params[range_param].len`.
    pub(super) good_conds: Vec<HirExpr>,
}

/// One argument passed to an active `ForallPred`, resolved in the enclosing function.
#[derive(Clone)]
pub(in crate::lower) enum ForallArg {
    Place(Place),
    ConstInt(i128, IntKind),
}

/// An active `forall` assumption in scope for the current function.
#[derive(Clone)]
pub(in crate::lower) struct ActiveForall {
    pub(super) pred: ForallPred,
    pub(super) args: Vec<ForallArg>,
}

/// Dominating read of an immutable container element `container[index_local](.field)* -> val_local`.
#[derive(Clone)]
pub(in crate::lower) struct ImmIndexRead {
    pub(super) container: Place,
    pub(super) index_local: MirLocalId,
    pub(super) field_tail: Vec<usize>,
    pub(super) val_local: MirLocalId,
}

/// Extracts a `ForallPred` only if `callee` matches the exact single shape:
/// leading `if <pure_cond> { return false }` guards, then
/// `for i in 0..xs.len { if <bad> { return false } }`, then `return true`.
pub(super) fn extract_forall_pred(callee: &HirFn) -> Option<ForallPred> {
    if callee.return_type != Type::Bool || callee.receiver.is_some() {
        return None;
    }
    if callee
        .params
        .iter()
        .any(|p| p.mode != ParamMode::Read || p.mutable)
    {
        return None;
    }

    let stmts = &callee.body.stmts;
    if stmts.len() < 2 || !is_return_bool(&stmts[stmts.len() - 1], true) {
        return None;
    }

    let loop_stmt = &stmts[stmts.len() - 2];
    let guards = &stmts[..stmts.len() - 2];
    if !guards.iter().all(|s| pure_false_guard_cond(s).is_some()) {
        return None;
    }

    let HirStmtKind::For {
        kind:
            HirForKind::ForRange {
                binding,
                start,
                end,
                inclusive: false,
            },
        body,
    } = &loop_stmt.kind
    else {
        return None;
    };
    if !matches!(
        start.kind,
        HirExprKind::IntLit(denim_sema::hir::HirIntLit::Val(0))
    ) {
        return None;
    }
    let range_param = match &end.kind {
        HirExprKind::Field {
            object,
            field: HirField::Len,
        } => param_of_expr(object, callee)?,
        _ => return None,
    };
    if body.stmts.len() != 1 {
        return None;
    }
    let bad_cond = pure_false_guard_cond(&body.stmts[0])?;

    let mut good_conds = Vec::new();
    if !negate_bad_cond(bad_cond, &mut good_conds) || good_conds.is_empty() {
        return None;
    }

    Some(ForallPred {
        callee_id: callee.id,
        loop_var: *binding,
        range_param,
        good_conds,
    })
}

/// If `stmt` is `if <pure_cond> { return false }` (no `else`, no calls), returns `<pure_cond>`.
fn pure_false_guard_cond(stmt: &HirStmt) -> Option<&HirExpr> {
    let HirStmtKind::If {
        branches,
        else_block: None,
    } = &stmt.kind
    else {
        return None;
    };
    if branches.len() != 1 || expr_has_call(&branches[0].cond) {
        return None;
    }
    let body = &branches[0].body.stmts;
    if body.len() == 1 && is_return_bool(&body[0], false) {
        Some(&branches[0].cond)
    } else {
        None
    }
}

fn is_return_bool(stmt: &HirStmt, expected: bool) -> bool {
    matches!(
        &stmt.kind,
        HirStmtKind::Return(Some(HirExpr {
            kind: HirExprKind::BoolLit(b),
            ..
        })) if *b == expected
    )
}

/// Negates `<bad>` strictly when it is a `||`-chain of atomic comparisons (`<`, `<=`, `>`,
/// `>=`, `==`, `!=`). Rejects `&&`, `!`, and any other boolean form.
fn negate_bad_cond(expr: &HirExpr, out: &mut Vec<HirExpr>) -> bool {
    let HirExprKind::Binary { op, lhs, rhs } = &expr.kind else {
        return false;
    };
    if *op == BinaryOp::Or {
        return negate_bad_cond(lhs, out) && negate_bad_cond(rhs, out);
    }
    if matches!(lhs.ty, Type::Bool) || matches!(rhs.ty, Type::Bool) {
        return false;
    }
    let flipped = match op {
        BinaryOp::Lt => BinaryOp::GtEq,
        BinaryOp::LtEq => BinaryOp::Gt,
        BinaryOp::Gt => BinaryOp::LtEq,
        BinaryOp::GtEq => BinaryOp::Lt,
        BinaryOp::Eq => BinaryOp::NotEq,
        BinaryOp::NotEq => BinaryOp::Eq,
        _ => return false,
    };
    out.push(HirExpr {
        kind: HirExprKind::Binary {
            op: flipped,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        },
        ty: Type::Bool,
        span: expr.span,
    });
    true
}

struct ForallInstCtx<'a> {
    callee_hir: &'a HirFn,
    af: &'a ActiveForall,
    idx_local: MirLocalId,
}

impl FnBuilder<'_, '_> {
    /// Registers an active `forall` assumption from `assert(P(args...))` only when `P` matches
    /// the single accepted shape and every argument is immutable, clean, and unlent.
    pub(in crate::lower) fn try_register_forall_assert(
        &mut self,
        cond: &HirExpr,
        _hir_fn: &HirFn,
    ) -> bool {
        let HirExprKind::Call { callee, args } = &cond.kind else {
            return false;
        };
        let Some(callee_hir) = self.hir_mod.functions.get(callee.0) else {
            return false;
        };
        let Some(pred) = extract_forall_pred(callee_hir) else {
            return false;
        };
        if args.len() != callee_hir.params.len() {
            return false;
        }
        let mut resolved_args = Vec::with_capacity(args.len());
        for arg in args {
            let Some(fa) = self.resolve_immutable_forall_arg(&arg.value) else {
                return false;
            };
            resolved_args.push(fa);
        }
        if !self.all_forall_args_safe(&resolved_args) {
            return false;
        }
        self.active_foralls.push(ActiveForall {
            pred,
            args: resolved_args,
        });
        true
    }

    /// Recognizes a call to `__check_rule_S(h)` and registers any `forall` invariants of `S`
    /// on `h` just as `try_register_forall_assert` recognizes `assert(P(...))`.
    pub(in crate::lower) fn try_register_struct_rule_call_forall(
        &mut self,
        sid: denim_sema::StructId,
        struct_place: &Place,
        hir_fn: &HirFn,
    ) {
        if !struct_place.projections.is_empty() || !self.place_is_safe_for_forall(struct_place) {
            return;
        }
        let PlaceBase::Local(root_id) = struct_place.base else {
            return;
        };
        let sdef = &self.hir_mod.structs[sid.0];
        let saved_self = self.self_local.clone();
        let saved_self_override = self.self_place_override.take();
        self.self_local = Some((root_id, false, MirType::Struct(sid)));
        for inv in &sdef.invariants {
            if !inv.is_test {
                self.try_register_forall_assert(&inv.cond, hir_fn);
            }
        }
        self.self_local = saved_self;
        self.self_place_override = saved_self_override;
    }

    fn place_is_safe_for_forall(&self, place: &Place) -> bool {
        let PlaceBase::Local(root_id) = place.base else {
            return false;
        };
        if !self.immutable_locals.contains(&root_id)
            || self.locals[root_id.0].is_mut
            || self.mut_exit_roots.contains(&root_id)
        {
            return false;
        }
        !self.place_touches_dirty(place) && !self.place_is_mutably_lent(place)
    }

    fn all_forall_args_safe(&self, args: &[ForallArg]) -> bool {
        args.iter().all(|arg| match arg {
            ForallArg::Place(p) => self.place_is_safe_for_forall(p),
            ForallArg::ConstInt(_, _) => true,
        })
    }

    fn resolve_immutable_forall_arg(&self, expr: &HirExpr) -> Option<ForallArg> {
        match &expr.kind {
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::DistinctCast(inner) => self.resolve_immutable_forall_arg(inner),
            HirExprKind::IntLit(denim_sema::hir::HirIntLit::Val(v)) => {
                let k = self.lower_ty(&expr.ty).as_int().unwrap_or(IntKind::Int);
                Some(ForallArg::ConstInt(*v, k))
            }
            HirExprKind::Const(cid) => {
                let c = self.hir_mod.consts.get(cid.0)?;
                let denim_sema::hir::ConstValue::Int(v) = c.const_val.as_ref()? else {
                    return None;
                };
                let k = self.lower_ty(&c.ty).as_int().unwrap_or(IntKind::Int);
                Some(ForallArg::ConstInt(*v, k))
            }
            HirExprKind::Local(lid) => {
                let place = if let Some(p) = self.contract_place_map.get(lid) {
                    p.clone()
                } else {
                    let &(mir_id, by_ptr) = self.hir_local_map.get(lid)?;
                    if by_ptr {
                        return None;
                    }
                    Place::local(mir_id, self.locals[mir_id.0].ty.clone())
                };
                self.place_is_safe_for_forall(&place)
                    .then_some(ForallArg::Place(place))
            }
            HirExprKind::SelfRef => {
                let place = if let Some(p) = &self.self_place_override {
                    p.clone()
                } else {
                    let (sid, by_ptr, ref sty) = self.self_local.as_ref()?.clone();
                    if by_ptr {
                        return None;
                    }
                    Place::local(sid, sty.clone())
                };
                self.place_is_safe_for_forall(&place)
                    .then_some(ForallArg::Place(place))
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(f_idx),
            } => {
                let ForallArg::Place(mut base) = self.resolve_immutable_forall_arg(object)? else {
                    return None;
                };
                let Type::Struct(sid) = *object.ty.peel_alias() else {
                    return None;
                };
                let field_ty = self.lower_ty(&expr.ty);
                base.projections.push(Projection::Field {
                    struct_id: sid,
                    field_idx: *f_idx,
                    field_ty: field_ty.clone(),
                });
                base.ty = field_ty;
                self.place_is_safe_for_forall(&base)
                    .then_some(ForallArg::Place(base))
            }
            _ => None,
        }
    }

    /// Invalidates any cached immutable-index reads that depend on `written_local`.
    pub(in crate::lower) fn invalidate_imm_reads_for_local(&mut self, written_local: MirLocalId) {
        self.imm_index_reads
            .retain(|r| r.index_local != written_local && r.val_local != written_local);
    }

    /// Invalidates cached reads whose container overlaps a newly mutably-lent `target`.
    pub(in crate::lower) fn invalidate_imm_reads_overlapping(&mut self, target: &Place) {
        if self.imm_index_reads.is_empty() {
            return;
        }
        let reads = std::mem::take(&mut self.imm_index_reads);
        self.imm_index_reads = reads
            .into_iter()
            .filter(|r| !self.places_overlap(&r.container, target))
            .collect();
    }

    /// Invalidates cached reads whose container overlaps a newly dirtied struct `(root, prefix)`.
    pub(in crate::lower) fn invalidate_imm_reads_for_root_prefix(
        &mut self,
        root: MirLocalId,
        prefix: &[usize],
    ) {
        self.imm_index_reads.retain(|r| {
            let Some((c_root, c_fields)) = place_root_and_leading_fields(&r.container) else {
                return true;
            };
            c_root != root || (!c_fields.starts_with(prefix) && !prefix.starts_with(&c_fields))
        });
    }

    /// Records a dominating read `val_local = container[idx_local](.field)*` on a safe immutable
    /// container and instantiates any ready `ActiveForall` conjuncts.
    pub(in crate::lower) fn note_imm_index_read_and_instantiate(
        &mut self,
        src: &Place,
        dest: &Place,
        span: Span,
    ) {
        if self.in_contract_emit || self.active_foralls.is_empty() || !dest.projections.is_empty() {
            return;
        }
        let PlaceBase::Local(val_local) = dest.base else {
            return;
        };
        let Some((idx_pos, idx_local)) = find_single_local_index(&src.projections) else {
            return;
        };
        let mut field_tail = Vec::new();
        for proj in &src.projections[idx_pos + 1..] {
            let Projection::Field { field_idx, .. } = proj else {
                return;
            };
            field_tail.push(*field_idx);
        }
        let container_ty = container_type_at(self, src.base, &src.projections[..idx_pos]);
        let container = Place {
            base: src.base,
            projections: src.projections[..idx_pos].to_vec(),
            ty: container_ty,
        };
        if !self.place_is_safe_for_forall(&container) {
            return;
        }
        self.imm_index_reads.push(ImmIndexRead {
            container: container.clone(),
            index_local: idx_local,
            field_tail,
            val_local,
        });
        self.instantiate_active_foralls(&container, idx_local, span);
    }

    fn instantiate_active_foralls(&mut self, container: &Place, idx_local: MirLocalId, span: Span) {
        let active = self.active_foralls.clone();
        let prev_in = self.in_contract_emit;
        self.in_contract_emit = true;
        for af in &active {
            let touches = af.args.iter().any(|a| match a {
                ForallArg::Place(p) => p == container,
                ForallArg::ConstInt(_, _) => false,
            });
            if touches {
                self.instantiate_one_forall(af, idx_local, span);
            }
        }
        self.in_contract_emit = prev_in;
    }

    fn instantiate_one_forall(&mut self, af: &ActiveForall, idx_local: MirLocalId, span: Span) {
        if !self.all_forall_args_safe(&af.args) {
            return;
        }
        // The loop ran over `0..xs.len`, so `idx_local` must have passed a dominating bounds
        // check on `xs` itself before we instantiate any conjunct at `idx_local`.
        let Some(ForallArg::Place(range_container)) = af.args.get(af.pred.range_param) else {
            return;
        };
        let has_range_read = self
            .imm_index_reads
            .iter()
            .any(|r| &r.container == range_container && r.index_local == idx_local);
        if !has_range_read {
            return;
        }

        let callee_hir = &self.hir_mod.functions[af.pred.callee_id.0];
        let ctx = ForallInstCtx {
            callee_hir,
            af,
            idx_local,
        };
        let ready_conds: Vec<&HirExpr> = af
            .pred
            .good_conds
            .iter()
            .filter(|c| self.forall_expr_ready(c, &ctx))
            .collect();
        if ready_conds.is_empty() {
            return;
        }

        let region_entry = self.new_block();
        let after_bb = self.new_block();
        self.terminate(Terminator::Goto(region_entry));
        self.switch_to(region_entry);

        for cond in ready_conds {
            if let Some(cond_op) = self.lower_forall_expr(cond, &ctx) {
                self.emit_check(
                    CheckKind::Assert,
                    span,
                    CheckFact::Assert {
                        cond: cond_op,
                        is_test: false,
                        message: Vec::new(),
                        walks_list: false,
                        origin: AssertOrigin::EntryAssume,
                    },
                );
            }
        }
        if !self.terminated {
            self.terminate(Terminator::Goto(after_bb));
        }
        self.entry_assume_regions.push((region_entry, after_bb));
        self.switch_to(after_bb);
    }

    fn forall_expr_ready(&self, expr: &HirExpr, ctx: &ForallInstCtx<'_>) -> bool {
        if let Some((p_idx, field_tail)) = match_indexed_param_expr(expr, ctx) {
            return self.lookup_imm_read(p_idx, &field_tail, ctx).is_some();
        }
        match &expr.kind {
            HirExprKind::IntLit(_) | HirExprKind::BoolLit(_) | HirExprKind::Const(_) => true,
            HirExprKind::Local(lid) => {
                *lid == ctx.af.pred.loop_var || param_index_of(ctx.callee_hir, *lid).is_some()
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => param_of_expr(object, ctx.callee_hir).is_some(),
            HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::Convert { expr: inner, .. }
            | HirExprKind::DistinctCast(inner)
            | HirExprKind::Unary { expr: inner, .. } => self.forall_expr_ready(inner, ctx),
            HirExprKind::Binary { lhs, rhs, .. } => {
                self.forall_expr_ready(lhs, ctx) && self.forall_expr_ready(rhs, ctx)
            }
            _ => false,
        }
    }

    fn lower_forall_expr(&mut self, expr: &HirExpr, ctx: &ForallInstCtx<'_>) -> Option<Operand> {
        if let Some((p_idx, field_tail)) = match_indexed_param_expr(expr, ctx) {
            let val_local = self.lookup_imm_read(p_idx, &field_tail, ctx)?;
            let ty = self.locals[val_local.0].ty.clone();
            return Some(Operand::Copy(Place::local(val_local, ty)));
        }
        match &expr.kind {
            HirExprKind::IntLit(lit) => {
                let v = lit.as_val()?;
                let k = self.lower_ty(&expr.ty).as_int().unwrap_or(IntKind::Int);
                Some(Operand::ConstInt(v, k))
            }
            HirExprKind::BoolLit(b) => Some(Operand::ConstBool(*b)),
            HirExprKind::Const(cid) => Some(Operand::ConstRef(*cid)),
            HirExprKind::Local(lid) => {
                if *lid == ctx.af.pred.loop_var {
                    let ty = self.locals[ctx.idx_local.0].ty.clone();
                    return Some(Operand::Copy(Place::local(ctx.idx_local, ty)));
                }
                let p_idx = param_index_of(ctx.callee_hir, *lid)?;
                match ctx.af.args.get(p_idx)? {
                    ForallArg::Place(p) => Some(Operand::Copy(p.clone())),
                    ForallArg::ConstInt(v, k) => Some(Operand::ConstInt(*v, *k)),
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => self.lower_forall_len(object, ctx),
            HirExprKind::Widen {
                expr: inner,
                from,
                to,
            } => {
                let operand = self.lower_forall_expr(inner, ctx)?;
                Some(self.emit_forall_temp(
                    MirType::Int(*to),
                    Rvalue::Widen {
                        operand,
                        from: *from,
                        to: *to,
                    },
                ))
            }
            HirExprKind::Convert {
                expr: inner,
                from,
                to,
                ..
            } => {
                let operand = self.lower_forall_expr(inner, ctx)?;
                Some(self.emit_forall_temp(
                    MirType::Int(*to),
                    Rvalue::Convert {
                        operand,
                        from: *from,
                        to: *to,
                    },
                ))
            }
            HirExprKind::DistinctCast(inner) => self.lower_forall_expr(inner, ctx),
            HirExprKind::Unary { op, expr: inner } => {
                let operand = self.lower_forall_expr(inner, ctx)?;
                let ty = self.lower_ty(&expr.ty);
                Some(self.emit_forall_temp(
                    ty.clone(),
                    Rvalue::Unary {
                        op: *op,
                        operand,
                        ty,
                    },
                ))
            }
            HirExprKind::Binary { op, lhs, rhs } => {
                let lhs_op = self.lower_forall_expr(lhs, ctx)?;
                let rhs_op = self.lower_forall_expr(rhs, ctx)?;
                let operand_ty = self.lower_ty(&lhs.ty);
                let result_ty = self.lower_ty(&expr.ty);
                Some(self.emit_forall_temp(
                    result_ty.clone(),
                    Rvalue::Binary {
                        op: *op,
                        lhs: lhs_op,
                        rhs: rhs_op,
                        operand_ty,
                        result_ty,
                    },
                ))
            }
            _ => None,
        }
    }

    fn emit_forall_temp(&mut self, ty: MirType, rv: Rvalue) -> Operand {
        let tmp = self.alloc_temp(ty.clone());
        self.emit_assign(Place::local(tmp, ty.clone()), rv);
        Operand::Copy(Place::local(tmp, ty))
    }

    fn lower_forall_len(&mut self, object: &HirExpr, ctx: &ForallInstCtx<'_>) -> Option<Operand> {
        let p_idx = param_of_expr(object, ctx.callee_hir)?;
        let ForallArg::Place(place) = ctx.af.args.get(p_idx)? else {
            return None;
        };
        let container = match &place.ty {
            MirType::Array { len, .. } => LenContainer::FixedArray(*len),
            MirType::View { .. } => LenContainer::View,
            MirType::List { .. } => LenContainer::List,
            MirType::String => LenContainer::String,
            _ => return None,
        };
        let tmp = self.alloc_temp(MirType::Int(IntKind::Int));
        self.emit_assign(
            Place::local(tmp, MirType::Int(IntKind::Int)),
            Rvalue::Len {
                place: place.clone(),
                container,
            },
        );
        Some(Operand::Copy(Place::local(tmp, MirType::Int(IntKind::Int))))
    }

    fn lookup_imm_read(
        &self,
        p_idx: usize,
        field_tail: &[usize],
        ctx: &ForallInstCtx<'_>,
    ) -> Option<MirLocalId> {
        let ForallArg::Place(target_container) = ctx.af.args.get(p_idx)? else {
            return None;
        };
        self.imm_index_reads
            .iter()
            .rev()
            .find(|r| {
                &r.container == target_container
                    && r.index_local == ctx.idx_local
                    && r.field_tail == field_tail
            })
            .map(|r| r.val_local)
    }
}

fn find_single_local_index(projs: &[Projection]) -> Option<(usize, MirLocalId)> {
    let mut found = None;
    for (i, proj) in projs.iter().enumerate() {
        if let Projection::Index { index, .. } = proj {
            if found.is_some() {
                return None;
            }
            let (Operand::Copy(p) | Operand::Move(p)) = index else {
                return None;
            };
            if !p.projections.is_empty() {
                return None;
            }
            let PlaceBase::Local(lid) = p.base else {
                return None;
            };
            found = Some((i, lid));
        } else if matches!(proj, Projection::RefDeref { .. }) {
            return None;
        }
    }
    found
}

fn container_type_at(
    builder: &FnBuilder<'_, '_>,
    base: PlaceBase,
    prefix: &[Projection],
) -> MirType {
    if let Some(last) = prefix.last() {
        match last {
            Projection::Field { field_ty, .. } => field_ty.clone(),
            Projection::Index { elem_ty, .. } => elem_ty.clone(),
            Projection::RefDeref { inner_ty } | Projection::PtrDeref { inner_ty } => {
                inner_ty.clone()
            }
        }
    } else {
        match base {
            PlaceBase::Local(id) => builder.locals[id.0].ty.clone(),
            PlaceBase::Deref(id) => match &builder.locals[id.0].ty {
                MirType::Ptr(inner) => (**inner).clone(),
                other => other.clone(),
            },
            PlaceBase::Global(_) => MirType::Void,
        }
    }
}

fn param_index_of(callee: &HirFn, lid: LocalId) -> Option<usize> {
    callee.params.iter().position(|p| p.local_id == lid)
}

fn param_of_expr(expr: &HirExpr, callee: &HirFn) -> Option<usize> {
    match &expr.kind {
        HirExprKind::Local(lid) => param_index_of(callee, *lid),
        HirExprKind::ArrayToView(inner) | HirExprKind::ListToView(inner) => {
            param_of_expr(inner, callee)
        }
        _ => None,
    }
}

/// Matches `param[loop_var](.field)*` and returns `(param_idx, field_tail)`.
fn match_indexed_param_expr(
    expr: &HirExpr,
    ctx: &ForallInstCtx<'_>,
) -> Option<(usize, Vec<usize>)> {
    let mut fields_rev = Vec::new();
    let mut cur = expr;
    while let HirExprKind::Field {
        object,
        field: HirField::StructField(f_idx),
    } = &cur.kind
    {
        fields_rev.push(*f_idx);
        cur = object;
    }
    let HirExprKind::Index { object, index } = &cur.kind else {
        return None;
    };
    let HirExprKind::Local(idx_lid) = index.kind else {
        return None;
    };
    if idx_lid != ctx.af.pred.loop_var {
        return None;
    }
    let p_idx = param_of_expr(object, ctx.callee_hir)?;
    fields_rev.reverse();
    Some((p_idx, fields_rev))
}
