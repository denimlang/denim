//! Termination check lowering for `for cond` / `for {}` under `[checks] unproved = "error"`.
//!
//! In default mode (`check_termination == false`) this module emits nothing so `for {}` event loops
//! never trap. Under `unproved = "error"`, every `for cond` / `for {}` loop gets ordinary linear
//! back-edge checks (`m_saved >= 0 && m_next < m_saved`, or the lexicographic pair disjunction),
//! evaluated on every back-edge including early `continue` and every falling-through arm of a
//! trailing `if`/`switch` before joining. Synthetic locals are marked `is_ghost = true,
//! is_temp = true, decl_line = 0` so `denim-lower/src/ghosts.rs` erases them completely once
//! `denim-certify` verifies the checks.

use std::collections::HashSet;

use denim_sema::hir::{
    HirBlock, HirExpr, HirExprKind, HirField, HirFn, HirIfBranch, HirMethod, HirStmt, HirStmtKind,
};
use denim_sema::hir_walk::{HirNode, walk_block_nodes, walk_expr_nodes};
use denim_sema::{AssignOp, BinaryOp, IntKind, LocalId, ParamMode, Span};

use crate::ir::{
    AssertOrigin, CheckFact, CheckKind, LenContainer, MirLocalId, MirPrintPart, MirType, Operand,
    Place, PlaceBase, Projection, Rvalue, Terminator,
};

use super::FnBuilder;
use super::places::expr_may_mutate;

#[derive(Clone, PartialEq, Eq)]
pub(super) enum TermExpr {
    Place(Place),
    Len {
        place: Place,
        container: LenContainer,
    },
    Const(i128, IntKind),
    Add(Box<TermExpr>, Box<TermExpr>, MirType),
    Sub(Box<TermExpr>, Box<TermExpr>, MirType),
    MulConst(Box<TermExpr>, i128, MirType),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum TermDir {
    /// Bounded below by 0 and strictly decreasing: `m_saved >= 0 && m_next < m_saved`.
    Decreasing,
    /// Bounded above by loop-invariant `bound` and strictly increasing: `m_saved <= bound && m_next > m_saved`.
    Increasing { bound: TermExpr },
}

#[derive(Clone)]
pub(super) struct TermComponent {
    pub(super) expr: TermExpr,
    pub(super) dir: TermDir,
    pub(super) saved_local: MirLocalId,
    pub(super) ty: MirType,
    pub(super) name: String,
}

#[derive(Clone)]
pub(super) enum LoopTermKind {
    Single(Box<TermComponent>),
    Pair(Box<TermComponent>, Box<TermComponent>),
    Missing,
}

#[derive(Clone)]
pub(super) struct LoopTermPlan {
    pub(super) kind: LoopTermKind,
    pub(super) capture_before_cond: bool,
    pub(super) loop_span: Span,
    pub(super) loop_line: u32,
}

#[derive(Default)]
struct VarActivity {
    has_dec: bool,
    has_inc: bool,
    has_reset: bool,
}

struct LoopActivity {
    mutated_roots: HashSet<MirLocalId>,
    mutated_places: Vec<Place>,
    mutated_globals: bool,
    places: Vec<(Place, VarActivity)>,
}

impl LoopActivity {
    fn get_place(&self, place: &Place) -> Option<&VarActivity> {
        self.places
            .iter()
            .find_map(|(p, a)| (p == place).then_some(a))
    }

    fn entry_mut(&mut self, place: &Place) -> &mut VarActivity {
        if let Some(idx) = self.places.iter().position(|(p, _)| p == place) {
            return &mut self.places[idx].1;
        }
        self.places.push((place.clone(), VarActivity::default()));
        &mut self.places.last_mut().unwrap().1
    }
}

struct RawCandidate {
    expr: TermExpr,
    dir: TermDir,
    ty: MirType,
    name: String,
    from_cond: bool,
    from_or: bool,
}

impl TermExpr {
    fn is_mutated(&self, act: &LoopActivity) -> bool {
        match self {
            Self::Place(p) | Self::Len { place: p, .. } => {
                let root_mut = match p.base {
                    PlaceBase::Local(id) | PlaceBase::Deref(id) => act.mutated_roots.contains(&id),
                    PlaceBase::Global(_) => act.mutated_globals,
                };
                root_mut
                    || act
                        .mutated_places
                        .iter()
                        .any(|mp| places_may_overlap(p, mp))
            }
            Self::Const(..) => false,
            Self::Add(a, b, _) | Self::Sub(a, b, _) => a.is_mutated(act) || b.is_mutated(act),
            Self::MulConst(a, _, _) => a.is_mutated(act),
        }
    }

    fn as_place(&self) -> Option<&Place> {
        match self {
            Self::Place(p) => Some(p),
            _ => None,
        }
    }

    fn ty(&self) -> MirType {
        match self {
            Self::Place(p) => p.ty.clone(),
            Self::Len { .. } => MirType::Int(IntKind::Int),
            Self::Const(_, k) => MirType::Int(*k),
            Self::Add(_, _, ty) | Self::Sub(_, _, ty) | Self::MulConst(_, _, ty) => ty.clone(),
        }
    }
}

impl FnBuilder<'_, '_> {
    pub(super) fn should_check_termination(&self) -> bool {
        self.check_termination && (!self.is_std || self.check_std_termination)
    }

    pub(super) fn alloc_term_ghost(
        &mut self,
        ty: MirType,
        source_expr: Option<String>,
    ) -> MirLocalId {
        let n = self.temp_counter;
        self.temp_counter += 1;
        let id = self.alloc_local_full(
            format!("_tm{n}"),
            ty,
            false,
            true,
            false,
            ParamMode::Read,
            false,
            source_expr,
            Span::new(0, 0),
        );
        self.locals[id.0].is_ghost = true;
        self.locals[id.0].decl_line = 0;
        self.locals[id.0].decl_depth = self.current_scope_depth().saturating_add(1);
        id
    }

    pub(super) fn plan_loop_termination(
        &mut self,
        cond_expr: Option<&HirExpr>,
        body: &HirBlock,
        loop_span: Span,
        hir_fn: &HirFn,
    ) -> LoopTermPlan {
        let loop_line = self.line_index.line_of(loop_span.start);
        let capture_before_cond = cond_expr.is_some_and(expr_may_mutate);
        let act = self.collect_loop_activity(cond_expr, body, hir_fn);

        if let Some(comp) = self.find_explicit_saved_measure(body, &act, hir_fn) {
            return LoopTermPlan {
                kind: LoopTermKind::Single(Box::new(comp)),
                capture_before_cond,
                loop_span,
                loop_line,
            };
        }

        let mut cands = Vec::new();
        if let Some(cond) = cond_expr {
            self.collect_cond_candidates(cond, false, &act, hir_fn, &mut cands);
        }
        self.collect_body_step_candidates(body, &act, hir_fn, &mut cands);
        let kind = self.select_term_kind(cands, &act);
        LoopTermPlan {
            kind,
            capture_before_cond,
            loop_span,
            loop_line,
        }
    }

    pub(super) fn capture_loop_term_saved(&mut self, plan: &LoopTermPlan) {
        let prev_line = self.current_line;
        let prev_span = self.current_span;
        self.current_line = plan.loop_line;
        self.current_span = plan.loop_span;
        match &plan.kind {
            LoopTermKind::Single(c) => {
                let _ = self.eval_term_expr(&c.expr, Some(c.saved_local), plan.loop_span);
            }
            LoopTermKind::Pair(c1, c2) => {
                let _ = self.eval_term_expr(&c1.expr, Some(c1.saved_local), plan.loop_span);
                let _ = self.eval_term_expr(&c2.expr, Some(c2.saved_local), plan.loop_span);
            }
            LoopTermKind::Missing => {}
        }
        self.current_line = prev_line;
        self.current_span = prev_span;
    }

    pub(super) fn emit_loop_term_check(&mut self, plan: &LoopTermPlan) {
        if self.terminated {
            return;
        }
        let prev_line = self.current_line;
        let prev_span = self.current_span;
        self.current_line = plan.loop_line;
        self.current_span = plan.loop_span;
        match &plan.kind {
            LoopTermKind::Single(c) => self.emit_single_term_checks(c, plan.loop_span),
            LoopTermKind::Pair(c1, c2) => self.emit_pair_term_check(c1, c2, plan.loop_span),
            LoopTermKind::Missing => {
                let f_id = self.alloc_term_ghost(MirType::Bool, Some("loop termination".into()));
                self.emit_assign(
                    Place::local(f_id, MirType::Bool),
                    Rvalue::Use(Operand::ConstBool(false)),
                );
                self.emit_term_assert(
                    Operand::Copy(Place::local(f_id, MirType::Bool)),
                    "loop may not end: no measure found that gets smaller on every pass",
                    plan.loop_span,
                );
            }
        }
        self.current_line = prev_line;
        self.current_span = prev_span;
    }

    pub(super) fn emit_loop_back_edge(&mut self, hir_fn: &HirFn) {
        let Some(targets) = self.loop_stack.last().cloned() else {
            return;
        };
        let cleanups = self.collect_cleanups_from(targets.defer_scope_depth);
        self.run_scope_cleanups(&cleanups, hir_fn);
        if !self.terminated {
            if let Some(ref plan) = targets.term_plan {
                self.emit_loop_term_check(plan);
            }
            if !self.terminated {
                self.terminate(Terminator::Goto(targets.continue_bb));
            }
        }
    }

    /// Lowers a block in loop-tail position so a trailing `if`/`switch` emits the termination check
    /// on each falling-through arm before any join (identical to `continue`).
    pub(super) fn lower_loop_tail_block(&mut self, block: &HirBlock, hir_fn: &HirFn) {
        self.defer_scopes.push(super::DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        let last_idx = block.stmts.len().saturating_sub(1);
        for (idx, stmt) in block.stmts.iter().enumerate() {
            if self.terminated {
                break;
            }
            if idx == last_idx && is_tail_branch_stmt(stmt) {
                self.lower_loop_tail_stmt(stmt, hir_fn);
            } else {
                self.lower_stmt(stmt, hir_fn);
            }
        }
        self.pop_and_run_scope(hir_fn);
    }

    pub(super) fn lower_loop_tail_stmt(&mut self, stmt: &HirStmt, hir_fn: &HirFn) {
        self.current_line = self.line_index.line_of(stmt.span.start);
        self.current_span = stmt.span;
        match &stmt.kind {
            HirStmtKind::If {
                branches,
                else_block,
            } if branches.iter().all(|b| b.binding.is_none()) => {
                self.lower_tail_if_stmt(branches, else_block.as_ref(), hir_fn);
            }
            HirStmtKind::Switch(sw) => self.lower_switch_tail(sw, hir_fn),
            _ => self.lower_stmt(stmt, hir_fn),
        }
    }

    fn lower_tail_if_stmt(
        &mut self,
        branches: &[HirIfBranch],
        else_block: Option<&HirBlock>,
        hir_fn: &HirFn,
    ) {
        let mut merged_dirty = std::collections::HashMap::new();
        let saved_reads = self.imm_index_reads.len();
        for br in branches {
            self.current_line = self.line_index.line_of(br.cond.span.start);
            let then_bb = self.new_block();
            let next_bb = self.new_block();
            let out = self.lower_cond_branch(&br.cond, then_bb, next_bb, hir_fn);

            if out.reaches_true {
                self.switch_to(then_bb);
                self.dirty_structs = out.true_dirty;
                let branch_reads = self.imm_index_reads.len();
                let prev_arm = self.term_arm_span.replace(br.cond.span);
                self.lower_loop_tail_block(&br.body, hir_fn);
                self.imm_index_reads.truncate(branch_reads);
                if !self.terminated {
                    Self::merge_dirty_structs(&mut merged_dirty, &self.dirty_structs);
                    self.emit_loop_back_edge(hir_fn);
                }
                self.term_arm_span = prev_arm;
            }

            if out.reaches_false {
                self.switch_to(next_bb);
                self.dirty_structs = out.false_dirty;
            } else {
                self.terminated = true;
                break;
            }
        }

        if !self.terminated {
            let prev_arm = else_block.map(|eb| self.term_arm_span.replace(eb.span));
            if let Some(eb) = else_block {
                let branch_reads = self.imm_index_reads.len();
                self.lower_loop_tail_block(eb, hir_fn);
                self.imm_index_reads.truncate(branch_reads);
            }
            if !self.terminated {
                Self::merge_dirty_structs(&mut merged_dirty, &self.dirty_structs);
                self.emit_loop_back_edge(hir_fn);
            }
            if let Some(prev) = prev_arm {
                self.term_arm_span = prev;
            }
        }

        self.imm_index_reads.truncate(saved_reads);
        Self::merge_dirty_structs(&mut self.dirty_structs, &merged_dirty);
        self.terminated = true;
    }

    fn emit_single_term_checks(&mut self, comp: &TermComponent, span: Span) {
        let next_id = self.alloc_term_ghost(comp.ty.clone(), Some(comp.name.clone()));
        let next_op = self.eval_term_expr(&comp.expr, Some(next_id), span);
        let bnd_op = self.emit_comp_bounded(comp, span);
        let bnd_msg = match &comp.dir {
            TermDir::Decreasing => {
                format!("loop may not end: `{}` could go below 0", comp.name)
            }
            TermDir::Increasing { .. } => {
                format!("loop may not end: `{}` has no upper bound", comp.name)
            }
        };
        self.emit_term_assert(bnd_op, &bnd_msg, span);

        let strict_op = self.emit_comp_strict(comp, next_op);
        let strict_msg = match &comp.dir {
            TermDir::Decreasing => format!(
                "loop may not end: `{}` does not get smaller on every pass",
                comp.name
            ),
            TermDir::Increasing { .. } => format!(
                "loop may not end: `{}` does not get larger on every pass",
                comp.name
            ),
        };
        self.emit_term_assert(strict_op, &strict_msg, span);
    }

    fn emit_pair_term_check(&mut self, c1: &TermComponent, c2: &TermComponent, span: Span) {
        let m1_next_id = self.alloc_term_ghost(c1.ty.clone(), Some(c1.name.clone()));
        let m1_next = self.eval_term_expr(&c1.expr, Some(m1_next_id), span);
        let m2_next_id = self.alloc_term_ghost(c2.ty.clone(), Some(c2.name.clone()));
        let m2_next = self.eval_term_expr(&c2.expr, Some(m2_next_id), span);

        let m1_strict = self.emit_comp_strict(c1, m1_next.clone());
        let m1_bnd = self.emit_comp_bounded(c1, span);
        let arm1 = self.emit_ghost_bool_bin(BinaryOp::And, m1_strict, m1_bnd.clone(), None);

        let m1_eq = self.emit_ghost_cmp(
            BinaryOp::Eq,
            m1_next,
            Operand::Copy(Place::local(c1.saved_local, c1.ty.clone())),
            &c1.ty,
            None,
        );
        let m2_strict = self.emit_comp_strict(c2, m2_next);
        let m2_bnd = self.emit_comp_bounded(c2, span);

        let a2_l = self.emit_ghost_bool_bin(BinaryOp::And, m1_eq, m1_bnd, None);
        let a2_r = self.emit_ghost_bool_bin(BinaryOp::And, m2_strict, m2_bnd, None);
        let arm2 = self.emit_ghost_bool_bin(BinaryOp::And, a2_l, a2_r, None);
        let ok = self.emit_ghost_bool_bin(
            BinaryOp::Or,
            arm1,
            arm2,
            Some(format!("termination pair ({}, {})", c1.name, c2.name)),
        );
        self.emit_term_assert(
            ok,
            &format!(
                "loop may not end: `({}, {})` does not get smaller on every pass",
                c1.name, c2.name
            ),
            span,
        );
    }

    fn emit_comp_bounded(&mut self, comp: &TermComponent, span: Span) -> Operand {
        let saved = Operand::Copy(Place::local(comp.saved_local, comp.ty.clone()));
        match &comp.dir {
            TermDir::Decreasing => {
                let kind = comp.ty.as_int().unwrap_or(IntKind::Int);
                self.emit_ghost_cmp(
                    BinaryOp::GtEq,
                    saved,
                    Operand::ConstInt(0, kind),
                    &comp.ty,
                    Some(format!("{} >= 0", comp.name)),
                )
            }
            TermDir::Increasing { bound } => {
                let b_op = self.eval_term_expr(bound, None, span);
                self.emit_ghost_cmp(
                    BinaryOp::LtEq,
                    saved,
                    b_op,
                    &comp.ty,
                    Some(format!("{} <= bound", comp.name)),
                )
            }
        }
    }

    fn emit_comp_strict(&mut self, comp: &TermComponent, next_op: Operand) -> Operand {
        let saved = Operand::Copy(Place::local(comp.saved_local, comp.ty.clone()));
        let (op, sym) = match &comp.dir {
            TermDir::Decreasing => (BinaryOp::Lt, "<"),
            TermDir::Increasing { .. } => (BinaryOp::Gt, ">"),
        };
        self.emit_ghost_cmp(
            op,
            next_op,
            saved,
            &comp.ty,
            Some(format!("{}_next {sym} {}_saved", comp.name, comp.name)),
        )
    }

    fn emit_ghost_cmp(
        &mut self,
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        operand_ty: &MirType,
        name: Option<String>,
    ) -> Operand {
        let id = self.alloc_term_ghost(MirType::Bool, name);
        self.emit_assign(
            Place::local(id, MirType::Bool),
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty: operand_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        Operand::Copy(Place::local(id, MirType::Bool))
    }

    fn emit_ghost_bool_bin(
        &mut self,
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        name: Option<String>,
    ) -> Operand {
        let id = self.alloc_term_ghost(MirType::Bool, name);
        self.emit_assign(
            Place::local(id, MirType::Bool),
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty: MirType::Bool,
                result_ty: MirType::Bool,
            },
        );
        Operand::Copy(Place::local(id, MirType::Bool))
    }

    fn emit_term_assert(&mut self, cond: Operand, msg: &str, span: Span) {
        self.emit_check(
            CheckKind::Assert,
            span,
            CheckFact::Assert {
                cond,
                message: vec![MirPrintPart::Literal(msg.to_string())],
                is_test: false,
                origin: AssertOrigin::LoopTermination {
                    arm_span: self.term_arm_span,
                },
                walks_list: false,
            },
        );
    }

    fn eval_term_expr(&mut self, expr: &TermExpr, dest: Option<MirLocalId>, span: Span) -> Operand {
        match expr {
            TermExpr::Const(v, k) => {
                let op = Operand::ConstInt(*v, *k);
                if let Some(d) = dest {
                    self.emit_assign(Place::local(d, MirType::Int(*k)), Rvalue::Use(op));
                    Operand::Copy(Place::local(d, MirType::Int(*k)))
                } else {
                    op
                }
            }
            TermExpr::Place(p) => {
                let op = Operand::Copy(p.clone());
                if let Some(d) = dest {
                    self.emit_assign(Place::local(d, p.ty.clone()), Rvalue::Use(op));
                    Operand::Copy(Place::local(d, p.ty.clone()))
                } else {
                    op
                }
            }
            TermExpr::Len { place, container } => {
                let int_ty = MirType::Int(IntKind::Int);
                let d = dest.unwrap_or_else(|| self.alloc_term_ghost(int_ty.clone(), None));
                self.emit_assign(
                    Place::local(d, int_ty.clone()),
                    Rvalue::Len {
                        place: place.clone(),
                        container: *container,
                    },
                );
                Operand::Copy(Place::local(d, int_ty))
            }
            TermExpr::Add(a, b, ty) => {
                let la = self.eval_term_expr(a, None, span);
                let rb = self.eval_term_expr(b, None, span);
                let d = dest.unwrap_or_else(|| self.alloc_term_ghost(ty.clone(), None));
                self.emit_checked_binary(
                    Place::local(d, ty.clone()),
                    BinaryOp::Add,
                    la,
                    rb,
                    ty.clone(),
                    span,
                );
                Operand::Copy(Place::local(d, ty.clone()))
            }
            TermExpr::Sub(a, b, ty) => {
                let la = self.eval_term_expr(a, None, span);
                let rb = self.eval_term_expr(b, None, span);
                let d = dest.unwrap_or_else(|| self.alloc_term_ghost(ty.clone(), None));
                self.emit_checked_binary(
                    Place::local(d, ty.clone()),
                    BinaryOp::Sub,
                    la,
                    rb,
                    ty.clone(),
                    span,
                );
                Operand::Copy(Place::local(d, ty.clone()))
            }
            TermExpr::MulConst(a, k, ty) => {
                let la = self.eval_term_expr(a, None, span);
                let kind = ty.as_int().unwrap_or(IntKind::Int);
                let d = dest.unwrap_or_else(|| self.alloc_term_ghost(ty.clone(), None));
                self.emit_checked_binary(
                    Place::local(d, ty.clone()),
                    BinaryOp::Mul,
                    la,
                    Operand::ConstInt(*k, kind),
                    ty.clone(),
                    span,
                );
                Operand::Copy(Place::local(d, ty.clone()))
            }
        }
    }

    fn collect_loop_activity(
        &self,
        cond_expr: Option<&HirExpr>,
        body: &HirBlock,
        hir_fn: &HirFn,
    ) -> LoopActivity {
        let mut act = LoopActivity {
            mutated_roots: HashSet::new(),
            mutated_places: Vec::new(),
            mutated_globals: false,
            places: Vec::new(),
        };
        let mut visit_node = |node: HirNode<'_>| match node {
            HirNode::Stmt(stmt) => self.record_stmt_activity(stmt, hir_fn, &mut act),
            HirNode::Expr(expr) => self.record_expr_activity(expr, hir_fn, &mut act),
        };
        if let Some(cond) = cond_expr {
            walk_expr_nodes(cond, &mut visit_node);
        }
        walk_block_nodes(body, &mut visit_node);
        act
    }

    fn record_stmt_activity(&self, stmt: &HirStmt, hir_fn: &HirFn, act: &mut LoopActivity) {
        match &stmt.kind {
            HirStmtKind::Assign { target, op, value } => {
                self.mark_expr_root_mutated(target, hir_fn, act);
                if let Some(place) = self.try_resolve_pure_place(target, hir_fn)
                    && place.ty.as_int().is_some_and(|k| !k.is_wrapping())
                {
                    let entry = act.entry_mut(&place);
                    match op {
                        AssignOp::SubAssign => {
                            if expr_const_int(value, self.hir_mod).is_some_and(|c| c < 0) {
                                entry.has_inc = true;
                            } else {
                                entry.has_dec = true;
                            }
                        }
                        AssignOp::AddAssign => {
                            if expr_const_int(value, self.hir_mod).is_some_and(|c| c < 0) {
                                entry.has_dec = true;
                            } else {
                                entry.has_inc = true;
                            }
                        }
                        AssignOp::Assign => {
                            if let Some(step) = self.classify_self_step(&place, value, hir_fn) {
                                if step < 0 {
                                    entry.has_dec = true;
                                } else if step > 0 {
                                    entry.has_inc = true;
                                } else {
                                    entry.has_reset = true;
                                }
                            } else {
                                entry.has_reset = true;
                            }
                        }
                        _ => entry.has_reset = true,
                    }
                }
            }
            HirStmtKind::With {
                mutable: true,
                value,
                ..
            } => self.mark_expr_root_mutated(value, hir_fn, act),
            HirStmtKind::For {
                kind:
                    denim_sema::hir::HirForKind::ForEach {
                        mutable: true,
                        iter,
                        ..
                    },
                ..
            } => self.mark_expr_root_mutated(iter, hir_fn, act),
            _ => {}
        }
    }

    fn record_expr_activity(&self, expr: &HirExpr, hir_fn: &HirFn, act: &mut LoopActivity) {
        match &expr.kind {
            HirExprKind::Call { args, .. } | HirExprKind::CallIndirect { args, .. } => {
                for arg in args {
                    if arg.mutable {
                        self.mark_expr_root_mutated(&arg.value, hir_fn, act);
                        if let Some(p) = self.try_resolve_pure_place(&arg.value, hir_fn)
                            && p.ty.as_int().is_some_and(|k| !k.is_wrapping())
                        {
                            act.entry_mut(&p).has_reset = true;
                        }
                    }
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                let recv_mut = match method {
                    HirMethod::User(fid) => {
                        self.fn_sigs.receiver_mut.get(fid).copied().unwrap_or(false)
                    }
                    HirMethod::ListPush
                    | HirMethod::ListTryPush
                    | HirMethod::ListInsert
                    | HirMethod::ListTryInsert
                    | HirMethod::ListAppend
                    | HirMethod::ListTryAppend
                    | HirMethod::ListPop
                    | HirMethod::Take
                    | HirMethod::MemReplace
                    | HirMethod::ListClear
                    | HirMethod::ListTruncate
                    | HirMethod::ListReserve
                    | HirMethod::ListTryReserve
                    | HirMethod::ListSwap
                    | HirMethod::Sort
                    | HirMethod::SortBy
                    | HirMethod::TrySort
                    | HirMethod::TrySortBy
                    | HirMethod::SortUnstable
                    | HirMethod::SortUnstableBy => true,
                    _ => false,
                };
                if recv_mut {
                    self.mark_expr_root_mutated(receiver, hir_fn, act);
                }
                for arg in args {
                    if arg.mutable {
                        self.mark_expr_root_mutated(&arg.value, hir_fn, act);
                        if let Some(p) = self.try_resolve_pure_place(&arg.value, hir_fn)
                            && p.ty.as_int().is_some_and(|k| !k.is_wrapping())
                        {
                            act.entry_mut(&p).has_reset = true;
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn mark_expr_root_mutated(&self, expr: &HirExpr, hir_fn: &HirFn, act: &mut LoopActivity) {
        if let Some(place) = self.try_resolve_pure_place(expr, hir_fn)
            && !place.projections.is_empty()
        {
            if !act.mutated_places.contains(&place) {
                act.mutated_places.push(place);
            }
            return;
        }
        let mut cur = expr;
        loop {
            match &cur.kind {
                HirExprKind::Local(lid) => {
                    if let Some(&(mir_id, _)) = self.hir_local_map.get(lid) {
                        act.mutated_roots.insert(mir_id);
                    }
                    return;
                }
                HirExprKind::SelfRef => {
                    if let Some((mir_id, _, _)) = self.self_local {
                        act.mutated_roots.insert(mir_id);
                    }
                    return;
                }
                HirExprKind::Global(_) => {
                    act.mutated_globals = true;
                    return;
                }
                HirExprKind::Field { object, .. }
                | HirExprKind::Index { object, .. }
                | HirExprKind::Slice { object, .. }
                | HirExprKind::RefDeref(object)
                | HirExprKind::DistinctCast(object) => cur = object,
                _ => {
                    let _ = hir_fn;
                    return;
                }
            }
        }
    }

    fn classify_self_step(&self, place: &Place, value: &HirExpr, hir_fn: &HirFn) -> Option<i128> {
        let HirExprKind::Binary { op, lhs, rhs } = &value.kind else {
            return None;
        };
        let lhs_same = self
            .try_resolve_pure_place(lhs, hir_fn)
            .is_some_and(|p| p == *place);
        let rhs_const = expr_const_int(rhs, self.hir_mod);
        if lhs_same && let Some(c) = rhs_const {
            return match op {
                BinaryOp::Add => Some(c),
                BinaryOp::Sub => c.checked_neg(),
                _ => None,
            };
        }
        let rhs_same = self
            .try_resolve_pure_place(rhs, hir_fn)
            .is_some_and(|p| p == *place);
        let lhs_const = expr_const_int(lhs, self.hir_mod);
        if rhs_same
            && *op == BinaryOp::Add
            && let Some(c) = lhs_const
        {
            return Some(c);
        }
        None
    }

    fn find_explicit_saved_measure(
        &mut self,
        body: &HirBlock,
        act: &LoopActivity,
        hir_fn: &HirFn,
    ) -> Option<TermComponent> {
        let mut idx = 0;
        while idx < body.stmts.len() && matches!(body.stmts[idx].kind, HirStmtKind::Assert { .. }) {
            idx += 1;
        }
        let stmt = body.stmts.get(idx)?;
        let HirStmtKind::LocalDecl {
            local,
            mutable: false,
            value,
        } = &stmt.kind
        else {
            return None;
        };
        let term = self.try_lower_term_expr(value, hir_fn)?;
        if !term.is_mutated(act) {
            return None;
        }
        if !body_has_decreasing_assert_against(&body.stmts[idx + 1..], *local) {
            return None;
        }
        let ty = term.ty();
        let name = self
            .source_expr_for_span(value.span)
            .unwrap_or_else(|| hir_fn.locals[local.0].name.clone());
        let saved_local = self.alloc_term_ghost(ty.clone(), Some(format!("{name}_saved")));
        Some(TermComponent {
            expr: term,
            dir: TermDir::Decreasing,
            saved_local,
            ty,
            name,
        })
    }

    fn collect_cond_candidates(
        &self,
        cond: &HirExpr,
        in_or: bool,
        act: &LoopActivity,
        hir_fn: &HirFn,
        out: &mut Vec<RawCandidate>,
    ) {
        let HirExprKind::Binary { op, lhs, rhs } = &cond.kind else {
            return;
        };
        match op {
            BinaryOp::And => {
                self.collect_cond_candidates(lhs, in_or, act, hir_fn, out);
                self.collect_cond_candidates(rhs, in_or, act, hir_fn, out);
            }
            BinaryOp::Or => {
                self.collect_cond_candidates(lhs, true, act, hir_fn, out);
                self.collect_cond_candidates(rhs, true, act, hir_fn, out);
            }
            BinaryOp::Gt | BinaryOp::GtEq | BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::NotEq => {
                self.extract_cmp_candidate(*op, lhs, rhs, in_or, act, hir_fn, out);
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_cmp_candidate(
        &self,
        op: BinaryOp,
        lhs: &HirExpr,
        rhs: &HirExpr,
        in_or: bool,
        act: &LoopActivity,
        hir_fn: &HirFn,
        out: &mut Vec<RawCandidate>,
    ) {
        let (Some(lt), Some(rt)) = (
            self.try_lower_term_expr(lhs, hir_fn),
            self.try_lower_term_expr(rhs, hir_fn),
        ) else {
            return;
        };
        if lt.ty() != rt.ty() {
            return;
        }
        let ty = lt.ty();
        let l_mut = lt.is_mutated(act);
        let r_mut = rt.is_mutated(act);
        let lname = self
            .source_expr_for_span(lhs.span)
            .unwrap_or_else(|| "m".into());
        let rname = self
            .source_expr_for_span(rhs.span)
            .unwrap_or_else(|| "m".into());

        match op {
            BinaryOp::Gt | BinaryOp::GtEq => {
                self.push_ordered_pair_cand(lt, lname, l_mut, rt, rname, r_mut, ty, in_or, out);
            }
            BinaryOp::Lt | BinaryOp::LtEq => {
                self.push_ordered_pair_cand(rt, rname, r_mut, lt, lname, l_mut, ty, in_or, out);
            }
            BinaryOp::NotEq => {
                if l_mut && !r_mut {
                    let is_zero = matches!(rt, TermExpr::Const(0, _));
                    let dec = is_zero
                        || lt
                            .as_place()
                            .and_then(|p| act.get_place(p))
                            .is_some_and(|a| a.has_dec && !a.has_inc);
                    let dir = if dec {
                        TermDir::Decreasing
                    } else {
                        TermDir::Increasing { bound: rt }
                    };
                    out.push(RawCandidate {
                        expr: lt,
                        dir,
                        ty,
                        name: lname,
                        from_cond: true,
                        from_or: in_or,
                    });
                } else if r_mut && !l_mut {
                    let is_zero = matches!(lt, TermExpr::Const(0, _));
                    let dec = is_zero
                        || rt
                            .as_place()
                            .and_then(|p| act.get_place(p))
                            .is_some_and(|a| a.has_dec && !a.has_inc);
                    let dir = if dec {
                        TermDir::Decreasing
                    } else {
                        TermDir::Increasing { bound: lt }
                    };
                    out.push(RawCandidate {
                        expr: rt,
                        dir,
                        ty,
                        name: rname,
                        from_cond: true,
                        from_or: in_or,
                    });
                }
            }
            _ => {}
        }
    }

    /// Handles `hi > lo` / `hi >= lo` (normalized so `hi` is the upper side and `lo` is the lower side).
    #[allow(clippy::too_many_arguments)]
    fn push_ordered_pair_cand(
        &self,
        hi: TermExpr,
        hi_name: String,
        hi_mut: bool,
        lo: TermExpr,
        lo_name: String,
        lo_mut: bool,
        ty: MirType,
        in_or: bool,
        out: &mut Vec<RawCandidate>,
    ) {
        match (hi_mut, lo_mut) {
            (true, false) => {
                let expr = if matches!(lo, TermExpr::Const(c, _) if c >= 0) {
                    hi
                } else {
                    TermExpr::Sub(Box::new(hi), Box::new(lo), ty.clone())
                };
                out.push(RawCandidate {
                    expr,
                    dir: TermDir::Decreasing,
                    ty,
                    name: hi_name,
                    from_cond: true,
                    from_or: in_or,
                });
            }
            (false, true) => {
                out.push(RawCandidate {
                    expr: lo,
                    dir: TermDir::Increasing { bound: hi },
                    ty,
                    name: lo_name,
                    from_cond: true,
                    from_or: in_or,
                });
            }
            (true, true) => {
                let name = format!("{hi_name} - {lo_name}");
                out.push(RawCandidate {
                    expr: TermExpr::Sub(Box::new(hi), Box::new(lo), ty.clone()),
                    dir: TermDir::Decreasing,
                    ty,
                    name,
                    from_cond: true,
                    from_or: in_or,
                });
            }
            (false, false) => {}
        }
    }

    fn collect_body_step_candidates(
        &self,
        body: &HirBlock,
        act: &LoopActivity,
        hir_fn: &HirFn,
        out: &mut Vec<RawCandidate>,
    ) {
        for (place, info) in &act.places {
            let expr = TermExpr::Place(place.clone());
            if out.iter().any(|c| c.expr == expr) {
                continue;
            }
            let name = self.place_source_name(place).unwrap_or_else(|| "m".into());
            if info.has_dec && !info.has_inc {
                out.push(RawCandidate {
                    expr,
                    dir: TermDir::Decreasing,
                    ty: place.ty.clone(),
                    name,
                    from_cond: false,
                    from_or: false,
                });
            } else if info.has_inc
                && !info.has_dec
                && let Some(bound) = self.find_body_upper_bound(body, place, act, hir_fn)
            {
                out.push(RawCandidate {
                    expr,
                    dir: TermDir::Increasing { bound },
                    ty: place.ty.clone(),
                    name,
                    from_cond: false,
                    from_or: false,
                });
            }
        }
    }

    fn find_body_upper_bound(
        &self,
        body: &HirBlock,
        place: &Place,
        act: &LoopActivity,
        hir_fn: &HirFn,
    ) -> Option<TermExpr> {
        let mut found: Option<TermExpr> = None;
        walk_block_nodes(body, &mut |node| {
            if found.is_some() {
                return;
            }
            let HirNode::Expr(expr) = node else {
                return;
            };
            let HirExprKind::Binary { op, lhs, rhs } = &expr.kind else {
                return;
            };
            if !matches!(
                op,
                BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq
            ) {
                return;
            }
            for (cand_var, cand_bnd) in [(lhs.as_ref(), rhs.as_ref()), (rhs.as_ref(), lhs.as_ref())]
            {
                let matches_place = self
                    .try_resolve_pure_place(cand_var, hir_fn)
                    .is_some_and(|p| p == *place)
                    || matches!(
                        &cand_var.kind,
                        HirExprKind::Binary {
                            op: BinaryOp::Add,
                            lhs: al,
                            rhs: ar,
                        } if self
                            .try_resolve_pure_place(al, hir_fn)
                            .is_some_and(|p| p == *place)
                            && expr_const_int(ar, self.hir_mod).is_some()
                    );
                if matches_place
                    && let Some(bt) = self.try_lower_term_expr(cand_bnd, hir_fn)
                    && bt.ty() == place.ty
                    && !bt.is_mutated(act)
                {
                    found = Some(bt);
                    return;
                }
            }
        });
        found
    }

    fn select_term_kind(&mut self, cands: Vec<RawCandidate>, act: &LoopActivity) -> LoopTermKind {
        let mut dedup: Vec<RawCandidate> = Vec::new();
        for c in cands {
            if !dedup.iter().any(|d| d.expr == c.expr) {
                dedup.push(c);
            }
        }
        if dedup.is_empty() {
            return LoopTermKind::Missing;
        }
        if dedup.len() >= 2 {
            // Look for an (outer, inner) lexicographic pair: outer does not reset, inner resets.
            let is_reset = |c: &RawCandidate| {
                c.expr
                    .as_place()
                    .and_then(|p| act.get_place(p))
                    .is_some_and(|a| a.has_reset)
            };
            let outer_idx = dedup.iter().position(|c| !is_reset(c));
            let inner_idx = dedup.iter().enumerate().find_map(|(i, c)| {
                (Some(i) != outer_idx && (is_reset(c) || c.from_or)).then_some(i)
            });
            if let (Some(oi), Some(ii)) = (outer_idx, inner_idx)
                && (is_reset(&dedup[ii]) || (dedup[oi].from_or && dedup[ii].from_or))
            {
                let c1 = self.materialize_component(&dedup[oi]);
                let c2 = self.materialize_component(&dedup[ii]);
                return LoopTermKind::Pair(Box::new(c1), Box::new(c2));
            }
        }
        let chosen = dedup.iter().find(|c| c.from_cond).unwrap_or(&dedup[0]);
        LoopTermKind::Single(Box::new(self.materialize_component(chosen)))
    }

    fn materialize_component(&mut self, cand: &RawCandidate) -> TermComponent {
        let saved_local =
            self.alloc_term_ghost(cand.ty.clone(), Some(format!("{}_saved", cand.name)));
        TermComponent {
            expr: cand.expr.clone(),
            dir: cand.dir.clone(),
            saved_local,
            ty: cand.ty.clone(),
            name: cand.name.clone(),
        }
    }

    fn try_lower_term_expr(&self, expr: &HirExpr, hir_fn: &HirFn) -> Option<TermExpr> {
        if let Some(c) = expr_const_int(expr, self.hir_mod) {
            let k = self.lower_ty(&expr.ty).as_int()?;
            if k.is_wrapping() {
                return None;
            }
            return Some(TermExpr::Const(c, k));
        }
        match &expr.kind {
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => {
                let place = self.try_resolve_pure_place(object, hir_fn)?;
                let container = match &place.ty {
                    MirType::Array { len, .. } => LenContainer::FixedArray(*len),
                    MirType::View { .. } => LenContainer::View,
                    MirType::List { .. } => LenContainer::List,
                    MirType::String => LenContainer::String,
                    _ => return None,
                };
                Some(TermExpr::Len { place, container })
            }
            HirExprKind::Binary { op, lhs, rhs } => {
                let ty = self.lower_ty(&expr.ty);
                if !ty.as_int().is_some_and(|k| !k.is_wrapping()) {
                    return None;
                }
                match op {
                    BinaryOp::Add => Some(TermExpr::Add(
                        Box::new(self.try_lower_term_expr(lhs, hir_fn)?),
                        Box::new(self.try_lower_term_expr(rhs, hir_fn)?),
                        ty,
                    )),
                    BinaryOp::Sub => Some(TermExpr::Sub(
                        Box::new(self.try_lower_term_expr(lhs, hir_fn)?),
                        Box::new(self.try_lower_term_expr(rhs, hir_fn)?),
                        ty,
                    )),
                    BinaryOp::Mul => {
                        if let Some(k) = expr_const_int(rhs, self.hir_mod) {
                            Some(TermExpr::MulConst(
                                Box::new(self.try_lower_term_expr(lhs, hir_fn)?),
                                k,
                                ty,
                            ))
                        } else if let Some(k) = expr_const_int(lhs, self.hir_mod) {
                            Some(TermExpr::MulConst(
                                Box::new(self.try_lower_term_expr(rhs, hir_fn)?),
                                k,
                                ty,
                            ))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            HirExprKind::DistinctCast(inner) => self.try_lower_term_expr(inner, hir_fn),
            _ => {
                let place = self.try_resolve_pure_place(expr, hir_fn)?;
                if !place.ty.as_int().is_some_and(|k| !k.is_wrapping()) {
                    return None;
                }
                Some(TermExpr::Place(place))
            }
        }
    }

    fn try_resolve_pure_place(&self, expr: &HirExpr, hir_fn: &HirFn) -> Option<Place> {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let &(mir_id, is_ptr) = self.hir_local_map.get(lid)?;
                let ty = self.lower_ty(&hir_fn.locals[lid.0].ty);
                if is_ptr {
                    Some(Place::deref(mir_id, ty))
                } else {
                    Some(Place::local(mir_id, ty))
                }
            }
            HirExprKind::SelfRef => {
                let &(mir_id, is_mut, ref owner_ty) = self.self_local.as_ref()?;
                if is_mut {
                    Some(Place::deref(mir_id, owner_ty.clone()))
                } else {
                    Some(Place::local(mir_id, owner_ty.clone()))
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(f_idx),
            } => {
                let mut base = self.try_resolve_pure_place(object, hir_fn)?;
                let MirType::Struct(sid) = base.ty else {
                    return None;
                };
                let f_ty = self.structs.get(sid.0)?.fields.get(*f_idx)?.ty.clone();
                base.projections.push(Projection::Field {
                    struct_id: sid,
                    field_idx: *f_idx,
                    field_ty: f_ty.clone(),
                });
                base.ty = f_ty;
                Some(base)
            }
            HirExprKind::DistinctCast(inner) => self.try_resolve_pure_place(inner, hir_fn),
            _ => None,
        }
    }
}

pub(super) fn is_tail_branch_stmt(stmt: &HirStmt) -> bool {
    matches!(stmt.kind, HirStmtKind::If { .. } | HirStmtKind::Switch(_))
}

fn places_may_overlap(a: &Place, b: &Place) -> bool {
    let same_root = match (a.base, b.base) {
        (PlaceBase::Local(x) | PlaceBase::Deref(x), PlaceBase::Local(y) | PlaceBase::Deref(y)) => {
            x == y
        }
        (PlaceBase::Global(x), PlaceBase::Global(y)) => x == y,
        _ => false,
    };
    if !same_root {
        return false;
    }
    let n = a.projections.len().min(b.projections.len());
    (0..n).all(|i| a.projections[i] == b.projections[i])
}

fn expr_const_int(expr: &HirExpr, hir_mod: &denim_sema::hir::HirModule) -> Option<i128> {
    match &expr.kind {
        HirExprKind::IntLit(v) => Some(*v),
        HirExprKind::Const(cid) => match hir_mod.consts.get(cid.0)?.const_val {
            Some(denim_sema::hir::ConstValue::Int(v)) => Some(v),
            _ => None,
        },
        HirExprKind::Unary {
            op: denim_sema::UnaryOp::Neg,
            expr: inner,
        } => expr_const_int(inner, hir_mod)?.checked_neg(),
        HirExprKind::DistinctCast(inner) => expr_const_int(inner, hir_mod),
        _ => None,
    }
}

fn body_has_decreasing_assert_against(stmts: &[HirStmt], saved_local: LocalId) -> bool {
    let mut found = false;
    for stmt in stmts {
        if found {
            break;
        }
        walk_block_nodes(
            &HirBlock {
                stmts: vec![stmt.clone()],
                span: stmt.span,
            },
            &mut |node| {
                if found {
                    return;
                }
                if let HirNode::Stmt(HirStmt {
                    kind: HirStmtKind::Assert { cond, .. },
                    ..
                }) = node
                    && expr_has_lt_against_local(cond, saved_local)
                {
                    found = true;
                }
            },
        );
    }
    found
}

fn expr_has_lt_against_local(expr: &HirExpr, saved_local: LocalId) -> bool {
    match &expr.kind {
        HirExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And | BinaryOp::Or => {
                expr_has_lt_against_local(lhs, saved_local)
                    || expr_has_lt_against_local(rhs, saved_local)
            }
            BinaryOp::Lt => matches!(rhs.kind, HirExprKind::Local(id) if id == saved_local),
            BinaryOp::Gt => matches!(lhs.kind, HirExprKind::Local(id) if id == saved_local),
            _ => false,
        },
        _ => false,
    }
}
