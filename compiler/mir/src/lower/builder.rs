//! `FnBuilder` core state, local/block allocation, check emission, and scope cleanups.

use std::collections::{HashMap, HashSet};

use denim_sema::hir::{HirBlock, HirFn, HirModule, HirStmtKind};
use denim_sema::{BinaryOp, CapKind, FnId, IntKind, LocalId, ParamMode, Span, TypeOwner};

use crate::ir::{
    BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, MirEnum, MirFn,
    MirLocal, MirLocalId, MirStmt, MirStruct, MirType, Operand, Place, PlaceBase, Projection,
    Rvalue, Terminator,
};

use super::{FnSigs, LineIndex, lower_type};

#[derive(Clone)]
pub(super) struct LoopTargets {
    pub(super) break_bb: BlockId,
    pub(super) continue_bb: BlockId,
    pub(super) defer_scope_depth: usize,
    pub(super) term_plan: Option<super::loops_term::LoopTermPlan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum DirtyFields {
    Fields(Vec<usize>),
    All,
}

impl DirtyFields {
    pub(super) fn merge(&mut self, other: &Self) {
        match (self, other) {
            (Self::All, _) => {}
            (s, Self::All) => *s = Self::All,
            (Self::Fields(a), Self::Fields(b)) => {
                for &f in b {
                    if !a.contains(&f) {
                        a.push(f);
                    }
                }
            }
        }
    }

    pub(super) fn as_slice(&self) -> Option<&[usize]> {
        match self {
            Self::Fields(fs) => Some(fs.as_slice()),
            Self::All => None,
        }
    }
}

#[derive(Clone)]
pub(super) enum ScopeCleanup {
    Defer(HirBlock),
    /// Top-of-function `defer assert(...)` promise.
    PromiseDefer(HirBlock),
    /// Checks dirty `mut` struct parameters/captures on function exit.
    MutParamInvariants,
    /// Ends `with mut s := r.clone_mut()` on every non-trap exit: checks a dirty ruled struct,
    /// then lets `weak` handles upgrade again.
    WithMakeMutExit {
        local: MirLocalId,
        end_span: Span,
    },
    /// Checks `*ptr_local` against `rule` when a `for mut` / `with mut` element lend ends.
    ElemRulePtrCheck {
        ptr_local: MirLocalId,
        elem_ty: MirType,
        rule: denim_sema::hir::HirRule,
        span: Span,
    },
    LiveEnd(MirLocalId),
    LoanEnd(u32),
    ContextPop(CapKind, u32, Option<MirLocalId>, bool),
}

pub(super) struct DeferScope {
    pub(super) cleanups: Vec<ScopeCleanup>,
    pub(super) depth: u32,
}

pub(super) struct LoweredFnMeta {
    pub(super) func: MirFn,
    pub(super) hover_point: Option<super::HoverProbeResult>,
    pub(super) local_map: HashMap<LocalId, (MirLocalId, bool)>,
    pub(super) self_local: Option<(MirLocalId, bool)>,
}

pub(super) struct FnBuilder<'a, 'b> {
    pub(super) hir_mod: &'a HirModule,
    pub(super) source: &'a str,
    pub(super) structs: &'a [MirStruct],
    pub(super) enums: &'a [MirEnum],
    pub(super) line_index: &'a LineIndex,
    pub(super) fn_sigs: &'a FnSigs,
    pub(super) base_fn_count: usize,
    pub(super) extra_fns: &'b mut Vec<MirFn>,
    pub(super) wrapper_map: &'b mut HashMap<FnId, FnId>,
    pub(super) elem_rule_fns: &'b mut HashMap<super::contracts::elems::ElemRuleFnKey, FnId>,
    pub(super) next_loan_id: &'b mut u32,

    pub(super) locals: Vec<MirLocal>,
    pub(super) immutable_locals: HashSet<MirLocalId>,
    /// Locals declared as `name: T`, with the rule of `T` that their one assignment checks.
    pub(super) set_later: HashMap<LocalId, Option<denim_sema::hir::HirRule>>,
    pub(super) params: Vec<MirLocalId>,
    pub(super) param_modes: Vec<ParamMode>,
    pub(super) param_enters_type_param: Vec<bool>,
    pub(super) hir_local_map: HashMap<LocalId, (MirLocalId, bool)>,
    pub(super) contract_place_map: HashMap<LocalId, Place>,
    pub(super) self_local: Option<(MirLocalId, bool, MirType)>,
    pub(super) self_place_override: Option<Place>,
    pub(super) return_type: MirType,

    pub(super) blocks: Vec<BasicBlock>,
    pub(super) current_bb: BlockId,
    pub(super) terminated: bool,
    pub(super) loop_stack: Vec<LoopTargets>,
    pub(super) defer_scopes: Vec<DeferScope>,
    pub(super) cleanup_base_depth: u32,
    pub(super) alloc_holders: Vec<Option<MirLocalId>>,
    pub(super) in_alloc_none_stack: Vec<bool>,
    /// Loans owned by temporary borrowing closures evaluated as call arguments;
    /// ended immediately after the enclosing `Call` / `CallIndirect` completes.
    pub(super) call_temp_loans: Vec<Vec<u32>>,
    /// `(entry_bb, after_bb)` regions for `test assert(...)` so non-test builds skip them entirely.
    pub(super) test_assert_regions: Vec<(BlockId, BlockId)>,
    /// `(entry_bb, after_bb)` regions for prover-only `EntryAssume` instantiations.
    pub(super) entry_assume_regions: Vec<(BlockId, BlockId)>,
    /// Spans of the parameter rules and top `assert`s assumed at entry.
    pub(super) written_reqs: Vec<Span>,
    /// Active pure `forall` loop assumptions in scope for the current function (`K3(d)`).
    pub(super) active_foralls: Vec<super::contracts::forall::ActiveForall>,
    /// Dominating immutable indexed reads `container[idx](.field)* -> val_local`.
    pub(super) imm_index_reads: Vec<super::contracts::forall::ImmIndexRead>,
    pub(super) temp_counter: usize,
    pub(super) in_contract_emit: bool,
    pub(super) term_arm_span: Option<Span>,
    pub(super) check_termination: bool,
    pub(super) check_std_termination: bool,
    pub(super) is_std: bool,
    /// Locally mutated struct roots `(root_local, field_prefix) -> dirty fields`.
    pub(super) dirty_structs: HashMap<(MirLocalId, Vec<usize>), DirtyFields>,
    /// `mut` parameter / `mut` capture locals whose dirty structs must be checked on function exit.
    pub(super) mut_exit_roots: HashSet<MirLocalId>,
    /// Pointer locals bound to container elements (`for mut`), whose writes check structs immediately.
    pub(super) container_ptr_locals: HashSet<MirLocalId>,
    /// `with mut` pointer locals mapped to their underlying target place.
    pub(super) with_mut_targets: HashMap<MirLocalId, Place>,
    /// Active mutable loans `(loan_id, resolved_target_place)` in scope (for assumption guards).
    pub(super) active_mut_loans: Vec<(u32, Place)>,
    pub(super) current_line: u32,
    pub(super) current_span: Span,
    pub(super) hover_probe: Option<Span>,
    pub(super) hover_point: Option<super::HoverProbeResult>,
    pub(super) track_template_checks: bool,
    pub(super) suppress_template_check_idx: bool,
    pub(super) next_template_check_idx: usize,
    /// When set, a rule or conversion-range check jumps here on failure instead of
    /// trapping; binding `else` uses it so its checks are branches.
    pub(super) bind_else_fail: Option<BlockId>,
    /// Mutable element-pointer locals (`for mut` / `with mut`) and their element rule.
    pub(super) mut_elem_ptr_rules: HashMap<MirLocalId, (MirType, denim_sema::hir::HirRule)>,
    /// Active element rule when lowering a collection literal directly into a ruled destination.
    pub(super) active_lit_elem_rule: Option<denim_sema::hir::HirRule>,
}

impl<'a, 'b> FnBuilder<'a, 'b> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        hir_fn: &HirFn,
        hir_mod: &'a HirModule,
        source: &'a str,
        structs: &'a [MirStruct],
        enums: &'a [MirEnum],
        line_index: &'a LineIndex,
        fn_sigs: &'a FnSigs,
        base_fn_count: usize,
        extra_fns: &'b mut Vec<MirFn>,
        wrapper_map: &'b mut HashMap<FnId, FnId>,
        elem_rule_fns: &'b mut HashMap<super::contracts::elems::ElemRuleFnKey, FnId>,
        next_loan_id: &'b mut u32,
    ) -> Self {
        let mut builder = Self {
            hir_mod,
            source,
            structs,
            enums,
            line_index,
            fn_sigs,
            base_fn_count,
            extra_fns,
            wrapper_map,
            elem_rule_fns,
            next_loan_id,
            locals: Vec::new(),
            immutable_locals: HashSet::new(),
            set_later: HashMap::new(),
            params: Vec::new(),
            param_modes: Vec::new(),
            param_enters_type_param: Vec::new(),
            hir_local_map: HashMap::new(),
            contract_place_map: HashMap::new(),
            self_local: None,
            self_place_override: None,
            return_type: lower_type(&hir_fn.return_type, &hir_mod.distincts),
            blocks: Vec::new(),
            current_bb: BlockId(0),
            terminated: false,
            loop_stack: Vec::new(),
            defer_scopes: Vec::new(),
            cleanup_base_depth: 0,
            alloc_holders: Vec::new(),
            in_alloc_none_stack: Vec::new(),
            call_temp_loans: Vec::new(),
            test_assert_regions: Vec::new(),
            entry_assume_regions: Vec::new(),
            written_reqs: Vec::new(),
            active_foralls: Vec::new(),
            imm_index_reads: Vec::new(),
            temp_counter: 0,
            in_contract_emit: false,
            term_arm_span: None,
            check_termination: false,
            check_std_termination: false,
            is_std: hir_fn.pkg.as_deref().is_some_and(|p| p.starts_with("std_")),
            dirty_structs: HashMap::new(),
            mut_exit_roots: HashSet::new(),
            container_ptr_locals: HashSet::new(),
            with_mut_targets: HashMap::new(),
            active_mut_loans: Vec::new(),
            current_line: 0,
            current_span: Span::new(0, 0),
            hover_probe: None,
            hover_point: None,
            track_template_checks: hir_fn.is_generic_template || hir_fn.instantiated_from.is_some(),
            suppress_template_check_idx: false,
            next_template_check_idx: 0,
            bind_else_fail: None,
            mut_elem_ptr_rules: HashMap::new(),
            active_lit_elem_rule: None,
        };

        let entry = builder.new_block();
        builder.current_bb = entry;
        builder.init_params(hir_fn);
        builder
    }

    fn init_params(&mut self, hir_fn: &HirFn) {
        // Add `self` / `mut self` / `own self` as the first parameter for methods.
        if let (Some(owner), Some(recv)) = (hir_fn.owner, hir_fn.receiver) {
            let owner_ty = match owner {
                TypeOwner::Struct(sid) => MirType::Struct(sid),
                TypeOwner::Enum(eid) => MirType::Enum(eid),
                TypeOwner::Distinct(did) => lower_type(
                    &self.hir_mod.distincts[did.0].repr_ty,
                    &self.hir_mod.distincts,
                ),
                TypeOwner::BuiltinString => MirType::String,
                TypeOwner::BuiltinAlloc => MirType::Cap(denim_sema::CapKind::Alloc),
                TypeOwner::BuiltinBytes => MirType::View {
                    elem: Box::new(MirType::Int(IntKind::U8)),
                },
                TypeOwner::BuiltinInt(k) => MirType::Int(k),
            };
            let param_ty = if recv.mutable {
                MirType::Ptr(Box::new(owner_ty.clone()))
            } else {
                owner_ty.clone()
            };
            let id = self.alloc_local_full(
                "self".to_string(),
                param_ty,
                true,
                false,
                recv.mutable,
                recv.mode,
                false,
                None,
                recv.span,
            );
            if recv.mode == ParamMode::Own {
                self.locals[id.0].decl_depth = 1;
            }
            if !recv.mutable {
                self.immutable_locals.insert(id);
            }
            self.params.push(id);
            self.param_modes.push(recv.mode);
            self.param_enters_type_param.push(false);
            self.self_local = Some((id, recv.mutable, owner_ty));
        }

        // Add explicit parameters.
        for p in &hir_fn.params {
            let base_ty = self.lower_ty(&p.ty);
            // Every `mut` parameter (including `[]T` views) is passed by pointer so both
            // element mutations and view rebinding (`v = other`) update the caller's variable.
            let by_ptr = p.mutable;
            let param_ty = if by_ptr {
                MirType::Ptr(Box::new(base_ty))
            } else {
                base_ty
            };
            let id = self.alloc_local_full(
                p.name.clone(),
                param_ty,
                true,
                false,
                p.mutable,
                p.mode,
                false,
                None,
                p.span,
            );
            if p.mode == ParamMode::Own {
                self.locals[id.0].decl_depth = 1;
            }
            if !p.mutable {
                self.immutable_locals.insert(id);
            }
            self.params.push(id);
            self.param_modes.push(p.mode);
            self.param_enters_type_param.push(p.enters_type_param);
            self.hir_local_map.insert(p.local_id, (id, by_ptr));
        }
        for p in &hir_fn.params {
            if let Some(&(mir_id, _)) = self.hir_local_map.get(&p.local_id) {
                self.locals[mir_id.0].elem_rule =
                    self.resolve_nested_mir_elem_rule(p.elem_rule.as_ref(), &p.ty, hir_fn);
            }
        }
    }

    pub(super) fn lower_ty(&self, ty: &denim_sema::Type) -> MirType {
        lower_type(ty, &self.hir_mod.distincts)
    }

    pub(super) fn distinct_rule_for_ty(
        &self,
        ty: &denim_sema::Type,
    ) -> Option<(String, denim_sema::hir::HirRule)> {
        if let denim_sema::Type::Distinct(did) = ty.peel_alias() {
            let d = self.hir_mod.distincts.get(did.0)?;
            let rule = d.rule.clone()?;
            return Some((d.name.clone(), rule));
        }
        None
    }

    pub(super) fn fresh_loan_id(&mut self) -> u32 {
        let id = *self.next_loan_id;
        *self.next_loan_id += 1;
        id
    }

    pub(super) fn current_scope_depth(&self) -> u32 {
        self.defer_scopes
            .last()
            .map_or(self.cleanup_base_depth, |s| s.depth)
    }

    pub(super) fn bump_scope_depth(&mut self) {
        if let Some(scope) = self.defer_scopes.last_mut() {
            scope.depth = scope.depth.saturating_add(1);
        }
    }

    pub(super) fn push_live_end(&mut self, id: MirLocalId) {
        if let Some(scope) = self.defer_scopes.last_mut() {
            scope.cleanups.push(ScopeCleanup::LiveEnd(id));
        }
        if !self.locals[id.0].is_temp {
            self.bump_scope_depth();
        }
    }

    pub(super) fn push_loan_end(&mut self, loan_id: u32) {
        if let Some(scope) = self.defer_scopes.last_mut() {
            scope.cleanups.push(ScopeCleanup::LoanEnd(loan_id));
        }
    }

    pub(super) fn alloc_local(
        &mut self,
        name: String,
        ty: MirType,
        is_param: bool,
        is_temp: bool,
    ) -> MirLocalId {
        self.alloc_local_with_source(name, ty, is_param, is_temp, None)
    }

    pub(super) fn alloc_local_with_source(
        &mut self,
        name: String,
        ty: MirType,
        is_param: bool,
        is_temp: bool,
        source_expr: Option<String>,
    ) -> MirLocalId {
        self.alloc_local_full(
            name,
            ty,
            is_param,
            is_temp,
            false,
            ParamMode::Read,
            false,
            source_expr,
            Span::new(0, 0),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn alloc_local_full(
        &mut self,
        name: String,
        ty: MirType,
        is_param: bool,
        is_temp: bool,
        is_mut: bool,
        mode: ParamMode,
        is_with_loan: bool,
        source_expr: Option<String>,
        decl_span: Span,
    ) -> MirLocalId {
        let id = MirLocalId(self.locals.len());
        let decl_line = if decl_span.start > 0 || decl_span.end > 0 {
            self.line_index.line_of(decl_span.start)
        } else {
            self.current_line
        };
        self.locals.push(MirLocal {
            id,
            name,
            ty,
            is_param,
            is_temp,
            is_mut,
            mode,
            is_ghost: false,
            is_with_loan,
            is_borrowed: false,
            decl_depth: self.current_scope_depth(),
            source_expr,
            elem_rule: None,
            decl_span,
            decl_line,
        });
        id
    }

    pub(super) fn alloc_temp(&mut self, ty: MirType) -> MirLocalId {
        self.alloc_temp_named(ty, None)
    }

    pub(super) fn alloc_temp_named(
        &mut self,
        ty: MirType,
        source_expr: Option<String>,
    ) -> MirLocalId {
        let n = self.temp_counter;
        self.temp_counter += 1;
        let should_drop = ty.needs_drop(self.structs, self.enums);
        let id = self.alloc_local_with_source(format!("_t{n}"), ty, false, true, source_expr);
        // Statement temporaries sit at `stmt_depth + 1` without raising the outer scope depth.
        self.locals[id.0].decl_depth = self.current_scope_depth().saturating_add(1);
        if should_drop {
            self.push_live_end(id);
        }
        id
    }

    pub(super) fn alloc_temp_no_drop(&mut self, ty: MirType) -> MirLocalId {
        self.alloc_temp_named_no_drop(ty, None)
    }

    pub(super) fn alloc_temp_named_no_drop(
        &mut self,
        ty: MirType,
        source_expr: Option<String>,
    ) -> MirLocalId {
        let n = self.temp_counter;
        self.temp_counter += 1;
        let id = self.alloc_local_with_source(format!("_t{n}"), ty, false, true, source_expr);
        self.locals[id.0].decl_depth = self.current_scope_depth().saturating_add(1);
        id
    }

    pub(super) fn source_expr_for_span(&self, span: Span) -> Option<String> {
        let raw = self.source.get(span.start..span.end)?.trim();
        if raw.is_empty() || raw.contains('\n') || raw.len() > 60 {
            return None;
        }
        Some(raw.to_string())
    }

    pub(super) fn place_source_name(&self, place: &Place) -> Option<String> {
        let mut s = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                let loc = &self.locals[id.0];
                if loc.is_temp {
                    loc.source_expr.clone()?
                } else {
                    loc.name.clone()
                }
            }
            PlaceBase::Global(gid) => format!("global#{}", gid.0),
        };
        for proj in &place.projections {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let fname = &self.structs[struct_id.0].fields[*field_idx].name;
                    s.push('.');
                    s.push_str(fname);
                }
                Projection::Index { index, .. } => {
                    let idx_s = self.operand_source_name(index)?;
                    s.push('[');
                    s.push_str(&idx_s);
                    s.push(']');
                }
                Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {}
            }
        }
        Some(s)
    }

    pub(super) fn operand_source_name(&self, op: &Operand) -> Option<String> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place_source_name(p),
            Operand::ConstInt(v, _) => Some(v.to_string()),
            Operand::ConstIntLimit { is_max, .. } => {
                Some(if *is_max { "int.MAX" } else { "int.MIN" }.to_string())
            }
            Operand::ConstBool(b) => Some(b.to_string()),
            Operand::ConstString(s) => Some(format!("{s:?}")),
            Operand::ConstRef(_) | Operand::AddrOf(_) | Operand::FnRef(_) => None,
        }
    }

    pub(super) fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            terminator: Terminator::Unreachable,
            term_line: 0,
            term_span: Span::new(0, 0),
            alloc_holder: self.alloc_holders.last().copied().flatten(),
            in_alloc_none: self.in_alloc_none_stack.last().copied().unwrap_or(false),
        });
        id
    }

    pub(super) fn switch_to(&mut self, bb: BlockId) {
        self.current_bb = bb;
        self.terminated = false;
        if self.blocks[bb.0].stmts.is_empty() {
            self.blocks[bb.0].alloc_holder = self.alloc_holders.last().copied().flatten();
            self.blocks[bb.0].in_alloc_none =
                self.in_alloc_none_stack.last().copied().unwrap_or(false);
        }
    }

    pub(super) fn emit_assign(&mut self, place: Place, rvalue: Rvalue) {
        self.emit(MirStmt::Assign {
            place,
            rvalue: Box::new(rvalue),
            span: self.current_span,
            line: self.current_line,
        });
    }

    pub(super) fn terminate_branch(&mut self, cond: Operand, then_bb: BlockId, else_bb: BlockId) {
        self.terminate(Terminator::Branch {
            cond,
            then_bb,
            else_bb,
            line: self.current_line,
        });
    }

    pub(super) fn emit_check(&mut self, kind: CheckKind, span: Span, fact: CheckFact) {
        if let Some(fail_bb) = self.bind_else_fail {
            let cond = match &fact {
                CheckFact::Assert { cond, .. } => Some(cond.clone()),
                CheckFact::InIntRange { value, from, to } => {
                    let bool_ty = MirType::Bool;
                    let tmp = self.alloc_temp(bool_ty.clone());
                    self.emit_assign(
                        Place::local(tmp, bool_ty.clone()),
                        Rvalue::IntFits {
                            operand: value.clone(),
                            from: *from,
                            to: *to,
                        },
                    );
                    Some(Operand::Copy(Place::local(tmp, bool_ty)))
                }
                _ => None,
            };
            if let Some(cond) = cond {
                let continue_bb = self.new_block();
                self.terminate_branch(cond, continue_bb, fail_bb);
                self.switch_to(continue_bb);
                return;
            }
        }
        let line = self.line_index.line_of(span.start);
        let template_check_idx = if self.track_template_checks && !self.suppress_template_check_idx
        {
            let idx = self.next_template_check_idx;
            self.next_template_check_idx += 1;
            Some(idx)
        } else {
            None
        };
        self.emit(MirStmt::Check {
            kind,
            span,
            line,
            fact: Box::new(fact),
            proved: false,
            certified: false,
            check_id: 0,
            template_check_idx,
        });
    }

    pub(super) fn emit_checked_binary(
        &mut self,
        dest: Place,
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        operand_ty: MirType,
        span: Span,
    ) {
        let rhs = match op {
            BinaryOp::Shl | BinaryOp::Shr => self.read_shift_count(rhs),
            _ => rhs,
        };
        let result_ty = dest.ty.clone();
        let eff_int_kind = result_ty.as_int().or_else(|| {
            matches!(result_ty, MirType::TypeParam { is_copy: true, .. }).then_some(IntKind::Int)
        });
        if let Some(k) = eff_int_kind {
            match op {
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul if !k.is_wrapping() => {
                    self.emit_check(
                        CheckKind::Overflow,
                        span,
                        CheckFact::ArithNoOverflow {
                            op,
                            kind: k,
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                        },
                    );
                }
                BinaryOp::Div | BinaryOp::Rem => {
                    self.emit_check(
                        CheckKind::DivZero,
                        span,
                        CheckFact::NonZero {
                            kind: k,
                            divisor: rhs.clone(),
                            is_rem: op == BinaryOp::Rem,
                        },
                    );
                    if op == BinaryOp::Div && k.is_signed() {
                        self.emit_check(
                            CheckKind::Overflow,
                            span,
                            CheckFact::DivNoOverflow {
                                kind: k,
                                lhs: lhs.clone(),
                                rhs: rhs.clone(),
                            },
                        );
                    }
                }
                BinaryOp::Shl => {
                    self.emit_check(
                        CheckKind::ShiftRange,
                        span,
                        CheckFact::ShiftInRange {
                            kind: k,
                            shift: rhs.clone(),
                        },
                    );
                    if !k.is_wrapping() {
                        self.emit_check(
                            CheckKind::Overflow,
                            span,
                            CheckFact::ShlNoOverflow {
                                kind: k,
                                lhs: lhs.clone(),
                                rhs: rhs.clone(),
                            },
                        );
                    }
                }
                BinaryOp::Shr => {
                    self.emit_check(
                        CheckKind::ShiftRange,
                        span,
                        CheckFact::ShiftInRange {
                            kind: k,
                            shift: rhs.clone(),
                        },
                    );
                }
                _ => {}
            }
        }
        self.emit_assign(
            dest,
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty,
            },
        );
    }

    /// The one integer operand that sema does not widen is a shift count. A `c_char`
    /// one is widened here, so the check and the shift read its byte.
    fn read_shift_count(&mut self, count: Operand) -> Operand {
        let c_char = MirType::Int(IntKind::CChar);
        match &count {
            Operand::Copy(p) | Operand::Move(p) if p.ty == c_char => {
                let ty = MirType::Int(IntKind::U8);
                let tmp = Place::local(self.alloc_temp(ty.clone()), ty);
                self.emit_assign(
                    tmp.clone(),
                    Rvalue::Widen {
                        operand: count,
                        from: IntKind::CChar,
                        to: IntKind::U8,
                    },
                );
                Operand::Copy(tmp)
            }
            _ => count,
        }
    }

    pub(super) fn container_len_operand(
        &mut self,
        place: &Place,
        container: IndexContainer,
    ) -> Operand {
        match container {
            IndexContainer::FixedArray(len) => {
                Operand::ConstInt(i128::try_from(len).unwrap_or(0), IntKind::Int)
            }
            IndexContainer::View | IndexContainer::List | IndexContainer::String => {
                let int_ty = MirType::Int(IntKind::Int);
                let len_name = self.place_source_name(place).map(|p| format!("{p}.len"));
                let len_id = self.alloc_temp_named(int_ty.clone(), len_name);
                let len_place = Place::local(len_id, int_ty);
                let len_container = match container {
                    IndexContainer::List => LenContainer::List,
                    IndexContainer::String => LenContainer::String,
                    _ => LenContainer::View,
                };
                self.emit_assign(
                    len_place.clone(),
                    Rvalue::Len {
                        place: place.clone(),
                        container: len_container,
                    },
                );
                Operand::Copy(len_place)
            }
        }
    }

    pub(super) fn emit(&mut self, stmt: MirStmt) {
        if !self.terminated {
            if let MirStmt::LoanStart {
                loan_id,
                target,
                mutable: true,
                ..
            } = &stmt
            {
                let resolved = self.resolve_with_mut_place(target);
                self.invalidate_imm_reads_overlapping(&resolved);
                self.active_mut_loans.push((*loan_id, resolved));
            }
            self.blocks[self.current_bb.0].stmts.push(stmt);
        }
    }

    pub(super) fn release_active_mut_loan(&mut self, loan_id: u32) {
        self.active_mut_loans.retain(|(id, _)| *id != loan_id);
    }

    pub(super) fn terminate(&mut self, term: Terminator) {
        if !self.terminated {
            self.blocks[self.current_bb.0].terminator = term;
            self.blocks[self.current_bb.0].term_line = self.current_line;
            self.blocks[self.current_bb.0].term_span = self.current_span;
            self.terminated = true;
        }
    }

    pub(super) fn check_hover_probe(&mut self, span: Span) {
        if self.hover_probe == Some(span) && !self.terminated {
            self.hover_point = Some(super::HoverProbeResult {
                block: self.current_bb,
                stmt_idx: self.blocks[self.current_bb.0].stmts.len(),
            });
        }
    }

    fn check_header_hover_probe(&mut self, hir_fn: &HirFn) {
        let Some(probe) = self.hover_probe else {
            return;
        };
        let in_param = hir_fn
            .params
            .iter()
            .any(|p| p.span.start <= probe.start && probe.end <= p.span.end);
        let in_recv = hir_fn
            .receiver
            .is_some_and(|r| r.span.start <= probe.start && probe.end <= r.span.end);
        if (in_param || in_recv) && !self.terminated {
            self.hover_point = Some(super::HoverProbeResult {
                block: self.current_bb,
                stmt_idx: self.blocks[self.current_bb.0].stmts.len(),
            });
        }
    }

    pub(super) fn lower_fn(self, hir_fn: &HirFn) -> MirFn {
        self.lower_fn_with_meta(hir_fn).func
    }

    pub(super) fn lower_fn_with_meta(mut self, hir_fn: &HirFn) -> LoweredFnMeta {
        // Outer function scope holds `own` parameters so they drop at function exit.
        let mut param_cleanups = Vec::new();
        for (&pid, &mode) in self.params.iter().zip(self.param_modes.iter()) {
            if mode == ParamMode::Own && self.locals[pid.0].ty.needs_drop(self.structs, self.enums)
            {
                param_cleanups.push(ScopeCleanup::LiveEnd(pid));
            }
        }
        // Every `mut` parameter (including `mut self`, private or `pub`) must leave with its
        // struct rules holding. Push before user defers so defers run first.
        for (&pid, &mode) in self.params.iter().zip(self.param_modes.iter()) {
            if mode == ParamMode::Mut
                || matches!(
                    self.locals[pid.0].ty,
                    MirType::ViewPtr { mutable: true, .. }
                )
            {
                self.mut_exit_roots.insert(pid);
            }
        }
        if !self.mut_exit_roots.is_empty() {
            param_cleanups.push(ScopeCleanup::MutParamInvariants);
        }
        self.defer_scopes.push(DeferScope {
            cleanups: param_cleanups,
            depth: 0,
        });
        // Seed entry assumptions for param rules and `self` field rules.
        self.emit_param_and_receiver_entry_assumes(hir_fn);
        self.check_header_hover_probe(hir_fn);
        self.lower_fn_body_block(hir_fn);
        self.pop_and_run_scope(hir_fn);
        if !self.terminated {
            if self.return_type == MirType::Void {
                self.terminate(Terminator::Return(None));
            } else {
                self.terminate(Terminator::Unreachable);
            }
        }

        let is_std = hir_fn.pkg.as_deref().is_some_and(|p| p.starts_with("std_"));
        let hover_point = self.hover_point;
        let return_elem_rule = match &hir_fn.return_rule {
            Some(denim_sema::hir::HirReturnRule::Elem(r)) => self.lower_fn_elem_rule(r, hir_fn),
            _ => self.resolve_nested_mir_elem_rule(None, &hir_fn.return_type, hir_fn),
        };
        let local_map = self.hir_local_map;
        let self_local = self.self_local.map(|(id, by_ptr, _)| (id, by_ptr));
        let type_params = collect_fn_type_params(self.hir_mod, hir_fn);
        let mf = MirFn {
            id: hir_fn.id,
            vis_pub: hir_fn.vis == denim_sema::Visibility::Pub,
            pkg: hir_fn.pkg.clone(),
            name: hir_fn.name.clone(),
            owner: hir_fn.owner,
            is_generic_template: hir_fn.is_generic_template,
            type_params,
            c_name: hir_fn.c_name.clone(),
            instantiated_from: hir_fn.instantiated_from.as_ref().map(|i| {
                crate::ir::MirInstantiation {
                    template_fn: i.template_fn,
                    call_span: i.call_span,
                    call_line: self.line_index.line_of(i.call_span.start),
                }
            }),
            params: self.params,
            param_modes: self.param_modes,
            param_enters_type_param: self.param_enters_type_param,
            return_type: self.return_type,
            returns_type_param: false,
            has_declared_return_rule: hir_fn.return_rule.is_some(),
            return_elem_rule,
            is_std,
            int_width: hir_fn.int_width,
            is_test: false,
            locals: self.locals,
            blocks: self.blocks,
            is_closure: false,
            is_own_closure: false,
            closure_captures: Vec::new(),
            is_global_init: false,
            rule_check_struct: None,
            rule_check_elem: None,
            rule_check_coll: None,
            test_assert_regions: self.test_assert_regions,
            entry_assume_regions: self.entry_assume_regions,
            entry_facts: Vec::new(),
            written_reqs: self.written_reqs,
            span: hir_fn.span,
            decl_line: self.line_index.line_of(hir_fn.span.start),
        };
        LoweredFnMeta {
            func: mf,
            hover_point,
            local_map,
            self_local,
        }
    }

    fn lower_fn_body_block(&mut self, hir_fn: &HirFn) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: 1,
        });
        self.emit_top_req_entry_assumes(hir_fn);
        let top_n = hir_fn.top_stmt_count.min(hir_fn.body.stmts.len());
        let asks_callers = !hir_fn.checks_its_own_requirements();
        let has_top_req = asks_callers
            && hir_fn.body.stmts[..top_n]
                .iter()
                .any(|s| matches!(s.kind, HirStmtKind::Assert { is_test: false, .. }));
        for (idx, stmt) in hir_fn.body.stmts.iter().enumerate() {
            if self.terminated {
                break;
            }
            if idx < top_n {
                match &stmt.kind {
                    HirStmtKind::Assert { is_test: false, .. } if asks_callers => {
                        // Already checked at every call site and assumed at entry.
                        continue;
                    }
                    HirStmtKind::LocalDecl { .. } if has_top_req => {
                        // Already lowered in `emit_top_req_entry_assumes`.
                        continue;
                    }
                    HirStmtKind::Defer(blk) => {
                        if let Some(scope) = self.defer_scopes.last_mut() {
                            scope.cleanups.push(ScopeCleanup::PromiseDefer(blk.clone()));
                        }
                        self.bump_scope_depth();
                        continue;
                    }
                    _ => {}
                }
            }
            self.lower_stmt(stmt, hir_fn);
        }
        self.pop_and_run_scope(hir_fn);
    }

    /// Whether `span` is code that no listed system reaches. An empty endless loop takes
    /// its place: it holds nothing to prove, control never leaves it, and no build keeps it.
    pub(super) fn skip_unlisted(&mut self, span: Span) -> bool {
        let unlisted = self.hir_mod.unlisted_code.contains(&span);
        if unlisted {
            let endless = self.new_block();
            self.terminate(Terminator::Goto(endless));
            self.switch_to(endless);
            self.terminate(Terminator::Goto(endless));
        }
        unlisted
    }

    pub(super) fn lower_block(&mut self, block: &HirBlock, hir_fn: &HirFn) {
        if self.skip_unlisted(block.span) {
            return;
        }
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        for stmt in &block.stmts {
            if self.terminated {
                break;
            }
            self.lower_stmt(stmt, hir_fn);
        }
        self.pop_and_run_scope(hir_fn);
    }

    pub(super) fn pop_and_run_scope(&mut self, hir_fn: &HirFn) {
        let scope = self
            .defer_scopes
            .pop()
            .expect("defer_scopes push/pop balanced");
        let scope_loan_ids: Vec<u32> = scope
            .cleanups
            .iter()
            .filter_map(|c| match c {
                ScopeCleanup::LoanEnd(id) => Some(*id),
                _ => None,
            })
            .collect();
        if !self.terminated && !scope.cleanups.is_empty() {
            let cleanups: Vec<ScopeCleanup> = scope.cleanups.into_iter().rev().collect();
            let prev_base = self.cleanup_base_depth;
            self.cleanup_base_depth = self.cleanup_base_depth.max(scope.depth);
            self.run_scope_cleanups(&cleanups, hir_fn);
            self.cleanup_base_depth = prev_base;
        }
        for id in scope_loan_ids {
            self.release_active_mut_loan(id);
        }
    }

    pub(super) fn has_any_cleanups(&self) -> bool {
        self.defer_scopes.iter().any(|s| !s.cleanups.is_empty())
    }

    pub(super) fn collect_cleanups_from(&self, start_depth: usize) -> Vec<ScopeCleanup> {
        let mut out = Vec::new();
        for scope in self.defer_scopes[start_depth..].iter().rev() {
            for item in scope.cleanups.iter().rev() {
                out.push(item.clone());
            }
        }
        out
    }

    pub(super) fn run_scope_cleanups(&mut self, cleanups: &[ScopeCleanup], hir_fn: &HirFn) {
        if cleanups.is_empty() || self.terminated {
            return;
        }
        let saved_scopes = std::mem::take(&mut self.defer_scopes);
        let saved_loops = std::mem::take(&mut self.loop_stack);
        let saved_base = self.cleanup_base_depth;
        if let Some(inner) = saved_scopes.last() {
            self.cleanup_base_depth = self.cleanup_base_depth.max(inner.depth);
        }
        for item in cleanups {
            if self.terminated {
                break;
            }
            match item {
                ScopeCleanup::Defer(blk) => self.lower_block(blk, hir_fn),
                ScopeCleanup::PromiseDefer(blk) => self.lower_promise_defer_block(blk, hir_fn),
                ScopeCleanup::MutParamInvariants => {
                    self.emit_mut_param_exit_struct_checks(hir_fn);
                }
                ScopeCleanup::WithMakeMutExit { local, end_span } => {
                    self.emit_with_make_mut_exit_struct_checks(*local, *end_span, hir_fn);
                    let ty = self.locals[local.0].ty.clone();
                    let value = Operand::Copy(Place::local(*local, ty));
                    self.emit(MirStmt::RefMakeMutEnd { value });
                }
                ScopeCleanup::ElemRulePtrCheck {
                    ptr_local,
                    elem_ty,
                    rule,
                    span,
                } => {
                    let deref_place = Place::deref(*ptr_local, elem_ty.clone());
                    self.emit_elem_rule_check_place(&deref_place, elem_ty, rule, *span, hir_fn);
                }
                ScopeCleanup::LiveEnd(lid) => self.emit(MirStmt::LiveEnd { local: *lid }),
                ScopeCleanup::LoanEnd(id) => self.emit(MirStmt::LoanEnd(*id)),
                ScopeCleanup::ContextPop(kind, slot_id, prev_holder, prev_alloc_none) => {
                    self.emit(MirStmt::ContextPop {
                        kind: *kind,
                        slot_id: *slot_id,
                        prev_holder: *prev_holder,
                        prev_alloc_none: *prev_alloc_none,
                    });
                }
            }
        }
        self.cleanup_base_depth = saved_base;
        self.loop_stack = saved_loops;
        self.defer_scopes = saved_scopes;
    }
}

fn collect_fn_type_params(hir_mod: &HirModule, hir_fn: &HirFn) -> Vec<denim_sema::HirTypeParam> {
    let mut all_tp_ids = Vec::new();
    if let Some(owner) = hir_fn.owner {
        match owner {
            TypeOwner::Struct(sid) => {
                all_tp_ids.extend_from_slice(&hir_mod.structs[sid.0].type_params);
            }
            TypeOwner::Enum(eid) => {
                all_tp_ids.extend_from_slice(&hir_mod.enums[eid.0].type_params);
            }
            _ => {}
        }
    }
    all_tp_ids.extend_from_slice(&hir_fn.type_params);
    all_tp_ids
        .iter()
        .filter_map(|id| hir_mod.type_params.get(id.0).cloned())
        .collect()
}
