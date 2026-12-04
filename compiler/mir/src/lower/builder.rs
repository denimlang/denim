//! `FnBuilder` core state, local/block allocation, check emission, and scope cleanups.

use std::collections::{HashMap, HashSet};

use proto_sema::hir::{HirBlock, HirFn};
use proto_sema::{BinaryOp, EnumId, IntKind, LocalId, ParamMode, Span, StructId, TypeOwner};

use crate::ir::{
    BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, MirEnum, MirFn,
    MirLocal, MirLocalId, MirStmt, MirStruct, MirType, Operand, Place, PlaceBase, Projection,
    Rvalue, Terminator,
};

use super::{FnSigs, LineIndex, lower_type};

#[derive(Clone, Copy)]
pub(super) struct LoopTargets {
    pub(super) break_bb: BlockId,
    pub(super) continue_bb: BlockId,
    pub(super) defer_scope_depth: usize,
}

#[derive(Clone)]
pub(super) enum ScopeCleanup {
    Defer(HirBlock),
    LiveEnd(MirLocalId),
    LoanEnd(u32),
}

pub(super) struct DeferScope {
    pub(super) cleanups: Vec<ScopeCleanup>,
}

pub(super) struct FnBuilder<'a, 'b> {
    pub(super) source: &'a str,
    pub(super) structs: &'a [MirStruct],
    pub(super) enums: &'a [MirEnum],
    pub(super) line_index: &'a LineIndex,
    pub(super) fn_sigs: &'a FnSigs,
    pub(super) base_fn_count: usize,
    pub(super) extra_fns: &'b mut Vec<MirFn>,
    pub(super) next_loan_id: &'b mut u32,

    pub(super) locals: Vec<MirLocal>,
    pub(super) immutable_locals: HashSet<MirLocalId>,
    pub(super) params: Vec<MirLocalId>,
    pub(super) param_modes: Vec<ParamMode>,
    pub(super) hir_local_map: HashMap<LocalId, (MirLocalId, bool)>,
    pub(super) self_local: Option<(MirLocalId, bool, MirType)>,
    pub(super) return_type: MirType,

    pub(super) blocks: Vec<BasicBlock>,
    pub(super) current_bb: BlockId,
    pub(super) terminated: bool,
    pub(super) loop_stack: Vec<LoopTargets>,
    pub(super) defer_scopes: Vec<DeferScope>,
    /// Loans owned by temporary borrowing closures evaluated as call arguments;
    /// ended immediately after the enclosing `Call` / `CallIndirect` completes.
    pub(super) call_temp_loans: Vec<Vec<u32>>,
    /// `(entry_bb, after_bb)` regions for `test assert(...)` so non-test builds skip them entirely.
    pub(super) test_assert_regions: Vec<(BlockId, BlockId)>,
    pub(super) temp_counter: usize,
    pub(super) current_line: u32,
    pub(super) current_span: Span,
}

impl<'a, 'b> FnBuilder<'a, 'b> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        hir_fn: &HirFn,
        source: &'a str,
        structs: &'a [MirStruct],
        enums: &'a [MirEnum],
        line_index: &'a LineIndex,
        fn_sigs: &'a FnSigs,
        base_fn_count: usize,
        extra_fns: &'b mut Vec<MirFn>,
        next_loan_id: &'b mut u32,
    ) -> Self {
        let mut builder = Self {
            source,
            structs,
            enums,
            line_index,
            fn_sigs,
            base_fn_count,
            extra_fns,
            next_loan_id,
            locals: Vec::new(),
            immutable_locals: HashSet::new(),
            params: Vec::new(),
            param_modes: Vec::new(),
            hir_local_map: HashMap::new(),
            self_local: None,
            return_type: lower_type(&hir_fn.return_type),
            blocks: Vec::new(),
            current_bb: BlockId(0),
            terminated: false,
            loop_stack: Vec::new(),
            defer_scopes: Vec::new(),
            call_temp_loans: Vec::new(),
            test_assert_regions: Vec::new(),
            temp_counter: 0,
            current_line: 0,
            current_span: Span::new(0, 0),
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
            self.params.push(id);
            self.param_modes.push(recv.mode);
            self.self_local = Some((id, recv.mutable, owner_ty));
        }

        // Add explicit parameters.
        for p in &hir_fn.params {
            let base_ty = lower_type(&p.ty);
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
            if !p.mutable {
                self.immutable_locals.insert(id);
            }
            self.params.push(id);
            self.param_modes.push(p.mode);
            self.hir_local_map.insert(p.local_id, (id, by_ptr));
        }
    }

    pub(super) fn is_copy_type(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.is_copy_type_inner(ty, &mut vs, &mut ve)
    }

    fn is_copy_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::Int(_)
            | MirType::Bool
            | MirType::String
            | MirType::Void
            | MirType::View { .. }
            | MirType::Ptr(_)
            | MirType::Env
            | MirType::Out => true,
            MirType::List { .. }
            | MirType::Ref { .. }
            | MirType::Weak { .. }
            | MirType::Atomic { .. }
            | MirType::Lock { .. }
            | MirType::Fn { .. } => false,
            MirType::Array { elem, .. } | MirType::Option(elem) => {
                self.is_copy_type_inner(elem, vs, ve)
            }
            MirType::Result { ok, err } => {
                self.is_copy_type_inner(ok, vs, ve) && self.is_copy_type_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return true;
                }
                self.structs
                    .get(sid.0)
                    .is_none_or(|s| s.fields.iter().all(|f| self.is_copy_type_inner(&f.ty, vs, ve)))
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return true;
                }
                self.enums.get(eid.0).is_none_or(|e| {
                    e.variants
                        .iter()
                        .all(|v| v.fields.iter().all(|f| self.is_copy_type_inner(&f.ty, vs, ve)))
                })
            }
        }
    }

    pub(super) fn needs_drop(&self, ty: &MirType) -> bool {
        !self.is_copy_type(ty) && !matches!(ty, MirType::Atomic { .. })
    }

    pub(super) fn fresh_loan_id(&mut self) -> u32 {
        let id = *self.next_loan_id;
        *self.next_loan_id += 1;
        id
    }

    pub(super) fn push_live_end(&mut self, id: MirLocalId) {
        if let Some(scope) = self.defer_scopes.last_mut() {
            scope.cleanups.push(ScopeCleanup::LiveEnd(id));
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
            scope_depth: u32::try_from(self.defer_scopes.len()).unwrap_or(u32::MAX),
            source_expr,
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
        let should_drop = self.needs_drop(&ty);
        let id = self.alloc_local_with_source(format!("_t{n}"), ty, false, true, source_expr);
        if should_drop {
            self.push_live_end(id);
        }
        id
    }

    pub(super) fn alloc_temp_no_drop(&mut self, ty: MirType) -> MirLocalId {
        let n = self.temp_counter;
        self.temp_counter += 1;
        self.alloc_local_with_source(format!("_t{n}"), ty, false, true, None)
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
                Projection::RefDeref { .. } => {}
            }
        }
        Some(s)
    }

    fn operand_source_name(&self, op: &Operand) -> Option<String> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place_source_name(p),
            Operand::ConstInt(v, _) => Some(v.to_string()),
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
        });
        id
    }

    pub(super) fn switch_to(&mut self, bb: BlockId) {
        self.current_bb = bb;
        self.terminated = false;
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
        let line = self.line_index.line_of(span.start);
        self.emit(MirStmt::Check {
            kind,
            span,
            line,
            fact: Box::new(fact),
            proved: false,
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
        let result_ty = dest.ty.clone();
        if let Some(k) = result_ty.as_int() {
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
                    if k.is_signed() {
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

    pub(super) fn container_len_operand(
        &mut self,
        place: &Place,
        container: IndexContainer,
    ) -> Operand {
        match container {
            IndexContainer::FixedArray(len) => {
                Operand::ConstInt(i128::try_from(len).unwrap_or(0), IntKind::Int)
            }
            IndexContainer::View | IndexContainer::List => {
                let int_ty = MirType::Int(IntKind::Int);
                let len_name = self.place_source_name(place).map(|p| format!("{p}.len"));
                let len_id = self.alloc_temp_named(int_ty.clone(), len_name);
                let len_place = Place::local(len_id, int_ty);
                let len_container = if container == IndexContainer::List {
                    LenContainer::List
                } else {
                    LenContainer::View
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
            self.blocks[self.current_bb.0].stmts.push(stmt);
        }
    }

    pub(super) fn terminate(&mut self, term: Terminator) {
        if !self.terminated {
            self.blocks[self.current_bb.0].terminator = term;
            self.blocks[self.current_bb.0].term_line = self.current_line;
            self.blocks[self.current_bb.0].term_span = self.current_span;
            self.terminated = true;
        }
    }

    pub(super) fn lower_fn(mut self, hir_fn: &HirFn) -> MirFn {
        // Outer function scope holds `own` parameters so they drop at function exit.
        let mut param_cleanups = Vec::new();
        for (&pid, &mode) in self.params.iter().zip(self.param_modes.iter()) {
            if mode == ParamMode::Own && self.needs_drop(&self.locals[pid.0].ty) {
                param_cleanups.push(ScopeCleanup::LiveEnd(pid));
            }
        }
        self.defer_scopes.push(DeferScope {
            cleanups: param_cleanups,
        });
        self.lower_block(&hir_fn.body, hir_fn);
        self.pop_and_run_scope(hir_fn);
        if !self.terminated {
            if self.return_type == MirType::Void {
                self.terminate(Terminator::Return(None));
            } else {
                self.terminate(Terminator::Unreachable);
            }
        }

        MirFn {
            id: hir_fn.id,
            name: hir_fn.name.clone(),
            owner: hir_fn.owner,
            params: self.params,
            param_modes: self.param_modes,
            return_type: self.return_type,
            locals: self.locals,
            blocks: self.blocks,
            is_closure: false,
            is_own_closure: false,
            closure_captures: Vec::new(),
            is_global_init: false,
            test_assert_regions: self.test_assert_regions,
            span: hir_fn.span,
        }
    }

    pub(super) fn lower_block(&mut self, block: &HirBlock, hir_fn: &HirFn) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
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
        if !self.terminated && !scope.cleanups.is_empty() {
            let cleanups: Vec<ScopeCleanup> = scope.cleanups.into_iter().rev().collect();
            self.run_scope_cleanups(&cleanups, hir_fn);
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
        for item in cleanups {
            if self.terminated {
                break;
            }
            match item {
                ScopeCleanup::Defer(blk) => self.lower_block(blk, hir_fn),
                ScopeCleanup::LiveEnd(lid) => self.emit(MirStmt::LiveEnd { local: *lid }),
                ScopeCleanup::LoanEnd(id) => self.emit(MirStmt::LoanEnd(*id)),
            }
        }
        self.loop_stack = saved_loops;
        self.defer_scopes = saved_scopes;
    }
}
