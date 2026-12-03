//! Lowering checked HIR into CFG MIR with 1-based source line numbers.

use std::collections::HashMap;

use proto_sema::hir::{
    HirBlock, HirConst, HirExpr, HirExprKind, HirField, HirFn, HirForKind, HirMethod, HirModule,
    HirStmt, HirStmtKind, HirStringPart,
};
use proto_sema::{AssignOp, BinaryOp, FnId, IntKind, LocalId, Span, StructId, Type, UnaryOp};

use crate::ir::{
    BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, MirConst,
    MirConstInit, MirField, MirFn, MirLocal, MirLocalId, MirModule, MirPrintPart, MirStmt,
    MirStruct, MirType, Operand, Place, Projection, Rvalue, Terminator,
};

/// Lowers a type-checked `HirModule` into `MirModule`.
#[must_use]
pub fn lower(file_name: impl Into<String>, source: &str, hir: &HirModule) -> MirModule {
    let line_index = LineIndex::new(source);
    let file_name = file_name.into();

    let structs: Vec<MirStruct> = hir
        .structs
        .iter()
        .map(|s| MirStruct {
            id: s.id,
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|f| MirField {
                    name: f.name.clone(),
                    ty: lower_type(&f.ty),
                })
                .collect(),
        })
        .collect();

    let consts: Vec<MirConst> = hir.consts.iter().map(lower_const).collect();

    let mut fn_param_mut = HashMap::new();
    let mut fn_receiver_mut = HashMap::new();
    let mut entry_fn = None;
    for f in &hir.functions {
        if f.owner.is_none() && f.name == "main" {
            entry_fn = Some(f.id);
        }
        fn_param_mut.insert(
            f.id,
            f.params.iter().map(|p| p.mutable).collect::<Vec<_>>(),
        );
        fn_receiver_mut.insert(f.id, f.receiver.is_some_and(|r| r.mutable));
    }

    let functions: Vec<MirFn> = hir
        .functions
        .iter()
        .map(|f| {
            let builder = FnBuilder::new(
                f,
                &structs,
                &line_index,
                &fn_param_mut,
                &fn_receiver_mut,
            );
            builder.lower_fn(f)
        })
        .collect();

    MirModule {
        file_name,
        structs,
        consts,
        functions,
        entry_fn,
    }
}

struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    fn new(source: &str) -> Self {
        let mut line_starts = vec![0];
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self { line_starts }
    }

    /// Returns the 1-based line number for `byte_offset`.
    fn line_of(&self, byte_offset: usize) -> u32 {
        let idx = self.line_starts.partition_point(|&start| start <= byte_offset);
        u32::try_from(idx.max(1)).unwrap_or(u32::MAX)
    }
}

fn lower_type(ty: &Type) -> MirType {
    match ty {
        Type::Int(k) => MirType::Int(*k),
        Type::Bool => MirType::Bool,
        Type::String => MirType::String,
        Type::Void | Type::Error => MirType::Void,
        Type::Array { len, elem } => MirType::Array {
            len: *len,
            elem: Box::new(lower_type(elem)),
        },
        Type::View(elem) => MirType::View {
            elem: Box::new(lower_type(elem)),
        },
        Type::Struct(id) => MirType::Struct(*id),
        Type::Env => MirType::Env,
        Type::Out => MirType::Out,
    }
}

fn lower_const(c: &HirConst) -> MirConst {
    let ty = lower_type(&c.ty);
    let init = c
        .const_val
        .as_ref()
        .and_then(|cv| MirConstInit::from_const_value(cv, &ty))
        .unwrap_or_else(|| lower_const_expr(&c.value, &ty));

    MirConst {
        id: c.id,
        name: c.name.clone(),
        ty,
        init,
    }
}

fn lower_const_expr(expr: &HirExpr, ty: &MirType) -> MirConstInit {
    match &expr.kind {
        HirExprKind::IntLit(v) => {
            MirConstInit::Int(*v, ty.as_int().unwrap_or(IntKind::Int))
        }
        HirExprKind::BoolLit(b) => MirConstInit::Bool(*b),
        HirExprKind::StringLit(s) => MirConstInit::String(s.clone()),
        HirExprKind::Widen { expr: inner, to, .. }
        | HirExprKind::Convert { expr: inner, to, .. } => {
            lower_const_expr(inner, &MirType::Int(*to))
        }
        HirExprKind::ArrayLit(elems) => {
            let elem_ty = match ty {
                MirType::Array { elem, .. } => (**elem).clone(),
                _ => MirType::Int(IntKind::Int),
            };
            let lowered = elems
                .iter()
                .map(|e| lower_const_expr(e, &elem_ty))
                .collect();
            MirConstInit::Array {
                elem_ty,
                elems: lowered,
            }
        }
        HirExprKind::ArrayZero { len, elem } => MirConstInit::ArrayZero {
            len: *len,
            elem_ty: lower_type(elem),
        },
        HirExprKind::StructLit { struct_id, fields } => {
            let lowered = fields
                .iter()
                .map(|(idx, e)| (*idx, lower_const_expr(e, &lower_type(&e.ty))))
                .collect();
            MirConstInit::Struct {
                struct_id: *struct_id,
                fields: lowered,
            }
        }
        _ => MirConstInit::Int(0, IntKind::Int),
    }
}

struct LoopTargets {
    break_bb: BlockId,
    continue_bb: BlockId,
}

struct FnBuilder<'a> {
    structs: &'a [MirStruct],
    line_index: &'a LineIndex,
    fn_param_mut: &'a HashMap<FnId, Vec<bool>>,
    fn_receiver_mut: &'a HashMap<FnId, bool>,

    locals: Vec<MirLocal>,
    params: Vec<MirLocalId>,
    hir_local_map: HashMap<LocalId, (MirLocalId, bool)>,
    self_local: Option<(MirLocalId, bool, MirType)>,
    return_type: MirType,

    blocks: Vec<BasicBlock>,
    current_bb: BlockId,
    terminated: bool,
    loop_stack: Vec<LoopTargets>,
    temp_counter: usize,
}

impl<'a> FnBuilder<'a> {
    fn new(
        hir_fn: &HirFn,
        structs: &'a [MirStruct],
        line_index: &'a LineIndex,
        fn_param_mut: &'a HashMap<FnId, Vec<bool>>,
        fn_receiver_mut: &'a HashMap<FnId, bool>,
    ) -> Self {
        let mut builder = Self {
            structs,
            line_index,
            fn_param_mut,
            fn_receiver_mut,
            locals: Vec::new(),
            params: Vec::new(),
            hir_local_map: HashMap::new(),
            self_local: None,
            return_type: lower_type(&hir_fn.return_type),
            blocks: Vec::new(),
            current_bb: BlockId(0),
            terminated: false,
            loop_stack: Vec::new(),
            temp_counter: 0,
        };

        let entry = builder.new_block();
        builder.current_bb = entry;

        // Add `self` / `mut self` as the first parameter for methods.
        if let (Some(owner), Some(recv)) = (hir_fn.owner, hir_fn.receiver) {
            let struct_ty = MirType::Struct(owner);
            let param_ty = if recv.mutable {
                MirType::Ptr(Box::new(struct_ty.clone()))
            } else {
                struct_ty.clone()
            };
            let id = builder.alloc_local("self".to_string(), param_ty, true, false);
            builder.params.push(id);
            builder.self_local = Some((id, recv.mutable, struct_ty));
        }

        // Add explicit parameters.
        for p in &hir_fn.params {
            let base_ty = lower_type(&p.ty);
            // `mut` parameters are passed by pointer, EXCEPT `[]T` views which already
            // carry a mutable data pointer inside the view header struct.
            let by_ptr = p.mutable && !matches!(base_ty, MirType::View { .. });
            let param_ty = if by_ptr {
                MirType::Ptr(Box::new(base_ty))
            } else {
                base_ty
            };
            let id = builder.alloc_local(p.name.clone(), param_ty, true, false);
            builder.params.push(id);
            builder.hir_local_map.insert(p.local_id, (id, by_ptr));
        }

        builder
    }

    fn alloc_local(&mut self, name: String, ty: MirType, is_param: bool, is_temp: bool) -> MirLocalId {
        let id = MirLocalId(self.locals.len());
        self.locals.push(MirLocal {
            id,
            name,
            ty,
            is_param,
            is_temp,
        });
        id
    }

    fn alloc_temp(&mut self, ty: MirType) -> MirLocalId {
        let n = self.temp_counter;
        self.temp_counter += 1;
        self.alloc_local(format!("_t{n}"), ty, false, true)
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            terminator: Terminator::Unreachable,
        });
        id
    }

    fn switch_to(&mut self, bb: BlockId) {
        self.current_bb = bb;
        self.terminated = false;
    }

    fn emit_assign(&mut self, place: Place, rvalue: Rvalue) {
        self.emit(MirStmt::Assign {
            place,
            rvalue: Box::new(rvalue),
        });
    }

    fn emit_check(&mut self, kind: CheckKind, span: Span, fact: CheckFact) {
        let line = self.line_index.line_of(span.start);
        self.emit(MirStmt::Check {
            kind,
            span,
            line,
            fact: Box::new(fact),
        });
    }

    fn emit_checked_binary(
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

    fn container_len_operand(&mut self, place: &Place, container: IndexContainer) -> Operand {
        match container {
            IndexContainer::FixedArray(len) => {
                Operand::ConstInt(i128::try_from(len).unwrap_or(0), IntKind::Int)
            }
            IndexContainer::View => {
                let int_ty = MirType::Int(IntKind::Int);
                let len_id = self.alloc_temp(int_ty.clone());
                let len_place = Place::local(len_id, int_ty);
                self.emit_assign(
                    len_place.clone(),
                    Rvalue::Len {
                        place: place.clone(),
                        container: LenContainer::View,
                    },
                );
                Operand::Copy(len_place)
            }
        }
    }

    fn emit(&mut self, stmt: MirStmt) {
        if !self.terminated {
            self.blocks[self.current_bb.0].stmts.push(stmt);
        }
    }

    fn terminate(&mut self, term: Terminator) {
        if !self.terminated {
            self.blocks[self.current_bb.0].terminator = term;
            self.terminated = true;
        }
    }

    fn lower_fn(mut self, hir_fn: &HirFn) -> MirFn {
        self.lower_block(&hir_fn.body, hir_fn);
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
            return_type: self.return_type,
            locals: self.locals,
            blocks: self.blocks,
        }
    }

    fn lower_block(&mut self, block: &HirBlock, hir_fn: &HirFn) {
        for stmt in &block.stmts {
            if self.terminated {
                break;
            }
            self.lower_stmt(stmt, hir_fn);
        }
    }

    fn lower_stmt(&mut self, stmt: &HirStmt, hir_fn: &HirFn) {
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                let info = &hir_fn.locals[local.0];
                let ty = lower_type(&info.ty);
                if info.name == "_" {
                    let _ = self.lower_expr_operand(value, hir_fn);
                    return;
                }
                let mir_id = self.alloc_local(info.name.clone(), ty.clone(), false, false);
                self.hir_local_map.insert(*local, (mir_id, false));
                let dest = Place::local(mir_id, ty);
                self.lower_expr_into(value, dest, hir_fn);
            }
            HirStmtKind::Assign { target, op, value } => {
                let place = self.lower_place(target, hir_fn);
                if *op == AssignOp::Assign {
                    self.lower_expr_into(value, place, hir_fn);
                } else {
                    let bin_op = assign_to_binary(*op);
                    let rhs = self.lower_expr_operand(value, hir_fn);
                    let lhs = Operand::Copy(place.clone());
                    let ty = place.ty.clone();
                    self.emit_checked_binary(place, bin_op, lhs, rhs, ty, stmt.span);
                }
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                let join_bb = self.new_block();
                let mut any_reaches_join = false;

                for (idx, br) in branches.iter().enumerate() {
                    let cond = self.lower_expr_operand(&br.cond, hir_fn);
                    let then_bb = self.new_block();
                    let is_last = idx + 1 == branches.len();
                    let next_bb = if is_last && else_block.is_none() {
                        any_reaches_join = true;
                        join_bb
                    } else {
                        self.new_block()
                    };

                    self.terminate(Terminator::Branch {
                        cond,
                        then_bb,
                        else_bb: next_bb,
                    });

                    self.switch_to(then_bb);
                    self.lower_block(&br.body, hir_fn);
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }

                    if !is_last || else_block.is_some() {
                        self.switch_to(next_bb);
                    }
                }

                if let Some(eb) = else_block {
                    self.lower_block(eb, hir_fn);
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }
                }

                self.switch_to(join_bb);
                if !any_reaches_join {
                    self.terminated = true;
                }
            }
            HirStmtKind::For { kind, body } => match kind {
                HirForKind::Infinite => {
                    let header_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: header_bb,
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(header_bb));
                    }

                    self.switch_to(exit_bb);
                }
                HirForKind::While(cond_expr) => {
                    let header_bb = self.new_block();
                    let body_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    let cond = self.lower_expr_operand(cond_expr, hir_fn);
                    self.terminate(Terminator::Branch {
                        cond,
                        then_bb: body_bb,
                        else_bb: exit_bb,
                    });

                    self.switch_to(body_bb);
                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: header_bb,
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(header_bb));
                    }

                    self.switch_to(exit_bb);
                }
                HirForKind::ForRange {
                    binding,
                    start,
                    end,
                    inclusive,
                } => {
                    let info = &hir_fn.locals[binding.0];
                    let elem_ty = lower_type(&info.ty);
                    let elem_k = elem_ty.as_int().unwrap_or(IntKind::Int);
                    let bind_id =
                        self.alloc_local(info.name.clone(), elem_ty.clone(), false, false);
                    self.hir_local_map.insert(*binding, (bind_id, false));
                    let end_id = self.alloc_temp(elem_ty.clone());

                    let start_op = self.lower_expr_operand(start, hir_fn);
                    self.emit_assign(
                        Place::local(bind_id, elem_ty.clone()),
                        Rvalue::Use(start_op),
                    );
                    let end_op = self.lower_expr_operand(end, hir_fn);
                    self.emit_assign(
                        Place::local(end_id, elem_ty.clone()),
                        Rvalue::Use(end_op),
                    );

                    let header_bb = self.new_block();
                    let body_bb = self.new_block();
                    let step_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    let cond_id = self.alloc_temp(MirType::Bool);
                    let cmp_op = if *inclusive {
                        BinaryOp::LtEq
                    } else {
                        BinaryOp::Lt
                    };
                    self.emit_assign(
                        Place::local(cond_id, MirType::Bool),
                        Rvalue::Binary {
                            op: cmp_op,
                            lhs: Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                            rhs: Operand::Copy(Place::local(end_id, elem_ty.clone())),
                            operand_ty: elem_ty.clone(),
                            result_ty: MirType::Bool,
                        },
                    );
                    self.terminate(Terminator::Branch {
                        cond: Operand::Copy(Place::local(cond_id, MirType::Bool)),
                        then_bb: body_bb,
                        else_bb: exit_bb,
                    });

                    self.switch_to(body_bb);
                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: step_bb,
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(step_bb));
                    }

                    self.switch_to(step_bb);
                    if *inclusive {
                        // Guard against overflowing `MAX` on the final inclusive iteration.
                        let done_id = self.alloc_temp(MirType::Bool);
                        self.emit_assign(
                            Place::local(done_id, MirType::Bool),
                            Rvalue::Binary {
                                op: BinaryOp::Eq,
                                lhs: Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                                rhs: Operand::Copy(Place::local(end_id, elem_ty.clone())),
                                operand_ty: elem_ty.clone(),
                                result_ty: MirType::Bool,
                            },
                        );
                        let inc_bb = self.new_block();
                        self.terminate(Terminator::Branch {
                            cond: Operand::Copy(Place::local(done_id, MirType::Bool)),
                            then_bb: exit_bb,
                            else_bb: inc_bb,
                        });
                        self.switch_to(inc_bb);
                    }
                    self.emit_checked_binary(
                        Place::local(bind_id, elem_ty.clone()),
                        BinaryOp::Add,
                        Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                        Operand::ConstInt(1, elem_k),
                        elem_ty,
                        stmt.span,
                    );
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(exit_bb);
                }
                HirForKind::ForEach {
                    binding,
                    mutable,
                    iter,
                } => {
                    let iter_place = self.lower_as_addressable_place(iter, hir_fn);
                    let (container, len_container, elem_ty) = match &iter_place.ty {
                        MirType::Array { len, elem } => (
                            IndexContainer::FixedArray(*len),
                            LenContainer::FixedArray(*len),
                            (**elem).clone(),
                        ),
                        MirType::View { elem } => (
                            IndexContainer::View,
                            LenContainer::View,
                            (**elem).clone(),
                        ),
                        _ => (
                            IndexContainer::View,
                            LenContainer::View,
                            MirType::Int(IntKind::Int),
                        ),
                    };

                    let int_ty = MirType::Int(IntKind::Int);
                    let len_id = self.alloc_temp(int_ty.clone());
                    self.emit_assign(
                        Place::local(len_id, int_ty.clone()),
                        Rvalue::Len {
                            place: iter_place.clone(),
                            container: len_container,
                        },
                    );
                    let idx_id = self.alloc_temp(int_ty.clone());
                    self.emit_assign(
                        Place::local(idx_id, int_ty.clone()),
                        Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
                    );

                    let info = &hir_fn.locals[binding.0];
                    let bind_ty = if *mutable {
                        MirType::Ptr(Box::new(elem_ty.clone()))
                    } else {
                        elem_ty.clone()
                    };
                    let bind_id = self.alloc_local(info.name.clone(), bind_ty.clone(), false, false);
                    self.hir_local_map.insert(*binding, (bind_id, *mutable));

                    let header_bb = self.new_block();
                    let body_bb = self.new_block();
                    let step_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    let cond_id = self.alloc_temp(MirType::Bool);
                    self.emit_assign(
                        Place::local(cond_id, MirType::Bool),
                        Rvalue::Binary {
                            op: BinaryOp::Lt,
                            lhs: Operand::Copy(Place::local(idx_id, int_ty.clone())),
                            rhs: Operand::Copy(Place::local(len_id, int_ty.clone())),
                            operand_ty: int_ty.clone(),
                            result_ty: MirType::Bool,
                        },
                    );
                    self.terminate(Terminator::Branch {
                        cond: Operand::Copy(Place::local(cond_id, MirType::Bool)),
                        then_bb: body_bb,
                        else_bb: exit_bb,
                    });

                    self.switch_to(body_bb);
                    let idx_op = Operand::Copy(Place::local(idx_id, int_ty.clone()));
                    let len_op = Operand::Copy(Place::local(len_id, int_ty.clone()));
                    self.emit_check(
                        CheckKind::Bounds,
                        stmt.span,
                        CheckFact::InBounds {
                            index: idx_op.clone(),
                            len: len_op,
                        },
                    );
                    let mut elem_place = iter_place;
                    elem_place.projections.push(Projection::Index {
                        index: idx_op,
                        elem_ty: elem_ty.clone(),
                        container,
                    });
                    elem_place.ty = elem_ty;
                    let elem_op = if *mutable {
                        Operand::AddrOf(elem_place)
                    } else {
                        Operand::Copy(elem_place)
                    };
                    self.emit_assign(
                        Place::local(bind_id, bind_ty),
                        Rvalue::Use(elem_op),
                    );

                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: step_bb,
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(step_bb));
                    }

                    self.switch_to(step_bb);
                    self.emit_checked_binary(
                        Place::local(idx_id, int_ty.clone()),
                        BinaryOp::Add,
                        Operand::Copy(Place::local(idx_id, int_ty.clone())),
                        Operand::ConstInt(1, IntKind::Int),
                        int_ty,
                        stmt.span,
                    );
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(exit_bb);
                }
            },
            HirStmtKind::Return(opt_expr) => {
                let op = opt_expr
                    .as_ref()
                    .map(|e| self.lower_expr_operand(e, hir_fn));
                self.terminate(Terminator::Return(op));
            }
            HirStmtKind::Break => {
                if let Some(targets) = self.loop_stack.last() {
                    let target = targets.break_bb;
                    self.terminate(Terminator::Goto(target));
                }
            }
            HirStmtKind::Continue => {
                if let Some(targets) = self.loop_stack.last() {
                    let target = targets.continue_bb;
                    self.terminate(Terminator::Goto(target));
                }
            }
            HirStmtKind::Expr(expr) => {
                self.lower_expr_stmt(expr, hir_fn);
            }
        }
    }

    fn lower_expr_stmt(&mut self, expr: &HirExpr, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::MethodCall {
                method: HirMethod::OutPrint,
                args,
                ..
            } => {
                let parts = if let Some(arg) = args.first() {
                    self.lower_print_arg(&arg.value, hir_fn)
                } else {
                    Vec::new()
                };
                self.emit(MirStmt::Print { parts });
            }
            HirExprKind::Call { callee, args } => {
                let lowered_args = self.lower_call_args(*callee, args, hir_fn);
                self.emit(MirStmt::Call {
                    dest: None,
                    callee: *callee,
                    args: lowered_args,
                });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid),
                args,
            } => {
                let recv_op = self.lower_method_receiver(*fid, receiver, hir_fn);
                let mut lowered_args = Vec::with_capacity(args.len() + 1);
                lowered_args.push(recv_op);
                lowered_args.extend(self.lower_call_args(*fid, args, hir_fn));
                self.emit(MirStmt::Call {
                    dest: None,
                    callee: *fid,
                    args: lowered_args,
                });
            }
            _ => {
                let _ = self.lower_expr_operand(expr, hir_fn);
            }
        }
    }

    fn lower_print_arg(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Vec<MirPrintPart> {
        match &expr.kind {
            HirExprKind::StringLit(s) => vec![MirPrintPart::Literal(s.clone())],
            HirExprKind::StringInterp(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        HirStringPart::Literal(s) => out.push(MirPrintPart::Literal(s.clone())),
                        HirStringPart::Expr(e) => {
                            let op = self.lower_expr_operand(e, hir_fn);
                            out.push(MirPrintPart::Value {
                                operand: op,
                                ty: lower_type(&e.ty),
                            });
                        }
                    }
                }
                out
            }
            _ => {
                let op = self.lower_expr_operand(expr, hir_fn);
                vec![MirPrintPart::Value {
                    operand: op,
                    ty: lower_type(&expr.ty),
                }]
            }
        }
    }

    fn lower_place(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Place {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let (mir_id, is_deref) = self.hir_local_map[lid];
                let ty = lower_type(&expr.ty);
                if is_deref {
                    Place::deref(mir_id, ty)
                } else {
                    Place::local(mir_id, ty)
                }
            }
            HirExprKind::SelfRef => {
                let (mir_id, is_mut, ty) = self
                    .self_local
                    .clone()
                    .expect("SelfRef only valid in method with receiver");
                if is_mut {
                    Place::deref(mir_id, ty)
                } else {
                    Place::local(mir_id, ty)
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(idx),
            } => {
                let mut base = self.lower_as_addressable_place(object, hir_fn);
                let struct_id = match base.ty {
                    MirType::Struct(sid) => sid,
                    _ => StructId(0),
                };
                let field_ty = self.structs[struct_id.0].fields[*idx].ty.clone();
                base.projections.push(Projection::Field {
                    struct_id,
                    field_idx: *idx,
                    field_ty: field_ty.clone(),
                });
                base.ty = field_ty;
                base
            }
            HirExprKind::Index { object, index } => {
                let mut base = self.lower_as_addressable_place(object, hir_fn);
                let idx_op = self.lower_expr_operand(index, hir_fn);
                let (container, elem_ty) = match &base.ty {
                    MirType::Array { len, elem } => {
                        (IndexContainer::FixedArray(*len), (**elem).clone())
                    }
                    MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
                    _ => (IndexContainer::View, lower_type(&expr.ty)),
                };
                let len_op = self.container_len_operand(&base, container);
                self.emit_check(
                    CheckKind::Bounds,
                    expr.span,
                    CheckFact::InBounds {
                        index: idx_op.clone(),
                        len: len_op,
                    },
                );
                base.projections.push(Projection::Index {
                    index: idx_op,
                    elem_ty: elem_ty.clone(),
                    container,
                });
                base.ty = elem_ty;
                base
            }
            _ => self.lower_as_addressable_place(expr, hir_fn),
        }
    }

    fn lower_as_addressable_place(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Place {
        match &expr.kind {
            HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            }
            | HirExprKind::Index { .. } => self.lower_place(expr, hir_fn),
            _ => {
                let ty = lower_type(&expr.ty);
                let temp = self.alloc_temp(ty.clone());
                let place = Place::local(temp, ty);
                self.lower_expr_into(expr, place.clone(), hir_fn);
                place
            }
        }
    }

    fn lower_expr_operand(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                Operand::ConstInt(*v, k)
            }
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::Local(_) | HirExprKind::SelfRef => {
                Operand::Copy(self.lower_place(expr, hir_fn))
            }
            _ => {
                let ty = lower_type(&expr.ty);
                let temp = self.alloc_temp(ty.clone());
                let dest = Place::local(temp, ty);
                self.lower_expr_into(expr, dest.clone(), hir_fn);
                Operand::Copy(dest)
            }
        }
    }

    fn lower_expr_into(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                self.emit_assign(dest, Rvalue::Use(Operand::ConstInt(*v, k)));
            }
            HirExprKind::BoolLit(b) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(*b)));
            }
            HirExprKind::StringLit(s) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstString(s.clone())));
            }
            HirExprKind::Const(cid) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstRef(*cid)));
            }
            HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Index { .. }
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } => {
                let src = self.lower_place(expr, hir_fn);
                self.emit_assign(dest, Rvalue::Use(Operand::Copy(src)));
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => {
                let place = self.lower_as_addressable_place(object, hir_fn);
                let container = match &place.ty {
                    MirType::Array { len, .. } => LenContainer::FixedArray(*len),
                    MirType::View { .. } => LenContainer::View,
                    _ => LenContainer::String,
                };
                self.emit_assign(dest, Rvalue::Len { place, container });
            }
            HirExprKind::Field {
                field: HirField::EnvOut,
                ..
            } => {
                // `Out` is a zero-state capability value in M1.
            }
            HirExprKind::Unary { op, expr: inner } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                let ty = lower_type(&expr.ty);
                if *op == UnaryOp::Neg
                    && let Some(k) = ty.as_int()
                    && !k.is_wrapping()
                {
                    self.emit_check(
                        CheckKind::Overflow,
                        expr.span,
                        CheckFact::NegNoOverflow {
                            kind: k,
                            operand: operand.clone(),
                        },
                    );
                }
                self.emit_assign(
                    dest,
                    Rvalue::Unary {
                        op: *op,
                        operand,
                        ty,
                    },
                );
            }
            HirExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => {
                let lhs_op = self.lower_expr_operand(lhs, hir_fn);
                let rhs_bb = self.new_block();
                let false_bb = self.new_block();
                let join_bb = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: lhs_op,
                    then_bb: rhs_bb,
                    else_bb: false_bb,
                });

                self.switch_to(rhs_bb);
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                self.emit_assign(dest.clone(), Rvalue::Use(rhs_op));
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(false_bb);
                self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(join_bb);
            }
            HirExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => {
                let lhs_op = self.lower_expr_operand(lhs, hir_fn);
                let true_bb = self.new_block();
                let rhs_bb = self.new_block();
                let join_bb = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: lhs_op,
                    then_bb: true_bb,
                    else_bb: rhs_bb,
                });

                self.switch_to(true_bb);
                self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(rhs_bb);
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                self.emit_assign(dest, Rvalue::Use(rhs_op));
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(join_bb);
            }
            HirExprKind::Binary { op, lhs, rhs } => {
                let lhs_op = self.lower_expr_operand(lhs, hir_fn);
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                let operand_ty = lower_type(&lhs.ty);
                self.emit_checked_binary(dest, *op, lhs_op, rhs_op, operand_ty, expr.span);
            }
            HirExprKind::Widen {
                expr: inner,
                from,
                to,
            } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                self.emit_assign(
                    dest,
                    Rvalue::Widen {
                        operand,
                        from: *from,
                        to: *to,
                    },
                );
            }
            HirExprKind::Convert {
                expr: inner,
                from,
                to,
            } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                if from != to
                    && !to.is_wrapping()
                    && (from.min_value() < to.min_value() || from.max_value() > to.max_value())
                {
                    self.emit_check(
                        CheckKind::ConvRange,
                        expr.span,
                        CheckFact::InIntRange {
                            value: operand.clone(),
                            from: *from,
                            to: *to,
                        },
                    );
                }
                self.emit_assign(
                    dest,
                    Rvalue::Convert {
                        operand,
                        from: *from,
                        to: *to,
                    },
                );
            }
            HirExprKind::ArrayToView(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let (len, elem_ty) = match &place.ty {
                    MirType::Array { len, elem } => (*len, (**elem).clone()),
                    _ => (0, MirType::Int(IntKind::Int)),
                };
                self.emit_assign(
                    dest,
                    Rvalue::ArrayToView {
                        place,
                        len,
                        elem_ty,
                    },
                );
            }
            HirExprKind::Slice {
                object,
                start,
                end,
                inclusive,
            } => {
                let place = self.lower_as_addressable_place(object, hir_fn);
                let (container, elem_ty) = match &place.ty {
                    MirType::Array { len, elem } => {
                        (IndexContainer::FixedArray(*len), (**elem).clone())
                    }
                    MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
                    _ => (IndexContainer::View, MirType::Int(IntKind::Int)),
                };
                let len_op = self.container_len_operand(&place, container);
                let start_op = start.as_deref().map_or_else(
                    || Operand::ConstInt(0, IntKind::Int),
                    |s| self.lower_expr_operand(s, hir_fn),
                );
                let end_op = end
                    .as_deref()
                    .map_or_else(|| len_op.clone(), |e| self.lower_expr_operand(e, hir_fn));
                self.emit_check(
                    CheckKind::Bounds,
                    expr.span,
                    CheckFact::SliceInBounds {
                        start: start_op.clone(),
                        end: end_op.clone(),
                        len: len_op,
                        inclusive: *inclusive,
                    },
                );
                self.emit_assign(
                    dest,
                    Rvalue::Slice {
                        place,
                        container,
                        elem_ty,
                        start: start_op,
                        end: end_op,
                        inclusive: *inclusive,
                    },
                );
            }
            HirExprKind::Call { callee, args } => {
                let lowered_args = self.lower_call_args(*callee, args, hir_fn);
                self.emit(MirStmt::Call {
                    dest: Some(dest),
                    callee: *callee,
                    args: lowered_args,
                });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid),
                args,
            } => {
                let recv_op = self.lower_method_receiver(*fid, receiver, hir_fn);
                let mut lowered_args = Vec::with_capacity(args.len() + 1);
                lowered_args.push(recv_op);
                lowered_args.extend(self.lower_call_args(*fid, args, hir_fn));
                self.emit(MirStmt::Call {
                    dest: Some(dest),
                    callee: *fid,
                    args: lowered_args,
                });
            }
            HirExprKind::MethodCall {
                method: HirMethod::OutPrint,
                args,
                ..
            } => {
                let parts = if let Some(arg) = args.first() {
                    self.lower_print_arg(&arg.value, hir_fn)
                } else {
                    Vec::new()
                };
                self.emit(MirStmt::Print { parts });
            }
            HirExprKind::ArrayLit(elems) => {
                let elem_ty = match &dest.ty {
                    MirType::Array { elem, .. } => (**elem).clone(),
                    _ => MirType::Int(IntKind::Int),
                };
                let lowered = elems
                    .iter()
                    .map(|e| self.lower_expr_operand(e, hir_fn))
                    .collect();
                self.emit_assign(
                    dest,
                    Rvalue::ArrayLit {
                        elem_ty,
                        elems: lowered,
                    },
                );
            }
            HirExprKind::ArrayZero { len, elem } => {
                self.emit_assign(
                    dest,
                    Rvalue::ArrayZero {
                        len: *len,
                        elem_ty: lower_type(elem),
                    },
                );
            }
            HirExprKind::StructLit { struct_id, fields } => {
                let lowered = fields
                    .iter()
                    .map(|(idx, e)| (*idx, self.lower_expr_operand(e, hir_fn)))
                    .collect();
                self.emit_assign(
                    dest,
                    Rvalue::StructLit {
                        struct_id: *struct_id,
                        fields: lowered,
                    },
                );
            }
            HirExprKind::StringInterp(_) | HirExprKind::Error => {}
        }
    }

    fn lower_method_receiver(&mut self, fid: FnId, receiver: &HirExpr, hir_fn: &HirFn) -> Operand {
        if self.fn_receiver_mut.get(&fid).copied().unwrap_or(false) {
            Operand::AddrOf(self.lower_place(receiver, hir_fn))
        } else {
            self.lower_expr_operand(receiver, hir_fn)
        }
    }

    fn lower_call_args(
        &mut self,
        fid: FnId,
        args: &[proto_sema::hir::HirCallArg],
        hir_fn: &HirFn,
    ) -> Vec<Operand> {
        let mut_flags = self.fn_param_mut.get(&fid);
        args.iter()
            .enumerate()
            .map(|(idx, arg)| {
                let param_mut = mut_flags
                    .and_then(|v| v.get(idx))
                    .copied()
                    .unwrap_or(arg.mutable);
                let arg_ty = lower_type(&arg.value.ty);
                // Views (`[]T`) are passed by value (the header struct already holds a mutable pointer).
                if param_mut && !matches!(arg_ty, MirType::View { .. }) {
                    Operand::AddrOf(self.lower_place(&arg.value, hir_fn))
                } else {
                    self.lower_expr_operand(&arg.value, hir_fn)
                }
            })
            .collect()
    }
}

const fn assign_to_binary(op: AssignOp) -> BinaryOp {
    match op {
        AssignOp::AddAssign => BinaryOp::Add,
        AssignOp::SubAssign => BinaryOp::Sub,
        AssignOp::MulAssign => BinaryOp::Mul,
        AssignOp::DivAssign => BinaryOp::Div,
        AssignOp::RemAssign => BinaryOp::Rem,
        AssignOp::BitAndAssign => BinaryOp::BitAnd,
        AssignOp::BitOrAssign => BinaryOp::BitOr,
        AssignOp::BitXorAssign => BinaryOp::BitXor,
        AssignOp::ShlAssign => BinaryOp::Shl,
        AssignOp::ShrAssign => BinaryOp::Shr,
        AssignOp::Assign => BinaryOp::Add,
    }
}
