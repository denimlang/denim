//! Lowering of MIR statements, runtime checks, places, and operands to C11 AST.

use std::collections::HashSet;

use denim_mir::{
    BinaryOp, CheckFact, IndexContainer, MirFn, MirLocalId, MirPrintPart, MirStmt, MirType,
    Operand, Place, PlaceBase, Projection, Rvalue, UnaryOp,
};
use denim_sema::IntKind;

use crate::c_ast::{CCheck, CExpr, CFmtPart, CInit, CStmt, CType, CWrapOp, RuntimeHelper};

use super::liveness::{
    place_indexes_zero_array, rvalue_has_side_effect, rvalue_indexes_zero_array,
};
use super::{Emitter, field_access, local_c_name, operand_int_kind};

impl Emitter<'_> {
    /// Fuses an unproved arithmetic overflow `Check` with the immediately following matching
    /// `Assign` so a single checked helper call computes both the value and overflow check.
    pub(super) fn try_emit_fused_checked_arith(
        &mut self,
        f: &MirFn,
        check_stmt: &MirStmt,
        next_stmt: &MirStmt,
        cur_line: u32,
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) -> bool {
        let MirStmt::Check {
            fact,
            certified: false,
            check_id,
            ..
        } = check_stmt
        else {
            return false;
        };
        let MirStmt::Assign { place, rvalue, .. } = next_stmt else {
            return false;
        };
        if place_indexes_zero_array(place) {
            return false;
        }
        let call = match (fact.as_ref(), rvalue.as_ref()) {
            (
                CheckFact::ArithNoOverflow { op, kind, lhs, rhs },
                Rvalue::Binary {
                    op: op2,
                    lhs: lhs2,
                    rhs: rhs2,
                    result_ty,
                    ..
                },
            ) if op == op2 && lhs == lhs2 && rhs == rhs2 && *result_ty == MirType::Int(*kind) => {
                let (prefix, helper) = match op {
                    BinaryOp::Add => ("denim_rt_check_add", RuntimeHelper::CheckAdd(*kind)),
                    BinaryOp::Sub => ("denim_rt_check_sub", RuntimeHelper::CheckSub(*kind)),
                    BinaryOp::Mul => ("denim_rt_check_mul", RuntimeHelper::CheckMul(*kind)),
                    _ => return false,
                };
                self.helpers.insert(helper);
                CExpr::Call {
                    callee: format!("{prefix}_{}", kind.name()),
                    args: vec![
                        self.emit_operand(f, lhs),
                        self.emit_operand(f, rhs),
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(cur_line), IntKind::I32),
                        CExpr::IntLit(i128::from(*check_id), IntKind::I32),
                    ],
                }
            }
            (
                CheckFact::NegNoOverflow { kind, operand },
                Rvalue::Unary {
                    op: UnaryOp::Neg,
                    operand: op2,
                    ty,
                },
            ) if operand == op2 && *ty == MirType::Int(*kind) => {
                self.helpers.insert(RuntimeHelper::CheckNeg(*kind));
                CExpr::Call {
                    callee: format!("denim_rt_check_neg_{}", kind.name()),
                    args: vec![
                        self.emit_operand(f, operand),
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(cur_line), IntKind::I32),
                        CExpr::IntLit(i128::from(*check_id), IntKind::I32),
                    ],
                }
            }
            _ => return false,
        };
        if self.is_dead_plain_local(place, live_locals) {
            out.push(CStmt::Expr(call));
        } else {
            let lhs = self.emit_place(f, place);
            out.push(CStmt::Assign { lhs, rhs: call });
        }
        true
    }

    fn record_test_err_offset(
        &self,
        rvalue: &Rvalue,
        span: denim_sema::Span,
        out: &mut Vec<CStmt>,
    ) {
        if self.cur_is_test_fn && matches!(rvalue, Rvalue::ResultErr(_)) {
            out.push(CStmt::Assign {
                lhs: CExpr::Ident("denim_rt_test_err_offset".to_string()),
                rhs: CExpr::IntLit(i128::try_from(span.start).unwrap_or(0), IntKind::U64),
            });
        }
    }

    pub(super) fn emit_stmt(
        &mut self,
        f: &MirFn,
        stmt: &MirStmt,
        cur_line: u32,
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        match stmt {
            MirStmt::Assign {
                place,
                rvalue,
                span,
                ..
            } => {
                self.record_test_err_offset(rvalue, *span, out);
                self.emit_assign_stmt(f, place, rvalue, cur_line, live_locals, out);
            }
            MirStmt::Check {
                fact,
                certified,
                check_id,
                ..
            } => {
                if !*certified {
                    self.emit_check_stmt(f, cur_line, *check_id, fact, out);
                }
            }
            MirStmt::Call {
                dest, callee, args, ..
            } => self.emit_call_stmt(f, dest.as_ref(), *callee, args, cur_line, live_locals, out),
            MirStmt::CallIndirect {
                dest, callee, args, ..
            } => self.emit_call_indirect_stmt(f, dest.as_ref(), callee, args, live_locals, out),
            MirStmt::ListPush { .. }
            | MirStmt::ListInsert { .. }
            | MirStmt::ListClear { .. }
            | MirStmt::ListTruncate { .. }
            | MirStmt::ListReserve { .. } => self.emit_list_stmt(f, stmt, cur_line, out),
            MirStmt::Swap { a, b, ty, .. } => {
                let helper = self.ensure_swap_helper(ty);
                let a_expr = self.emit_place(f, a);
                let b_expr = self.emit_place(f, b);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(a_expr)),
                        CExpr::AddrOf(Box::new(b_expr)),
                    ],
                }));
            }
            MirStmt::AtomicStore { place, value, .. } => {
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Assign {
                    lhs: field_access(p_expr, "val"),
                    rhs: v_expr,
                });
            }
            MirStmt::LockSet {
                place,
                inner_ty,
                value,
                ..
            } => {
                let helper = self.ensure_lock_set_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), v_expr],
                }));
            }
            MirStmt::Drop { place, ty } => {
                if !self.mir.needs_drop(ty) {
                    return;
                }
                let drop_fn = self.ensure_drop_helper(ty);
                let p_expr = self.emit_place(f, place);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: drop_fn,
                    args: vec![CExpr::AddrOf(Box::new(p_expr))],
                }));
            }
            MirStmt::RefMakeMutEnd { value } => self.emit_ref_make_mut_end(f, value, out),
            MirStmt::LoanStart { .. }
            | MirStmt::LoanEnd(_)
            | MirStmt::LiveEnd { .. }
            | MirStmt::ConceptCall { .. } => {
                // Stripped by `denim-lower` (no-op if emitted directly without `denim-lower`).
            }
            MirStmt::ContextPush {
                kind,
                value,
                slot_id,
                ..
            } => self.emit_context_push(f, *kind, value, *slot_id, out),
            MirStmt::ContextPop { kind, slot_id, .. } => {
                self.emit_context_pop(*kind, *slot_id, out)
            }
            MirStmt::Print {
                parts, to_stderr, ..
            } => self.emit_print_stmt(f, parts, *to_stderr, out),
            MirStmt::RawWrite { ptr, value, .. } => {
                let p_expr = self.emit_operand(f, ptr);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Assign {
                    lhs: CExpr::Deref(Box::new(p_expr)),
                    rhs: v_expr,
                });
            }
        }
    }

    fn emit_context_push(
        &mut self,
        f: &MirFn,
        kind: denim_mir::CapKind,
        value: &Operand,
        slot_id: u32,
        out: &mut Vec<CStmt>,
    ) {
        self.mark_cap_context_needed();
        let save_name = format!("denim_ctx_save_{slot_id}");
        let cap_ty = self.lower_type(&MirType::Cap(kind));
        if !self.cur_extra_locals.iter().any(|(n, _)| n == &save_name) {
            self.cur_extra_locals.push((save_name.clone(), cap_ty));
        }
        let slot_expr = field_access(CExpr::Ident("denim_rt_ctx".to_string()), kind.field_name());
        let val_expr = self.emit_operand(f, value);
        out.push(CStmt::Assign {
            lhs: CExpr::Ident(save_name),
            rhs: slot_expr.clone(),
        });
        out.push(CStmt::Assign {
            lhs: slot_expr,
            rhs: val_expr,
        });
    }

    fn emit_context_pop(&mut self, kind: denim_mir::CapKind, slot_id: u32, out: &mut Vec<CStmt>) {
        self.mark_cap_context_needed();
        let save_name = format!("denim_ctx_save_{slot_id}");
        let slot_expr = field_access(CExpr::Ident("denim_rt_ctx".to_string()), kind.field_name());
        out.push(CStmt::Assign {
            lhs: slot_expr,
            rhs: CExpr::Ident(save_name),
        });
    }

    fn is_dead_plain_local(&self, place: &Place, live_locals: &HashSet<MirLocalId>) -> bool {
        place.ty == MirType::Void
            || (place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(id) if !live_locals.contains(&id) && !self.cur_captures.contains_key(&id)))
    }

    fn emit_print_stmt(
        &mut self,
        f: &MirFn,
        parts: &[MirPrintPart],
        to_stderr: bool,
        out: &mut Vec<CStmt>,
    ) {
        self.emit_fmt_print(f, parts, to_stderr, out);
    }

    fn emit_assign_stmt(
        &mut self,
        f: &MirFn,
        place: &Place,
        rvalue: &Rvalue,
        effective_line: u32,
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        if place.projections.is_empty()
            && let PlaceBase::Local(id) = place.base
            && self.cur_const_aliases.contains_key(&id)
        {
            return;
        }
        if let Rvalue::Format { kind, parts } = rvalue {
            let dest = (!self.is_dead_plain_local(place, live_locals)).then_some(place);
            self.emit_fmt_assign(f, dest, kind, parts, effective_line, out);
            return;
        }
        if let Rvalue::ListLit { elem_ty, elems } = rvalue {
            let dest = (!self.is_dead_plain_local(place, live_locals)).then_some(place);
            self.emit_list_lit_assign(f, dest, elem_ty, elems, effective_line, out);
            return;
        }
        if self.is_dead_plain_local(place, live_locals) {
            if rvalue_has_side_effect(rvalue) {
                let rhs = self.emit_rvalue(f, rvalue, &place.ty, effective_line);
                out.push(CStmt::Expr(rhs));
            }
            return;
        }
        if place_indexes_zero_array(place) || rvalue_indexes_zero_array(rvalue) {
            self.needs_trap = true;
            self.needs_stdio_h = true;
            self.needs_stdlib_h = true;
            out.push(CStmt::Trap {
                file: self.cur_file.clone(),
                line: effective_line,
                use_call_loc: false,
                check_id: 0,
                message: "index out of bounds for length 0".to_string(),
            });
            return;
        }
        let lhs = self.emit_place(f, place);
        if let Rvalue::MakeClosure {
            fn_id,
            is_own: false,
            captures,
            fn_ty,
            ..
        } = rvalue
            && !captures.is_empty()
        {
            self.emit_stack_borrowing_closure(f, lhs, *fn_id, captures, fn_ty, out);
            return;
        }
        let rhs = self.emit_rvalue(f, rvalue, &place.ty, effective_line);
        if lhs == rhs {
            // `x = x` does nothing, and clang rejects it under `-Wself-assign`.
            out.push(CStmt::Expr(CExpr::Cast {
                ty: CType::Void,
                expr: Box::new(rhs),
            }));
            return;
        }
        out.push(CStmt::Assign { lhs, rhs });
    }

    /// Emits direct heap allocation + element stores for `Rvalue::ListLit`:
    /// allocates once via `denim_rt_list_alloc_<E>` and writes each element straight
    /// into `target.data[i]` with no intermediate stack array or copy loop.
    fn emit_list_lit_assign(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        elem_ty: &MirType,
        elems: &[Operand],
        line: u32,
        out: &mut Vec<CStmt>,
    ) {
        if elems.is_empty() {
            if let Some(place) = dest {
                let lhs = self.emit_place(f, place);
                let rhs = self.emit_rvalue(
                    f,
                    &Rvalue::ListZero {
                        elem_ty: elem_ty.clone(),
                    },
                    &place.ty,
                    line,
                );
                out.push(CStmt::Assign { lhs, rhs });
            }
            return;
        }
        let helper = self.ensure_list_alloc_helper(elem_ty);
        let alloc_call = CExpr::Call {
            callee: helper,
            args: vec![
                CExpr::IntLit(i128::try_from(elems.len()).unwrap_or(0), IntKind::Int),
                CExpr::StringLit(self.cur_file.clone()),
                CExpr::IntLit(i128::from(line), IntKind::I32),
            ],
        };

        let direct_local = dest.filter(|p| {
            p.projections.is_empty()
                && matches!(p.base, PlaceBase::Local(id)
                    if !elems.iter().any(|e| operand_mentions_local(e, id)))
        });

        let (target_expr, assign_dest) = if let Some(p) = direct_local {
            (self.emit_place(f, p), None)
        } else {
            let list_c_ty = self.lower_type(&MirType::List {
                elem: Box::new(elem_ty.clone()),
            });
            let tmp_name = format!("denim_ll_{}", self.cur_extra_locals.len());
            self.cur_extra_locals.push((tmp_name.clone(), list_c_ty));
            (CExpr::Ident(tmp_name), dest)
        };

        out.push(CStmt::Assign {
            lhs: target_expr.clone(),
            rhs: alloc_call,
        });
        for (i, elem) in elems.iter().enumerate() {
            let val = self.emit_operand(f, elem);
            out.push(CStmt::Assign {
                lhs: CExpr::Index {
                    arr: Box::new(field_access(target_expr.clone(), "data")),
                    index: Box::new(CExpr::IntLit(i128::try_from(i).unwrap_or(0), IntKind::Int)),
                },
                rhs: val,
            });
        }
        if let Some(p) = assign_dest {
            let lhs = self.emit_place(f, p);
            out.push(CStmt::Assign {
                lhs,
                rhs: target_expr,
            });
        }
    }

    /// Emits a borrowing closure with its capture environment on the stack (no heap alloc, no drop).
    fn emit_stack_borrowing_closure(
        &mut self,
        f: &MirFn,
        lhs: CExpr,
        fn_id: denim_sema::FnId,
        captures: &[denim_mir::MirCaptureInit],
        fn_ty: &MirType,
        out: &mut Vec<CStmt>,
    ) {
        self.needs_stddef_h = true;
        let c_fn_ty = self.lower_type(fn_ty);
        let env_name = self.ensure_closure_env_type(fn_id);
        let env_ty = CType::Named(env_name);
        let cenv_name = format!("denim_cenv_{}", self.cur_extra_locals.len());
        self.cur_extra_locals
            .push((cenv_name.clone(), env_ty.clone()));

        let cap_fields: Vec<(String, CInit)> = captures
            .iter()
            .enumerate()
            .map(|(i, c)| {
                (
                    format!("cap_{i}"),
                    CInit::Expr(self.emit_closure_capture_operand(f, fn_id, false, i, c)),
                )
            })
            .collect();
        out.push(CStmt::Assign {
            lhs: CExpr::Ident(cenv_name.clone()),
            rhs: CExpr::CompoundLit {
                ty: env_ty,
                init: Box::new(CInit::StructFields(cap_fields)),
            },
        });
        out.push(CStmt::Assign {
            lhs,
            rhs: CExpr::CompoundLit {
                ty: c_fn_ty,
                init: Box::new(CInit::StructFields(vec![
                    (
                        "fn".to_string(),
                        CInit::Expr(CExpr::Ident(self.fn_c_names[fn_id.0].clone())),
                    ),
                    (
                        "env".to_string(),
                        CInit::Expr(CExpr::Cast {
                            ty: CType::VoidPtr,
                            expr: Box::new(CExpr::AddrOf(Box::new(CExpr::Ident(cenv_name)))),
                        }),
                    ),
                    (
                        "drop".to_string(),
                        CInit::Expr(CExpr::Ident("NULL".to_string())),
                    ),
                    (
                        "clone".to_string(),
                        CInit::Expr(CExpr::Ident("NULL".to_string())),
                    ),
                ])),
            },
        });
    }

    fn emit_check_stmt(
        &mut self,
        f: &MirFn,
        line: u32,
        check_id: u32,
        fact: &CheckFact,
        out: &mut Vec<CStmt>,
    ) {
        if let CheckFact::Assert {
            origin: denim_mir::AssertOrigin::EntryAssume,
            ..
        } = fact
        {
            return;
        }
        if let CheckFact::Assert { cond, message, .. } = fact
            && !message.is_empty()
        {
            self.needs_trap = true;
            self.needs_stdio_h = true;
            self.needs_stdlib_h = true;
            let use_call_loc = f.is_rule_check_fn();
            let trap_stmt = if message.len() == 1
                && let MirPrintPart::Literal(msg) = &message[0]
            {
                CStmt::Trap {
                    file: self.cur_file.clone(),
                    line,
                    use_call_loc,
                    check_id,
                    message: msg.clone(),
                }
            } else {
                let (fmt_parts, args) = self.build_fmt_parts(f, message, false);
                CStmt::TrapFmt {
                    file: self.cur_file.clone(),
                    line,
                    use_call_loc,
                    check_id,
                    fmt_parts,
                    args,
                }
            };
            let cond_c = self.emit_operand(f, cond);
            out.push(CStmt::If {
                cond: CExpr::BoolNot(Box::new(cond_c)),
                then_body: vec![trap_stmt],
                else_body: Vec::new(),
            });
            return;
        }
        if let CheckFact::Panic { parts } = fact {
            self.needs_trap = true;
            self.needs_stdio_h = true;
            self.needs_stdlib_h = true;
            if parts.len() == 1
                && let MirPrintPart::Literal(msg) = &parts[0]
            {
                out.push(CStmt::Trap {
                    file: self.cur_file.clone(),
                    line,
                    use_call_loc: false,
                    check_id,
                    message: msg.clone(),
                });
            } else if parts.iter().any(|p| {
                matches!(
                    p,
                    MirPrintPart::Value { spec: Some(_), .. }
                        | MirPrintPart::Value {
                            debug_label: Some(_),
                            ..
                        }
                ) || matches!(
                    p,
                    MirPrintPart::Value { ty, .. }
                        if !matches!(ty, MirType::Int(_) | MirType::Bool | MirType::String)
                )
            }) {
                self.emit_fmt_panic(f, parts, line, check_id, out);
            } else {
                let (fmt_parts, args) = self.build_fmt_parts(f, parts, false);
                out.push(CStmt::TrapFmt {
                    file: self.cur_file.clone(),
                    line,
                    use_call_loc: false,
                    check_id,
                    fmt_parts,
                    args,
                });
            }
        } else {
            let check = self.emit_check(f, line, fact);
            out.push(CStmt::Check(Box::new(check), check_id));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_call_stmt(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        callee: denim_sema::FnId,
        args: &[Operand],
        cur_line: u32,
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        let mut c_args = Vec::with_capacity(args.len() + 2);
        for (i, a) in args.iter().enumerate() {
            let pass_const_ptr = self.const_ptr_params[callee.0]
                .get(i)
                .copied()
                .unwrap_or(false);
            if pass_const_ptr {
                let callee_fn = &self.mir.functions[callee.0];
                let param_ty = callee_fn.locals[callee_fn.params[i].0].ty.clone();
                let mode = callee_fn
                    .param_modes
                    .get(i)
                    .copied()
                    .unwrap_or(denim_sema::ParamMode::Read);
                let is_borrow_ptr = super::opt::param_passes_by_borrow_ptr(
                    self.mir,
                    mode,
                    &param_ty,
                    &callee_fn.return_type,
                );
                c_args.push(self.emit_const_ptr_call_arg(f, &param_ty, is_borrow_ptr, a, out));
            } else {
                c_args.push(self.emit_operand(f, a));
            }
        }
        if self.mir.functions[callee.0].is_rule_check_fn() {
            c_args.push(CExpr::StringLit(self.cur_file.clone()));
            c_args.push(CExpr::IntLit(i128::from(cur_line), IntKind::I32));
        }
        let call = CExpr::Call {
            callee: self.fn_c_names[callee.0].clone(),
            args: c_args,
        };
        self.emit_call_result(f, dest, call, live_locals, out);
    }

    fn emit_call_indirect_stmt(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        callee: &Operand,
        args: &[Operand],
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        let fn_sig = match callee {
            Operand::Copy(p) | Operand::Move(p) => match &p.ty {
                MirType::Fn { params, ret, .. } => Some((params.clone(), (**ret).clone())),
                _ => None,
            },
            Operand::FnRef(fid) => match self.fn_type_of_mir_fn(*fid) {
                MirType::Fn { params, ret, .. } => Some((params, *ret)),
                _ => None,
            },
            _ => None,
        };
        let callee_c = self.emit_operand(f, callee);
        let fn_ptr = field_access(callee_c.clone(), "fn");
        let env_ptr = field_access(callee_c, "env");
        let mut c_args = Vec::with_capacity(args.len() + 1);
        c_args.push(env_ptr);
        for (i, a) in args.iter().enumerate() {
            if let Some((ref params, ref ret)) = fn_sig
                && let Some(p) = params.get(i)
                && super::opt::param_passes_by_borrow_ptr(self.mir, p.mode, &p.ty, ret)
            {
                c_args.push(self.emit_const_ptr_call_arg(f, &p.ty, true, a, out));
            } else {
                c_args.push(self.emit_operand(f, a));
            }
        }
        let call = CExpr::CallIndirect {
            fn_expr: Box::new(fn_ptr),
            args: c_args,
        };
        self.emit_call_result(f, dest, call, live_locals, out);
    }

    fn emit_call_result(
        &mut self,
        f: &MirFn,
        dest: Option<&Place>,
        call: CExpr,
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        if let Some(d) = dest
            && !self.is_dead_plain_local(d, live_locals)
        {
            let lhs = self.emit_place(f, d);
            out.push(CStmt::Assign { lhs, rhs: call });
        } else {
            out.push(CStmt::Expr(call));
        }
    }

    fn emit_list_stmt(&mut self, f: &MirFn, stmt: &MirStmt, cur_line: u32, out: &mut Vec<CStmt>) {
        match stmt {
            MirStmt::ListPush {
                place,
                elem_ty,
                value,
                ..
            } => {
                let helper = self.ensure_list_push_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        v_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(cur_line), IntKind::I32),
                    ],
                }));
            }
            MirStmt::ListInsert {
                place,
                elem_ty,
                index,
                value,
                ..
            } => {
                let helper = self.ensure_list_insert_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                let i_expr = self.emit_operand(f, index);
                let v_expr = self.emit_operand(f, value);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        i_expr,
                        v_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(cur_line), IntKind::I32),
                    ],
                }));
            }
            MirStmt::ListClear { place, elem_ty, .. } => {
                let helper = self.ensure_list_clear_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr))],
                }));
            }
            MirStmt::ListTruncate {
                place,
                elem_ty,
                new_len,
                ..
            } => {
                let helper = self.ensure_list_truncate_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                let len_expr = self.emit_operand(f, new_len);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        len_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(cur_line), IntKind::I32),
                    ],
                }));
            }
            MirStmt::ListReserve {
                place,
                elem_ty,
                cap,
                ..
            } => {
                let helper = self.ensure_list_reserve_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                let cap_expr = self.emit_operand(f, cap);
                out.push(CStmt::Expr(CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        cap_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(cur_line), IntKind::I32),
                    ],
                }));
            }
            _ => unreachable!("only list statements dispatched here"),
        }
    }

    fn build_fmt_parts(
        &mut self,
        f: &MirFn,
        parts: &[MirPrintPart],
        trailing_newline: bool,
    ) -> (Vec<CFmtPart>, Vec<CExpr>) {
        let mut fmt_parts = Vec::new();
        let mut args = Vec::new();

        for part in parts {
            match part {
                MirPrintPart::Literal(s) => {
                    let escaped = s.replace('%', "%%");
                    fmt_parts.push(CFmtPart::Literal(escaped));
                }
                MirPrintPart::Value { operand, ty, .. } => {
                    let expr = self.emit_operand(f, operand);
                    match ty {
                        MirType::Int(k) => {
                            self.needs_inttypes_h = true;
                            push_int_fmt_part(*k, expr, &mut fmt_parts, &mut args);
                        }
                        MirType::Bool => {
                            fmt_parts.push(CFmtPart::Literal("%s".to_string()));
                            args.push(CExpr::Ternary {
                                cond: Box::new(expr),
                                then_expr: Box::new(CExpr::StringLit("true".to_string())),
                                else_expr: Box::new(CExpr::StringLit("false".to_string())),
                            });
                        }
                        MirType::String => {
                            fmt_parts.push(CFmtPart::Literal("%.*s".to_string()));
                            if let Operand::ConstString(lit) = operand {
                                args.push(CExpr::CastToCInt(Box::new(CExpr::IntLit(
                                    i128::try_from(lit.len()).unwrap_or(0),
                                    IntKind::Int,
                                ))));
                                args.push(CExpr::StringLit(lit.clone()));
                            } else {
                                let data_fn = self.ensure_str_data_helper();
                                args.push(CExpr::CastToCInt(Box::new(field_access(
                                    expr.clone(),
                                    "len",
                                ))));
                                args.push(CExpr::Call {
                                    callee: data_fn,
                                    args: vec![expr],
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if trailing_newline {
            fmt_parts.push(CFmtPart::Literal("\n".to_string()));
        }
        (fmt_parts, args)
    }

    fn emit_check(&mut self, f: &MirFn, line: u32, fact: &CheckFact) -> CCheck {
        let file = self.cur_file.clone();
        match fact {
            CheckFact::ArithNoOverflow { op, kind, lhs, rhs } => {
                let (wop, helper) = match op {
                    BinaryOp::Add => (CWrapOp::Add, RuntimeHelper::CheckAdd(*kind)),
                    BinaryOp::Sub => (CWrapOp::Sub, RuntimeHelper::CheckSub(*kind)),
                    BinaryOp::Mul => (CWrapOp::Mul, RuntimeHelper::CheckMul(*kind)),
                    _ => unreachable!(),
                };
                self.helpers.insert(helper);
                CCheck::ArithOverflow {
                    op: wop,
                    kind: *kind,
                    lhs: self.emit_operand(f, lhs),
                    rhs: self.emit_operand(f, rhs),
                    file,
                    line,
                }
            }
            CheckFact::NegNoOverflow { kind, operand } => {
                self.helpers.insert(RuntimeHelper::CheckNeg(*kind));
                CCheck::NegOverflow {
                    kind: *kind,
                    expr: self.emit_operand(f, operand),
                    file,
                    line,
                }
            }
            CheckFact::DivNoOverflow { kind, lhs, rhs } => {
                self.helpers.insert(RuntimeHelper::CheckDivOverflow(*kind));
                CCheck::DivOverflow {
                    kind: *kind,
                    lhs: self.emit_operand(f, lhs),
                    rhs: self.emit_operand(f, rhs),
                    file,
                    line,
                }
            }
            CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
                self.helpers.insert(RuntimeHelper::CheckShlOverflow(*kind));
                let rhs_unsigned64 =
                    matches!(operand_int_kind(f, rhs), Some(IntKind::U64 | IntKind::W64));
                CCheck::ShlOverflow {
                    kind: *kind,
                    lhs: self.emit_operand(f, lhs),
                    rhs: self.emit_operand(f, rhs),
                    rhs_unsigned64,
                    file,
                    line,
                }
            }
            CheckFact::NonZero {
                kind,
                divisor,
                is_rem,
            } => {
                self.helpers.insert(RuntimeHelper::CheckDivZero {
                    kind: *kind,
                    is_rem: *is_rem,
                });
                CCheck::DivZero {
                    kind: *kind,
                    divisor: self.emit_operand(f, divisor),
                    is_rem: *is_rem,
                    file,
                    line,
                }
            }
            CheckFact::ShiftInRange { kind, shift } => {
                self.helpers.insert(RuntimeHelper::CheckShiftRange(*kind));
                let shift_unsigned64 = matches!(
                    operand_int_kind(f, shift),
                    Some(IntKind::U64 | IntKind::W64)
                );
                CCheck::ShiftRange {
                    kind: *kind,
                    shift: self.emit_operand(f, shift),
                    shift_unsigned64,
                    file,
                    line,
                }
            }
            CheckFact::InBounds { .. }
            | CheckFact::SliceInBounds { .. }
            | CheckFact::InIntRange { .. }
            | CheckFact::Assert { .. }
            | CheckFact::DisjointRanges { .. } => {
                self.emit_bounds_or_conv_check(f, line, fact, file)
            }
            CheckFact::Panic { .. } => unreachable!("Panic handled directly in emit_stmt"),
        }
    }

    fn emit_bounds_or_conv_check(
        &mut self,
        f: &MirFn,
        line: u32,
        fact: &CheckFact,
        file: String,
    ) -> CCheck {
        match fact {
            CheckFact::InBounds { index, len } => {
                self.helpers.insert(RuntimeHelper::CheckBounds);
                CCheck::Bounds {
                    index: self.emit_operand(f, index),
                    len: self.emit_operand(f, len),
                    file,
                    line,
                }
            }
            CheckFact::SliceInBounds {
                start,
                end,
                len,
                inclusive,
            } => {
                self.helpers.insert(RuntimeHelper::CheckSlice);
                CCheck::SliceBounds {
                    start: self.emit_operand(f, start),
                    end: self.emit_operand(f, end),
                    len: self.emit_operand(f, len),
                    inclusive: *inclusive,
                    file,
                    line,
                }
            }
            CheckFact::InIntRange { value, from, to } => {
                self.helpers.insert(RuntimeHelper::CheckConvert {
                    from: *from,
                    to: *to,
                });
                CCheck::ConvRange {
                    expr: CExpr::read_int(self.emit_operand(f, value), *from),
                    from: *from,
                    to: *to,
                    file,
                    line,
                }
            }
            CheckFact::Assert { cond, .. } => {
                self.helpers.insert(RuntimeHelper::CheckAssert);
                CCheck::Assert {
                    cond: self.emit_operand(f, cond),
                    file,
                    line,
                }
            }
            CheckFact::DisjointRanges {
                a_start,
                a_end,
                a_incl,
                b_start,
                b_end,
                b_incl,
            } => {
                self.helpers.insert(RuntimeHelper::CheckBorrowDistinct);
                CCheck::BorrowDistinct {
                    a_lo: self.emit_operand(f, a_start),
                    a_hi: self.emit_operand(f, a_end),
                    a_incl: *a_incl,
                    b_lo: self.emit_operand(f, b_start),
                    b_hi: self.emit_operand(f, b_end),
                    b_incl: *b_incl,
                    file,
                    line,
                }
            }
            _ => unreachable!("only bounds/conv/assert/borrow checks dispatched here"),
        }
    }

    pub(super) fn emit_local_base(&self, f: &MirFn, id: MirLocalId) -> CExpr {
        if let Some(&cap_idx) = self.cur_captures.get(&id) {
            return CExpr::Field {
                base: Box::new(CExpr::Ident("denim_e".to_string())),
                name: format!("cap_{cap_idx}"),
                via_ptr: true,
            };
        }
        CExpr::Ident(local_c_name(&f.locals[id.0]))
    }

    fn emit_const_ptr_call_arg(
        &mut self,
        f: &MirFn,
        param_ty: &MirType,
        is_borrow_ptr: bool,
        op: &Operand,
        out: &mut Vec<CStmt>,
    ) -> CExpr {
        match op {
            Operand::Copy(place) | Operand::Move(place) => {
                // Forward an existing `const T *` or `mut` `T *` parameter without dereferencing.
                if place.projections.is_empty() {
                    if let PlaceBase::Local(id) = place.base
                        && self.cur_const_ptr_params.contains(&id)
                    {
                        return self.emit_local_base(f, id);
                    }
                    if let PlaceBase::Deref(id) = place.base {
                        return self.emit_local_base(f, id);
                    }
                }
                let safe_direct = is_borrow_ptr
                    || (matches!(place.base, PlaceBase::Local(_) | PlaceBase::Deref(_))
                        && !place
                            .projections
                            .iter()
                            .any(|p| matches!(p, Projection::RefDeref { .. })));
                if safe_direct {
                    let p_expr = self.emit_place(f, place);
                    return CExpr::AddrOf(Box::new(p_expr));
                }
            }
            Operand::ConstRef(cid) => {
                self.referenced_consts.insert(*cid);
                return CExpr::AddrOf(Box::new(CExpr::Ident(self.const_c_names[cid.0].clone())));
            }
            _ => {}
        }
        // Fallback (e.g. `PlaceBase::Global` or `Projection::RefDeref`): materialize
        // a caller-side copy so mutations to globals or shared refs cannot alias.
        let c_ty = self.lower_type(param_ty);
        let tmp_name = format!("_denim_carg_{}", self.cur_extra_locals.len());
        self.cur_extra_locals.push((tmp_name.clone(), c_ty));
        let val_expr = self.emit_operand(f, op);
        out.push(CStmt::Assign {
            lhs: CExpr::Ident(tmp_name.clone()),
            rhs: val_expr,
        });
        CExpr::AddrOf(Box::new(CExpr::Ident(tmp_name)))
    }

    pub(super) fn emit_place(&mut self, f: &MirFn, place: &Place) -> CExpr {
        let mut proj_start = 0usize;
        let mut cur = match place.base {
            PlaceBase::Local(id) => {
                if let Some(&cid) = self.cur_const_aliases.get(&id) {
                    self.referenced_consts.insert(cid);
                    CExpr::Ident(self.const_c_names[cid.0].clone())
                } else {
                    let base = self.emit_local_base(f, id);
                    if self.cur_const_ptr_params.contains(&id) {
                        CExpr::Deref(Box::new(base))
                    } else {
                        base
                    }
                }
            }
            PlaceBase::Deref(id) => {
                if let Some(local_name) = self.cur_local_views.get(&id).cloned() {
                    self.cur_used_local_containers.insert(local_name.clone());
                    CExpr::Ident(local_name)
                } else if let Some(Projection::Field { field_idx, .. }) = place.projections.first()
                    && let Some(local_name) = self.cur_local_fields.get(&(id, *field_idx)).cloned()
                {
                    self.cur_used_local_containers.insert(local_name.clone());
                    proj_start = 1;
                    CExpr::Ident(local_name)
                } else {
                    CExpr::Deref(Box::new(self.emit_local_base(f, id)))
                }
            }
            PlaceBase::Global(gid) => CExpr::Ident(self.global_c_names[gid.0].clone()),
        };

        for proj in &place.projections[proj_start..] {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let fname = format!(
                        "f_{}",
                        self.mir.structs[struct_id.0].fields[*field_idx].name
                    );
                    cur = field_access(cur, &fname);
                }
                Projection::Index {
                    index, container, ..
                } => {
                    let idx_c = self.emit_operand(f, index);
                    let data_expr = match container {
                        IndexContainer::FixedArray(_)
                        | IndexContainer::View
                        | IndexContainer::List
                        | IndexContainer::String => field_access(cur, "data"),
                    };
                    cur = CExpr::Index {
                        arr: Box::new(data_expr),
                        index: Box::new(idx_c),
                    };
                }
                Projection::RefDeref { .. } => {
                    cur = CExpr::Field {
                        base: Box::new(cur),
                        name: "val".to_string(),
                        via_ptr: true,
                    };
                }
                Projection::PtrDeref { .. } => {
                    cur = CExpr::Deref(Box::new(cur));
                }
            }
        }

        cur
    }

    pub(super) fn emit_operand(&mut self, f: &MirFn, op: &Operand) -> CExpr {
        match op {
            Operand::Copy(place) => self.emit_place(f, place),
            Operand::Move(place) => {
                let p_expr = self.emit_place(f, place);
                if self.mir.needs_drop(&place.ty) {
                    let move_fn = self.ensure_move_helper(&place.ty);
                    CExpr::Call {
                        callee: move_fn,
                        args: vec![CExpr::AddrOf(Box::new(p_expr))],
                    }
                } else {
                    p_expr
                }
            }
            Operand::ConstInt(v, k) => CExpr::IntLit(*v, *k),
            Operand::ConstIntLimit { is_max, .. } => {
                CExpr::Ident(if *is_max { "INTPTR_MAX" } else { "INTPTR_MIN" }.to_string())
            }
            Operand::ConstBool(b) => CExpr::BoolLit(*b),
            Operand::ConstString(s) => {
                let init = self.str_lit_init(s);
                CExpr::CompoundLit {
                    ty: CType::Named("denim_rt_str".to_string()),
                    init: Box::new(init),
                }
            }
            Operand::ConstRef(cid) => {
                self.referenced_consts.insert(*cid);
                CExpr::Ident(self.const_c_names[cid.0].clone())
            }
            Operand::AddrOf(place) => {
                if place.projections.is_empty()
                    && let PlaceBase::Deref(id) = place.base
                {
                    // `&(*p)` simplifies directly to `p`.
                    return self.emit_local_base(f, id);
                }
                let p = self.emit_place(f, place);
                CExpr::AddrOf(Box::new(p))
            }
            Operand::FnRef(fid) => {
                let fn_ty = self.fn_type_of_mir_fn(*fid);
                let c_fn_ty = self.lower_type(&fn_ty);
                let thunk_name = self.ensure_fn_thunk(*fid);
                self.needs_stddef_h = true;
                CExpr::CompoundLit {
                    ty: c_fn_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("fn".to_string(), CInit::Expr(CExpr::Ident(thunk_name))),
                        (
                            "env".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                        (
                            "drop".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                        (
                            "clone".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                    ])),
                }
            }
        }
    }
}

fn cast_int_lit(expr: CExpr, to: IntKind) -> CExpr {
    if matches!(expr, CExpr::IntLit(_, _)) {
        CExpr::IntCast {
            expr: Box::new(expr),
            to,
        }
    } else {
        expr
    }
}

fn push_int_fmt_part(
    k: IntKind,
    expr: CExpr,
    fmt_parts: &mut Vec<CFmtPart>,
    args: &mut Vec<CExpr>,
) {
    // The C types differ in size between targets, so they print through 64 bits.
    if k.is_c_type() {
        let (macro_name, to) = if k.is_unsigned() {
            ("PRIu64", IntKind::U64)
        } else {
            ("PRId64", IntKind::I64)
        };
        fmt_parts.push(CFmtPart::Literal("%".to_string()));
        fmt_parts.push(CFmtPart::Macro(macro_name));
        args.push(CExpr::IntCast {
            expr: Box::new(CExpr::read_int(expr, k)),
            to,
        });
        return;
    }
    match k {
        IntKind::I8 | IntKind::I16 => {
            fmt_parts.push(CFmtPart::Literal("%".to_string()));
            fmt_parts.push(CFmtPart::Macro("PRId32"));
            args.push(CExpr::IntCast {
                expr: Box::new(expr),
                to: IntKind::I32,
            });
        }
        IntKind::I32 => {
            fmt_parts.push(CFmtPart::Literal("%".to_string()));
            fmt_parts.push(CFmtPart::Macro("PRId32"));
            args.push(cast_int_lit(expr, IntKind::I32));
        }
        IntKind::Int => {
            fmt_parts.push(CFmtPart::Literal("%".to_string()));
            fmt_parts.push(CFmtPart::Macro("PRIdPTR"));
            args.push(cast_int_lit(expr, IntKind::Int));
        }
        IntKind::I64 => {
            fmt_parts.push(CFmtPart::Literal("%".to_string()));
            fmt_parts.push(CFmtPart::Macro("PRId64"));
            args.push(cast_int_lit(expr, IntKind::I64));
        }
        IntKind::U8 | IntKind::U16 | IntKind::W8 | IntKind::W16 => {
            fmt_parts.push(CFmtPart::Literal("%".to_string()));
            fmt_parts.push(CFmtPart::Macro("PRIu32"));
            args.push(CExpr::IntCast {
                expr: Box::new(expr),
                to: IntKind::U32,
            });
        }
        IntKind::U32 | IntKind::W32 => {
            fmt_parts.push(CFmtPart::Literal("%".to_string()));
            fmt_parts.push(CFmtPart::Macro("PRIu32"));
            args.push(cast_int_lit(expr, IntKind::U32));
        }
        IntKind::U64 | IntKind::W64 => {
            fmt_parts.push(CFmtPart::Literal("%".to_string()));
            fmt_parts.push(CFmtPart::Macro("PRIu64"));
            args.push(cast_int_lit(expr, IntKind::U64));
        }
        IntKind::CChar | IntKind::CLong | IntKind::CULong | IntKind::CSize | IntKind::CSSize => {
            unreachable!("C types are handled above")
        }
    }
}

fn place_mentions_local(place: &Place, target: MirLocalId) -> bool {
    if matches!(place.base, PlaceBase::Local(id) if id == target) {
        return true;
    }
    place.projections.iter().any(|proj| match proj {
        Projection::Index { index, .. } => operand_mentions_local(index, target),
        _ => false,
    })
}

fn operand_mentions_local(op: &Operand, target: MirLocalId) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) => place_mentions_local(p, target),
        _ => false,
    }
}
