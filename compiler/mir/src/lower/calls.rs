//! Direct calls, indirect calls, user method calls, call argument lowering, and print formatting.

use proto_sema::hir::{HirCallArg, HirExpr, HirExprKind, HirField, HirFn, HirStringPart};
use proto_sema::{FnId, ParamMode, Span};

use crate::ir::{MirPrintPart, MirStmt, MirType, Operand, Place};

use super::FnBuilder;
use super::places::expr_may_mutate;

impl FnBuilder<'_, '_> {
    pub(super) fn lower_direct_call(
        &mut self,
        dest: Option<Place>,
        callee: FnId,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.call_temp_loans.push(Vec::new());
        let arg_spans: Vec<Span> = args.iter().map(|a| a.span).collect();
        let lowered_args = self.lower_call_args(callee, args, hir_fn);
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if !self.terminated {
            for op in &lowered_args {
                self.emit_dirty_struct_checks_for_operand(op, span, hir_fn);
            }
        }
        if !self.terminated {
            self.emit_call_site_requirements(callee, None, &lowered_args, args, span, hir_fn);
        }
        if !self.terminated {
            self.emit(MirStmt::Call {
                dest,
                callee,
                args: lowered_args.clone(),
                arg_spans,
                span,
                line: self.current_line,
            });
            for op in &lowered_args {
                if let Operand::AddrOf(p) = op {
                    self.mark_place_write_for_structs(p, span, hir_fn);
                }
            }
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
    }

    pub(super) fn lower_indirect_call(
        &mut self,
        dest: Option<Place>,
        callee: &HirExpr,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.call_temp_loans.push(Vec::new());
        let arg_spans: Vec<Span> = args.iter().map(|a| a.span).collect();
        let callee_op = self.lower_callee_operand(callee, hir_fn);
        let (param_modes, ret_ty) = match self.lower_ty(&callee.ty) {
            MirType::Fn { params, ret, .. } => {
                (params.into_iter().map(|p| p.mode).collect::<Vec<_>>(), *ret)
            }
            _ => (Vec::new(), MirType::Void),
        };
        let lowered_args = self.lower_indirect_call_args(&param_modes, args, hir_fn);
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if !self.terminated {
            for op in &lowered_args {
                self.emit_dirty_struct_checks_for_operand(op, span, hir_fn);
            }
        }
        if !self.terminated {
            self.emit(MirStmt::CallIndirect {
                dest,
                callee: callee_op,
                args: lowered_args.clone(),
                arg_spans,
                arg_modes: param_modes,
                ret_ty,
                span,
                line: self.current_line,
            });
            for op in &lowered_args {
                if let Operand::AddrOf(p) = op {
                    self.mark_place_write_for_structs(p, span, hir_fn);
                }
            }
            for loan_id in temp_loans.into_iter().rev() {
                self.emit(MirStmt::LoanEnd(loan_id));
                self.release_active_mut_loan(loan_id);
            }
        } else {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
        }
    }

    pub(super) fn lower_user_method_stmt(
        &mut self,
        receiver: &HirExpr,
        fid: FnId,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.call_temp_loans.push(Vec::new());
        let recv_op = self.lower_method_receiver(fid, receiver, hir_fn);
        let mut arg_spans = Vec::with_capacity(args.len() + 1);
        arg_spans.push(receiver.span);
        arg_spans.extend(args.iter().map(|a| a.span));
        let mut lowered_args = Vec::with_capacity(args.len() + 1);
        lowered_args.push(recv_op);
        lowered_args.extend(self.lower_call_args(fid, args, hir_fn));
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if !self.terminated {
            for op in &lowered_args {
                self.emit_dirty_struct_checks_for_operand(op, span, hir_fn);
            }
        }
        if !self.terminated {
            self.emit_call_site_requirements(
                fid,
                Some(&lowered_args[0]),
                &lowered_args[1..],
                args,
                span,
                hir_fn,
            );
        }
        if !self.terminated {
            self.emit(MirStmt::Call {
                dest: None,
                callee: fid,
                args: lowered_args.clone(),
                arg_spans,
                span,
                line: self.current_line,
            });
            for op in &lowered_args {
                if let Operand::AddrOf(p) = op {
                    self.mark_place_write_for_structs(p, span, hir_fn);
                }
            }
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
    }

    pub(super) fn lower_user_method_expr(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        fid: FnId,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.call_temp_loans.push(Vec::new());
        let raw_recv = self.lower_method_receiver(fid, receiver, hir_fn);
        if self.terminated {
            for loan_id in self.call_temp_loans.pop().unwrap_or_default() {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        let recv_op = if !self
            .fn_sigs
            .receiver_mut
            .get(&fid)
            .copied()
            .unwrap_or(false)
            && args.iter().any(|a| expr_may_mutate(&a.value))
        {
            self.snapshot_operand_if_mutable_place(raw_recv)
        } else {
            raw_recv
        };
        let mut arg_spans = Vec::with_capacity(args.len() + 1);
        arg_spans.push(receiver.span);
        arg_spans.extend(args.iter().map(|a| a.span));
        let mut lowered_args = Vec::with_capacity(args.len() + 1);
        lowered_args.push(recv_op);
        lowered_args.extend(self.lower_call_args(fid, args, hir_fn));
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if self.terminated {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        for op in &lowered_args {
            self.emit_dirty_struct_checks_for_operand(op, span, hir_fn);
        }
        if self.terminated {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        self.emit_call_site_requirements(
            fid,
            Some(&lowered_args[0]),
            &lowered_args[1..],
            args,
            span,
            hir_fn,
        );
        if self.terminated {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
            return;
        }
        self.emit(MirStmt::Call {
            dest: Some(dest),
            callee: fid,
            args: lowered_args.clone(),
            arg_spans,
            span,
            line: self.current_line,
        });
        for op in &lowered_args {
            if let Operand::AddrOf(p) = op {
                self.mark_place_write_for_structs(p, span, hir_fn);
            }
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
    }

    /// Lowers the callee of a `CallIndirect` (`f(...)`, `cbs[0](...)`, `s.cb(...)`).
    /// Calling a stored closure borrows it in place (`Operand::Copy`) rather than moving out (`H-05`).
    pub(super) fn lower_callee_operand(&mut self, callee: &HirExpr, hir_fn: &HirFn) -> Operand {
        match &callee.kind {
            HirExprKind::Local(_)
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            }
            | HirExprKind::Index { .. }
            | HirExprKind::RefDeref(_) => {
                let place = self.lower_place(callee, hir_fn);
                Operand::Copy(place)
            }
            _ => self.lower_expr_operand(callee, hir_fn),
        }
    }

    fn lower_method_receiver(&mut self, fid: FnId, receiver: &HirExpr, hir_fn: &HirFn) -> Operand {
        let mode = self
            .fn_sigs
            .receiver_mode
            .get(&fid)
            .copied()
            .unwrap_or(ParamMode::Read);
        match mode {
            ParamMode::Mut => {
                let place = self.lower_place(receiver, hir_fn);
                Operand::AddrOf(place)
            }
            ParamMode::Own => self.lower_expr_move(receiver, hir_fn),
            ParamMode::Read => self.lower_expr_operand(receiver, hir_fn),
        }
    }

    fn lower_call_args(&mut self, fid: FnId, args: &[HirCallArg], hir_fn: &HirFn) -> Vec<Operand> {
        let modes = self.fn_sigs.param_modes.get(&fid).cloned();
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let mode = modes
                .as_ref()
                .and_then(|v| v.get(idx))
                .copied()
                .unwrap_or(arg.mode);
            let op = self.lower_one_call_arg(mode, arg, &args[idx + 1..], hir_fn);
            if self.terminated {
                break;
            }
            out.push(op);
        }
        out
    }

    fn lower_indirect_call_args(
        &mut self,
        modes: &[ParamMode],
        args: &[HirCallArg],
        hir_fn: &HirFn,
    ) -> Vec<Operand> {
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let mode = modes.get(idx).copied().unwrap_or(arg.mode);
            let op = self.lower_one_call_arg(mode, arg, &args[idx + 1..], hir_fn);
            if self.terminated {
                break;
            }
            out.push(op);
        }
        out
    }

    fn lower_one_call_arg(
        &mut self,
        mode: ParamMode,
        arg: &HirCallArg,
        later_args: &[HirCallArg],
        hir_fn: &HirFn,
    ) -> Operand {
        match mode {
            ParamMode::Mut => {
                let place = self.lower_as_addressable_place(&arg.value, hir_fn);
                Operand::AddrOf(place)
            }
            ParamMode::Own => self.lower_expr_move(&arg.value, hir_fn),
            ParamMode::Read => {
                let raw = self.lower_expr_operand(&arg.value, hir_fn);
                if later_args.iter().any(|a| expr_may_mutate(&a.value)) {
                    self.snapshot_operand_if_mutable_place(raw)
                } else {
                    raw
                }
            }
        }
    }

    pub(super) fn lower_fmt_parts(
        &mut self,
        parts: &[HirStringPart],
        hir_fn: &HirFn,
    ) -> Vec<MirPrintPart> {
        let mut out = Vec::with_capacity(parts.len());
        for (i, part) in parts.iter().enumerate() {
            match part {
                HirStringPart::Literal(s) => out.push(MirPrintPart::Literal(s.clone())),
                HirStringPart::Expr(e) | HirStringPart::DebugExpr { expr: e, .. } => {
                    let debug_label = match part {
                        HirStringPart::DebugExpr { text, .. } => Some(text.clone()),
                        _ => None,
                    };
                    let ty = self.lower_ty(&e.ty);
                    // Borrow non-Copy places in place so formatting fields/elements
                    // (e.g. `print("{p.items=}")`) never moves ownership out of the place,
                    // while Copy places copy into a temp so NLL can end their borrow early.
                    let op = if !ty.is_copy(self.structs, self.enums) && is_borrowable_place_expr(e)
                    {
                        Operand::Copy(self.lower_place(e, hir_fn))
                    } else {
                        self.lower_expr_operand(e, hir_fn)
                    };
                    if self.terminated {
                        return out;
                    }
                    let later_mut = parts[i + 1..].iter().any(|p| match p {
                        HirStringPart::Expr(ne) | HirStringPart::DebugExpr { expr: ne, .. } => {
                            expr_may_mutate(ne)
                        }
                        HirStringPart::Literal(_) => false,
                    });
                    let op = if later_mut && ty.is_copy(self.structs, self.enums) {
                        self.snapshot_operand_if_mutable_place(op)
                    } else {
                        op
                    };
                    out.push(MirPrintPart::Value {
                        operand: op,
                        ty,
                        debug_label,
                    });
                }
            }
        }
        out
    }

    pub(super) fn lower_print_parts(&mut self, parts: &[HirStringPart], hir_fn: &HirFn) {
        let out = self.lower_fmt_parts(parts, hir_fn);
        if !self.terminated {
            self.emit(MirStmt::Print {
                parts: out,
                span: self.current_span,
                line: self.current_line,
            });
        }
    }

    pub(super) fn lower_string_interp(
        &mut self,
        parts: &[HirStringPart],
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let mir_parts = self.lower_fmt_parts(parts, hir_fn);
        if !self.terminated {
            self.emit_assign(
                dest,
                crate::ir::Rvalue::Format {
                    kind: crate::ir::FormatKind::String,
                    parts: mir_parts,
                },
            );
        }
    }

    pub(super) fn lower_stream_write_fmt(
        &mut self,
        receiver: &HirExpr,
        parts: &[HirStringPart],
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let stream = self.lower_expr_operand(receiver, hir_fn);
        let mir_parts = self.lower_fmt_parts(parts, hir_fn);
        if !self.terminated {
            let ret_ty = dest.ty.clone();
            self.emit_assign(
                dest,
                crate::ir::Rvalue::Format {
                    kind: crate::ir::FormatKind::StreamWrite { stream, ret_ty },
                    parts: mir_parts,
                },
            );
        }
    }

    pub(super) fn lower_builder_write_fmt(
        &mut self,
        receiver: &HirExpr,
        parts: &[HirStringPart],
        fallible: bool,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let b_place = self.lower_place(receiver, hir_fn);
        let mir_parts = self.lower_fmt_parts(parts, hir_fn);
        if !self.terminated {
            let ret_ty = dest.ty.clone();
            self.emit_assign(
                dest,
                crate::ir::Rvalue::Format {
                    kind: crate::ir::FormatKind::BuilderWrite {
                        builder: Operand::AddrOf(b_place),
                        fallible,
                        ret_ty,
                    },
                    parts: mir_parts,
                },
            );
        }
    }

    pub(super) fn lower_std_intrinsic(
        &mut self,
        kind: proto_sema::StdIntrinsic,
        args: &[HirCallArg],
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let mut lowered = Vec::with_capacity(args.len());
        for arg in args {
            let op = match arg.mode {
                ParamMode::Mut => {
                    let p = self.lower_place(&arg.value, hir_fn);
                    Operand::AddrOf(p)
                }
                ParamMode::Own => self.lower_expr_move(&arg.value, hir_fn),
                ParamMode::Read => self.lower_expr_operand(&arg.value, hir_fn),
            };
            if self.terminated {
                return;
            }
            lowered.push(op);
        }
        let ret_ty = dest.ty.clone();
        self.emit_assign(
            dest,
            crate::ir::Rvalue::StdIntrinsic {
                kind,
                args: lowered,
                ret_ty,
            },
        );
    }
}

pub(super) fn is_borrowable_place_expr(expr: &HirExpr) -> bool {
    matches!(
        &expr.kind,
        HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Global(_)
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            }
            | HirExprKind::Index { .. }
            | HirExprKind::RefDeref(_)
    )
}
