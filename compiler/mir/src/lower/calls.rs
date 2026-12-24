//! Direct calls, indirect calls, user method calls, call argument lowering, and print formatting.

use denim_sema::hir::{HirCallArg, HirExpr, HirExprKind, HirField, HirFn, HirStringPart};
use denim_sema::{FnId, ParamMode, Span};

use crate::ir::{LoanKind, MirPrintPart, MirStmt, MirType, Operand, Place, PlaceBase};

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
            for (arg, op) in args.iter().zip(&lowered_args) {
                if let Operand::AddrOf(p) = op {
                    if let Some(erule) = self.lent_elem_hir_rule(&arg.value, hir_fn) {
                        self.emit_elem_rule_check_place(p, &p.ty, &erule, arg.span, hir_fn);
                    }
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
        let raw_callee = self.lower_expr_operand(callee, hir_fn);
        let callee_op = if !self.terminated && args.iter().any(|a| expr_may_mutate(&a.value)) {
            self.protect_read_operand_before_mut(raw_callee, callee.span, false)
        } else {
            raw_callee
        };
        let (param_modes, ret_ty) = match self.lower_ty(&callee.ty) {
            MirType::Fn { params, ret, .. } => {
                (params.into_iter().map(|p| p.mode).collect::<Vec<_>>(), *ret)
            }
            _ => (Vec::new(), MirType::Void),
        };
        let ret_may_borrow = ret_ty.may_borrow(self.structs, self.enums);
        let lowered_args =
            self.lower_indirect_call_args(&param_modes, args, ret_may_borrow, hir_fn);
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
            for (arg, op) in args.iter().zip(&lowered_args) {
                if let Operand::AddrOf(p) = op {
                    if let Some(erule) = self.lent_elem_hir_rule(&arg.value, hir_fn) {
                        self.emit_elem_rule_check_place(p, &p.ty, &erule, arg.span, hir_fn);
                    }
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

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_concept_method_call(
        &mut self,
        dest: Option<Place>,
        receiver: &HirExpr,
        concept: denim_sema::ConceptId,
        method_idx: usize,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.call_temp_loans.push(Vec::new());
        let (recv_mode, param_modes, sig_ret_may_borrow) = self
            .hir_mod
            .concepts
            .get(concept.0)
            .and_then(|c| c.methods.get(method_idx))
            .map_or_else(
                || {
                    (
                        ParamMode::Read,
                        args.iter().map(|a| a.mode).collect(),
                        false,
                    )
                },
                |m| {
                    (
                        m.receiver_mode,
                        m.params
                            .iter()
                            .map(|(_, mode, _)| *mode)
                            .collect::<Vec<_>>(),
                        self.lower_ty(&m.return_type)
                            .may_borrow(self.structs, self.enums),
                    )
                },
            );
        let ret_may_borrow = sig_ret_may_borrow
            || dest
                .as_ref()
                .is_some_and(|d| d.ty.may_borrow(self.structs, self.enums));
        let raw_recv = match recv_mode {
            ParamMode::Mut => Operand::AddrOf(self.lower_place(receiver, hir_fn)),
            ParamMode::Own => self.lower_expr_move_explicit(receiver, hir_fn),
            ParamMode::Read => self.lower_read_call_arg_operand(receiver, ret_may_borrow, hir_fn),
        };
        let recv_op = if !self.terminated
            && recv_mode != ParamMode::Mut
            && args.iter().any(|a| expr_may_mutate(&a.value))
        {
            self.protect_read_operand_before_mut(raw_recv, receiver.span, ret_may_borrow)
        } else {
            raw_recv
        };
        let mut arg_spans = Vec::with_capacity(args.len() + 1);
        arg_spans.push(receiver.span);
        arg_spans.extend(args.iter().map(|a| a.span));
        let mut arg_modes = Vec::with_capacity(args.len() + 1);
        arg_modes.push(recv_mode);
        arg_modes.extend(param_modes.iter().copied());
        let mut lowered_args = Vec::with_capacity(args.len() + 1);
        lowered_args.push(recv_op);
        lowered_args.extend(self.lower_indirect_call_args(
            &param_modes,
            args,
            ret_may_borrow,
            hir_fn,
        ));
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if !self.terminated {
            for op in &lowered_args {
                self.emit_dirty_struct_checks_for_operand(op, span, hir_fn);
            }
        }
        if !self.terminated {
            self.emit(MirStmt::ConceptCall {
                dest,
                args: lowered_args.clone(),
                arg_spans,
                arg_modes,
                span,
                line: self.current_line,
            });
            if let Some(Operand::AddrOf(p)) = lowered_args.first() {
                if let Some(erule) = self.lent_elem_hir_rule(receiver, hir_fn) {
                    self.emit_elem_rule_check_place(p, &p.ty, &erule, receiver.span, hir_fn);
                }
                self.mark_place_write_for_structs(p, span, hir_fn);
            }
            for (arg, op) in args.iter().zip(lowered_args.iter().skip(1)) {
                if let Operand::AddrOf(p) = op {
                    if let Some(erule) = self.lent_elem_hir_rule(&arg.value, hir_fn) {
                        self.emit_elem_rule_check_place(p, &p.ty, &erule, arg.span, hir_fn);
                    }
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
        suppress_req_idx: bool,
    ) {
        if self.try_lower_writer_fmt(None, receiver, fid, args, span, hir_fn) {
            return;
        }
        self.call_temp_loans.push(Vec::new());
        let ret_may_borrow = self.fn_ret_may_borrow(fid);
        let raw_recv = self.lower_method_receiver(fid, receiver, ret_may_borrow, hir_fn);
        let recv_op = if !self.terminated
            && !self
                .fn_sigs
                .receiver_mut
                .get(&fid)
                .copied()
                .unwrap_or(false)
            && args.iter().any(|a| expr_may_mutate(&a.value))
        {
            self.protect_read_operand_before_mut(raw_recv, receiver.span, ret_may_borrow)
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
        if !self.terminated {
            for op in &lowered_args {
                self.emit_dirty_struct_checks_for_operand(op, span, hir_fn);
            }
        }
        if !self.terminated {
            let prev = self.suppress_template_check_idx;
            if suppress_req_idx {
                self.suppress_template_check_idx = true;
            }
            self.emit_call_site_requirements(
                fid,
                Some(&lowered_args[0]),
                &lowered_args[1..],
                args,
                span,
                hir_fn,
            );
            self.suppress_template_check_idx = prev;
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
            if let Some(Operand::AddrOf(p)) = lowered_args.first() {
                if let Some(erule) = self.lent_elem_hir_rule(receiver, hir_fn) {
                    self.emit_elem_rule_check_place(p, &p.ty, &erule, receiver.span, hir_fn);
                }
                self.mark_place_write_for_structs(p, span, hir_fn);
            }
            for (arg, op) in args.iter().zip(lowered_args.iter().skip(1)) {
                if let Operand::AddrOf(p) = op {
                    if let Some(erule) = self.lent_elem_hir_rule(&arg.value, hir_fn) {
                        self.emit_elem_rule_check_place(p, &p.ty, &erule, arg.span, hir_fn);
                    }
                    self.mark_place_write_for_structs(p, span, hir_fn);
                }
            }
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_user_method_expr(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        fid: FnId,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
        suppress_req_idx: bool,
    ) {
        if self.try_lower_writer_fmt(Some(dest.clone()), receiver, fid, args, span, hir_fn) {
            return;
        }
        self.call_temp_loans.push(Vec::new());
        let ret_may_borrow = self.fn_ret_may_borrow(fid);
        let raw_recv = self.lower_method_receiver(fid, receiver, ret_may_borrow, hir_fn);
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
            self.protect_read_operand_before_mut(raw_recv, receiver.span, ret_may_borrow)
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
        let prev = self.suppress_template_check_idx;
        if suppress_req_idx {
            self.suppress_template_check_idx = true;
        }
        self.emit_call_site_requirements(
            fid,
            Some(&lowered_args[0]),
            &lowered_args[1..],
            args,
            span,
            hir_fn,
        );
        self.suppress_template_check_idx = prev;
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
        if let Some(Operand::AddrOf(p)) = lowered_args.first() {
            if let Some(erule) = self.lent_elem_hir_rule(receiver, hir_fn) {
                self.emit_elem_rule_check_place(p, &p.ty, &erule, receiver.span, hir_fn);
            }
            self.mark_place_write_for_structs(p, span, hir_fn);
        }
        for (arg, op) in args.iter().zip(lowered_args.iter().skip(1)) {
            if let Operand::AddrOf(p) = op {
                if let Some(erule) = self.lent_elem_hir_rule(&arg.value, hir_fn) {
                    self.emit_elem_rule_check_place(p, &p.ty, &erule, arg.span, hir_fn);
                }
                self.mark_place_write_for_structs(p, span, hir_fn);
            }
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
    }

    pub(super) fn start_temp_call_loan(
        &mut self,
        target: Place,
        span: Span,
        kind: LoanKind,
    ) -> Option<u32> {
        if matches!(target.base, PlaceBase::Local(id) if self.locals[id.0].is_temp) {
            return None;
        }
        let holder = self.alloc_temp_no_drop(MirType::Void);
        let loan_id = self.fresh_loan_id();
        self.emit(MirStmt::LoanStart {
            loan_id,
            holder,
            target,
            mutable: false,
            kind,
            span,
            line: self.line_index.line_of(span.start),
        });
        Some(loan_id)
    }

    fn fn_ret_may_borrow(&self, fid: FnId) -> bool {
        self.hir_mod.functions.get(fid.0).is_some_and(|f| {
            self.lower_ty(&f.return_type)
                .may_borrow(self.structs, self.enums)
        })
    }

    fn lower_read_call_arg_operand(
        &mut self,
        expr: &HirExpr,
        ret_may_borrow: bool,
        hir_fn: &HirFn,
    ) -> Operand {
        let ty = self.lower_ty(&expr.ty);
        if is_borrowable_place_expr(expr)
            && (crate::ir::holds_cell(&ty, self.structs, self.enums)
                || (ret_may_borrow && matches!(ty, MirType::Struct(_) | MirType::Array { .. })))
        {
            return Operand::Copy(self.lower_place(expr, hir_fn));
        }
        self.lower_expr_operand(expr, hir_fn)
    }

    pub(super) fn protect_read_operand_before_mut(
        &mut self,
        op: Operand,
        span: Span,
        ret_may_borrow: bool,
    ) -> Operand {
        if let Operand::Copy(ref place) = op
            && (!place.ty.is_copy(self.structs, self.enums)
                || (ret_may_borrow
                    && matches!(place.ty, MirType::Struct(_) | MirType::Array { .. })))
        {
            if let Some(loan_id) = self.start_temp_call_loan(place.clone(), span, LoanKind::Call)
                && let Some(call_frame) = self.call_temp_loans.last_mut()
            {
                call_frame.push(loan_id);
            }
            return op;
        }
        self.snapshot_operand_if_mutable_place(op)
    }

    fn lower_method_receiver(
        &mut self,
        fid: FnId,
        receiver: &HirExpr,
        ret_may_borrow: bool,
        hir_fn: &HirFn,
    ) -> Operand {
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
            ParamMode::Own => self.lower_expr_move_explicit(receiver, hir_fn),
            ParamMode::Read => self.lower_read_call_arg_operand(receiver, ret_may_borrow, hir_fn),
        }
    }

    fn lower_call_args(&mut self, fid: FnId, args: &[HirCallArg], hir_fn: &HirFn) -> Vec<Operand> {
        let modes = self.fn_sigs.param_modes.get(&fid).cloned();
        let ret_may_borrow = self.fn_ret_may_borrow(fid);
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let mode = modes
                .as_ref()
                .and_then(|v| v.get(idx))
                .copied()
                .unwrap_or(arg.mode);
            let op = self.lower_one_call_arg(mode, arg, &args[idx + 1..], ret_may_borrow, hir_fn);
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
        ret_may_borrow: bool,
        hir_fn: &HirFn,
    ) -> Vec<Operand> {
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let mode = modes.get(idx).copied().unwrap_or(arg.mode);
            let op = self.lower_one_call_arg(mode, arg, &args[idx + 1..], ret_may_borrow, hir_fn);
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
        ret_may_borrow: bool,
        hir_fn: &HirFn,
    ) -> Operand {
        match mode {
            ParamMode::Mut => {
                let place = self.lower_as_addressable_place(&arg.value, hir_fn);
                Operand::AddrOf(place)
            }
            ParamMode::Own => self.lower_expr_move_explicit(&arg.value, hir_fn),
            ParamMode::Read => {
                let raw = self.lower_read_call_arg_operand(&arg.value, ret_may_borrow, hir_fn);
                if !self.terminated && later_args.iter().any(|a| expr_may_mutate(&a.value)) {
                    self.protect_read_operand_before_mut(raw, arg.span, ret_may_borrow)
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
                HirStringPart::Expr { expr: e, .. } | HirStringPart::DebugExpr { expr: e, .. } => {
                    let (debug_label, spec, format_fn) = match part {
                        HirStringPart::DebugExpr { text, .. } => (Some(text.clone()), None, None),
                        HirStringPart::Expr {
                            spec, format_fn, ..
                        } => (None, *spec, *format_fn),
                        HirStringPart::Literal(_) => unreachable!(),
                    };
                    let ty = self.lower_ty(&e.ty);
                    let op = self.lower_expr_operand(e, hir_fn);
                    if self.terminated {
                        return out;
                    }
                    let later_mut = parts[i + 1..].iter().any(|p| match p {
                        HirStringPart::Expr { expr: ne, .. }
                        | HirStringPart::DebugExpr { expr: ne, .. } => expr_may_mutate(ne),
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
                        spec,
                        format_fn,
                    });
                }
            }
        }
        out
    }

    pub(super) fn lower_print_parts(
        &mut self,
        parts: &[HirStringPart],
        to_stderr: bool,
        hir_fn: &HirFn,
    ) {
        let out = self.lower_fmt_parts(parts, hir_fn);
        if !self.terminated {
            self.emit(MirStmt::Print {
                parts: out,
                to_stderr,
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

    fn writer_method_arg_is_str(&self, fid: FnId) -> Option<bool> {
        let f = &self.hir_mod.functions[fid.0];
        if f.receiver.is_none()
            || !matches!(f.name.as_str(), "write" | "try_write")
            || f.params.len() != 1
            || f.params[0].mode != denim_sema::ParamMode::Read
        {
            return None;
        }
        let arg_is_str = match f.params[0].ty.peel_alias() {
            denim_sema::Type::String => true,
            denim_sema::Type::View(el)
                if *el.peel_alias() == denim_sema::Type::Int(denim_sema::IntKind::U8) =>
            {
                false
            }
            _ => return None,
        };
        let valid_ret = match f.return_type.peel_alias() {
            denim_sema::Type::Void => true,
            denim_sema::Type::Result { ok, .. } => {
                *ok.peel_alias() == denim_sema::Type::Void || ok.peel_alias().as_int().is_some()
            }
            _ => false,
        };
        valid_ret.then_some(arg_is_str)
    }

    fn try_lower_writer_fmt(
        &mut self,
        dest: Option<Place>,
        receiver: &HirExpr,
        fid: FnId,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) -> bool {
        let [arg] = args else {
            return false;
        };
        let HirExprKind::StringInterp(parts) = &arg.value.kind else {
            return false;
        };
        let Some(arg_is_str) = self.writer_method_arg_is_str(fid) else {
            return false;
        };
        self.call_temp_loans.push(Vec::new());
        let raw_recv = self.lower_method_receiver(fid, receiver, false, hir_fn);
        if self.terminated {
            for loan_id in self.call_temp_loans.pop().unwrap_or_default() {
                self.release_active_mut_loan(loan_id);
            }
            return true;
        }
        let parts_may_mut = parts
            .iter()
            .any(|p| matches!(p, HirStringPart::Expr { expr, .. } if expr_may_mutate(expr)));
        let recv_op = if !self
            .fn_sigs
            .receiver_mut
            .get(&fid)
            .copied()
            .unwrap_or(false)
            && parts_may_mut
        {
            self.protect_read_operand_before_mut(raw_recv, receiver.span, false)
        } else {
            raw_recv
        };
        let mir_parts = self.lower_fmt_parts(parts, hir_fn);
        let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
        if self.terminated {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
            return true;
        }
        self.emit_dirty_struct_checks_for_operand(&recv_op, span, hir_fn);
        if self.terminated {
            for loan_id in temp_loans {
                self.release_active_mut_loan(loan_id);
            }
            return true;
        }
        let ret_ty = super::lower_type(
            &self.hir_mod.functions[fid.0].return_type,
            &self.hir_mod.distincts,
        );
        let target = dest.unwrap_or_else(|| {
            let ty = if ret_ty == MirType::Void {
                MirType::Bool
            } else {
                ret_ty.clone()
            };
            Place::local(self.alloc_temp(ty.clone()), ty)
        });
        self.emit_assign(
            target,
            crate::ir::Rvalue::Format {
                kind: crate::ir::FormatKind::Writer {
                    receiver: recv_op.clone(),
                    write_fn: fid,
                    arg_is_str,
                    ret_ty,
                },
                parts: mir_parts,
            },
        );
        if let Operand::AddrOf(p) = &recv_op {
            self.mark_place_write_for_structs(p, span, hir_fn);
        }
        for loan_id in temp_loans.into_iter().rev() {
            self.emit(MirStmt::LoanEnd(loan_id));
            self.release_active_mut_loan(loan_id);
        }
        true
    }

    pub(super) fn lower_std_intrinsic(
        &mut self,
        kind: denim_sema::StdIntrinsic,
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
                ParamMode::Own => self.lower_expr_move_explicit(&arg.value, hir_fn),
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
            | HirExprKind::Deref(..)
    )
}
