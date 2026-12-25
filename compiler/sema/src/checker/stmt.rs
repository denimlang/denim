//! Statement type-checking and control-flow reachability analysis.

use denim_syntax::Span;
use denim_syntax::ast::{
    AssignOp, Block, Expr, ExprKind, ForKind, ForStmt, Ident, IfBind, IfExpr, IfStmt, Stmt,
    StmtKind, WithContextStmt, WithStmt,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirField, HirForKind, HirIfBranch, HirStmt, HirStmtKind,
};
use crate::types::{CapKind, FnId, Type, TypeOwner};

use super::Checker;
use super::context::{FnContext, LocalOrigin};
use super::expr::{hir_error, is_untyped_int_expr, needs_expected_type_hint};
use super::lift::is_result_void;

pub(super) const RESERVED_BUILTIN_NAMES: &[&str] = &[
    "print", "eprint", "panic", "assert", "Some", "None", "Ok", "Err", "target",
];

struct ResolvedCursor {
    start_fn: FnId,
    start_type_args: Vec<Type>,
    next_fn: FnId,
    next_type_args: Vec<Type>,
    cursor_ty: Type,
    elem_ty: Type,
}

impl<'a> Checker<'a> {
    pub(super) fn check_fn_body_block(&mut self, block: &Block, ctx: &mut FnContext) -> HirBlock {
        self.check_block_inner(block, ctx, false, true)
    }

    pub(super) fn check_block(
        &mut self,
        block: &Block,
        ctx: &mut FnContext,
        new_scope: bool,
    ) -> HirBlock {
        self.check_block_inner(block, ctx, new_scope, false)
    }

    fn check_block_inner(
        &mut self,
        block: &Block,
        ctx: &mut FnContext,
        new_scope: bool,
        is_fn_body: bool,
    ) -> HirBlock {
        if new_scope {
            ctx.push_scope();
        }
        let last_idx = block.stmts.len().saturating_sub(1);
        let mut stmts = Vec::with_capacity(block.stmts.len());
        for (idx, stmt) in block.stmts.iter().enumerate() {
            stmts.push(self.check_stmt(stmt, ctx, is_fn_body && idx == last_idx));
        }
        if new_scope {
            ctx.pop_scope();
        }
        HirBlock {
            stmts,
            span: block.span,
        }
    }

    pub(super) fn check_stmt(
        &mut self,
        stmt: &Stmt,
        ctx: &mut FnContext,
        is_last_fn_stmt: bool,
    ) -> HirStmt {
        let kind = match &stmt.kind {
            StmtKind::LocalDecl {
                mutable,
                name,
                value,
            } => self.check_local_decl_stmt(*mutable, name, value, stmt.span, ctx),
            StmtKind::DeclareLater { name, ty } => {
                self.check_declare_later_stmt(name, ty, stmt.span, ctx)
            }
            StmtKind::Assign {
                target,
                op,
                op_span,
                value_mut,
                value,
            } => self.check_assign_stmt(target, *op, *op_span, *value_mut, value, ctx),
            StmtKind::If(if_stmt) => self.check_if_stmt(if_stmt, ctx),
            StmtKind::For(for_stmt) => self.check_for_stmt(for_stmt, ctx),
            StmtKind::Switch(sw) => {
                HirStmtKind::Switch(Box::new(self.check_switch(sw, None, false, ctx)))
            }
            StmtKind::Defer(blk) => {
                let saved_loop = ctx.loop_depth;
                ctx.loop_depth = 0;
                ctx.defer_depth += 1;
                let hir_blk = self.check_block(blk, ctx, true);
                ctx.defer_depth -= 1;
                ctx.loop_depth = saved_loop;
                HirStmtKind::Defer(hir_blk)
            }
            StmtKind::With(w) => self.check_with_stmt(w, stmt.span, ctx),
            StmtKind::WithContext(w) => self.check_with_context_stmt(w, ctx),
            StmtKind::Assert { is_test, cond } => {
                let hir_cond = self.check_bool_condition(cond, "assert", ctx);
                self.check_assert_purity(&hir_cond);
                HirStmtKind::Assert {
                    is_test: *is_test,
                    cond: hir_cond,
                }
            }
            StmtKind::Return(opt_expr) => self.check_return_stmt(opt_expr.as_ref(), stmt.span, ctx),
            StmtKind::Break => {
                self.check_loop_jump_stmt("break", HirStmtKind::Break, stmt.span, ctx)
            }
            StmtKind::Continue => {
                self.check_loop_jump_stmt("continue", HirStmtKind::Continue, stmt.span, ctx)
            }
            StmtKind::Expr(expr) => self.check_expr_stmt(expr, is_last_fn_stmt, ctx),
        };

        HirStmt {
            kind,
            span: stmt.span,
        }
    }

    pub(super) fn reject_reserved_builtin_name(
        &mut self,
        name: &Ident,
        kind: &str,
        is_type: bool,
    ) -> bool {
        if !RESERVED_BUILTIN_NAMES.contains(&name.name.as_str()) {
            return false;
        }
        let rename = if is_type
            && name
                .name
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_uppercase())
        {
            format!("My{}", name.name)
        } else {
            format!("my_{}", name.name)
        };
        self.errors.push(
            SemaError::new(
                format!(
                    "`{}` is a reserved built-in name and cannot be declared as {kind}",
                    name.name
                ),
                name.span,
            )
            .with_code_fix(name.span, rename),
        );
        true
    }

    pub(super) fn check_local_decl_name(
        &mut self,
        name: &Ident,
        kind: &str,
        allow_same_name_unwrap: bool,
        ctx: &mut FnContext,
    ) -> bool {
        if name.name == "_" {
            return false;
        }
        if self.reject_reserved_builtin_name(name, kind, false) {
            return true;
        }
        if allow_same_name_unwrap {
            return false;
        }
        let prev_span = if let Some(prev_id) = ctx.lookup(&name.name) {
            ctx.mark_used(prev_id);
            ctx.name_span(prev_id)
        } else if let Some(info) = ctx.outer_locals.get(&name.name) {
            info.name_span
        } else {
            return false;
        };
        let line_of = |pos| denim_syntax::render::byte_pos_to_line_col(self.source, pos).0;
        let file_start = self
            .file_starts
            .iter()
            .filter(|&&s| s <= prev_span.start)
            .max();
        let prev_line = line_of(prev_span.start) - file_start.map_or(0, |&s| line_of(s) - 1);
        self.errors.push(
            SemaError::new(
                format!(
                    "`{}` is already declared on line {prev_line}; assign with `{} = ...` or pick a new name",
                    name.name, name.name
                ),
                name.span,
            )
            .with_secondary(prev_span, "first declared here"),
        );
        true
    }

    pub(super) fn expr_is_ident(expr: &Expr, name: &str) -> bool {
        matches!(&super::first_use::strip_parens(expr).kind, ExprKind::Ident(id) if id.name == name)
    }

    fn check_local_decl_stmt(
        &mut self,
        mutable: bool,
        name: &Ident,
        value: &Expr,
        stmt_span: Span,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        let dup_decl = if name.name == "_" && mutable {
            self.errors.push(
                SemaError::new("cannot mark `_` as `mut`", name.span)
                    .with_fix("write `_ := ...` without `mut`"),
            );
            false
        } else {
            let allow_unwrap = is_same_name_unwrap_rhs(&name.name, value);
            self.check_local_decl_name(name, "a local", allow_unwrap, ctx)
        };

        let value = if ctx.bare_decls.contains(&value.span)
            && let ExprKind::Call { args, .. } = &super::first_use::strip_parens(value).kind
            && let [literal] = args.as_slice()
        {
            &literal.value
        } else {
            value
        };
        let predecided = if name.name != "_" {
            ctx.predecided_locals.get(&name.span).cloned()
        } else {
            None
        };
        let pending_kind = if predecided.is_none() && name.name != "_" {
            super::first_use::classify_pending_init(value, ctx).or_else(|| {
                self.is_removed_empty_list_call(value, ctx)
                    .then_some(super::first_use::PendingKind::RemovedEmptyList)
            })
        } else {
            None
        };
        let hir_val = if let Some((decided_ty, decide_span)) = &predecided {
            let err_before = self.errors.len();
            let v = self.check_expr(value, Some(decided_ty), ctx);
            if self.errors.len() > err_before {
                let ty_name = self.type_name(decided_ty);
                for err in &mut self.errors[err_before..] {
                    *err = err.clone().with_secondary(
                        *decide_span,
                        format!("type `{ty_name}` decided from first use here"),
                    );
                }
            }
            v
        } else {
            match pending_kind {
                Some(super::first_use::PendingKind::NoneLit) => HirExpr {
                    kind: HirExprKind::OptionNone,
                    ty: Type::Option(Box::new(Type::Error)),
                    span: value.span,
                },
                Some(super::first_use::PendingKind::RemovedEmptyList) => HirExpr {
                    kind: HirExprKind::Error,
                    ty: Type::List(Box::new(Type::Error)),
                    span: value.span,
                },
                _ => self.check_expr(value, None, ctx),
            }
        };
        let ty = if hir_val.ty == Type::Void {
            if name.name != "_" {
                let val_text = self.slice(value.span).to_string();
                self.errors.push(
                    SemaError::new(
                        format!(
                            "cannot store the result of a function that returns nothing in `{}`",
                            name.name
                        ),
                        value.span,
                    )
                    .with_fix(format!("call `{val_text}` on its own line without `:=`")),
                );
            }
            Type::Error
        } else {
            hir_val.ty.clone()
        };

        if mutable
            && self.type_is_or_opt_view(&ty)
            && !self.expr_is_writable_view_source(&hir_val, ctx)
        {
            let fix = if let Some(ref_text) = self.hir_expr_ref_deref_target(&hir_val) {
                format!("use `with mut s := {ref_text}.make_mut() {{ ... }}`")
            } else {
                format!(
                    "declare `{}` without `mut`, or slice a `mut` variable",
                    name.name
                )
            };
            self.errors.push(
                SemaError::new(
                    format!("cannot bind read-only view to `mut {}`", name.name),
                    stmt_span,
                )
                .with_fix(fix),
            );
        }

        let is_owning_place = self.is_owning_type(&ty) && Self::is_place_expr_kind(&hir_val);
        if mutable && is_owning_place {
            let val_text = self.slice(value.span).trim();
            let mut err = SemaError::new(
                format!(
                    "`mut {} := {val_text}` reads `{val_text}`, which is read-only",
                    name.name
                ),
                stmt_span,
            );
            if val_text.contains('\n') {
                err = err.with_hint(
                    "use `with mut` to change in place, `own` to move, or `.clone()` to copy",
                );
            } else {
                err = err.with_hint(format!(
                    "use `with mut {} := {val_text} {{ ... }}` to change in place, `mut {} := own {val_text}` to move, or `mut {} := {val_text}.clone()` to copy",
                    name.name, name.name, name.name
                ));
            }
            self.errors.push(err);
        }

        let (inferred_elem_rule, elem_rule_inferred) =
            self.binding_elem_rule_from_init(&hir_val, &ty, mutable, ctx);
        let redundant_cand = if predecided.is_none() && pending_kind.is_none() && name.name != "_" {
            self.detect_redundant_decl_candidate(value, &ty, inferred_elem_rule.is_some())
        } else {
            None
        };
        let local = ctx.declare_with_origin(
            name.name.clone(),
            mutable,
            ty,
            name.span,
            LocalOrigin::LocalDecl,
        );
        let init_span = super::first_use::strip_parens(value).span;
        if let Some((_, _, first_use)) = self.undecided_calls.decided_from_use(init_span).last() {
            ctx.locals_from_undecided_calls.insert(local, init_span);
            let ty = ctx.locals[local.0].ty.clone();
            ctx.decided_from_use.insert(local, (ty, *first_use));
        }
        if let Some((decided_ty, decide_span)) = predecided {
            ctx.decided_from_use
                .insert(local, (decided_ty, decide_span));
        } else if let Some(kind) = pending_kind {
            ctx.pending_locals.insert(
                local,
                super::first_use::PendingLocal {
                    kind,
                    decl_span: name.span,
                    init_span: value.span,
                    decided: None,
                    decider_span: None,
                },
            );
        } else if let Some(cand) = redundant_cand {
            ctx.redundant_decl_candidates.insert(local, cand);
        }
        if !mutable && is_owning_place {
            ctx.read_locals.insert(local);
        }
        self.record_def(name.span, name.span);
        ctx.locals[local.0].elem_rule = inferred_elem_rule;
        ctx.local_elem_rule_inferred[local.0] = elem_rule_inferred;
        if mutable {
            ctx.set_decl_span(local, Span::new(stmt_span.start, name.span.end));
        }
        if dup_decl {
            ctx.mark_used(local);
        }
        HirStmtKind::LocalDecl {
            local,
            mutable,
            value: hir_val,
        }
    }

    pub(super) fn is_place_expr_kind(hir_val: &HirExpr) -> bool {
        matches!(
            hir_val.kind,
            HirExprKind::Local(_)
                | HirExprKind::SelfRef
                | HirExprKind::Global(_)
                | HirExprKind::RefDeref(_)
                | HirExprKind::Deref(_)
                | HirExprKind::Index { .. }
                | HirExprKind::Field {
                    field: HirField::StructField(_),
                    ..
                }
        )
    }

    pub(super) fn is_owning_type(&self, ty: &Type) -> bool {
        !ty.is_error()
            && !ty.is_never()
            && !crate::hir::is_copy_type(
                ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
            && !crate::hir::is_view_type(
                ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
    }

    pub(super) fn is_non_string_owning_type(&self, ty: &Type) -> bool {
        self.is_owning_type(ty) && *self.peel_distinct(ty) != Type::String
    }

    pub(super) fn maybe_hint_redundant_own(
        &mut self,
        ty: &Type,
        inner_span: Span,
        full_span: Span,
    ) {
        if !self.active_type_params.is_empty()
            || ty.is_error()
            || ty.is_never()
            || !crate::hir::is_copy_type(
                ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
        {
            return;
        }
        let inner_text = self.slice(inner_span).trim().to_string();
        let ty_name = self.type_name(ty);
        let mut hint = SemaError::hint(
            format!("`own` is not needed here; `{ty_name}` owns nothing"),
            full_span,
        );
        hint = if inner_text.contains('\n') {
            hint.with_hint(format!("remove `own` and write `{inner_text}`"))
        } else {
            hint.with_safe_fix(full_span, inner_text, "removed unnecessary `own`")
        };
        self.hints.push(hint);
    }

    pub(super) fn check_non_string_move_place(
        &mut self,
        context_desc: &str,
        expr: &HirExpr,
        arg_span: Span,
        ctx: &FnContext,
    ) {
        if !self.is_non_string_owning_type(&expr.ty) || !Self::is_place_expr_kind(expr) {
            return;
        }
        let text = self.slice(arg_span).trim().to_string();
        let can_own =
            super::calls::is_named_place_for_own(expr) && !self.expr_is_borrowed_place(expr, ctx);
        let mut err = SemaError::new(
            if can_own {
                format!("{context_desc} moves `{text}`, so mark it `own` here")
            } else {
                format!("{context_desc} moves `{text}`, which is borrowed")
            },
            arg_span,
        );
        let repl = if can_own {
            format!("own {text}")
        } else {
            format!("{text}.clone()")
        };
        err = if text.contains('\n') {
            err.with_hint(format!("write `{repl}`"))
        } else if can_own {
            err.with_safe_fix(arg_span, repl, "marked move `own`")
                .with_hint(format!("or call `{text}.clone()` to keep using `{text}`"))
        } else {
            err.with_code_fix(arg_span, repl)
        };
        self.errors.push(err);
    }

    fn check_assign_stmt(
        &mut self,
        target: &Expr,
        op: AssignOp,
        op_span: Span,
        value_mut: bool,
        value: &Expr,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        if op == AssignOp::Assign
            && let ExprKind::Ident(id) = &target.kind
            && id.name == "_"
        {
            self.check_expr(value, None, ctx);
            self.errors.push(
                SemaError::new(
                    "`_` is not a variable, so `=` cannot assign to it",
                    target.span,
                )
                .with_code_fix(Span::new(target.span.start, op_span.end), "_ :="),
            );
            return HirStmtKind::Expr(hir_error(value.span));
        }
        // Plain assignment `x = v` does not count as reading `x` (unless `x` is a `for mut` binding).
        let saved_used = if op == AssignOp::Assign
            && let ExprKind::Ident(id) = &target.kind
            && let Some(lid) = ctx.lookup(&id.name)
            && ctx.local_origins[lid.0] != LocalOrigin::ForMut
        {
            Some((lid, ctx.local_used[lid.0]))
        } else {
            None
        };
        let hir_target = self.check_expr(target, None, ctx);
        if let Some((lid, was_used)) = saved_used {
            ctx.local_used[lid.0] = was_used;
            ctx.mark_written(lid);
        }
        let sets_later_local = op == AssignOp::Assign
            && matches!(hir_target.kind, HirExprKind::Local(lid)
                if ctx.local_origins[lid.0] == LocalOrigin::SetLater && !ctx.is_captured_local(lid));
        if !hir_target.ty.is_error()
            && !sets_later_local
            && let Err(err) = self.check_place_mutability(&hir_target, ctx)
        {
            if let HirExprKind::Local(lid) = hir_target.kind {
                ctx.mark_used(lid);
            }
            self.errors.push(*err);
        }
        self.mark_capture_mutated(&hir_target, ctx);

        if let HirExprKind::Local(lid) = hir_target.kind
            && ctx.pending_locals.contains_key(&lid)
            && let Some(hir_val) = self.try_decide_pending_assign_lhs(lid, op, value, ctx)
        {
            return HirStmtKind::Assign {
                target: hir_target,
                op,
                value: hir_val,
            };
        }

        let target_ty = hir_target.ty.clone();
        let target_wants_writable_view = self.type_is_or_opt_view(&target_ty)
            && self.expr_is_writable_view_source(&hir_target, ctx);
        let mut_view_local = if target_wants_writable_view
            && let HirExprKind::Local(lid) = hir_target.kind
            && ctx.locals[lid.0].mutable
        {
            Some((
                ctx.locals[lid.0].name.clone(),
                ctx.locals[lid.0]
                    .elem_rule
                    .clone()
                    .or_else(|| self.view_or_opt_type_elem_rule(&target_ty)),
            ))
        } else {
            None
        };
        let hir_val = self.check_assign_rhs(
            op_span,
            &target_ty,
            target_wants_writable_view,
            mut_view_local.as_ref(),
            op,
            value_mut,
            value,
            ctx,
        );
        HirStmtKind::Assign {
            target: hir_target,
            op,
            value: hir_val,
        }
    }

    fn try_decide_pending_assign_lhs(
        &mut self,
        lid: crate::types::LocalId,
        op: AssignOp,
        value: &Expr,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        if matches!(op, AssignOp::ShlAssign | AssignOp::ShrAssign) {
            return None;
        }
        let is_pending_none = ctx
            .pending_locals
            .get(&lid)
            .is_some_and(|p| p.kind == super::first_use::PendingKind::NoneLit);
        if is_pending_none && op == AssignOp::Assign {
            let stripped = super::first_use::strip_parens(value);
            if let ExprKind::Call { callee, args } = &stripped.kind
                && matches!(&callee.kind, ExprKind::Ident(id) if id.name == "Some")
                && args.len() == 1
            {
                if !super::first_use::is_undecided_or_literal_expr(&args[0].value, ctx) {
                    let inner = self.check_expr(&args[0].value, None, ctx);
                    if !inner.ty.is_error() && !inner.ty.is_never() {
                        let opt_ty =
                            Type::Option(Box::new(super::first_use::unruled_base(&inner.ty)));
                        self.note_local_use_expected_with_decider(
                            lid,
                            &opt_ty,
                            value.span,
                            false,
                            Some(args[0].value.span),
                            ctx,
                        );
                    }
                }
                return Some(hir_error(value.span));
            }
            if !super::first_use::is_undecided_or_literal_expr(value, ctx) {
                let rhs = self.check_expr(value, None, ctx);
                if !rhs.ty.is_error() && !rhs.ty.is_never() {
                    let opt_ty = match rhs.ty.peel_alias() {
                        Type::Option(_) => super::first_use::unruled_base(&rhs.ty),
                        _ => Type::Option(Box::new(super::first_use::unruled_base(&rhs.ty))),
                    };
                    self.note_local_use_expected_with_decider(
                        lid,
                        &opt_ty,
                        value.span,
                        false,
                        Some(value.span),
                        ctx,
                    );
                }
            }
            return Some(hir_error(value.span));
        }
        if super::expr::is_untyped_float_expr(value)
            && self.report_float_into_whole_local(lid, "f64", value.span, ctx)
        {
            return Some(hir_error(value.span));
        }
        if !super::first_use::is_undecided_or_literal_expr(value, ctx) {
            let err_len = self.errors.len();
            let hint_len = self.hints.len();
            let def_len = self.definitions.len();
            let rhs = self.check_expr(value, None, ctx);
            if !rhs.ty.is_error() && !rhs.ty.is_never() {
                self.note_local_use_expected_with_decider(
                    lid,
                    &rhs.ty,
                    value.span,
                    false,
                    Some(value.span),
                    ctx,
                );
            }
            if ctx
                .pending_locals
                .get(&lid)
                .is_some_and(|p| p.decided.is_some())
            {
                return Some(rhs);
            }
            self.errors.truncate(err_len);
            self.hints.truncate(hint_len);
            self.definitions.truncate(def_len);
            if let Some(float) = rhs.ty.as_float()
                && self.report_float_into_whole_local(lid, float.name(), value.span, ctx)
            {
                return Some(hir_error(value.span));
            }
        }
        None
    }

    /// `mut sum := 0` then `sum += 1.5`: a local set from a whole number is never a float, so
    /// the fix writes `0.0` where it was set. Returns whether the error was reported.
    fn report_float_into_whole_local(
        &mut self,
        lid: crate::types::LocalId,
        float: &str,
        value_span: Span,
        ctx: &FnContext,
    ) -> bool {
        let Some(pending) = ctx
            .pending_locals
            .get(&lid)
            .filter(|p| p.kind == super::first_use::PendingKind::IntLit && p.decided.is_none())
        else {
            return false;
        };
        let written = self.slice(pending.init_span).to_string();
        let digits = written.strip_prefix('-').unwrap_or(&written);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return false;
        }
        self.errors.push(
            SemaError::new(format!("expected `int`, got `{float}`"), value_span)
                .with_label("expected `int` here")
                .with_code_fix(pending.init_span, format!("{written}.0")),
        );
        true
    }

    fn check_float_compound_assign(
        &mut self,
        op_span: Span,
        target_ty: &Type,
        op: AssignOp,
        value: &Expr,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if op == AssignOp::RemAssign {
            self.errors.push(
                SemaError::new("modulo `%=` is not supported on floats", op_span)
                    .with_fix("compute `a = a - (a / b).trunc() * b` instead"),
            );
            self.check_expr(value, None, ctx)
        } else if matches!(
            op,
            AssignOp::BitAndAssign | AssignOp::BitOrAssign | AssignOp::BitXorAssign
        ) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` only works on integers, got `{}`",
                        op.as_str(),
                        self.type_name(target_ty)
                    ),
                    op_span,
                )
                .with_fix("use `.to_bits()` for bitwise operations on floats"),
            );
            self.check_expr(value, None, ctx)
        } else {
            let v = self.check_expr(value, Some(target_ty), ctx);
            self.coerce_or_error(v, target_ty)
        }
    }

    fn check_plain_assign_rhs(
        &mut self,
        target_ty: &Type,
        target_wants_writable_view: bool,
        mut_view_local: Option<&(String, Option<crate::hir::HirRule>)>,
        value_mut: bool,
        value: &Expr,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !Self::type_expects_ptr(target_ty) {
            self.emit_redundant_deref_hint(value);
        }
        let v = self.check_expr(value, Some(target_ty), ctx);
        if value_mut && !Self::type_expects_mut_ptr(target_ty) && !target_ty.is_error() {
            self.errors.push(
                SemaError::new(
                    "`mut` on assignment right-hand side is only for `MutPtr`",
                    value.span,
                )
                .with_fix("remove `mut`"),
            );
        }
        let raw_v = v.clone();
        let coerced = if let Some(ptr_coerced) =
            self.try_coerce_into_ptr(v.clone(), target_ty, value_mut, ctx)
        {
            ptr_coerced
        } else {
            let v = if !Self::type_expects_ptr(target_ty) {
                self.auto_deref_ptr(v)
            } else {
                v
            };
            let c = self.coerce_or_error(v, target_ty);
            if !Self::type_expects_ptr(target_ty) {
                self.check_non_string_move_place("assignment", &c, value.span, ctx);
            }
            c
        };
        if target_wants_writable_view && !self.expr_is_writable_view_source(&coerced, ctx) {
            let fix = if let Some(ref_text) = self.hir_expr_ref_deref_target(&coerced) {
                format!("use `with mut s := {ref_text}.make_mut() {{ ... }}`")
            } else {
                "assign a slice of a `mut` buffer, or use a read-only binding".to_string()
            };
            self.errors.push(
                SemaError::new(
                    "cannot assign a read-only view to a `mut` view variable",
                    value.span,
                )
                .with_fix(fix),
            );
        } else if !coerced.ty.is_error()
            && let Some((lhs_name, lhs_rule)) = mut_view_local
            && !self.check_mut_collection_lend(
                &raw_v,
                target_ty,
                lhs_rule.as_ref(),
                None,
                Some(lhs_name.as_str()),
                ctx,
            )
        {
            return hir_error(value.span);
        }
        coerced
    }

    #[allow(clippy::too_many_arguments)]
    fn check_assign_rhs(
        &mut self,
        op_span: Span,
        target_ty: &Type,
        target_wants_writable_view: bool,
        mut_view_local: Option<&(String, Option<crate::hir::HirRule>)>,
        op: AssignOp,
        value_mut: bool,
        value: &Expr,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match op {
            AssignOp::Assign => self.check_plain_assign_rhs(
                target_ty,
                target_wants_writable_view,
                mut_view_local,
                value_mut,
                value,
                ctx,
            ),
            AssignOp::ShlAssign | AssignOp::ShrAssign => {
                let target_int = self.underlying_int_kind(target_ty);
                if !target_ty.is_error() && target_int.is_none() {
                    self.errors.push(SemaError::new(
                        format!(
                            "`{}` only works on integers, got `{}`",
                            op.as_str(),
                            self.type_name(target_ty)
                        ),
                        op_span,
                    ));
                }
                let rhs = self.check_expr(value, None, ctx);
                if !rhs.ty.is_error() {
                    if rhs.ty.as_int().is_none() {
                        self.errors.push(SemaError::new(
                            format!(
                                "shift count must be an integer, got `{}`",
                                self.type_name(&rhs.ty)
                            ),
                            value.span,
                        ));
                    } else if let Some(target_k) = target_int {
                        self.check_const_shift_count(target_k, &rhs);
                    }
                }
                rhs
            }
            AssignOp::AddAssign
            | AssignOp::SubAssign
            | AssignOp::MulAssign
            | AssignOp::DivAssign
            | AssignOp::RemAssign
            | AssignOp::BitAndAssign
            | AssignOp::BitOrAssign
            | AssignOp::BitXorAssign => {
                if !target_ty.is_error() && self.peel_distinct(target_ty).is_float() {
                    self.check_float_compound_assign(op_span, target_ty, op, value, ctx)
                } else if !target_ty.is_error() && self.underlying_int_kind(target_ty).is_none() {
                    let mut err = SemaError::new(
                        format!(
                            "`{}` only works on integers, got `{}`",
                            op.as_str(),
                            self.type_name(target_ty)
                        ),
                        op_span,
                    );
                    if op == AssignOp::AddAssign && *self.peel_distinct(target_ty) == Type::String {
                        err = err.with_fix(
                            "to build strings, use `strings.Builder` from `std.strings` (or string interpolation `\"{a}{b}\"`)",
                        );
                    }
                    self.errors.push(err);
                    self.check_expr(value, None, ctx)
                } else {
                    let v = self.check_expr(value, Some(target_ty), ctx);
                    let coerced = self.coerce_or_error(v, target_ty);
                    if matches!(op, AssignOp::DivAssign | AssignOp::RemAssign)
                        && self.eval_hir_const_int(&coerced) == Some(0)
                    {
                        let msg = if matches!(op, AssignOp::DivAssign) {
                            "division by zero"
                        } else {
                            "remainder by zero"
                        };
                        self.errors.push(
                            SemaError::new(msg, value.span).with_fix("use a non-zero divisor"),
                        );
                    }
                    coerced
                }
            }
        }
    }

    fn check_with_stmt(
        &mut self,
        w: &WithStmt,
        stmt_span: Span,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        let prev_allow = ctx.allowing_make_mut_span;
        ctx.allowing_make_mut_span = allowed_make_mut_span(w.mutable, &w.value);
        let hir_val = self.check_expr(&w.value, None, ctx);
        ctx.allowing_make_mut_span = prev_allow;
        let is_make_mut = is_make_mut_hir(&hir_val);
        if !w.mutable && !hir_val.ty.is_error() && Self::is_place_expr_kind(&hir_val) {
            let val_text = self.slice(w.value.span).trim().to_string();
            let mut hint = SemaError::hint(
                format!(
                    "`with` is not needed to read a place; write `{} := {val_text}` directly",
                    w.name.name
                ),
                Span::new(stmt_span.start, w.value.span.end),
            );
            if ctx.lookup_current_scope(&w.name.name).is_none()
                && let Some(rewritten) = self.rewrite_readonly_with_place(
                    stmt_span,
                    &w.name.name,
                    &val_text,
                    w.body.span,
                )
            {
                hint = hint.with_safe_fix(stmt_span, rewritten, "replaced `with` read with `:=`");
            } else {
                hint = hint.with_hint(format!("write `{} := {val_text}` instead", w.name.name));
            }
            self.hints.push(hint);
        }
        if w.mutable
            && !hir_val.ty.is_error()
            && !matches!(hir_val.kind, HirExprKind::StructLit { .. })
            && !is_make_mut
            && let Err(err) = self.check_place_mutability(&hir_val, ctx)
        {
            self.errors.push(*err);
        }
        if w.mutable && !is_make_mut {
            self.mark_capture_mutated(&hir_val, ctx);
        }
        ctx.push_scope();
        let bad_name = self.check_local_decl_name(&w.name, "a local", false, ctx);
        let origin = if w.mutable {
            LocalOrigin::ForMut
        } else {
            LocalOrigin::Other
        };
        let local = ctx.declare_with_origin(
            w.name.name.clone(),
            w.mutable,
            hir_val.ty.clone(),
            w.name.span,
            origin,
        );
        if bad_name {
            ctx.mark_used(local);
        }
        let (with_erule, with_erule_inferred) =
            self.binding_elem_rule_from_init(&hir_val, &hir_val.ty, w.mutable, ctx);
        ctx.locals[local.0].elem_rule = with_erule;
        ctx.local_elem_rule_inferred[local.0] = with_erule_inferred;
        if w.mutable
            && crate::hir::is_view_type(
                &hir_val.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
            && !self.expr_is_writable_view_source(&hir_val, ctx)
        {
            ctx.readonly_view_locals.insert(local);
        }
        let body = self.check_block(&w.body, ctx, false);
        ctx.pop_scope();
        HirStmtKind::With {
            local,
            mutable: w.mutable,
            value: hir_val,
            body,
        }
    }

    fn rewrite_readonly_with_place(
        &self,
        stmt_span: Span,
        name: &str,
        val_text: &str,
        body_span: Span,
    ) -> Option<String> {
        let src = self.source;
        let start = stmt_span.start;
        let line_start = src[..start].rfind('\n').map_or(0, |i| i + 1);
        let base_indent = &src[line_start..start];
        if !base_indent.chars().all(|c| c == ' ' || c == '\t') {
            return None;
        }
        let body_src = self.slice(body_span);
        let inner = body_src.strip_prefix('{')?.strip_suffix('}')?;
        if !inner.contains('\n') {
            let trimmed = inner.trim();
            if trimmed.is_empty() {
                return Some(format!("{name} := {val_text}"));
            }
            return Some(format!("{name} := {val_text}\n{base_indent}{trimmed}"));
        }
        let mut lines: Vec<&str> = inner.lines().collect();
        if lines.first().is_some_and(|l| l.trim().is_empty()) {
            lines.remove(0);
        }
        while lines.last().is_some_and(|l| l.trim().is_empty()) {
            lines.pop();
        }
        if lines.is_empty() {
            return Some(format!("{name} := {val_text}"));
        }
        let min_indent = lines
            .iter()
            .filter(|l| !l.trim().is_empty())
            .map(|l| l.len() - l.trim_start_matches([' ', '\t']).len())
            .min()
            .unwrap_or(0);
        let mut out = format!("{name} := {val_text}");
        for line in lines {
            out.push('\n');
            if line.trim().is_empty() {
                continue;
            }
            out.push_str(base_indent);
            out.push_str(&line[min_indent..]);
        }
        Some(out)
    }

    fn check_with_context_stmt(&mut self, w: &WithContextStmt, ctx: &mut FnContext) -> HirStmtKind {
        let Some(val_expr) = &w.value else {
            let value = HirExpr {
                kind: HirExprKind::StdIntrinsic {
                    kind: crate::types::StdIntrinsic::AllocNone,
                    args: Vec::new(),
                },
                ty: Type::Cap(CapKind::Alloc),
                span: w.kind.span,
            };
            let prev_scoped = ctx.in_scoped_alloc;
            ctx.in_scoped_alloc = false;
            let body = self.check_block(&w.body, ctx, true);
            ctx.in_scoped_alloc = prev_scoped;
            return HirStmtKind::WithContext {
                kind: CapKind::Alloc,
                value,
                body,
            };
        };
        if w.kind.name.is_empty() {
            return self.check_bare_with_stmt(w, val_expr, ctx);
        }
        let Some(kind) = CapKind::from_name(&w.kind.name) else {
            let mut err = SemaError::new(
                format!("`{}` is not a capability kind", w.kind.name),
                w.kind.span,
            )
            .with_fix(
                "valid capability kinds are `Fs`, `Net`, `Proc`, `Vars`, `Clock`, `Random`, and `Alloc`",
            );
            if let Some(nearest) = nearest_cap_kind(&w.kind.name) {
                err = err.with_code_fix(w.kind.span, nearest);
            }
            self.errors.push(err);
            let _ = self.check_expr(val_expr, None, ctx);
            let body = self.check_block(&w.body, ctx, true);
            return HirStmtKind::WithContext {
                kind: CapKind::Fs,
                value: hir_error(val_expr.span),
                body,
            };
        };
        let expected_ty = Type::Cap(kind);
        let hir_val = self.check_expr(val_expr, Some(&expected_ty), ctx);
        let is_provider = kind == CapKind::Alloc && self.has_alloc_method(&hir_val.ty);
        let value = if !hir_val.ty.is_error() && !hir_val.ty.is_never() && hir_val.ty != expected_ty
        {
            let found = self.type_name(&hir_val.ty);
            let mut err = SemaError::new(
                format!(
                    "`with {} = ...` expects `{}`, got `{found}`",
                    kind.name(),
                    kind.name()
                ),
                val_expr.span,
            );
            err = if is_provider {
                err.with_safe_fix(
                    val_expr.span,
                    self.with_alloc_call(val_expr),
                    "added `.alloc()` to the allocator",
                )
            } else if kind == CapKind::Alloc {
                err.with_fix(
                    "pass `mem.heap`, `mem.none`, or the `.alloc()` of a `mem.Arena`, `mem.FixedBuf` or `mem.Limit`",
                )
            } else {
                let art = super::a_or_an(kind.name());
                err.with_fix(format!("pass {art} `{}` capability value", kind.name()))
            };
            self.errors.push(err);
            hir_error(val_expr.span)
        } else {
            hir_val
        };
        let prev_scoped = ctx.in_scoped_alloc;
        if is_provider {
            ctx.in_scoped_alloc = true;
        }
        if kind == CapKind::Alloc && !value.ty.is_error() {
            ctx.in_scoped_alloc = !matches!(
                value.kind,
                HirExprKind::StdIntrinsic {
                    kind: crate::types::StdIntrinsic::MemHeap
                        | crate::types::StdIntrinsic::AllocNone,
                    ..
                }
            );
        }
        let body = self.check_block(&w.body, ctx, true);
        ctx.in_scoped_alloc = prev_scoped;
        HirStmtKind::WithContext { kind, value, body }
    }

    fn check_bare_with_stmt(
        &mut self,
        w: &WithContextStmt,
        val_expr: &Expr,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        let header_span = Span::new(w.kind.span.start, val_expr.span.end);
        if let ExprKind::Call { callee, args } = &val_expr.kind
            && let ExprKind::Ident(name) = &callee.kind
            && let [arg] = args.as_slice()
            && let Some(kind) = nearest_cap_kind(&name.name)
        {
            let mut arg_src = self.slice(arg.value.span).trim().to_string();
            if kind == "Alloc" {
                let hir_arg = self.check_expr(&arg.value, None, ctx);
                if self.has_alloc_method(&hir_arg.ty) {
                    arg_src = self.with_alloc_call(&arg.value);
                }
            }
            self.errors.push(
                SemaError::new(
                    format!("`{}` is not written as a function; a capability block is `with Kind = value`", name.name),
                    header_span,
                )
                .with_code_fix(header_span, format!("with {kind} = {arg_src}")),
            );
            let body = self.check_block(&w.body, ctx, true);
            return HirStmtKind::WithContext {
                kind: CapKind::Alloc,
                value: hir_error(val_expr.span),
                body,
            };
        }
        let hir_val = self.check_expr(val_expr, None, ctx);
        let alloc_target = if hir_val.ty == Type::Cap(CapKind::Alloc) {
            Some(self.slice(val_expr.span).trim().to_string())
        } else {
            self.has_alloc_method(&hir_val.ty)
                .then(|| self.with_alloc_call(val_expr))
        };
        if let Some(target_src) = alloc_target {
            self.errors.push(
                SemaError::new(
                    "`with` needs the capability kind before the value",
                    header_span,
                )
                .with_code_fix(header_span, format!("with Alloc = {target_src}")),
            );
        } else {
            self.errors.push(
                SemaError::new(
                    "expected `with x := expr { ... }` or `with Kind = value { ... }`",
                    header_span,
                )
                .with_fix(
                    "write `with x := expr { ... }` to borrow, or\n        `with Kind = value { ... }` to swap a capability",
                ),
            );
        }
        let body = self.check_block(&w.body, ctx, true);
        HirStmtKind::WithContext {
            kind: CapKind::Alloc,
            value: hir_error(val_expr.span),
            body,
        }
    }

    /// Whether `value.alloc()` gives an `Alloc`, so a message can say to write it.
    pub(super) fn has_alloc_method(&self, ty: &Type) -> bool {
        let gives_alloc = Type::Cap(CapKind::Alloc);
        let owner = match ty.peel_alias() {
            Type::Ref(inner) => return self.has_alloc_method(inner),
            Type::TypeParam { id, .. } => {
                let Some(crate::types::ConceptBound::User(cid)) = self.type_param_bound(*id) else {
                    return false;
                };
                return self.concept_defs[cid.0].methods.iter().any(|m| {
                    m.name == "alloc"
                        && !m.is_unsafe
                        && !m.receiver_mode.is_mut()
                        && m.params.is_empty()
                        && m.return_type == gives_alloc
                });
            }
            Type::Struct(sid) => TypeOwner::Struct(*sid),
            Type::Enum(eid) => TypeOwner::Enum(*eid),
            Type::Distinct(did) => TypeOwner::Distinct(*did),
            _ => return false,
        };
        let lookup = self
            .owner_type_bindings(owner)
            .map_or(owner, |(template, _)| template);
        let Some(fid) = self.method_map.get(&(lookup, "alloc".to_string())) else {
            return false;
        };
        let sig = &self.fn_sigs[fid.0];
        (sig.vis == denim_syntax::ast::Visibility::Pub || sig.pkg == self.active_pkg_prefix())
            && !sig.is_unsafe
            && sig.receiver.is_some_and(|r| !r.mutable)
            && sig.params.is_empty()
            && sig.return_type == gives_alloc
    }

    /// The source of `value` with `.alloc()` after it.
    fn with_alloc_call(&self, value: &Expr) -> String {
        let text = self.slice(value.span).trim();
        match value.kind {
            ExprKind::Ident(_)
            | ExprKind::SelfExpr
            | ExprKind::Field { .. }
            | ExprKind::Call { .. }
            | ExprKind::MethodCall { .. }
            | ExprKind::Index { .. }
            | ExprKind::StructLit { .. }
            | ExprKind::GenericCall(_)
            | ExprKind::Group(_)
            | ExprKind::Try(_) => format!("{text}.alloc()"),
            _ => format!("({text}).alloc()"),
        }
    }

    fn check_return_stmt(
        &mut self,
        opt_expr: Option<&Expr>,
        stmt_span: Span,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        if ctx.defer_depth > 0 {
            self.errors.push(
                SemaError::new("`return` is not allowed inside `defer`", stmt_span)
                    .with_fix("remove `return` from the deferred block"),
            );
            if let Some(expr) = opt_expr {
                let _ = self.check_expr(expr, None, ctx);
            }
            return HirStmtKind::Return(None);
        }

        let expected_ret = ctx.return_type.clone();
        match (opt_expr, &expected_ret) {
            (None, Type::Void | Type::Error) => HirStmtKind::Return(None),
            (None, ty) if is_result_void(ty) => HirStmtKind::Return(Some(HirExpr {
                kind: HirExprKind::ResultOk(None),
                ty: expected_ret,
                span: stmt_span,
            })),
            (None, Type::Never) => {
                self.errors.push(
                    SemaError::new("a `never` function cannot return", stmt_span)
                        .with_fix("remove `return` or change the function return type"),
                );
                HirStmtKind::Return(None)
            }
            (None, _) => {
                let ty_name = self.type_name(&expected_ret);
                let art = super::a_or_an(&ty_name);
                self.errors.push(
                    SemaError::new(format!("`return` needs {art} `{ty_name}` value"), stmt_span)
                        .with_fix(format!("write `return <value>` of type `{ty_name}`")),
                );
                HirStmtKind::Return(None)
            }
            (Some(expr), Type::Never) => {
                let hir_e = self.check_expr(expr, None, ctx);
                if !hir_e.ty.is_error() && !hir_e.ty.is_never() {
                    self.errors.push(
                        SemaError::new("a `never` function cannot return", stmt_span)
                            .with_fix("remove `return` or change the function return type"),
                    );
                }
                HirStmtKind::Return(Some(hir_e))
            }
            (Some(expr), Type::Void) => {
                let hir_e = self.check_expr(expr, None, ctx);
                if !hir_e.ty.is_error() {
                    let found_name = self.type_name(&hir_e.ty);
                    self.errors.push(
                        SemaError::new("this function does not return a value", expr.span)
                            .with_fix(format!(
                                "write `return` alone, or add `-> {found_name}` to the function signature"
                            )),
                    );
                }
                HirStmtKind::Return(Some(hir_e))
            }
            (Some(expr), _) => self.check_return_value_expr(expr, stmt_span, &expected_ret, ctx),
        }
    }

    fn check_return_value_expr(
        &mut self,
        expr: &Expr,
        stmt_span: Span,
        expected_ret: &Type,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        let check_target = if let ExprKind::Own(inner) = &expr.kind {
            let inner_text = self.slice(inner.span).trim().to_string();
            let mut err = SemaError::new("`own` is not written on `return`", expr.span);
            err = if inner_text.contains('\n') {
                err.with_hint(format!("write `return {inner_text}`"))
            } else {
                err.with_safe_fix(expr.span, inner_text, "removed `own` on `return`")
            };
            self.errors.push(err);
            inner.as_ref()
        } else {
            expr
        };
        let prev_ret = ctx.in_return_expr;
        ctx.in_return_expr = true;
        let hir_e = self.check_expr(check_target, Some(expected_ret), ctx);
        ctx.in_return_expr = prev_ret;
        if is_result_void(expected_ret)
            && matches!(hir_e.kind, HirExprKind::ResultOk(None))
            && matches!(
                &expr.kind,
                ExprKind::Call { callee, args }
                    if args.is_empty()
                        && matches!(&callee.kind, ExprKind::Ident(id) if id.name == "Ok")
            )
        {
            let ret_name = self.type_name(expected_ret);
            self.hints.push(
                SemaError::hint(
                    format!("`Ok()` is not needed on `return`; `{ret_name}` is already expected"),
                    expr.span,
                )
                .with_safe_fix(stmt_span, "return", "removed redundant `Ok()`"),
            );
        }
        if is_result_void(expected_ret)
            && !hir_e.ty.is_error()
            && *hir_e.ty.peel_alias() == Type::Void
        {
            let ret_name = self.type_name(expected_ret);
            let expr_text = self.slice(expr.span);
            self.errors.push(
                SemaError::new(
                    format!("cannot return a `void` value from `{ret_name}`"),
                    expr.span,
                )
                .with_fix(format!(
                    "call `{expr_text}` on its own line and write `return`"
                )),
            );
            return HirStmtKind::Return(Some(hir_error(expr.span)));
        }
        if !Self::type_expects_ptr(expected_ret) {
            self.emit_redundant_deref_hint(expr);
        }
        let hir_e = if let Some(ptr_coerced) =
            self.try_coerce_into_ptr(hir_e.clone(), expected_ret, false, ctx)
        {
            ptr_coerced
        } else {
            self.try_reach_through_return(hir_e, expected_ret)
        };
        let hir_e = self.try_lift_result_for_inferred_return(hir_e, expected_ret);
        let coerced = self.coerce_or_error(hir_e, expected_ret);
        HirStmtKind::Return(Some(coerced))
    }

    fn check_loop_jump_stmt(
        &mut self,
        kw: &str,
        kind: HirStmtKind,
        span: Span,
        ctx: &FnContext,
    ) -> HirStmtKind {
        if ctx.loop_depth == 0 {
            if ctx.defer_depth > 0 {
                self.errors.push(
                    SemaError::new(format!("`{kw}` is not allowed inside `defer`"), span)
                        .with_fix(format!("remove `{kw}` from the deferred block")),
                );
            } else {
                self.errors.push(
                    SemaError::new(format!("`{kw}` can only be used inside a `for` loop"), span)
                        .with_fix(format!("remove `{kw}` or move it inside a `for` loop")),
                );
            }
        }
        kind
    }

    fn check_expr_stmt(
        &mut self,
        expr: &Expr,
        is_last_fn_stmt: bool,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        let errs_before = self.errors.len();
        let expected = match &expr.kind {
            ExprKind::If(ie)
                if is_last_fn_stmt
                    && !matches!(ctx.return_type, Type::Void | Type::Error)
                    && if_expr_wants_expected(ie) =>
            {
                Some(ctx.return_type.clone())
            }
            _ => None,
        };
        let hir_e = self.check_expr(expr, expected.as_ref(), ctx);
        if self.errors.len() == errs_before && !hir_e.ty.is_error() {
            self.report_unused_expr_stmt(expr, &hir_e, is_last_fn_stmt, ctx);
        }
        HirStmtKind::Expr(hir_e)
    }

    fn report_unused_expr_stmt(
        &mut self,
        expr: &Expr,
        hir_e: &HirExpr,
        is_last_fn_stmt: bool,
        ctx: &mut FnContext,
    ) {
        let expr_text = self.slice(expr.span).to_string();
        if let ExprKind::If(ie) = &expr.kind {
            self.report_unused_if_expr_stmt(ie, expr.span, &expr_text, hir_e, is_last_fn_stmt, ctx);
            return;
        }
        if matches!(hir_e.ty, Type::Result { .. }) {
            self.errors.push(
                SemaError::new(
                    "this `Result` is ignored and its error would be lost",
                    expr.span,
                )
                .with_fix(format!(
                    "handle it with `?`, `or`, or `switch`, or discard it with `_ := {expr_text}`"
                )),
            );
            return;
        }
        let allowed_stmt = matches!(
            hir_e.kind,
            HirExprKind::Call { .. }
                | HirExprKind::CallIndirect { .. }
                | HirExprKind::GenericCall { .. }
                | HirExprKind::ConceptMethodCall { .. }
                | HirExprKind::MethodCall { .. }
                | HirExprKind::Print { .. }
                | HirExprKind::StdIntrinsic { .. }
                | HirExprKind::Panic { .. }
                | HirExprKind::Switch(_)
                | HirExprKind::RawWrite { .. }
                | HirExprKind::Error
        ) || (matches!(
            hir_e.kind,
            HirExprKind::Try { .. } | HirExprKind::Or { .. } | HirExprKind::Unsafe { .. }
        ) && matches!(hir_e.ty, Type::Void | Type::Never | Type::Error));
        if allowed_stmt {
            return;
        }
        let looks_like_return = !matches!(ctx.return_type, Type::Void | Type::Never | Type::Error)
            && !hir_e.ty.is_error()
            && !hir_e.ty.is_never()
            && self.can_lift_to(&hir_e.ty, &ctx.return_type);
        if looks_like_return {
            if !ctx.reported_implicit_return {
                ctx.reported_implicit_return = true;
                self.errors.push(not_returned(&expr_text, expr.span));
            }
        } else if !ctx.reported_implicit_return {
            let fix = if expr_text.contains('\n') {
                "bind it with `_ :=` or remove it".to_string()
            } else {
                format!("bind it with `_ := {expr_text}` or remove it")
            };
            self.errors.push(
                SemaError::new("this value is computed and never used", expr.span).with_fix(fix),
            );
        }
    }

    fn report_unused_if_expr_stmt(
        &mut self,
        ie: &IfExpr,
        span: Span,
        expr_text: &str,
        hir_e: &HirExpr,
        is_last_fn_stmt: bool,
        ctx: &mut FnContext,
    ) {
        if hir_e.ty == Type::Void {
            let mut err =
                SemaError::new("`if ... then` is a value expression, not a statement", span);
            let fix = self.format_if_expr_as_stmt(ie);
            if !expr_text.contains('\n') {
                err = err.with_code_fix(span, fix);
            } else {
                err = err.with_fix(format!("write `{fix}`"));
            }
            self.errors.push(err);
            return;
        }
        let can_return = is_last_fn_stmt
            && !matches!(ctx.return_type, Type::Void | Type::Never | Type::Error)
            && !hir_e.ty.is_never()
            && self.can_lift_to(&hir_e.ty, &ctx.return_type);
        if can_return {
            if !ctx.reported_implicit_return {
                ctx.reported_implicit_return = true;
                let mut err = not_returned(expr_text, span);
                if !expr_text.contains('\n') {
                    err.hint = None;
                    err = err.with_code_fix(span, format!("return {expr_text}"));
                }
                self.errors.push(err);
            }
            return;
        }
        if matches!(hir_e.ty, Type::Result { .. }) {
            self.errors.push(
                SemaError::new(
                    "this `Result` is ignored and its error would be lost",
                    span,
                )
                .with_fix(format!(
                    "handle it with `?`, `or`, or `switch`, or discard it with `_ := {expr_text}`"
                )),
            );
            return;
        }
        if !ctx.reported_implicit_return {
            self.errors.push(SemaError::new(
                "this value is computed and never used",
                span,
            ));
        }
    }

    fn format_if_expr_as_stmt(&self, ie: &IfExpr) -> String {
        let mut out = String::new();
        for (i, br) in ie.branches.iter().enumerate() {
            if i > 0 {
                out.push_str(" else ");
            }
            let cond = self.slice(br.cond.span).trim();
            let val = self.slice(br.value.span).trim();
            if let Some(bind) = &br.bind {
                let kw_mut = if bind.mutable { "mut " } else { "" };
                out.push_str(&format!(
                    "if {kw_mut}{} := {cond} {{ {val} }}",
                    bind.name.name
                ));
            } else {
                out.push_str(&format!("if {cond} {{ {val} }}"));
            }
        }
        let else_val = self.slice(ie.else_expr.span).trim();
        out.push_str(&format!(" else {{ {else_val} }}"));
        out
    }

    fn check_if_stmt(&mut self, if_stmt: &IfStmt, ctx: &mut FnContext) -> HirStmtKind {
        let mut branches = Vec::with_capacity(if_stmt.branches.len());
        for br in &if_stmt.branches {
            if let Some(bind) = &br.bind {
                let (cond, inner_ty) = self.check_opt_bind_expr(&br.cond, "if", bind, ctx);
                let allow_unwrap = Self::expr_is_ident(&br.cond, &bind.name.name);
                ctx.push_scope();
                let lid =
                    self.declare_opt_bind_local(bind, &cond, inner_ty, br.span, allow_unwrap, ctx);
                let body = self.check_block(&br.body, ctx, false);
                ctx.pop_scope();
                branches.push(HirIfBranch {
                    binding: Some(lid),
                    cond,
                    body,
                    span: br.span,
                });
            } else {
                let cond = self.check_bool_condition(&br.cond, "if", ctx);
                let body = self.check_block(&br.body, ctx, true);
                branches.push(HirIfBranch {
                    binding: None,
                    cond,
                    body,
                    span: br.span,
                });
            }
        }
        let else_block = if_stmt
            .else_block
            .as_ref()
            .map(|b| self.check_block(b, ctx, true));
        HirStmtKind::If {
            branches,
            else_block,
        }
    }

    pub(super) fn check_opt_bind_expr(
        &mut self,
        expr: &Expr,
        kw: &str,
        bind: &IfBind,
        ctx: &mut FnContext,
    ) -> (HirExpr, Type) {
        let hir_opt = self.check_expr(expr, None, ctx);
        if hir_opt.ty.is_error() || hir_opt.ty.is_never() {
            return (hir_opt, Type::Error);
        }
        if let Type::Option(inner) = hir_opt.ty.peel_alias() {
            let inner_ty = inner.as_ref().clone();
            return (hir_opt, inner_ty);
        }
        let ok_of_never_failing = match hir_opt.ty.peel_alias() {
            Type::Result { ok, err } if self.type_name(err) == "never" => Some(self.type_name(ok)),
            _ => None,
        };
        let expr_text = self.slice(expr.span).trim();
        let name = &bind.name.name;
        if let Some(ok_name) = ok_of_never_failing {
            self.errors.push(
                SemaError::new(
                    format!("`{expr_text}` never fails, so there is nothing to unwrap"),
                    expr.span,
                )
                .with_fix(format!(
                    "return `{ok_name}` instead of a `Result` and write `{name} := {expr_text}`"
                )),
            );
            return (hir_opt, Type::Error);
        }
        let found = self.type_name(&hir_opt.ty);
        let fix = if hir_opt.ty == Type::Bool {
            format!("write `{kw} {expr_text} {{ ... }}` without `:=`")
        } else if matches!(hir_opt.ty.peel_alias(), Type::Result { .. }) {
            if kw == "for" {
                format!(
                    "write `for {{ {name} := {expr_text} or e {{ ... }} }}` or `switch` on the `Result`"
                )
            } else {
                format!(
                    "handle the error with `{name} := {expr_text} or e {{ ... }}` or `switch {expr_text} {{ case Ok({name}): ... case Err(e): ... }}`"
                )
            }
        } else if kw == "for" {
            "use an expression returning `Option[T]`".to_string()
        } else {
            format!(
                "use an `Option` expression, or bind it on its own line with `{name} := {expr_text}`"
            )
        };
        self.errors.push(
            SemaError::new(
                format!("`{kw} {name} := ...` takes an `Option`, got `{found}`"),
                expr.span,
            )
            .with_fix(fix),
        );
        (hir_opt, Type::Error)
    }

    pub(super) fn declare_opt_bind_local(
        &mut self,
        bind: &IfBind,
        hir_opt: &HirExpr,
        inner_ty: Type,
        stmt_span: Span,
        allow_same_name_unwrap: bool,
        ctx: &mut FnContext,
    ) -> crate::types::LocalId {
        let bad_name =
            self.check_local_decl_name(&bind.name, "a local", allow_same_name_unwrap, ctx);
        if bind.mutable
            && self.type_is_or_opt_view(&inner_ty)
            && !self.expr_is_writable_view_source(hir_opt, ctx)
        {
            self.errors.push(
                SemaError::new(
                    format!("cannot bind read-only view to `mut {}`", bind.name.name),
                    stmt_span,
                )
                .with_fix(format!(
                    "bind `{}` without `mut`, or use a `mut` view source",
                    bind.name.name
                )),
            );
        }
        let elem_rule = self.collection_type_elem_rule(&inner_ty);
        let is_opt_place_read =
            !bind.mutable && self.is_owning_type(&inner_ty) && Self::is_place_expr_kind(hir_opt);
        let lid = ctx.declare_with_origin(
            bind.name.name.clone(),
            bind.mutable,
            inner_ty,
            bind.name.span,
            LocalOrigin::LocalDecl,
        );
        if is_opt_place_read {
            ctx.read_locals.insert(lid);
        }
        if bad_name {
            ctx.mark_used(lid);
        }
        ctx.locals[lid.0].elem_rule = elem_rule;
        self.record_def(bind.name.span, bind.name.span);
        if bind.mutable {
            ctx.set_decl_span(lid, Span::new(stmt_span.start, bind.name.span.end));
        }
        lid
    }

    pub(super) fn check_bool_condition(
        &mut self,
        cond: &Expr,
        kw: &str,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_cond = self.check_expr(cond, Some(&Type::Bool), ctx);
        if !hir_cond.ty.is_error() && !hir_cond.ty.is_never() && hir_cond.ty != Type::Bool {
            let cond_text = self.slice(cond.span).trim().to_string();
            let found = self.type_name(&hir_cond.ty);
            let fix = if hir_cond.ty.as_int().is_some() {
                format!("write `{kw} {cond_text} != 0`")
            } else if kw == "if" && matches!(hir_cond.ty.peel_alias(), Type::Option(_)) {
                format!(
                    "write `{cond_text} or default` or `if x := {cond_text} then ... else ...` (or `if x := {cond_text} {{ ... }}` for a statement)"
                )
            } else {
                format!("use a `bool` expression as the `{kw}` condition")
            };
            self.errors.push(
                SemaError::new(
                    format!("`{kw}` condition must be `bool`, got `{found}`"),
                    cond.span,
                )
                .with_fix(fix),
            );
        }
        hir_cond
    }

    fn check_for_stmt(&mut self, for_stmt: &ForStmt, ctx: &mut FnContext) -> HirStmtKind {
        match &for_stmt.kind {
            ForKind::Infinite => {
                ctx.loop_depth += 1;
                let body = self.check_block(&for_stmt.body, ctx, true);
                ctx.loop_depth -= 1;
                HirStmtKind::For {
                    kind: HirForKind::Infinite,
                    body,
                }
            }
            ForKind::While(cond) => {
                let hir_cond = self.check_bool_condition(cond, "for", ctx);
                ctx.loop_depth += 1;
                let body = self.check_block(&for_stmt.body, ctx, true);
                ctx.loop_depth -= 1;
                HirStmtKind::For {
                    kind: HirForKind::While(hir_cond),
                    body,
                }
            }
            ForKind::ForOpt {
                mutable,
                binding,
                expr,
            } => {
                let bind = IfBind {
                    mutable: *mutable,
                    name: binding.clone(),
                };
                let (hir_opt, inner_ty) = self.check_opt_bind_expr(expr, "for", &bind, ctx);
                ctx.push_scope();
                let lid = self.declare_opt_bind_local(
                    &bind,
                    &hir_opt,
                    inner_ty,
                    for_stmt.span,
                    false,
                    ctx,
                );
                ctx.loop_depth += 1;
                let body = self.check_block(&for_stmt.body, ctx, false);
                ctx.loop_depth -= 1;
                ctx.pop_scope();
                HirStmtKind::For {
                    kind: HirForKind::ForOpt {
                        binding: lid,
                        expr: hir_opt,
                    },
                    body,
                }
            }
            ForKind::ForIn {
                mutable,
                binding,
                value_binding,
                iter,
            } => {
                if let ExprKind::Range {
                    start,
                    end,
                    inclusive,
                } = &iter.kind
                {
                    if let Some(vb) = value_binding {
                        self.errors.push(
                            SemaError::new(
                                "cannot bind two loop variables in a range `for` loop",
                                vb.span,
                            )
                            .with_fix(format!("write `for {} in ...`", binding.name)),
                        );
                    }
                    self.check_for_range_stmt(
                        *mutable,
                        binding,
                        start.as_deref(),
                        end.as_deref(),
                        *inclusive,
                        iter.span,
                        &for_stmt.body,
                        ctx,
                    )
                } else {
                    self.check_for_each_stmt(
                        *mutable,
                        binding,
                        value_binding.as_ref(),
                        iter,
                        &for_stmt.body,
                        ctx,
                    )
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_for_range_stmt(
        &mut self,
        mutable: bool,
        binding: &Ident,
        start: Option<&Expr>,
        end: Option<&Expr>,
        inclusive: bool,
        iter_span: Span,
        body_ast: &Block,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        if mutable {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot mark range loop variable `{}` as `mut`",
                        binding.name
                    ),
                    binding.span,
                )
                .with_fix(format!("write `for {} in ...`", binding.name)),
            );
        }
        let (Some(start_e), Some(end_e)) = (start, end) else {
            self.errors.push(
                SemaError::new("`for` range needs both a start and an end", iter_span)
                    .with_fix("write `for i in start..end` or `for i in start..=end`"),
            );
            ctx.push_scope();
            let bad_name = self.check_local_decl_name(binding, "a local", false, ctx);
            let local = ctx.declare(binding.name.clone(), false, Type::Error, binding.span);
            if bad_name {
                ctx.mark_used(local);
            }
            ctx.loop_depth += 1;
            let body = self.check_block(body_ast, ctx, false);
            ctx.loop_depth -= 1;
            ctx.pop_scope();
            return HirStmtKind::For {
                kind: HirForKind::ForRange {
                    binding: local,
                    start: hir_error(iter_span),
                    end: hir_error(iter_span),
                    inclusive,
                },
                body,
            };
        };

        let both_bare_lits = is_untyped_int_expr(start_e) && is_untyped_int_expr(end_e);
        let predecided = if both_bare_lits && binding.name != "_" {
            ctx.predecided_locals.get(&binding.span).cloned()
        } else {
            None
        };
        let hint = predecided.as_ref().and_then(|(ty, _)| ty.as_int());
        let err_before = self.errors.len();
        let (hir_start, hir_end, elem_ty) = self.check_int_pair(start_e, end_e, hint, "range", ctx);
        if let Some((decided_ty, decide_span)) = &predecided
            && self.errors.len() > err_before
        {
            let ty_name = self.type_name(decided_ty);
            let end_lit = super::first_use::strip_parens(end_e);
            let inclusive_fix = if !inclusive
                && !hir_start.ty.is_error()
                && let Some(k) = decided_ty.as_int()
                && let ExprKind::IntLit(v) = end_lit.kind
                && u128::try_from(k.max_value())
                    .ok()
                    .is_some_and(|max| v == max + 1)
            {
                let start_src = self.slice(start_e.span).trim();
                Some(format!("{start_src}..={}", k.max_value()))
            } else {
                None
            };
            for err in &mut self.errors[err_before..] {
                if let Some(ref repl) = inclusive_fix
                    && err.span == end_lit.span
                {
                    *err = err
                        .clone()
                        .with_code_fix(iter_span, repl.clone())
                        .with_fix(format!("write `{repl}` for an inclusive range"));
                }
                *err = err.clone().with_secondary(
                    *decide_span,
                    format!("type `{ty_name}` decided from first use here"),
                );
            }
        }
        if let (Some(lo), Some(hi)) = (
            self.eval_hir_const_int(&hir_start),
            self.eval_hir_const_int(&hir_end),
        ) {
            let empty = if inclusive { lo > hi } else { lo >= hi };
            if empty {
                let op = if inclusive { "..=" } else { ".." };
                let msg = if lo > hi {
                    format!(
                        "range `{lo}{op}{hi}` is empty, so this loop runs zero times (ranges count upward; use a `for` condition loop to count down)"
                    )
                } else {
                    format!("range `{lo}{op}{hi}` is empty, so this loop runs zero times")
                };
                self.hints.push(SemaError::hint(msg, iter_span));
            }
        }
        ctx.push_scope();
        let bad_name = self.check_local_decl_name(binding, "a local", false, ctx);
        let local = ctx.declare(binding.name.clone(), false, elem_ty, binding.span);
        if let Some((decided_ty, decide_span)) = predecided {
            if decide_span != binding.span {
                ctx.decided_from_use
                    .insert(local, (decided_ty, decide_span));
            }
        } else if both_bare_lits && binding.name != "_" {
            ctx.pending_locals.insert(
                local,
                super::first_use::PendingLocal {
                    kind: super::first_use::PendingKind::ForRangeLit,
                    decl_span: binding.span,
                    init_span: iter_span,
                    decided: None,
                    decider_span: None,
                },
            );
        }
        if mutable || bad_name {
            ctx.mark_used(local);
        }
        ctx.loop_depth += 1;
        let body = self.check_block(body_ast, ctx, false);
        ctx.loop_depth -= 1;
        ctx.pop_scope();
        HirStmtKind::For {
            kind: HirForKind::ForRange {
                binding: local,
                start: hir_start,
                end: hir_end,
                inclusive,
            },
            body,
        }
    }

    fn resolve_for_cursor(&mut self, iter_ty: &Type, iter_span: Span) -> Option<ResolvedCursor> {
        let owner = match iter_ty.peel_alias() {
            Type::Struct(sid) => TypeOwner::Struct(*sid),
            Type::Enum(eid) => TypeOwner::Enum(*eid),
            Type::Distinct(did) => TypeOwner::Distinct(*did),
            _ => return None,
        };
        let (start_owner, start_bindings) = self
            .owner_type_bindings(owner)
            .unwrap_or((owner, Vec::new()));
        let &start_fn = self.method_map.get(&(start_owner, "start".to_string()))?;
        let start_sig = self.fn_sigs[start_fn.0].clone();
        if start_sig.receiver.is_none()
            || !start_sig.params.is_empty()
            || !start_sig.type_params.is_empty()
        {
            return None;
        }
        let cursor_ty = self.substitute_type(&start_sig.return_type, &start_bindings, iter_span);
        let cur_owner = match cursor_ty.peel_alias() {
            Type::Struct(sid) => TypeOwner::Struct(*sid),
            Type::Enum(eid) => TypeOwner::Enum(*eid),
            Type::Distinct(did) => TypeOwner::Distinct(*did),
            _ => return None,
        };
        let (next_owner, next_bindings) = self
            .owner_type_bindings(cur_owner)
            .unwrap_or((cur_owner, Vec::new()));
        let &next_fn = self.method_map.get(&(next_owner, "next".to_string()))?;
        let next_sig = self.fn_sigs[next_fn.0].clone();

        // The loop calls both with no `unsafe` written at the call.
        for (name, sig) in [("start", &start_sig), ("next", &next_sig)] {
            if sig.is_unsafe {
                let ty_name = self.type_name(iter_ty);
                self.errors.push(
                    SemaError::new(
                        format!("`for` cannot call `unsafe fn {name}` of `{ty_name}`"),
                        iter_span,
                    )
                    .with_fix("make it a safe `fn` with an `unsafe` block inside"),
                );
            }
        }

        if start_sig.receiver.is_some_and(|r| r.mutable) {
            let ty_name = self.type_name(iter_ty);
            self.errors.push(
                SemaError::new(
                    format!("`start` on `{ty_name}` cannot take `mut self`"),
                    iter_span,
                )
                .with_fix("change `start` to take `self` or `own self`"),
            );
        }
        let mut elem_ty = Type::Error;
        if !next_sig.receiver.is_some_and(|r| r.mutable)
            || !next_sig.params.is_empty()
            || !next_sig.type_params.is_empty()
        {
            let cur_name = self.type_name(&cursor_ty);
            self.errors.push(
                SemaError::new(
                    format!("`next` on `{cur_name}` must take `mut self` with no arguments"),
                    iter_span,
                )
                .with_fix("define `fn next(mut self) -> Option[T]`"),
            );
        } else {
            let next_ret = self.substitute_type(&next_sig.return_type, &next_bindings, iter_span);
            if let Type::Option(inner) = next_ret.peel_alias() {
                elem_ty = (**inner).clone();
            } else {
                let cur_name = self.type_name(&cursor_ty);
                self.errors.push(
                    SemaError::new(
                        format!("`next` on `{cur_name}` must return `Option[T]`"),
                        iter_span,
                    )
                    .with_fix("change `next` to return `Option[T]`"),
                );
            }
        }
        let start_type_args = if start_sig.is_generic_template {
            start_bindings.into_iter().map(|(_, t)| t).collect()
        } else {
            Vec::new()
        };
        let next_type_args = if next_sig.is_generic_template {
            next_bindings.into_iter().map(|(_, t)| t).collect()
        } else {
            Vec::new()
        };
        Some(ResolvedCursor {
            start_fn,
            start_type_args,
            next_fn,
            next_type_args,
            cursor_ty,
            elem_ty,
        })
    }

    fn check_for_cursor_stmt(
        &mut self,
        cursor: ResolvedCursor,
        mutable: bool,
        binding: &Ident,
        hir_iter: HirExpr,
        body_ast: &Block,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        let ResolvedCursor {
            start_fn,
            start_type_args,
            next_fn,
            next_type_args,
            cursor_ty,
            elem_ty,
        } = cursor;
        if mutable {
            self.errors.push(
                SemaError::new("cannot use `for mut` over a cursor", binding.span)
                    .with_fix("use `for item in ...` (cursors yield read-only views)"),
            );
        }

        ctx.push_scope();
        let bad_name = self.check_local_decl_name(binding, "a local", false, ctx);
        let local = ctx.declare_with_origin(
            binding.name.clone(),
            false,
            elem_ty.clone(),
            binding.span,
            LocalOrigin::Other,
        );
        if bad_name {
            ctx.mark_used(local);
        }
        ctx.loop_depth += 1;
        let body = self.check_block(body_ast, ctx, false);
        ctx.loop_depth -= 1;
        ctx.pop_scope();

        HirStmtKind::For {
            kind: HirForKind::ForCursor {
                binding: local,
                iter: hir_iter,
                start_fn,
                start_type_args,
                next_fn,
                next_type_args,
                cursor_ty,
                elem_ty,
            },
            body,
        }
    }

    fn report_own_in_for(
        &mut self,
        own_span: Span,
        binding: &Ident,
        iter: &Expr,
        hir_iter: &HirExpr,
        ctx: &FnContext,
    ) {
        let label = match &iter.kind {
            ExprKind::Ident(name) => format!("`for` borrows `{}`; remove `own`", name.name),
            _ => "remove `own`".to_string(),
        };
        let mut err = SemaError::new(
            "`for` borrows what it iterates and cannot take `own`",
            Span::new(own_span.start, own_span.start + "own".len()),
        )
        .with_label(label)
        .with_safe_fix(
            Span::new(own_span.start, iter.span.start),
            "",
            "removed `own` on what `for` iterates",
        );
        if let Some(hint) = self.move_out_of_for_hint(binding, iter, hir_iter, ctx) {
            err = err.with_hint(hint);
        }
        self.errors.push(err);
    }

    /// How to move the elements out instead, naming only what builds for this value.
    fn move_out_of_for_hint(
        &self,
        binding: &Ident,
        iter: &Expr,
        hir_iter: &HirExpr,
        ctx: &FnContext,
    ) -> Option<String> {
        let (elem, is_list) = match hir_iter.ty.peel_alias() {
            Type::List(elem) => (elem, true),
            Type::Array { elem, .. } => (elem, false),
            _ => return None,
        };
        let name = &binding.name;
        let source = self.slice(iter.span).trim();
        // Both ways change the value, so a temporary or a fixed local has neither.
        if name == "_"
            || source.contains('\n')
            || !crate::hir::type_needs_drop(
                elem,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
            || self.check_place_mutability(hir_iter, ctx).is_err()
        {
            return None;
        }
        let take = matches!(
            elem.peel_alias(),
            Type::String | Type::List(_) | Type::Option(_)
        )
        .then(|| format!("`for mut {name} in {source}` with `{name}.take()`"));
        let pop = is_list.then(|| {
            format!("`for {name} := {source}.pop()`, which goes from the last to the first")
        });
        let ways: Vec<String> = take.into_iter().chain(pop).collect();
        (!ways.is_empty()).then(|| format!("to move the elements out, use {}", ways.join(", or ")))
    }

    fn check_for_each_stmt(
        &mut self,
        mutable: bool,
        binding: &Ident,
        value_binding: Option<&Ident>,
        iter: &Expr,
        body_ast: &Block,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        // `for` lends what it iterates. Check the value without the `own`, so this is the one error.
        let (own_span, iter) = match &super::first_use::strip_parens(iter).kind {
            ExprKind::Own(inner) => (Some(super::first_use::strip_parens(iter).span), &**inner),
            _ => (None, iter),
        };
        let hir_iter = self.check_expr(iter, None, ctx);
        if let Some(own_span) = own_span {
            self.report_own_in_for(own_span, binding, iter, &hir_iter, ctx);
        }
        if let Some(vb) = value_binding {
            self.errors.push(
                SemaError::new("a `for` loop binds one variable", vb.span)
                    .with_fix(format!("write `for {} in ...`", binding.name)),
            );
        }
        if let Some(cursor) = self.resolve_for_cursor(&hir_iter.ty, iter.span) {
            return self.check_for_cursor_stmt(cursor, mutable, binding, hir_iter, body_ast, ctx);
        }
        let elem_ty = match self.peel_distinct(&hir_iter.ty).clone() {
            Type::Array { elem, .. } | Type::View(elem) | Type::List(elem) => *elem,
            Type::Error => Type::Error,
            _ => {
                let ty_name = self.type_name(&hir_iter.ty);
                self.errors.push(
                    SemaError::new(format!("cannot loop over `{ty_name}`"), iter.span).with_fix(
                        "loop over a range `a..b`, an array `[N]T`, a list `[..]T`, or a view `[]T`",
                    ),
                );
                Type::Error
            }
        };

        let mut mut_err = false;
        if mutable && !elem_ty.is_error() {
            if let Err(err) = self.check_place_mutability(&hir_iter, ctx) {
                mut_err = true;
                self.errors.push(*err);
            } else if matches!(self.peel_distinct(&hir_iter.ty), Type::View(_))
                && !self.expr_is_writable_view_source(&hir_iter, ctx)
            {
                mut_err = true;
                self.errors.push(
                    SemaError::new("cannot mutate elements through a read-only view", iter.span)
                        .with_fix(
                            "stored views in containers are read-only; copy with `.clone()` to edit",
                        ),
                );
            }
        }

        ctx.push_scope();
        let bad_name = self.check_local_decl_name(binding, "a local", false, ctx);
        let origin = if mutable {
            LocalOrigin::ForMut
        } else {
            LocalOrigin::Other
        };
        let is_stored_view = mutable
            && crate::hir::is_view_type(
                &elem_ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            );
        let bind_elem_rule = self.collection_type_elem_rule(&elem_ty);
        let local =
            ctx.declare_with_origin(binding.name.clone(), mutable, elem_ty, binding.span, origin);
        ctx.locals[local.0].elem_rule = bind_elem_rule;
        if is_stored_view {
            ctx.readonly_view_locals.insert(local);
        }
        if mut_err || bad_name {
            ctx.mark_used(local);
        }
        ctx.loop_depth += 1;
        let body = self.check_block(body_ast, ctx, false);
        ctx.loop_depth -= 1;
        ctx.pop_scope();
        HirStmtKind::For {
            kind: HirForKind::ForEach {
                binding: local,
                mutable,
                iter: hir_iter,
            },
            body,
        }
    }
}

fn is_same_name_unwrap_rhs(name: &str, value: &Expr) -> bool {
    match &super::first_use::strip_parens(value).kind {
        ExprKind::Or { expr, .. } => Checker::expr_is_ident(expr, name),
        ExprKind::BindElse { expr, .. } => match &super::first_use::strip_parens(expr).kind {
            ExprKind::Call { args, .. } if args.len() == 1 => {
                Checker::expr_is_ident(&args[0].value, name)
            }
            ExprKind::TypeConv(tc) if tc.args.len() == 1 => {
                Checker::expr_is_ident(&tc.args[0].value, name)
            }
            _ => false,
        },
        _ => false,
    }
}

fn expr_wants_expected_hint(expr: &Expr) -> bool {
    if needs_expected_type_hint(expr) || is_untyped_int_expr(expr) {
        return true;
    }
    match &expr.kind {
        ExprKind::ArrayLit(elems) => elems.is_empty(),
        ExprKind::If(inner) => if_expr_wants_expected(inner),
        ExprKind::Switch(_) => true,
        ExprKind::Group(inner) => expr_wants_expected_hint(inner),
        _ => false,
    }
}

fn if_expr_wants_expected(ie: &IfExpr) -> bool {
    ie.branches
        .iter()
        .any(|b| expr_wants_expected_hint(&b.value))
        || expr_wants_expected_hint(&ie.else_expr)
}

fn allowed_make_mut_span(mutable: bool, expr: &Expr) -> Option<Span> {
    if !mutable {
        return None;
    }
    let mut cur = expr;
    while let ExprKind::Group(inner) = &cur.kind {
        cur = inner;
    }
    match &cur.kind {
        ExprKind::MethodCall { method, .. } if method.name == "make_mut" => Some(cur.span),
        ExprKind::Try(inner) => {
            let mut inner_cur = inner.as_ref();
            while let ExprKind::Group(g) = &inner_cur.kind {
                inner_cur = g;
            }
            if let ExprKind::MethodCall { method, .. } = &inner_cur.kind
                && method.name == "try_make_mut"
            {
                Some(inner_cur.span)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_make_mut_hir(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::MethodCall { method, .. } => {
            matches!(method, crate::hir::HirMethod::RefMakeMut)
        }
        HirExprKind::Try { expr: inner, .. } => matches!(
            &inner.kind,
            HirExprKind::MethodCall {
                method: crate::hir::HirMethod::RefTryMakeMut,
                ..
            }
        ),
        _ => false,
    }
}

fn nearest_cap_kind(name: &str) -> Option<&'static str> {
    const KINDS: [&str; 7] = ["Fs", "Net", "Proc", "Vars", "Clock", "Random", "Alloc"];
    let lower = name.to_ascii_lowercase();
    if let Some(&exact) = KINDS.iter().find(|k| k.to_ascii_lowercase() == lower) {
        return Some(exact);
    }
    KINDS
        .iter()
        .filter_map(|&k| {
            let d = ascii_edit_distance(&lower, &k.to_ascii_lowercase());
            (d <= 2).then_some((d, k))
        })
        .min_by_key(|(d, _)| *d)
        .map(|(_, k)| k)
}

fn ascii_edit_distance(a: &str, b: &str) -> usize {
    let (ab, bb) = (a.as_bytes(), b.as_bytes());
    let mut prev: Vec<usize> = (0..=bb.len()).collect();
    let mut curr = vec![0; bb.len() + 1];
    for (i, &ac) in ab.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &bc) in bb.iter().enumerate() {
            let cost = usize::from(ac != bc);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[bb.len()]
}

/// An expression over several lines is not quoted back: the excerpt already points at it.
fn not_returned(expr_text: &str, span: Span) -> SemaError {
    if expr_text.contains('\n') {
        SemaError::new("this value is computed but not returned", span)
            .with_fix("write `return` before it")
    } else {
        SemaError::new(format!("`{expr_text}` is computed but not returned"), span)
            .with_fix(format!("write `return {expr_text}`"))
    }
}
