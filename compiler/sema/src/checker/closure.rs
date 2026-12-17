//! Closure type checking, capture resolution, and `mut fn` binding checks.

use std::collections::HashSet;

use denim_syntax::Span;
use denim_syntax::ast::{ClosureBody, ClosureExpr, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirBlock, HirClosure, HirExpr, HirExprKind, HirParam, HirStmt, HirStmtKind};
use crate::types::{EnumId, FnParamType, StructId, Type};

use super::Checker;
use super::context::{FnContext, LocalOrigin};
use super::control_flow::block_always_returns;
use super::expr::hir_error;
use super::lift::{is_result_void, peel_lift_target};

impl<'a> Checker<'a> {
    pub(super) fn check_closure_expr(
        &mut self,
        closure: &ClosureExpr,
        expected: Option<&Type>,
        outer_ctx: &mut FnContext,
    ) -> HirExpr {
        let (exp_is_mut, exp_params, exp_ret) =
            match expected.map(|t| peel_lift_target(t).peel_alias()) {
                Some(Type::Fn {
                    is_mut,
                    params,
                    ret,
                }) => (
                    *is_mut,
                    Some(params.as_slice()),
                    (!ret.is_error()).then_some(ret.as_ref()),
                ),
                _ => (false, None, None),
            };

        if let Some(ep) = exp_params
            && ep.len() != closure.params.len()
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "closure takes {} parameter(s), but expected {}",
                        closure.params.len(),
                        ep.len()
                    ),
                    closure.span,
                )
                .with_fix(format!(
                    "change the closure to take {} parameter(s)",
                    ep.len()
                )),
            );
            return hir_error(closure.span);
        }

        let explicit_ret = closure
            .return_type
            .as_ref()
            .map(|rt| self.resolve_type_inner(rt, true));
        let target_ret = explicit_ret
            .clone()
            .or_else(|| exp_ret.cloned())
            .unwrap_or(Type::Void);

        let mut inner_ctx = FnContext::new(None, None, target_ret.clone());
        inner_ctx.outer_locals = outer_ctx.snapshot_outer_locals();
        inner_ctx.is_own_closure = closure.is_own;

        let (hir_params, fn_param_tys, param_err) =
            self.check_closure_params(closure, exp_params, &mut inner_ctx);
        let (body, inferred_ret) = self.check_closure_body(
            closure,
            explicit_ret.as_ref(),
            exp_ret,
            target_ret,
            &mut inner_ctx,
        );

        self.report_unused_locals(&inner_ctx);
        let mutates_capture =
            self.finalize_closure_captures(closure, exp_is_mut, &mut inner_ctx, outer_ctx);

        if param_err {
            return hir_error(closure.span);
        }

        let is_mut = closure.is_mut || mutates_capture || exp_is_mut;
        let fn_ty = Type::Fn {
            is_mut,
            params: fn_param_tys,
            ret: Box::new(inferred_ret.clone()),
        };
        HirExpr {
            kind: HirExprKind::Closure(Box::new(HirClosure {
                is_mut,
                is_own: closure.is_own,
                params: hir_params,
                return_type: inferred_ret,
                locals: inner_ctx.locals,
                captures: inner_ctx.captures,
                mutates_capture,
                returns_type_param: false,
                body,
                span: closure.span,
            })),
            ty: fn_ty,
            span: closure.span,
        }
    }

    fn check_closure_params(
        &mut self,
        closure: &ClosureExpr,
        exp_params: Option<&[FnParamType]>,
        inner_ctx: &mut FnContext,
    ) -> (Vec<HirParam>, Vec<FnParamType>, bool) {
        let mut hir_params = Vec::with_capacity(closure.params.len());
        let mut fn_param_tys = Vec::with_capacity(closure.params.len());
        let mut param_err = false;
        for (idx, p) in closure.params.iter().enumerate() {
            let pty = if let Some(ref ty_ast) = p.ty {
                self.resolve_type(ty_ast)
            } else if let Some(ep) = exp_params.and_then(|ps| ps.get(idx)) {
                ep.ty.clone()
            } else {
                self.errors.push(
                    SemaError::new(
                        format!("cannot tell the type of closure parameter `{}`", p.name.name),
                        p.span,
                    )
                    .with_fix(format!(
                        "write `({}: int) => ...` or pass the closure where a `fn(...)` type is expected",
                        p.name.name
                    )),
                );
                param_err = true;
                Type::Error
            };
            let exp_mode = exp_params.and_then(|ps| ps.get(idx)).map(|ep| ep.mode);
            let mode = if p.mode == ParamMode::Read
                && let Some(em) = exp_mode
                && em != ParamMode::Read
            {
                em
            } else {
                if self.checking_std_pkg.is_none()
                    && p.mode != ParamMode::Read
                    && exp_mode == Some(p.mode)
                    && p.span.start < p.name.span.start
                {
                    let kw = if p.mode == ParamMode::Mut {
                        "mut"
                    } else {
                        "own"
                    };
                    let rm_span = Span::new(p.span.start, p.name.span.start);
                    self.hints.push(
                        SemaError::hint(
                            format!("`{kw}` is not needed here; the expected function type already gives it"),
                            rm_span,
                        )
                        .with_safe_fix(rm_span, "", format!("removed redundant `{kw}`")),
                    );
                }
                p.mode
            };
            let lid = inner_ctx.declare_with_mode(
                p.name.name.clone(),
                mode.is_mut(),
                mode,
                pty.clone(),
                p.span,
                LocalOrigin::Param,
            );
            inner_ctx.set_name_span(lid, p.name.span);
            self.record_def(p.name.span, p.name.span);
            let elem_rule = self.collection_type_elem_rule(&pty);
            inner_ctx.locals[lid.0].elem_rule = elem_rule.clone();
            hir_params.push(HirParam {
                local_id: lid,
                mutable: mode.is_mut(),
                mode,
                name: p.name.name.clone(),
                ty: pty.clone(),
                rule: None,
                elem_rule,
                enters_type_param: false,
                span: p.span,
            });
            fn_param_tys.push(FnParamType { mode, ty: pty });
        }
        (hir_params, fn_param_tys, param_err)
    }

    fn check_closure_body(
        &mut self,
        closure: &ClosureExpr,
        explicit_ret: Option<&Type>,
        exp_ret: Option<&Type>,
        target_ret: Type,
        inner_ctx: &mut FnContext,
    ) -> (HirBlock, Type) {
        match &closure.body {
            ClosureBody::Expr(expr) => {
                let hint = explicit_ret.or(exp_ret);
                let raw = self.check_expr(expr, hint, inner_ctx);
                let (val, ret_ty) = if let Some(target) = hint {
                    let c = self.coerce_or_error(raw, target);
                    let t = if c.ty.is_never() {
                        target.clone()
                    } else {
                        c.ty.clone()
                    };
                    (c, t)
                } else {
                    let t = raw.ty.clone();
                    (raw, t)
                };
                let stmts = if matches!(ret_ty, Type::Void) {
                    vec![HirStmt {
                        kind: HirStmtKind::Expr(val),
                        span: expr.span,
                    }]
                } else {
                    vec![HirStmt {
                        kind: HirStmtKind::Return(Some(val)),
                        span: expr.span,
                    }]
                };
                (
                    HirBlock {
                        stmts,
                        span: expr.span,
                    },
                    ret_ty,
                )
            }
            ClosureBody::Block(blk) => {
                let mut hblk = self.check_fn_body_block(blk, inner_ctx);
                if is_result_void(&target_ret) && !block_always_returns(&hblk) {
                    let end_span = Span::new(blk.span.end.saturating_sub(1), blk.span.end);
                    hblk.stmts.push(HirStmt {
                        kind: HirStmtKind::Return(Some(HirExpr {
                            kind: HirExprKind::ResultOk(None),
                            ty: target_ret.clone(),
                            span: end_span,
                        })),
                        span: end_span,
                    });
                } else if !matches!(target_ret, Type::Void | Type::Error)
                    && !block_always_returns(&hblk)
                {
                    let rname = self.type_name(&target_ret);
                    self.errors.push(
                        SemaError::new(
                            format!("closure can reach the end without returning `{rname}`"),
                            closure.span,
                        )
                        .with_fix(format!(
                            "add `return ...` returning `{rname}` on every path"
                        )),
                    );
                }
                (hblk, target_ret)
            }
        }
    }

    fn finalize_closure_captures(
        &mut self,
        closure: &ClosureExpr,
        exp_is_mut: bool,
        inner_ctx: &mut FnContext,
        outer_ctx: &mut FnContext,
    ) -> bool {
        let mutates_capture = !inner_ctx.mutated_captures.is_empty();
        let mut first_mut_cap: Option<String> = None;
        for cap in &mut inner_ctx.captures {
            // If this capture came from an enclosing grandparent function (nested closures),
            // materialize it in `outer_ctx` so `cap.outer_local` always refers to `outer_ctx`.
            let resolved_outer = if let Some(lid) = outer_ctx.lookup(&cap.name) {
                lid
            } else if let Some(outer_cap_lid) = outer_ctx.capture_outer(&cap.name, cap.span) {
                outer_cap_lid
            } else {
                cap.outer_local
            };
            cap.outer_local = resolved_outer;
            outer_ctx.mark_used(cap.outer_local);
            if inner_ctx.mutated_captures.contains(&cap.inner_local) {
                cap.mutated = true;
                if first_mut_cap.is_none() {
                    first_mut_cap = Some(cap.name.clone());
                }
                if !closure.is_own {
                    outer_ctx.mark_written(cap.outer_local);
                    if outer_ctx.is_captured_local(cap.outer_local) {
                        outer_ctx.mutated_captures.insert(cap.outer_local);
                    }
                }
            }
        }
        if closure.is_own {
            let caps: Vec<(String, Type, Span)> = inner_ctx
                .captures
                .iter()
                .map(|c| (c.name.clone(), c.ty.clone(), c.span))
                .collect();
            for (name, ty, span) in caps {
                self.check_own_closure_capture_clonable(&name, &ty, span);
            }
        }

        if mutates_capture && !closure.is_mut && !exp_is_mut {
            let cap_name = first_mut_cap.as_deref().unwrap_or("its capture");
            self.errors.push(
                SemaError::new(
                    format!(
                        "closure changes captured variable `{cap_name}` and must be marked `mut`"
                    ),
                    closure.span,
                )
                .with_safe_fix(
                    Span::new(closure.span.start, closure.span.start),
                    "mut ",
                    "added `mut` to closure",
                ),
            );
        } else if self.checking_std_pkg.is_none() && closure.is_mut && exp_is_mut {
            let rest = self
                .source
                .get(closure.span.start..closure.span.end)
                .unwrap_or("");
            if rest.starts_with("mut") {
                let mut rm_len = 3;
                while rest
                    .as_bytes()
                    .get(rm_len)
                    .is_some_and(|b| *b == b' ' || *b == b'\t')
                {
                    rm_len += 1;
                }
                let rm_span = Span::new(closure.span.start, closure.span.start + rm_len);
                self.hints.push(
                    SemaError::hint(
                        "`mut` is not needed here; `mut fn` is already expected",
                        rm_span,
                    )
                    .with_safe_fix(rm_span, "", "removed redundant `mut`"),
                );
            }
        }
        mutates_capture
    }

    pub(super) fn mark_capture_mutated(&self, expr: &HirExpr, ctx: &mut FnContext) {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                if ctx.is_captured_local(*lid) {
                    ctx.mutated_captures.insert(*lid);
                }
            }
            HirExprKind::Field { object, .. }
            | HirExprKind::Index { object, .. }
            | HirExprKind::Slice { object, .. }
            | HirExprKind::RefDeref(object)
            | HirExprKind::Deref(object)
            | HirExprKind::ArrayToView(object)
            | HirExprKind::ListToView(object) => self.mark_capture_mutated(object, ctx),
            _ => {}
        }
    }

    pub(super) fn check_mut_fn_binding(
        &mut self,
        expr: &HirExpr,
        span: Span,
        is_call: bool,
        ctx: &mut FnContext,
    ) {
        let action = if is_call { "call" } else { "pass" };
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let is_fn_param =
                    ctx.local_origins[lid.0] == LocalOrigin::Param && !ctx.is_captured_local(*lid);
                if !is_fn_param && !ctx.locals[lid.0].mutable {
                    let name = ctx.locals[lid.0].name.clone();
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "cannot {action} `mut fn` value `{name}` without a `mut` binding"
                            ),
                            span,
                        )
                        .with_fix(format!("declare it with `mut {name} := ...`")),
                    );
                }
                self.mark_capture_mutated(expr, ctx);
            }
            HirExprKind::Field { .. }
            | HirExprKind::Index { .. }
            | HirExprKind::RefDeref(_)
            | HirExprKind::Deref(_) => {
                if let Err(err) = self.check_place_mutability(expr, ctx) {
                    let hint = err
                        .hint
                        .clone()
                        .unwrap_or_else(|| "declare the owner with `mut`".to_string());
                    self.errors.push(
                        SemaError::new(
                            format!("cannot {action} `mut fn` value through a read-only binding"),
                            span,
                        )
                        .with_hint(hint),
                    );
                }
                self.mark_capture_mutated(expr, ctx);
            }
            _ => {}
        }
    }

    fn struct_is_non_clonable(&self, sid: StructId) -> bool {
        self.struct_defs[sid.0].is_resource
    }

    fn type_owns_non_clonable(&self, ty: &Type) -> bool {
        let mut visited_s = HashSet::new();
        let mut visited_e = HashSet::new();
        self.type_owns_non_clonable_inner(ty, &mut visited_s, &mut visited_e)
    }

    fn type_owns_non_clonable_inner(
        &self,
        ty: &Type,
        visited_s: &mut HashSet<StructId>,
        visited_e: &mut HashSet<EnumId>,
    ) -> bool {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !visited_s.insert(*sid) {
                    return false;
                }
                self.struct_is_non_clonable(*sid)
                    || self.struct_defs[sid.0]
                        .fields
                        .iter()
                        .any(|f| self.type_owns_non_clonable_inner(&f.ty, visited_s, visited_e))
            }
            Type::Enum(eid) => {
                if !visited_e.insert(*eid) {
                    return false;
                }
                self.enum_defs[eid.0].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|f| self.type_owns_non_clonable_inner(&f.ty, visited_s, visited_e))
                })
            }
            Type::Distinct(did) => {
                let base = &self.distinct_defs[did.0].base_ty;
                self.type_owns_non_clonable_inner(base, visited_s, visited_e)
            }
            Type::List(elem) | Type::Option(elem) | Type::Array { elem, .. } | Type::Lock(elem) => {
                self.type_owns_non_clonable_inner(elem, visited_s, visited_e)
            }
            Type::Result { ok, err } => {
                self.type_owns_non_clonable_inner(ok, visited_s, visited_e)
                    || self.type_owns_non_clonable_inner(err, visited_s, visited_e)
            }
            Type::Ref(_) | Type::Weak(_) => false,
            _ => false,
        }
    }

    pub(super) fn check_own_closure_capture_clonable(
        &mut self,
        cap_name: &str,
        cap_ty: &Type,
        cap_span: Span,
    ) {
        if !self.type_owns_non_clonable(cap_ty) {
            return;
        }
        let tname = self.type_name(cap_ty);
        self.errors.push(
            SemaError::new(
                format!(
                    "`own` closure cannot capture `{cap_name}` of type `{tname}` because it owns a resource"
                ),
                cap_span,
            )
            .with_fix("capture a `ref` to it"),
        );
    }
}
