//! Array literals, struct literals, and zero-value composite literals (`[N]T{}`, `[..]T{}`, `Option[T]{}`).

use std::collections::HashMap;

use denim_syntax::Span;
use denim_syntax::ast::{Expr, ExprKind, FieldInit, ListLitExpr, TypeExpr, TypeKind};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirStruct};
use crate::types::{StructId, Type};

use super::Checker;
use super::context::FnContext;
use super::expr::hir_error;
use super::lift::peel_lift_target;
use super::types::{contains_capability, contains_unstorable_capability};

impl<'a> Checker<'a> {
    pub(super) fn check_array_lit(
        &mut self,
        elems: &[Expr],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let (expected_len, expected_elem) = match expected.map(|t| peel_lift_target(t).peel_alias())
        {
            Some(Type::Array { len, elem }) => (Some(*len), Some(elem.as_ref())),
            Some(Type::View(elem)) => (None, Some(elem.as_ref())),
            _ => (None, None),
        };

        if elems.is_empty() {
            return self.check_empty_array_lit(span, expected, expected_len, expected_elem);
        }

        if let Some(exp_len) = expected_len
            && elems.len() != exp_len
        {
            let noun = if exp_len == 1 { "element" } else { "elements" };
            self.errors.push(
                SemaError::new(
                    format!("expected {exp_len} {noun}, got {}", elems.len()),
                    span,
                )
                .with_fix(format!(
                    "provide {exp_len} {noun} or change the array length"
                )),
            );
            return hir_error(span);
        }

        if expected_len.is_none()
            && expected_elem.is_none()
            && self.try_report_jagged_array_lit(elems, span, ctx)
        {
            return hir_error(span);
        }

        let mut hir_elems = Vec::with_capacity(elems.len());
        let mut elem_ty: Option<Type> = expected_elem.cloned();
        let mut anchor_idx: Option<usize> = None;

        if elem_ty.is_none() && elems.iter().any(super::expr::expr_is_context_variant) {
            for (idx, elem) in elems.iter().enumerate() {
                if !super::expr::needs_expected_type_hint(elem) {
                    let saved_errs = self.errors.len();
                    let saved_hints = self.hints.len();
                    let probe = self.check_expr(elem, None, ctx);
                    self.errors.truncate(saved_errs);
                    self.hints.truncate(saved_hints);
                    if !probe.ty.is_error() && !probe.ty.is_never() {
                        elem_ty = Some(probe.ty);
                        anchor_idx = Some(idx);
                        break;
                    }
                }
            }
        }

        for (idx, elem) in elems.iter().enumerate() {
            let elem_exp = if anchor_idx == Some(idx) {
                None
            } else {
                elem_ty.as_ref()
            };
            let checked = self.check_expr(elem, elem_exp, ctx);
            if checked.ty.is_error() {
                return hir_error(span);
            }
            let final_elem = match &elem_ty {
                None => {
                    elem_ty = Some(checked.ty.clone());
                    checked
                }
                Some(target) => self.coerce_or_error(checked, target),
            };
            self.check_non_string_move_place("array literal", &final_elem, elem.span, ctx);
            hir_elems.push(final_elem);
        }

        let final_elem = elem_ty.unwrap_or(Type::Error);
        if !final_elem.is_error() {
            self.check_type_container_rules(&final_elem, span);
        }
        HirExpr {
            kind: HirExprKind::ArrayLit(hir_elems),
            ty: Type::Array {
                len: elems.len(),
                elem: Box::new(final_elem),
            },
            span,
        }
    }

    /// Detects jagged nested array literals like `[[4], [5, 6]]` and reports them with a
    /// `fix │ [..][..]int{ {4}, {5, 6} }` code fix.
    fn check_empty_array_lit(
        &mut self,
        span: Span,
        expected: Option<&Type>,
        expected_len: Option<usize>,
        expected_elem: Option<&Type>,
    ) -> HirExpr {
        if let Some(Type::List(el)) = expected.map(Type::peel_alias) {
            let el_name = self.type_name(el);
            self.errors.push(
                SemaError::new(
                    format!("expected `[..]{el_name}`, got empty array `[]`"),
                    span,
                )
                .with_code_fix(span, format!("[..]{el_name}{{}}")),
            );
            return hir_error(span);
        }
        if let Some(el_ty) = expected_elem {
            if let Some(exp_len) = expected_len
                && exp_len != 0
            {
                let noun = if exp_len == 1 { "element" } else { "elements" };
                self.errors.push(
                    SemaError::new(
                        format!("expected {exp_len} {noun}, got empty array `[]`"),
                        span,
                    )
                    .with_fix(format!(
                        "write `[{exp_len}]{}{{}}` for a zero-filled array",
                        self.type_name(el_ty)
                    )),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::ArrayLit(Vec::new()),
                ty: Type::Array {
                    len: 0,
                    elem: Box::new(el_ty.clone()),
                },
                span,
            };
        }
        self.errors.push(
            SemaError::new("cannot tell the element type of empty array `[]`", span)
                .with_fix("write `[0]int{}` with an explicit type"),
        );
        hir_error(span)
    }

    fn try_report_jagged_array_lit(
        &mut self,
        elems: &[Expr],
        span: Span,
        ctx: &mut FnContext,
    ) -> bool {
        let Some(ExprKind::ArrayLit(first)) = elems.first().map(|e| &e.kind) else {
            return false;
        };
        if !elems
            .iter()
            .all(|e| matches!(e.kind, ExprKind::ArrayLit(_)))
        {
            return false;
        }
        let first_len = first.len();
        let Some(bad_row) = elems
            .iter()
            .skip(1)
            .find(|e| matches!(&e.kind, ExprKind::ArrayLit(row) if row.len() != first_len))
        else {
            return false;
        };
        let ExprKind::ArrayLit(bad_elems) = &bad_row.kind else {
            return false;
        };
        for elem in elems {
            crate::hir_walk::walk_ast_expr_idents(elem, &mut |name, _| {
                if let Some(lid) = ctx.lookup(name) {
                    ctx.mark_used(lid);
                }
            });
        }
        let list_fix = self.format_array_lit_as_list(elems, ctx);
        let noun = if first_len == 1 {
            "element"
        } else {
            "elements"
        };
        let mut err = SemaError::new(
            format!("expected {first_len} {noun}, got {}", bad_elems.len()),
            bad_row.span,
        );
        err = if self.slice(span).contains('\n') {
            err.with_hint(format!(
                "bracket literals `[...]` are fixed-size arrays; use `{list_fix}` for a jagged list"
            ))
        } else {
            err.with_code_fix(span, list_fix).with_hint(
                "bracket literals `[...]` are fixed-size arrays, so every row must have the same length",
            )
        };
        self.errors.push(err);
        true
    }

    fn format_array_lit_as_list(&mut self, elems: &[Expr], ctx: &mut FnContext) -> String {
        let inferred = self.infer_array_lit_elem_type_for_fix(elems, ctx);
        self.format_array_lit_as_list_with_ty(elems, inferred.as_deref())
    }

    fn infer_array_lit_elem_type_for_fix(
        &mut self,
        elems: &[Expr],
        ctx: &mut FnContext,
    ) -> Option<String> {
        let mut cur = elems;
        let mut depth = 0usize;
        loop {
            let first_non_empty = cur.iter().find(|e| match &e.kind {
                ExprKind::ArrayLit(inner) => !inner.is_empty(),
                _ => true,
            })?;
            match &first_non_empty.kind {
                ExprKind::ArrayLit(inner) => {
                    depth += 1;
                    cur = inner;
                }
                _ => {
                    let saved_errs = self.errors.len();
                    let saved_hints = self.hints.len();
                    let saved_defs = self.definitions.len();
                    let probe = self.check_expr(first_non_empty, None, ctx);
                    self.errors.truncate(saved_errs);
                    self.hints.truncate(saved_hints);
                    self.definitions.truncate(saved_defs);
                    if probe.ty.is_error() || probe.ty.is_never() {
                        return None;
                    }
                    let mut ty_str = self.type_name(&probe.ty);
                    for _ in 0..depth {
                        ty_str = format!("[..]{ty_str}");
                    }
                    return Some(ty_str);
                }
            }
        }
    }

    /// The rows inside leave their type out, since the outer literal states it.
    fn format_array_lit_as_list_with_ty(&self, elems: &[Expr], elem_ty: Option<&str>) -> String {
        format!(
            "[..]{}{}",
            elem_ty.unwrap_or("T"),
            self.format_list_body(elems)
        )
    }

    fn format_list_body(&self, elems: &[Expr]) -> String {
        let is_row = |e: &Expr| matches!(e.kind, ExprKind::ArrayLit(_));
        let parts: Vec<String> = elems
            .iter()
            .map(|e| match &e.kind {
                ExprKind::ArrayLit(inner) => self.format_list_body(inner),
                _ => self.slice(e.span).to_string(),
            })
            .collect();
        let body = parts.join(", ");
        if elems.first().is_some_and(is_row) {
            format!("{{ {body} }}")
        } else {
            format!("{{{body}}}")
        }
    }

    pub(super) fn check_list_lit(
        &mut self,
        lit: &ListLitExpr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match &lit.ty {
            Some(ty_expr) => self.check_typed_list_lit(ty_expr, &lit.elems, span, ctx),
            None => self.check_untyped_list_lit(lit, span, expected, ctx),
        }
    }

    fn check_typed_list_lit(
        &mut self,
        ty_expr: &TypeExpr,
        elems: &[Expr],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let resolved_ty = self.resolve_type(ty_expr);
        if resolved_ty.is_error() {
            for e in elems {
                crate::hir_walk::walk_ast_expr_idents(e, &mut |name, _| {
                    if let Some(lid) = ctx.lookup(name) {
                        ctx.mark_used(lid);
                    }
                });
            }
            return hir_error(span);
        }
        let outer_ty = resolved_ty.clone();
        let Type::List(elem_ty) = resolved_ty.peel_alias().clone() else {
            return hir_error(span);
        };
        let elem_rule = self.extract_elem_rule(ty_expr, &Type::List(elem_ty.clone()), ctx);
        if !self.validate_list_elem_type(&elem_ty, span) {
            for e in elems {
                crate::hir_walk::walk_ast_expr_idents(e, &mut |name, _| {
                    if let Some(lid) = ctx.lookup(name) {
                        ctx.mark_used(lid);
                    }
                });
            }
            return hir_error(span);
        }
        if elems.is_empty() {
            return HirExpr {
                kind: HirExprKind::ListZero {
                    elem: (*elem_ty).clone(),
                    elem_rule: elem_rule.map(Box::new),
                },
                ty: outer_ty,
                span,
            };
        }
        // Rows leave their type out only where it is written here as `[..]`, so that every
        // allocation can be seen; behind an alias or a type parameter it is written.
        let row_ty = match &ty_expr.kind {
            TypeKind::List { elem } if matches!(elem.kind, TypeKind::List { .. }) => Some(&**elem),
            _ => None,
        };
        if let Some(row_ty) = row_ty
            && self.checking_std_pkg.is_none()
        {
            self.hint_repeated_row_types(elems, span, row_ty);
        }
        let mut hir_elems = Vec::with_capacity(elems.len());
        let mut had_error = false;
        for elem in elems {
            let is_own = matches!(&elem.kind, ExprKind::Own(_));
            let arg_text = self.slice(elem.span).trim().to_string();
            if !Self::type_expects_ptr(&elem_ty) && !is_own {
                self.emit_redundant_deref_hint(elem);
            }
            let prev_own = ctx.needs_own_on_unwrap;
            ctx.needs_own_on_unwrap = !is_own;
            let raw = match (&elem.kind, row_ty) {
                (ExprKind::ListLit(row), Some(row_ty)) if row.is_row => {
                    self.check_typed_list_lit(row_ty, &row.elems, elem.span, ctx)
                }
                _ => self.check_expr(elem, Some(&elem_ty), ctx),
            };
            ctx.needs_own_on_unwrap = prev_own;
            if raw.ty.is_error() {
                had_error = true;
                continue;
            }
            let is_copy = crate::hir::is_copy_type(
                &raw.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            );
            let is_index = matches!(raw.kind, HirExprKind::Index { .. });
            if !Self::type_expects_ptr(&elem_ty)
                && !is_own
                && !is_copy
                && (super::calls::is_named_place_for_own(&raw) || is_index)
            {
                let borrowed = is_index || self.expr_is_borrowed_place(&raw, ctx);
                let mut err = SemaError::new(
                    if borrowed {
                        format!("list literal moves `{arg_text}`, which is borrowed")
                    } else {
                        format!("list literal moves `{arg_text}`, so mark it `own` here")
                    },
                    elem.span,
                );
                let repl = if borrowed {
                    format!("{arg_text}.clone()")
                } else {
                    format!("own {arg_text}")
                };
                err = if arg_text.contains('\n') {
                    err.with_hint(format!("write `{repl}`"))
                } else if !borrowed {
                    err.with_safe_fix(elem.span, repl, "marked move `own`")
                } else {
                    err.with_code_fix(elem.span, repl)
                };
                self.errors.push(err);
            }
            let coerced = if let Some(ptr_coerced) =
                self.try_coerce_into_ptr(raw.clone(), &elem_ty, false, ctx)
            {
                ptr_coerced
            } else {
                let raw = if !Self::type_expects_ptr(&elem_ty) {
                    self.auto_deref_ptr(raw)
                } else {
                    raw
                };
                self.coerce_or_error(raw, &elem_ty)
            };
            if coerced.ty.is_error() {
                had_error = true;
                continue;
            }
            hir_elems.push(coerced);
        }
        if had_error {
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::ListLit { elems: hir_elems },
            ty: outer_ty,
            span,
        }
    }

    /// Rows such as `[..]f64{2.0}` in a `[..][..]f64{...}`: the type is already written outside.
    fn hint_repeated_row_types(&mut self, elems: &[Expr], span: Span, row_ty: &TypeExpr) {
        let row_text = self.slice(row_ty.span).to_string();
        let repeated = |e: &Expr| match &e.kind {
            ExprKind::ListLit(row) => row.ty.as_ref().map(|t| t.span),
            _ => None,
        };
        let repeated: Vec<Option<Span>> = elems
            .iter()
            .map(|e| repeated(e).filter(|ty_span| self.slice(*ty_span) == row_text))
            .collect();
        let message =
            format!("`{row_text}` is not needed here; the list around it gives the row its type");
        let description = format!("removed the repeated `{row_text}`");
        if self.slice(span).contains('\n') {
            for ty_span in repeated.into_iter().flatten() {
                self.hints
                    .push(SemaError::hint(message.clone(), ty_span).with_safe_fix(
                        ty_span,
                        "",
                        description.clone(),
                    ));
            }
            return;
        }
        let Some(first) = repeated.iter().copied().flatten().next() else {
            return;
        };
        let rows: Vec<&str> = elems
            .iter()
            .zip(&repeated)
            .map(|(e, ty_span)| {
                let start = ty_span.map_or(e.span.start, |t| t.end);
                self.slice(Span::new(start, e.span.end)).trim()
            })
            .collect();
        let body = rows.join(", ");
        // Spaced as `denim fmt` writes it.
        let pad = if body.starts_with('{') { " " } else { "" };
        let before_first = self.slice(Span::new(span.start, elems[0].span.start));
        let opening = span.start + before_first.trim_end().len();
        let fix_span = Span::new(opening, span.end - 1);
        self.hints
            .push(SemaError::hint(message, first).with_safe_fix(
                fix_span,
                format!("{pad}{body}{pad}"),
                description,
            ));
    }

    fn check_untyped_list_lit(
        &mut self,
        lit: &ListLitExpr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let elems = &lit.elems;
        for e in elems {
            crate::hir_walk::walk_ast_expr_idents(e, &mut |name, _| {
                if let Some(lid) = ctx.lookup(name) {
                    ctx.mark_used(lid);
                }
            });
        }
        if lit.is_row
            && let Some(expected) = expected
            && !expected.is_error()
        {
            self.report_row_needs_type(lit, span, expected);
            return hir_error(span);
        }
        let expected_elem = match expected.map(|t| peel_lift_target(t).peel_alias()) {
            Some(Type::List(el)) if !el.is_error() => Some(el.as_ref().clone()),
            _ => None,
        };
        let inferred_elem = if expected_elem.is_some() {
            expected_elem
        } else if !elems.is_empty() {
            let saved_errs = self.errors.len();
            let saved_hints = self.hints.len();
            let saved_defs = self.definitions.len();
            let mut found = None;
            for elem in elems {
                if !super::expr::needs_expected_type_hint(elem) {
                    let probe = self.check_expr(elem, None, ctx);
                    if !probe.ty.is_error() && !probe.ty.is_never() {
                        found = Some(probe.ty);
                        break;
                    }
                }
            }
            self.errors.truncate(saved_errs);
            self.hints.truncate(saved_hints);
            self.definitions.truncate(saved_defs);
            found
        } else {
            None
        };
        let mut err = SemaError::new(
            if lit.is_row {
                "this row needs its type written"
            } else {
                "list literal needs an element type"
            },
            span,
        );
        if let Some(el_ty) = inferred_elem {
            let el_name = self.type_name(&el_ty);
            let src = self.slice(span);
            if let Some(brace_pos) = src.find('{') {
                let body = &src[brace_pos..];
                let repl = format!("[..]{el_name}{body}");
                if !src.contains('\n') {
                    err = err.with_code_fix(span, repl);
                } else {
                    err = err.with_fix(format!("write `[..]{el_name}{{...}}`"));
                }
            } else {
                err = err.with_fix(format!("write `[..]{el_name}{{...}}`"));
            }
        } else {
            err = err.with_fix("write `[..]T{...}` with the element type");
        }
        self.errors.push(err);
        hir_error(span)
    }

    /// A bare `{1, 2}` where the type written around it does not start with `[..][..]`.
    fn report_row_needs_type(&mut self, row: &ListLitExpr, span: Span, expected: &Type) {
        let target = peel_lift_target(expected);
        let text = self.slice(span).to_string();
        let written = match target.peel_alias() {
            Type::List(elem) => Some(format!("[..]{}{text}", self.type_name(elem))),
            Type::Array { len, elem } if row.elems.is_empty() => {
                Some(format!("[{len}]{}{{}}", self.type_name(elem)))
            }
            Type::Array { .. } => {
                let inner = text.trim_start_matches('{').trim_end_matches('}').trim();
                let has_rows = row
                    .elems
                    .iter()
                    .any(|e| matches!(&e.kind, ExprKind::ListLit(lit) if lit.is_row));
                (!has_rows).then(|| format!("[{inner}]"))
            }
            _ => None,
        };
        let err = if let Some(written) = written {
            let err = SemaError::new("this row needs its type written", span);
            if text.contains('\n') {
                err.with_fix("write the type before the `{`")
            } else {
                err.with_code_fix(span, written)
            }
        } else {
            let name = self.type_name(target);
            SemaError::new(format!("expected `{name}`, got a row of a list"), span)
                .with_fix(format!("write a value of type `{name}`"))
        };
        self.errors.push(err);
    }

    pub(super) fn check_struct_or_array_zero_lit(
        &mut self,
        ty_expr: &TypeExpr,
        fields: &[FieldInit],
        span: Span,
        _expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let errors_before = self.errors.len();
        let resolved_ty = self.resolve_type(ty_expr);
        if resolved_ty.is_error() {
            // `Lock{}` as a value: the hint for a type position would not compile here.
            if let TypeKind::Named(id) = &ty_expr.kind
                && let Some(hint) = self.how_to_make_named(&id.name)
                && let Some(err) = self.errors.get_mut(errors_before)
            {
                *err = err.clone().with_fix(hint);
            }
            return hir_error(span);
        }

        let outer_ty = resolved_ty.clone();
        match resolved_ty.peel_alias().clone() {
            Type::Cap(_) => {
                let name = self.type_name(&outer_ty);
                self.errors.push(
                    SemaError::new(format!("cannot create capability `{name}` directly"), span)
                        .with_fix(
                            "use the runtime context or a test stand-in such as `sim.Disk.new().fs()`",
                        ),
                );
                hir_error(span)
            }
            Type::Array { len, elem } => {
                let elem_rule = self.extract_elem_rule(
                    ty_expr,
                    &Type::Array {
                        len,
                        elem: elem.clone(),
                    },
                    ctx,
                );
                let mut res = self.check_array_zero_lit(len, elem, elem_rule, fields, span);
                if !res.ty.is_error() {
                    res.ty = outer_ty;
                }
                res
            }
            Type::Struct(sid) => {
                let mut res = self.check_struct_lit(sid, fields, span, ctx);
                if !res.ty.is_error() {
                    res.ty = outer_ty;
                }
                res
            }
            Type::List(elem) => {
                let elem_rule = self.extract_elem_rule(ty_expr, &Type::List(elem.clone()), ctx);
                let mut res = self.check_list_zero_lit(elem, elem_rule, fields, span);
                if !res.ty.is_error() {
                    res.ty = outer_ty;
                }
                res
            }
            Type::Option(_inner) => {
                if !fields.is_empty() {
                    let ty_name = self.type_name(&outer_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`{ty_name}{{}}` cannot have fields"),
                            fields[0].span,
                        )
                        .with_fix("write `None` or `Some(...)`"),
                    );
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::OptionNone,
                    ty: outer_ty,
                    span,
                }
            }
            Type::Distinct(did) => {
                self.check_distinct_zero_or_struct_lit(did, outer_ty, fields, span, ctx)
            }
            Type::Enum(eid) => {
                let name = self.enum_names[eid.0].clone();
                let example = self.enum_defs[eid.0].variants.first().map_or_else(
                    || format!("{name}.Variant"),
                    |v| format!("{name}.{}", v.name),
                );
                self.errors.push(
                    SemaError::new(
                        format!("cannot create enum `{name}` with `{name}{{}}`"),
                        span,
                    )
                    .with_fix(format!("pick a variant, e.g. `{example}`")),
                );
                hir_error(span)
            }
            _ => {
                let name = self.type_name(&outer_ty);
                let hint = self.how_to_make(&outer_ty).unwrap_or_else(|| {
                    "use `T{...}` with a struct or `[N]T{}` for a zero-filled array".to_string()
                });
                self.errors.push(
                    SemaError::new(format!("cannot create `{name}` with `{{...}}`"), span)
                        .with_fix(hint),
                );
                hir_error(span)
            }
        }
    }

    fn check_distinct_zero_or_struct_lit(
        &mut self,
        did: crate::types::DistinctId,
        outer_ty: Type,
        fields: &[FieldInit],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let repr = self.distinct_defs[did.0].repr_ty.clone();
        let elem_rule = self.distinct_defs[did.0].elem_rule.clone();
        let rule = self.distinct_defs[did.0].rule.clone();
        match repr {
            Type::Struct(sid) => {
                let mut res = self.check_struct_lit(sid, fields, span, ctx);
                if !res.ty.is_error() {
                    res.ty = outer_ty;
                }
                res
            }
            Type::Array { len, elem } => {
                let mut res = self.check_array_zero_lit(len, elem, elem_rule, fields, span);
                if !res.ty.is_error() {
                    res.ty = outer_ty;
                }
                res
            }
            Type::List(elem) => {
                let mut res = self.check_list_zero_lit(elem, elem_rule, fields, span);
                if !res.ty.is_error() {
                    res.ty = outer_ty;
                }
                res
            }
            Type::Option(_) if fields.is_empty() => HirExpr {
                kind: HirExprKind::OptionNone,
                ty: outer_ty,
                span,
            },
            Type::Int(_) if fields.is_empty() => {
                if let Some(r) = &rule
                    && self.eval_const_rule_violation(r, 0)
                {
                    let name = self.type_name(&outer_ty);
                    self.errors.push(SemaError::new(
                        format!("`0` does not satisfy `{name}` (`{}`)", r.text),
                        span,
                    ));
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::IntLit(crate::hir::HirIntLit::Val(0)),
                    ty: outer_ty,
                    span,
                }
            }
            Type::Float(fk) if fields.is_empty() => HirExpr {
                kind: HirExprKind::FloatLit { bits: 0, kind: fk },
                ty: outer_ty,
                span,
            },
            Type::Bool if fields.is_empty() => HirExpr {
                kind: HirExprKind::BoolLit(false),
                ty: outer_ty,
                span,
            },
            Type::String if fields.is_empty() => HirExpr {
                kind: HirExprKind::StringLit(String::new()),
                ty: outer_ty,
                span,
            },
            _ => {
                let name = self.type_name(&outer_ty);
                self.errors.push(
                    SemaError::new(format!("cannot create `{name}` with `{{...}}`"), span)
                        .with_fix(format!("construct a value with `{name}(...)`")),
                );
                hir_error(span)
            }
        }
    }

    fn check_array_zero_lit(
        &mut self,
        len: usize,
        elem: Box<Type>,
        elem_rule: Option<crate::hir::HirRule>,
        fields: &[FieldInit],
        span: Span,
    ) -> HirExpr {
        if !fields.is_empty() {
            self.errors.push(
                SemaError::new(
                    "array zero-value literal cannot have fields",
                    fields[0].span,
                )
                .with_fix(format!("write `[{len}]{}{{}}`", self.type_name(&elem))),
            );
            return hir_error(span);
        }
        if contains_capability(
            &elem,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            self.errors.push(
                SemaError::new(
                    "cannot zero-initialize an array containing a capability",
                    span,
                )
                .with_fix("pass capabilities explicitly instead of zero-initializing them"),
            );
            return hir_error(span);
        }
        if let Some(reason) = self.find_no_zero_value(&elem) {
            let elem_name = self.type_name(&elem);
            let arr_desc = format!("[{len}]{elem_name}{{}}");
            let (label, cases) = self.describe_no_zero_type(&elem, &reason);
            let fix = if cases.is_empty() {
                format!("write an explicit array literal with {len} values of `{elem_name}`")
            } else {
                let lines: Vec<String> = cases
                    .into_iter()
                    .map(|c| {
                        if len == 0 {
                            format!("[{c}]")
                        } else {
                            let items = vec![c; len.min(3)];
                            if len > 3 {
                                format!("[{}, ...]", items.join(", "))
                            } else {
                                format!("[{}]", items.join(", "))
                            }
                        }
                    })
                    .collect();
                format!("give explicit elements, e.g.:\n  {}", lines.join("\n  "))
            };
            self.errors.push(
                SemaError::new(format!("`{arr_desc}` has no empty value"), span)
                    .with_label(label)
                    .with_fix(fix),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::ArrayZero {
                len,
                elem: (*elem).clone(),
                elem_rule: elem_rule.map(Box::new),
            },
            ty: Type::Array { len, elem },
            span,
        }
    }

    fn check_struct_lit(
        &mut self,
        sid: StructId,
        fields: &[FieldInit],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let sdef = self.struct_defs[sid.0].clone();
        if sdef.pkg != self.active_pkg_prefix() {
            let sname = self.struct_names[sid.0].clone();
            let hint = self
                .how_to_make(&Type::Struct(sid))
                .unwrap_or_else(|| "use a constructor function from the package".to_string());
            if let Some(priv_field) = sdef
                .fields
                .iter()
                .find(|f| f.vis != denim_syntax::ast::Visibility::Pub)
            {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "cannot construct `{sname}` outside its package because field `{}` is private",
                            priv_field.name
                        ),
                        span,
                    )
                    .with_fix(hint.clone()),
                );
                return hir_error(span);
            }
            if sdef.has_rules {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "cannot construct `{sname}` with `{{...}}` outside its package because it has a struct rule"
                        ),
                        span,
                    )
                    .with_fix(hint),
                );
                return hir_error(span);
            }
        }
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut init_fields = Vec::with_capacity(fields.len());

        for f_init in fields {
            if let Some(&prev_span) = seen.get(&f_init.name.name) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "field `{}` is set more than once in `{}`",
                            f_init.name.name, sdef.name
                        ),
                        f_init.name.span,
                    )
                    .with_secondary(prev_span, "first set here")
                    .with_fix("remove the duplicate field"),
                );
                continue;
            }
            seen.insert(f_init.name.name.clone(), f_init.name.span);

            let Some((idx, fdef)) = sdef
                .fields
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == f_init.name.name)
            else {
                self.errors.push(SemaError::new(
                    format!("struct `{}` has no field `{}`", sdef.name, f_init.name.name),
                    f_init.name.span,
                ));
                continue;
            };

            self.record_def(f_init.name.span, fdef.span);
            if !Self::type_expects_ptr(&fdef.ty) {
                self.emit_redundant_deref_hint(&f_init.value);
            }
            let prev_mut_span = ctx.mut_prefix_allowed_span;
            ctx.mut_prefix_allowed_span = Some(f_init.value.span);
            let val = self.check_expr(&f_init.value, Some(&fdef.ty), ctx);
            ctx.mut_prefix_allowed_span = prev_mut_span;
            if f_init.mutable && !Self::type_expects_mut_ptr(&fdef.ty) && !fdef.ty.is_error() {
                self.errors.push(
                    SemaError::new(
                        "`mut` on a struct field initializer is only for `MutPtr` fields",
                        f_init.span,
                    )
                    .with_fix("remove `mut`"),
                );
            }
            let coerced = if let Some(ptr_coerced) =
                self.try_coerce_into_ptr(val.clone(), &fdef.ty, f_init.mutable, ctx)
            {
                ptr_coerced
            } else {
                let val = if !Self::type_expects_ptr(&fdef.ty) {
                    self.auto_deref_ptr(val)
                } else {
                    val
                };
                let c = self.coerce_or_error(val, &fdef.ty);
                if !Self::type_expects_ptr(&fdef.ty) {
                    self.check_non_string_move_place(
                        &format!("field `{}` of `{}`", fdef.name, sdef.name),
                        &c,
                        f_init.value.span,
                        ctx,
                    );
                }
                c
            };
            init_fields.push((idx, coerced));
        }

        self.check_omitted_struct_fields(&sdef, fields, &seen, span);

        HirExpr {
            kind: HirExprKind::StructLit {
                struct_id: sid,
                fields: init_fields,
            },
            ty: Type::Struct(sid),
            span,
        }
    }

    /// Any omitted field that holds a capability or an enum (directly, nested, or
    /// inside an Option/Result payload) cannot be zero-initialized.
    fn check_omitted_struct_fields(
        &mut self,
        sdef: &HirStruct,
        fields: &[FieldInit],
        seen: &HashMap<String, Span>,
        span: Span,
    ) {
        let existing_fields_str: String = fields
            .iter()
            .map(|f| format!("{}: {}", f.name.name, self.slice(f.value.span)))
            .collect::<Vec<_>>()
            .join(", ");
        for fdef in &sdef.fields {
            if seen.contains_key(&fdef.name) {
                continue;
            }
            if contains_capability(
                &fdef.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            ) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "field `{}` of `{}` holds a capability and must be set explicitly",
                            fdef.name, sdef.name
                        ),
                        span,
                    )
                    .with_fix(format!(
                        "add `{}: ...` to `{}{{...}}`",
                        fdef.name, sdef.name
                    )),
                );
            } else if let Some(reason) = self.find_no_zero_value(&fdef.ty) {
                let (label, cases) = self.describe_no_zero_field(&fdef.name, &fdef.ty, &reason);
                let mut err =
                    SemaError::new(format!("`{}` has no value", fdef.name), span).with_label(label);
                if !cases.is_empty() {
                    let fix_lines: Vec<String> = cases
                        .into_iter()
                        .map(|val_expr| {
                            if existing_fields_str.is_empty() {
                                format!("{}{{ {}: {val_expr} }}", sdef.name, fdef.name)
                            } else {
                                format!(
                                    "{}{{ {existing_fields_str}, {}: {val_expr} }}",
                                    sdef.name, fdef.name
                                )
                            }
                        })
                        .collect();
                    err = err.with_fix(format!("give it one of:\n  {}", fix_lines.join("\n  ")));
                }
                self.errors.push(err);
            }
        }
    }

    fn check_list_zero_lit(
        &mut self,
        elem: Box<Type>,
        elem_rule: Option<crate::hir::HirRule>,
        fields: &[FieldInit],
        span: Span,
    ) -> HirExpr {
        if !fields.is_empty() {
            self.errors.push(
                SemaError::new("list literal `[..]T{}` cannot have fields", fields[0].span)
                    .with_fix(format!(
                        "write `[..]{}{{}}` and add elements with `.push(...)`",
                        self.type_name(&elem)
                    )),
            );
            return HirExpr {
                kind: HirExprKind::ListZero {
                    elem: (*elem).clone(),
                    elem_rule: elem_rule.map(Box::new),
                },
                ty: Type::List(elem),
                span,
            };
        }
        if contains_unstorable_capability(
            &elem,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            self.errors.push(
                SemaError::new("list cannot store a capability", span)
                    .with_fix("pass capabilities explicitly instead of storing them in a list"),
            );
            return hir_error(span);
        }
        self.check_type_container_rules(&elem, span);
        HirExpr {
            kind: HirExprKind::ListZero {
                elem: (*elem).clone(),
                elem_rule: elem_rule.map(Box::new),
            },
            ty: Type::List(elem),
            span,
        }
    }
}
