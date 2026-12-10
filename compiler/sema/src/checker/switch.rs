//! `switch` expression/statement checking, multi-pattern binding alignment, and exhaustiveness reporting.

use std::collections::HashMap;

use proto_syntax::Span;
use proto_syntax::ast::{
    Ident, ParamMode, Pattern, PatternKind, SwitchCaseBody, SwitchCaseHeader, SwitchExpr,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirField, HirPattern, HirReturnRule, HirRule, HirStmt,
    HirStmtKind, HirSwitch, HirSwitchCase,
};
use crate::types::{LocalId, Type};

use super::Checker;
use super::context::{FnContext, LocalOrigin};
use super::exhaustiveness::{CheckPat, PatWitness, hir_to_check_pat, row_has_literal_overlap};

struct SwitchCheckState {
    matrix: Vec<Vec<CheckPat>>,
    matrix_spans: Vec<Span>,
    first_default_span: Option<Span>,
    any_case_pat_error: bool,
}

impl<'a> Checker<'a> {
    pub(super) fn check_switch(
        &mut self,
        sw: &SwitchExpr,
        expected: Option<&Type>,
        as_expr: bool,
        ctx: &mut FnContext,
    ) -> HirSwitch {
        let scrutinee = self.check_expr(&sw.scrutinee, None, ctx);
        let scrut_ty = scrutinee.ty.clone();
        let scrut_rule = self.scrutinee_value_rule(&scrutinee, ctx);
        let scrutinee_is_mut =
            !scrut_ty.is_error() && self.check_place_mutability(&scrutinee, ctx).is_ok();
        let mut_reaches_view = matches!(
            self.peel_distinct(&scrut_ty),
            Type::Option(inner) if matches!(self.peel_distinct(inner), Type::View(_))
        ) && self.expr_is_writable_view_source(&scrutinee, ctx);

        let switchable = matches!(
            self.peel_distinct(&scrut_ty),
            Type::Enum(_)
                | Type::Option(_)
                | Type::Result { .. }
                | Type::Bool
                | Type::Int(_)
                | Type::String
        );
        if !switchable && !scrut_ty.is_error() {
            let name = self.type_name(&scrut_ty);
            self.errors.push(
                SemaError::new(format!("cannot `switch` on `{name}`"), sw.scrutinee.span)
                    .with_fix(
                        "only enums, `Option`, `Result`, `bool`, integers, and `string` can be used in `switch`",
                    ),
            );
        }

        let mut inferred_res_ty: Option<Type> = if as_expr {
            expected.cloned()
        } else {
            Some(Type::Void)
        };
        let mut hir_cases = Vec::with_capacity(sw.cases.len());
        let mut state = SwitchCheckState {
            matrix: Vec::new(),
            matrix_spans: Vec::new(),
            first_default_span: None,
            any_case_pat_error: false,
        };

        for case in &sw.cases {
            ctx.push_scope();
            let hir_pats = match &case.header {
                SwitchCaseHeader::Default(def_span) => self.check_switch_default_header(
                    *def_span,
                    switchable,
                    &scrut_ty,
                    scrut_rule.as_ref(),
                    &mut state,
                ),
                SwitchCaseHeader::Patterns(pats) => self.check_switch_pattern_list(
                    pats,
                    switchable,
                    scrutinee_is_mut,
                    mut_reaches_view,
                    &scrut_ty,
                    scrut_rule.as_ref(),
                    &mut state,
                    ctx,
                ),
            };

            let (hir_body, case_val) =
                self.check_switch_case_body(&case.body, &mut inferred_res_ty, ctx);
            ctx.pop_scope();

            hir_cases.push(HirSwitchCase {
                patterns: hir_pats,
                body: hir_body,
                value: case_val,
                span: case.span,
            });
        }

        // Exhaustiveness check using pattern-matrix missing witnesses.
        // Skip if any case pattern had an error so one mistake gives one error.
        if switchable && !state.any_case_pat_error && !ctx.reported_implicit_return {
            self.check_switch_exhaustiveness(
                &state.matrix,
                &scrut_ty,
                scrut_rule.as_ref(),
                sw.span,
            );
        }

        let result_ty = if !switchable || scrut_ty.is_error() {
            Type::Error
        } else if as_expr {
            inferred_res_ty.unwrap_or(Type::Never)
        } else {
            Type::Void
        };

        HirSwitch {
            scrutinee,
            scrutinee_is_mut,
            cases: hir_cases,
            result_ty,
            span: sw.span,
        }
    }

    fn scrutinee_value_rule(&self, expr: &HirExpr, ctx: &FnContext) -> Option<HirRule> {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                if ctx.locals.get(lid.0).is_some_and(|l| !l.mutable) {
                    ctx.local_rules.get(lid.0).cloned().flatten()
                } else {
                    None
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(f_idx),
            } => {
                if let Type::Struct(sid) = self.peel_distinct(&object.ty) {
                    self.struct_defs
                        .get(sid.0)
                        .and_then(|s| s.fields.get(*f_idx))
                        .and_then(|f| f.rule.clone())
                } else {
                    None
                }
            }
            HirExprKind::Index { object, .. } => self.infer_expr_elem_rule(object, ctx),
            HirExprKind::Call { callee, .. } => {
                match self
                    .fn_sigs
                    .get(callee.0)
                    .and_then(|s| s.return_rule.as_ref())
                {
                    Some(HirReturnRule::Value(r)) => Some(r.clone()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn check_switch_default_header(
        &mut self,
        def_span: Span,
        switchable: bool,
        scrut_ty: &Type,
        scrut_rule: Option<&HirRule>,
        state: &mut SwitchCheckState,
    ) -> Vec<HirPattern> {
        if switchable {
            let cpat = CheckPat::Wild;
            if !self.pat_is_useful(
                &state.matrix,
                std::slice::from_ref(&cpat),
                std::slice::from_ref(scrut_ty),
                scrut_rule,
            ) {
                if let Some(prev_span) = state.first_default_span {
                    self.errors.push(
                        SemaError::new("unreachable switch case", def_span)
                            .with_secondary(
                                prev_span,
                                "`default:` here already covers all remaining cases",
                            )
                            .with_fix("remove this case"),
                    );
                } else {
                    self.errors.push(
                        SemaError::new("unreachable switch case", def_span).with_fix(
                            "earlier cases already cover every case; remove this `default:`",
                        ),
                    );
                }
            }
            if state.first_default_span.is_none() {
                state.first_default_span = Some(def_span);
            }
            state.matrix.push(vec![cpat]);
            state.matrix_spans.push(def_span);
        }
        vec![HirPattern::Wildcard]
    }

    #[allow(clippy::too_many_arguments)]
    fn check_switch_pattern_list(
        &mut self,
        pats: &[Pattern],
        switchable: bool,
        scrutinee_is_mut: bool,
        mut_reaches_view: bool,
        scrut_ty: &Type,
        scrut_rule: Option<&HirRule>,
        state: &mut SwitchCheckState,
        ctx: &mut FnContext,
    ) -> Vec<HirPattern> {
        let mut checked_pats = Vec::with_capacity(pats.len());
        let mut first_bindings: Vec<(String, LocalId, Type)> = Vec::new();

        for (pat_idx, pat) in pats.iter().enumerate() {
            let err_before = self.errors.len();
            let hir_pat = if switchable {
                if pat_idx == 0 {
                    let locals_before = ctx.locals.len();
                    let hp = self.check_pattern(pat, scrut_ty, false, ctx);
                    if scrutinee_is_mut {
                        for lid in locals_before..ctx.locals.len() {
                            ctx.locals[lid].mutable = true;
                            ctx.locals[lid].mode = ParamMode::Mut;
                            ctx.local_origins[lid] = LocalOrigin::ForMut;
                            if !mut_reaches_view
                                && crate::hir::is_view_type(
                                    &ctx.locals[lid].ty,
                                    &self.struct_defs,
                                    &self.enum_defs,
                                    &self.distinct_defs,
                                )
                            {
                                ctx.readonly_view_locals.insert(LocalId(lid));
                            }
                        }
                    }
                    if pats.len() > 1 {
                        for (lid, loc) in ctx.locals.iter().enumerate().skip(locals_before) {
                            first_bindings.push((loc.name.clone(), LocalId(lid), loc.ty.clone()));
                        }
                    }
                    hp
                } else {
                    self.check_switch_alt_pattern(pat, scrut_ty, &first_bindings, err_before, ctx)
                }
            } else {
                if pat_idx == 0 {
                    Self::bind_error_pattern_vars(pat, false, ctx);
                }
                HirPattern::Wildcard
            };

            let pat_had_error = self.errors.len() > err_before;
            if pat_had_error {
                state.any_case_pat_error = true;
                if pat_idx == 0 {
                    Self::bind_error_pattern_vars(pat, false, ctx);
                }
            }

            if switchable && !pat_had_error {
                self.record_switch_pattern_in_matrix(
                    &hir_pat,
                    pat.span,
                    pats.len() > 1,
                    scrut_ty,
                    scrut_rule,
                    state,
                );
            }
            checked_pats.push(hir_pat);
        }
        checked_pats
    }

    fn check_switch_alt_pattern(
        &mut self,
        pat: &Pattern,
        scrut_ty: &Type,
        first_bindings: &[(String, LocalId, Type)],
        err_before: usize,
        ctx: &mut FnContext,
    ) -> HirPattern {
        ctx.push_scope();
        let locals_before = ctx.locals.len();
        let mut hp = self.check_pattern(pat, scrut_ty, false, ctx);
        let alt_bindings: Vec<(String, LocalId, Type, Span)> = (locals_before..ctx.locals.len())
            .map(|lid| {
                let entry = {
                    let loc = &ctx.locals[lid];
                    (loc.name.clone(), LocalId(lid), loc.ty.clone(), loc.span)
                };
                ctx.mark_used(LocalId(lid));
                entry
            })
            .collect();
        ctx.pop_scope();
        if self.errors.len() == err_before {
            let mut remap: HashMap<LocalId, LocalId> = HashMap::new();
            let mut compatible = alt_bindings.len() == first_bindings.len();
            if compatible {
                for (aname, alid, aty, _) in &alt_bindings {
                    if let Some((_, flid, fty)) =
                        first_bindings.iter().find(|(fname, _, _)| fname == aname)
                        && fty == aty
                    {
                        remap.insert(*alid, *flid);
                    } else {
                        compatible = false;
                        break;
                    }
                }
            }
            if compatible {
                remap_pattern_bindings(&mut hp, &remap);
            } else {
                self.errors.push(
                    SemaError::new(
                        "every pattern in a `case` must bind the same variables with the same types",
                        pat.span,
                    )
                    .with_fix("split into separate `case` clauses, or use `_`"),
                );
            }
        }
        hp
    }

    fn record_switch_pattern_in_matrix(
        &mut self,
        hir_pat: &HirPattern,
        pat_span: Span,
        multi_pat_case: bool,
        scrut_ty: &Type,
        scrut_rule: Option<&HirRule>,
        state: &mut SwitchCheckState,
    ) {
        let cpat = hir_to_check_pat(hir_pat);
        if !self.pat_is_useful(
            &state.matrix,
            std::slice::from_ref(&cpat),
            std::slice::from_ref(scrut_ty),
            scrut_rule,
        ) {
            if let Some(def_span) = state.first_default_span {
                self.errors.push(
                    SemaError::new("unreachable switch case", pat_span)
                        .with_secondary(
                            def_span,
                            "`default:` here already covers all remaining cases",
                        )
                        .with_fix("remove this case"),
                );
            } else {
                let fix = if multi_pat_case {
                    "remove this duplicate pattern"
                } else {
                    "remove this case"
                };
                self.errors.push(
                    SemaError::new("unreachable switch case", pat_span)
                        .with_fix(format!("earlier cases already cover this pattern; {fix}")),
                );
            }
        } else if let Some(prev_idx) = state
            .matrix
            .iter()
            .position(|prev| row_has_literal_overlap(prev, std::slice::from_ref(&cpat)))
        {
            let prev_span = state.matrix_spans[prev_idx];
            self.errors.push(
                SemaError::new("overlapping switch case", pat_span)
                    .with_secondary(prev_span, "overlaps with this earlier case")
                    .with_fix("adjust the range so cases do not overlap"),
            );
        }
        state.matrix.push(vec![cpat]);
        state.matrix_spans.push(pat_span);
    }

    fn check_switch_case_body(
        &mut self,
        body: &SwitchCaseBody,
        inferred_res_ty: &mut Option<Type>,
        ctx: &mut FnContext,
    ) -> (HirBlock, Option<HirExpr>) {
        match body {
            SwitchCaseBody::Stmts(blk) => (self.check_block(blk, ctx, false), None),
            SwitchCaseBody::Expr(expr) => {
                let checked = self.check_expr(expr, inferred_res_ty.as_ref(), ctx);
                if checked.ty.is_never() {
                    (
                        HirBlock {
                            stmts: vec![HirStmt {
                                kind: HirStmtKind::Expr(checked),
                                span: expr.span,
                            }],
                            span: expr.span,
                        },
                        None,
                    )
                } else {
                    let val = match inferred_res_ty {
                        Some(target) if !target.is_error() => self.coerce_or_error(checked, target),
                        _ => {
                            if !checked.ty.is_error() {
                                *inferred_res_ty = Some(checked.ty.clone());
                            }
                            checked
                        }
                    };
                    (
                        HirBlock {
                            stmts: Vec::new(),
                            span: expr.span,
                        },
                        Some(val),
                    )
                }
            }
        }
    }

    fn check_switch_exhaustiveness(
        &mut self,
        matrix: &[Vec<CheckPat>],
        scrut_ty: &Type,
        scrut_rule: Option<&HirRule>,
        sw_span: Span,
    ) {
        let missing_witnesses =
            self.find_missing_witnesses(matrix, std::slice::from_ref(scrut_ty), scrut_rule, 8);
        if missing_witnesses.is_empty() {
            return;
        }
        if missing_witnesses.len() == 1
            && missing_witnesses[0].len() == 1
            && matches!(missing_witnesses[0][0], PatWitness::Wild)
        {
            let ty_name = self.type_name(scrut_ty);
            self.errors.push(
                SemaError::new(
                    format!("`switch` on `{ty_name}` does not cover all cases"),
                    sw_span,
                )
                .with_fix("add `default:`"),
            );
        } else {
            let missing: Vec<String> = missing_witnesses
                .iter()
                .filter_map(|row| row.first().map(|w| self.format_witness(w)))
                .collect();
            let list = missing
                .iter()
                .map(|c| format!("`{c}`"))
                .collect::<Vec<_>>()
                .join(", ");
            let stubs = missing
                .iter()
                .map(|c| format!("`case {c}:`"))
                .collect::<Vec<_>>()
                .join(", ");
            let msg = format!("`switch` does not cover all cases: missing {list}");
            self.errors
                .push(SemaError::new(msg, sw_span).with_fix(format!("add {stubs}, or `default:`")));
        }
    }

    pub(super) fn declare_pattern_binding(
        &mut self,
        ident: &Ident,
        ty: Type,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if ident.name == "_" {
            return HirPattern::Wildcard;
        }
        if let Some(prev_id) = ctx.lookup_current_scope(&ident.name) {
            let prev_span = ctx.locals[prev_id.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is bound more than once in this pattern", ident.name),
                    ident.span,
                )
                .with_secondary(prev_span, "first bound here")
                .with_fix("choose a different name or use `_`"),
            );
            return HirPattern::Wildcard;
        }
        let lid = ctx.declare(ident.name.clone(), false, ty, ident.span);
        HirPattern::Binding(lid)
    }

    fn bind_error_pattern_vars(pat: &Pattern, nested: bool, ctx: &mut FnContext) {
        if let PatternKind::Variant {
            pkg: _,
            qualifier,
            name,
            args,
        } = &pat.kind
        {
            if let Some(sub_pats) = args {
                for sub_p in sub_pats {
                    Self::bind_error_pattern_vars(sub_p, true, ctx);
                }
            } else if nested
                && qualifier.is_none()
                && name.name != "None"
                && ctx.lookup_current_scope(&name.name).is_none()
            {
                let lid = ctx.declare(name.name.clone(), false, Type::Error, name.span);
                ctx.mark_used(lid);
            }
        }
    }
}

fn remap_pattern_bindings(pat: &mut HirPattern, remap: &HashMap<LocalId, LocalId>) {
    match pat {
        HirPattern::Wildcard
        | HirPattern::BoolLit(_)
        | HirPattern::IntRange { .. }
        | HirPattern::StringLit(_)
        | HirPattern::OptionNone => {}
        HirPattern::Binding(lid) => {
            if let Some(&target) = remap.get(lid) {
                *lid = target;
            }
        }
        HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => {
            remap_pattern_bindings(sub, remap);
        }
        HirPattern::ResultOk(Some(sub)) => {
            remap_pattern_bindings(sub, remap);
        }
        HirPattern::ResultOk(None) => {}
        HirPattern::EnumVariant { args, .. } => {
            for a in args {
                remap_pattern_bindings(a, remap);
            }
        }
    }
}
