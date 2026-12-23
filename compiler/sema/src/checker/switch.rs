//! `switch` expression/statement checking, multi-pattern binding alignment, and exhaustiveness reporting.

use std::collections::{BTreeMap, HashMap};

use denim_syntax::Span;
use denim_syntax::ast::{
    ExprKind, Ident, ParamMode, Pattern, PatternKind, SwitchCaseBody, SwitchCaseHeader, SwitchExpr,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirField, HirPattern, HirReturnRule, HirRule, HirStmt,
    HirStmtKind, HirSwitch, HirSwitchCase, is_copy_type,
};
use crate::types::{LocalId, Type};

use super::Checker;
use super::calls::is_named_place_for_own;
use super::context::{FnContext, LocalOrigin};
use super::exhaustiveness::{CheckPat, PatWitness, hir_to_check_pat, row_has_literal_overlap};
use super::lift::{ArmErrorFlags, PendingArm};

struct SwitchCheckState {
    matrix: Vec<Vec<CheckPat>>,
    matrix_spans: Vec<Span>,
    first_default_span: Option<Span>,
    any_case_pat_error: bool,
    /// Fast disjoint-range index for top-level integer cases when no rule/default/overlap
    /// has been seen yet (`lo -> hi`). Keeps large integer switches `O(N log N)` in sema.
    disjoint_int_ranges: Option<BTreeMap<i128, i128>>,
}

impl SwitchCheckState {
    fn new(is_plain_int: bool) -> Self {
        Self {
            matrix: Vec::new(),
            matrix_spans: Vec::new(),
            first_default_span: None,
            any_case_pat_error: false,
            disjoint_int_ranges: is_plain_int.then(BTreeMap::new),
        }
    }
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

        let switchable = self.check_switch_scrutinee_type(&scrut_ty, sw.scrutinee.span);

        let join_unhinted = as_expr && expected.is_none();
        let mut inferred_res_ty: Option<Type> = if as_expr {
            expected.cloned()
        } else {
            Some(Type::Void)
        };
        let anchor_case_idx = if join_unhinted
            && sw.cases.iter().any(|c| match &c.body {
                SwitchCaseBody::Expr(e) => super::expr::expr_is_context_variant(e),
                SwitchCaseBody::Stmts(_) => false,
            }) {
            let (probed, idx) = self.probe_switch_sibling_hint(sw, ctx);
            inferred_res_ty = probed;
            idx
        } else {
            None
        };
        let mut hir_cases = Vec::with_capacity(sw.cases.len());
        let mut pending_arms: Vec<Option<(PendingArm, Span)>> = Vec::new();
        let is_plain_int =
            scrut_rule.is_none() && matches!(self.peel_distinct(&scrut_ty), Type::Int(_));
        let mut state = SwitchCheckState::new(is_plain_int);

        let unwrap_scrutinee = match &super::first_use::strip_parens(&sw.scrutinee).kind {
            ExprKind::Ident(id) => Some(id.name.as_str()),
            _ => None,
        };

        for (case_idx, case) in sw.cases.iter().enumerate() {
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
                    Self::is_place_expr_kind(&scrutinee),
                    mut_reaches_view,
                    unwrap_scrutinee,
                    &scrut_ty,
                    scrut_rule.as_ref(),
                    &mut state,
                    ctx,
                ),
            };

            let (hir_body, case_val) = if join_unhinted {
                let mut arm_hint = if anchor_case_idx == Some(case_idx) {
                    None
                } else {
                    inferred_res_ty.clone()
                };
                let res = self.check_unhinted_switch_case_body(
                    &case.body,
                    &mut arm_hint,
                    &mut pending_arms,
                    ctx,
                );
                if inferred_res_ty.is_none() {
                    inferred_res_ty = arm_hint;
                }
                res
            } else {
                self.check_switch_case_body(&case.body, &mut inferred_res_ty, ctx)
            };
            ctx.pop_scope();

            hir_cases.push(HirSwitchCase {
                patterns: hir_pats,
                body: hir_body,
                value: case_val,
                span: case.span,
            });
        }

        if join_unhinted {
            inferred_res_ty = self.finalize_unhinted_switch_cases(&mut hir_cases, pending_arms);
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
            if !as_expr {
                self.maybe_hint_option_switch_to_if(
                    sw,
                    &scrutinee,
                    &scrut_ty,
                    scrutinee_is_mut,
                    &hir_cases,
                    ctx,
                );
            }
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

    fn maybe_hint_option_switch_to_if(
        &mut self,
        sw: &SwitchExpr,
        scrutinee: &HirExpr,
        scrut_ty: &Type,
        scrutinee_is_mut: bool,
        hir_cases: &[HirSwitchCase],
        ctx: &FnContext,
    ) {
        let Type::Option(inner_ty) = self.peel_distinct(scrut_ty) else {
            return;
        };
        if sw.cases.len() != 2 || hir_cases.len() != 2 {
            return;
        }
        let mut some_arm: Option<(usize, String, Option<LocalId>)> = None;
        let mut empty_none_idx: Option<usize> = None;
        for (idx, (ast_c, hir_c)) in sw.cases.iter().zip(hir_cases.iter()).enumerate() {
            let SwitchCaseBody::Stmts(blk) = &ast_c.body else {
                return;
            };
            if hir_c.patterns.len() != 1 {
                return;
            }
            match &hir_c.patterns[0] {
                HirPattern::OptionSome(sub) => match sub.as_ref() {
                    HirPattern::Binding(lid) => {
                        some_arm = Some((idx, ctx.locals[lid.0].name.clone(), Some(*lid)));
                    }
                    HirPattern::Wildcard => {
                        some_arm = Some((idx, "_".to_string(), None));
                    }
                    _ => return,
                },
                HirPattern::OptionNone | HirPattern::Wildcard if blk.stmts.is_empty() => {
                    if !self.slice(ast_c.span).contains("//") {
                        empty_none_idx = Some(idx);
                    }
                }
                _ => return,
            }
        }
        let (Some((some_idx, bind_name, bind_lid)), Some(_)) = (some_arm, empty_none_idx) else {
            return;
        };
        if scrutinee_is_mut
            && bind_lid.is_some_and(|lid| {
                ctx.local_written[lid.0] || block_mutates_local(&hir_cases[some_idx].body, lid)
            })
        {
            return;
        }
        let scrut_text = self.slice(sw.scrutinee.span).trim();
        let msg = format!(
            "`switch` with one `Some` arm and an empty `None` arm can be written `if {bind_name} := {scrut_text}`"
        );
        let SwitchCaseBody::Stmts(some_blk) = &sw.cases[some_idx].body else {
            return;
        };
        let is_copy_inner = is_copy_type(
            inner_ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        );
        let safe_to_move = is_copy_inner || !is_named_place_for_own(scrutinee);
        let mut hint = SemaError::hint(msg, sw.span);
        if safe_to_move && !scrut_text.contains(['\n', '\r']) {
            let repl = self.format_option_switch_as_if(sw.span, &bind_name, scrut_text, some_blk);
            hint = hint.with_safe_fix(
                sw.span,
                repl,
                format!("rewrote `switch` as `if {bind_name} :=`"),
            );
        } else {
            hint = hint.with_fix(format!("write `if {bind_name} := {scrut_text} {{ ... }}`"));
        }
        self.hints.push(hint);
    }

    fn format_option_switch_as_if(
        &self,
        sw_span: Span,
        bind_name: &str,
        scrut_text: &str,
        some_blk: &denim_syntax::ast::Block,
    ) -> String {
        let before = self.source.get(..sw_span.start).unwrap_or("");
        let line_start = before.rfind('\n').map_or(0, |p| p + 1);
        let base_indent: String = before[line_start..]
            .chars()
            .take_while(|c| *c == ' ' || *c == '\t')
            .collect();
        if some_blk.stmts.is_empty() {
            return format!("if {bind_name} := {scrut_text} {{\n{base_indent}}}");
        }
        let first_start = some_blk
            .stmts
            .first()
            .map_or(some_blk.span.start, |s| s.span.start);
        let last_end = some_blk
            .stmts
            .last()
            .map_or(some_blk.span.end, |s| s.span.end);
        let stmt_line_start = self
            .source
            .get(..first_start)
            .and_then(|s| s.rfind('\n').map(|p| p + 1))
            .unwrap_or(first_start);
        let inline_first = self
            .source
            .get(stmt_line_start..first_start)
            .is_some_and(|prefix| !prefix.trim().is_empty());
        let mut out = format!("if {bind_name} := {scrut_text} {{\n");
        if inline_first {
            let raw_body = self.source.get(first_start..last_end).unwrap_or("");
            for (idx, line) in raw_body.lines().enumerate() {
                if idx == 0 {
                    out.push_str(&base_indent);
                    out.push_str("    ");
                    out.push_str(line.trim_start());
                    out.push('\n');
                } else if line.trim().is_empty() {
                    out.push('\n');
                } else if let Some(rest) = line.strip_prefix("    ") {
                    out.push_str(rest);
                    out.push('\n');
                } else if let Some(rest) = line.strip_prefix('\t') {
                    out.push_str(rest);
                    out.push('\n');
                } else {
                    out.push_str(line);
                    out.push('\n');
                }
            }
        } else {
            let raw_body = self.source.get(stmt_line_start..last_end).unwrap_or("");
            for line in raw_body.lines() {
                if line.trim().is_empty() {
                    out.push('\n');
                } else if let Some(rest) = line.strip_prefix("    ") {
                    out.push_str(rest);
                    out.push('\n');
                } else if let Some(rest) = line.strip_prefix('\t') {
                    out.push_str(rest);
                    out.push('\n');
                } else {
                    out.push_str(line);
                    out.push('\n');
                }
            }
        }
        out.push_str(&base_indent);
        out.push('}');
        out
    }
}

fn block_mutates_local(block: &HirBlock, target: LocalId) -> bool {
    block.stmts.iter().any(|s| stmt_mutates_local(s, target))
}

fn stmt_mutates_local(stmt: &HirStmt, target: LocalId) -> bool {
    match &stmt.kind {
        HirStmtKind::Assign { target: lhs, .. } => expr_root_is_local(lhs, target),
        HirStmtKind::If {
            branches,
            else_block,
        } => {
            branches
                .iter()
                .any(|b| block_mutates_local(&b.body, target))
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_mutates_local(eb, target))
        }
        HirStmtKind::For { body, .. }
        | HirStmtKind::Defer(body)
        | HirStmtKind::With { body, .. }
        | HirStmtKind::WithContext { body, .. } => block_mutates_local(body, target),
        HirStmtKind::Switch(sw) => sw
            .cases
            .iter()
            .any(|c| block_mutates_local(&c.body, target)),
        HirStmtKind::Expr(e) | HirStmtKind::LocalDecl { value: e, .. } => {
            expr_mutates_local(e, target)
        }
        _ => false,
    }
}

fn expr_mutates_local(expr: &HirExpr, target: LocalId) -> bool {
    match &expr.kind {
        HirExprKind::Call { args, .. } => args
            .iter()
            .any(|a| a.mutable && expr_root_is_local(&a.value, target)),
        HirExprKind::MethodCall { receiver, args, .. } => {
            expr_root_is_local(receiver, target)
                || args
                    .iter()
                    .any(|a| a.mutable && expr_root_is_local(&a.value, target))
        }
        _ => false,
    }
}

fn expr_root_is_local(expr: &HirExpr, target: LocalId) -> bool {
    match &expr.kind {
        HirExprKind::Local(lid) => *lid == target,
        HirExprKind::Field { object, .. }
        | HirExprKind::Index { object, .. }
        | HirExprKind::Slice { object, .. } => expr_root_is_local(object, target),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    fn check_switch_scrutinee_type(&mut self, scrut_ty: &Type, span: Span) -> bool {
        let switchable = matches!(
            self.peel_distinct(scrut_ty),
            Type::Enum(_)
                | Type::Option(_)
                | Type::Result { .. }
                | Type::Bool
                | Type::Int(_)
                | Type::String
        );
        if !switchable && !scrut_ty.is_error() {
            let name = self.type_name(scrut_ty);
            let fix = if self.peel_distinct(scrut_ty).is_float() {
                "floats cannot be used in `switch`; use `if` / `else if` instead"
            } else {
                "only enums, `Option`, `Result`, `bool`, integers, and `string` can be used in `switch`"
            };
            self.errors
                .push(SemaError::new(format!("cannot `switch` on `{name}`"), span).with_fix(fix));
        }
        switchable
    }

    fn check_unhinted_switch_case_body(
        &mut self,
        body: &SwitchCaseBody,
        inferred_res_ty: &mut Option<Type>,
        pending_arms: &mut Vec<Option<(PendingArm, Span)>>,
        ctx: &mut FnContext,
    ) -> (HirBlock, Option<HirExpr>) {
        match body {
            SwitchCaseBody::Stmts(blk) => {
                pending_arms.push(None);
                (self.check_block(blk, ctx, false), None)
            }
            SwitchCaseBody::Expr(expr) => {
                let arm = self.check_joinable_arm(expr, inferred_res_ty, ctx);
                pending_arms.push(Some((arm, expr.span)));
                (
                    HirBlock {
                        stmts: Vec::new(),
                        span: expr.span,
                    },
                    None,
                )
            }
        }
    }

    fn finalize_unhinted_switch_cases(
        &mut self,
        hir_cases: &mut [HirSwitchCase],
        pending_arms: Vec<Option<(PendingArm, Span)>>,
    ) -> Option<Type> {
        let joined = self.join_pending_arms(
            pending_arms
                .iter()
                .filter_map(|opt| opt.as_ref().map(|(a, _)| a)),
        );
        let mut flags = ArmErrorFlags::default();
        let mut had_error = false;
        for (case, slot) in hir_cases.iter_mut().zip(pending_arms) {
            let Some((arm, expr_span)) = slot else {
                continue;
            };
            let val = self.finalize_pending_arm(arm, joined.as_ref(), &mut flags);
            if val.ty.is_error() {
                had_error = true;
            }
            if val.ty.is_never() {
                case.body = HirBlock {
                    stmts: vec![HirStmt {
                        kind: HirStmtKind::Expr(val),
                        span: expr_span,
                    }],
                    span: expr_span,
                };
            } else {
                case.value = Some(val);
            }
        }
        match joined {
            Some(t) => Some(t),
            None if had_error => Some(Type::Error),
            None => None,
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
        scrutinee_is_place: bool,
        mut_reaches_view: bool,
        unwrap_scrutinee: Option<&str>,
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
                    let hp = self.check_pattern(pat, scrut_ty, false, unwrap_scrutinee, ctx);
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
                    } else if !scrutinee_is_place {
                        for lid in locals_before..ctx.locals.len() {
                            ctx.local_origins[lid] = LocalOrigin::LocalDecl;
                            ctx.moved_case_bindings.insert(LocalId(lid));
                        }
                    }
                    if pats.len() > 1 {
                        for (lid, loc) in ctx.locals.iter().enumerate().skip(locals_before) {
                            first_bindings.push((loc.name.clone(), LocalId(lid), loc.ty.clone()));
                        }
                    }
                    hp
                } else {
                    self.check_switch_alt_pattern(
                        pat,
                        scrut_ty,
                        unwrap_scrutinee,
                        &first_bindings,
                        err_before,
                        ctx,
                    )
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
        unwrap_scrutinee: Option<&str>,
        first_bindings: &[(String, LocalId, Type)],
        err_before: usize,
        ctx: &mut FnContext,
    ) -> HirPattern {
        let saved_case_scope = ctx.scopes.pop();
        ctx.push_scope();
        let locals_before = ctx.locals.len();
        let mut hp = self.check_pattern(pat, scrut_ty, false, unwrap_scrutinee, ctx);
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
        if let Some(s) = saved_case_scope {
            ctx.scopes.push(s);
        }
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
        if state.first_default_span.is_none()
            && let CheckPat::IntRange(lo, hi) = cpat
            && lo <= hi
            && let Some(ranges) = state.disjoint_int_ranges.as_mut()
        {
            let prev_overlaps = ranges
                .range(..=lo)
                .next_back()
                .is_some_and(|(_, &prev_hi)| prev_hi >= lo);
            let next_overlaps = ranges.range(lo..=hi).next().is_some();
            if !prev_overlaps && !next_overlaps {
                ranges.insert(lo, hi);
                state.matrix.push(vec![cpat]);
                state.matrix_spans.push(pat_span);
                return;
            }
            state.disjoint_int_ranges = None;
        } else {
            state.disjoint_int_ranges = None;
        }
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
        allow_same_name_unwrap: bool,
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
        let bad_name = self.check_local_decl_name(ident, "a local", allow_same_name_unwrap, ctx);
        let elem_rule = self.collection_type_elem_rule(&ty);
        let lid = ctx.declare(ident.name.clone(), false, ty, ident.span);
        ctx.locals[lid.0].elem_rule = elem_rule;
        if bad_name {
            ctx.mark_used(lid);
        }
        HirPattern::Binding(lid)
    }

    fn bind_error_pattern_vars(pat: &Pattern, nested: bool, ctx: &mut FnContext) {
        if let PatternKind::Variant {
            pkg: _,
            qualifier,
            name,
            args,
            leading_dot: _,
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

    fn probe_switch_sibling_hint(
        &mut self,
        sw: &SwitchExpr,
        ctx: &mut FnContext,
    ) -> (Option<Type>, Option<usize>) {
        for (idx, case) in sw.cases.iter().enumerate() {
            if let SwitchCaseBody::Expr(expr) = &case.body
                && !super::expr::needs_expected_type_hint(expr)
            {
                let saved_errs = self.errors.len();
                let saved_hints = self.hints.len();
                let probe = self.check_expr(expr, None, ctx);
                self.errors.truncate(saved_errs);
                self.hints.truncate(saved_hints);
                if !probe.ty.is_error() && !probe.ty.is_never() {
                    return (Some(probe.ty), Some(idx));
                }
            }
        }
        (None, None)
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
