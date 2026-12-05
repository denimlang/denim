//! Inferred error sets `Result[T, _]` (`TYP-14`) and `?` wrapping helpers (`EXP-10`).

use std::collections::{HashMap, HashSet};

use proto_syntax::Span;
use proto_syntax::ast::{
    Block, ClosureBody, Expr, ExprKind, FnDecl, Ident, Pattern, Stmt, StmtKind, SwitchCaseBody,
    TypeExpr, TypeKind, Visibility,
};

use crate::diagnostic::SemaError;
use crate::hir::{HirEnum, HirEnumField, HirEnumVariant, HirPattern};
use crate::types::{EnumId, FnId, Type};

use super::Checker;
use super::context::FnContext;

/// Metadata recorded when a function declares `-> Result[T, _]`.
#[derive(Debug, Clone)]
pub(super) struct InferredErrInfo {
    pub(super) enum_id: EnumId,
    pub(super) ok_ty: Type,
    pub(super) err_span: Span,
    /// True for `test "name" { }` blocks (suppresses "never fails" hint and `pub` check).
    pub(super) is_test_block: bool,
}

/// Returns `Some((ok_type_expr, err_underscore_span))` if `rt` is `Result[T, _]`.
pub(super) fn split_inferred_result_type(rt: &TypeExpr) -> Option<(&TypeExpr, Span)> {
    let TypeKind::Generic(gty) = &rt.kind else {
        return None;
    };
    if gty.name.name != "Result" || gty.args.len() != 2 {
        return None;
    }
    let TypeKind::Named(err_id) = &gty.args[1].kind else {
        return None;
    };
    if err_id.name == "_" {
        Some((&gty.args[0], gty.args[1].span))
    } else {
        None
    }
}

/// Orders functions within a package so callees returning `Result[T, _]` are type-checked
/// before callers that propagate or `switch` on them (DFS post-order).
pub(super) fn order_fns_for_body_check(fns: &[(usize, FnId, &FnDecl)]) -> Vec<usize> {
    let mut name_to_pos: HashMap<&str, usize> = HashMap::new();
    for (pos, (_, _, decl)) in fns.iter().enumerate() {
        name_to_pos.entry(decl.name.name.as_str()).or_insert(pos);
    }

    let mut edges: Vec<Vec<usize>> = Vec::with_capacity(fns.len());
    for (_, _, decl) in fns {
        let mut called_names = HashSet::new();
        collect_called_ident_names_in_block(&decl.body, &mut called_names);
        let mut deps = Vec::new();
        for name in called_names {
            if let Some(&target_pos) = name_to_pos.get(name.as_str()) {
                deps.push(target_pos);
            }
        }
        deps.sort_unstable();
        deps.dedup();
        edges.push(deps);
    }

    let mut state = vec![0u8; fns.len()]; // 0 = unvisited, 1 = visiting, 2 = done
    let mut order = Vec::with_capacity(fns.len());
    for i in 0..fns.len() {
        if state[i] == 0 {
            dfs_post_order(i, &edges, &mut state, &mut order);
        }
    }
    order
}

fn dfs_post_order(u: usize, edges: &[Vec<usize>], state: &mut [u8], order: &mut Vec<usize>) {
    state[u] = 1;
    for &v in &edges[u] {
        if state[v] == 0 {
            dfs_post_order(v, edges, state, order);
        }
    }
    state[u] = 2;
    order.push(u);
}

fn collect_called_ident_names_in_block(block: &Block, out: &mut HashSet<String>) {
    for stmt in &block.stmts {
        collect_called_ident_names_in_stmt(stmt, out);
    }
}

fn collect_called_ident_names_in_stmt(stmt: &Stmt, out: &mut HashSet<String>) {
    match &stmt.kind {
        StmtKind::LocalDecl { value, .. } | StmtKind::Expr(value) => {
            collect_called_ident_names_in_expr(value, out);
        }
        StmtKind::Assign { target, value, .. } => {
            collect_called_ident_names_in_expr(target, out);
            collect_called_ident_names_in_expr(value, out);
        }
        StmtKind::If(ifs) => {
            for b in &ifs.branches {
                collect_called_ident_names_in_expr(&b.cond, out);
                collect_called_ident_names_in_block(&b.body, out);
            }
            if let Some(eb) = &ifs.else_block {
                collect_called_ident_names_in_block(eb, out);
            }
        }
        StmtKind::For(fs) => {
            match &fs.kind {
                proto_syntax::ast::ForKind::Infinite => {}
                proto_syntax::ast::ForKind::While(c) => collect_called_ident_names_in_expr(c, out),
                proto_syntax::ast::ForKind::ForIn { iter, .. } => {
                    collect_called_ident_names_in_expr(iter, out);
                }
            }
            collect_called_ident_names_in_block(&fs.body, out);
        }
        StmtKind::Switch(sw) => {
            collect_called_ident_names_in_expr(&sw.scrutinee, out);
            for c in &sw.cases {
                collect_switch_case_body(&c.body, out);
            }
        }
        StmtKind::Defer(b) => collect_called_ident_names_in_block(b, out),
        StmtKind::With(w) => {
            collect_called_ident_names_in_expr(&w.value, out);
            collect_called_ident_names_in_block(&w.body, out);
        }
        StmtKind::WithContext(w) => {
            if let Some(v) = &w.value {
                collect_called_ident_names_in_expr(v, out);
            }
            collect_called_ident_names_in_block(&w.body, out);
        }
        StmtKind::Assert { cond, .. } => collect_called_ident_names_in_expr(cond, out),
        StmtKind::Return(Some(e)) => collect_called_ident_names_in_expr(e, out),
        StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {}
    }
}

fn collect_called_ident_names_in_expr(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(id) = &callee.kind {
                out.insert(id.name.clone());
            } else {
                collect_called_ident_names_in_expr(callee, out);
            }
            for a in args {
                collect_called_ident_names_in_expr(&a.value, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_called_ident_names_in_expr(receiver, out);
            for a in args {
                collect_called_ident_names_in_expr(&a.value, out);
            }
        }
        ExprKind::Group(e)
        | ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Ref(e)
        | ExprKind::Weak(e)
        | ExprKind::Field { object: e, .. } => collect_called_ident_names_in_expr(e, out),
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index {
            object: lhs,
            index: rhs,
        } => {
            collect_called_ident_names_in_expr(lhs, out);
            collect_called_ident_names_in_expr(rhs, out);
        }
        ExprKind::If(ife) => {
            for b in &ife.branches {
                collect_called_ident_names_in_expr(&b.cond, out);
                collect_called_ident_names_in_expr(&b.value, out);
            }
            collect_called_ident_names_in_expr(&ife.else_expr, out);
        }
        ExprKind::Switch(sw) => {
            collect_called_ident_names_in_expr(&sw.scrutinee, out);
            for c in &sw.cases {
                collect_switch_case_body(&c.body, out);
            }
        }
        ExprKind::Or { expr: e, fallback } => {
            collect_called_ident_names_in_expr(e, out);
            match fallback.as_ref() {
                proto_syntax::ast::OrFallback::Default(d) => {
                    collect_called_ident_names_in_expr(d, out);
                }
                proto_syntax::ast::OrFallback::Block { body, .. } => {
                    collect_called_ident_names_in_block(body, out);
                }
            }
        }
        ExprKind::ArrayLit(es) => {
            for e in es {
                collect_called_ident_names_in_expr(e, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for f in fields {
                collect_called_ident_names_in_expr(&f.value, out);
            }
        }
        ExprKind::Closure(c) => match &c.body {
            ClosureBody::Expr(e) => collect_called_ident_names_in_expr(e, out),
            ClosureBody::Block(b) => collect_called_ident_names_in_block(b, out),
        },
        _ => {}
    }
}

fn collect_switch_case_body(body: &SwitchCaseBody, out: &mut HashSet<String>) {
    match body {
        SwitchCaseBody::Stmts(b) => collect_called_ident_names_in_block(b, out),
        SwitchCaseBody::Expr(e) => collect_called_ident_names_in_expr(e, out),
    }
}

impl<'a> Checker<'a> {
    pub(super) fn alloc_inferred_error_enum(&mut self, fid: FnId, span: Span) -> EnumId {
        let id = EnumId(self.enum_defs.len());
        self.enum_names.push("_".to_string());
        self.enum_defs.push(HirEnum {
            id,
            vis: Visibility::Private,
            pkg: self.active_pkg_prefix(),
            name: format!("__errset_{}", fid.0),
            variants: Vec::new(),
            is_error_set: true,
            is_copy: true,
            needs_drop: false,
            span,
        });
        id
    }

    pub(super) fn is_error_set_enum(&self, eid: EnumId) -> bool {
        self.enum_defs.get(eid.0).is_some_and(|e| e.is_error_set)
    }

    /// Adds concrete member type `member_ty` to inferred error set `errset_eid`, returning its variant index.
    pub(super) fn add_error_set_member(
        &mut self,
        errset_eid: EnumId,
        member_ty: Type,
        span: Span,
    ) -> usize {
        if let Some(pos) = self.enum_defs[errset_eid.0]
            .variants
            .iter()
            .position(|v| v.fields.len() == 1 && v.fields[0].ty == member_ty)
        {
            return pos;
        }
        let idx = self.enum_defs[errset_eid.0].variants.len();
        self.enum_defs[errset_eid.0].variants.push(HirEnumVariant {
            name: format!("M{idx}"),
            fields: vec![HirEnumField {
                name: "err".to_string(),
                ty: member_ty,
                span,
            }],
            span,
        });
        idx
    }

    /// Returns the concrete member types of an inferred error-set enum (empty if never fails).
    pub(super) fn error_set_member_types(&self, eid: EnumId) -> Vec<Type> {
        self.enum_defs[eid.0]
            .variants
            .iter()
            .filter(|v| v.fields.len() == 1)
            .map(|v| v.fields[0].ty.clone())
            .collect()
    }

    pub(super) fn finalize_inferred_error_fn(
        &mut self,
        decl: &FnDecl,
        info: &InferredErrInfo,
    ) {
        let members = self.error_set_member_types(info.enum_id);
        let member_names: Vec<String> = members.iter().map(|t| self.type_name(t)).collect();

        if members.is_empty() {
            // Keep C11 tagged union valid with one placeholder variant, and emit the TYP-14 hint.
            self.enum_defs[info.enum_id.0].variants.push(HirEnumVariant {
                name: "Never".to_string(),
                fields: Vec::new(),
                span: info.err_span,
            });
            self.enum_names[info.enum_id.0] = "never".to_string();
            if !info.is_test_block && decl.vis != Visibility::Pub {
                let ok_name = self.type_name(&info.ok_ty);
                let hint_span = decl
                    .return_type
                    .as_ref()
                    .map_or(decl.name.span, |t| t.span);
                let suggestion = if info.ok_ty == Type::Void {
                    format!("`{}` never fails; remove `-> Result[void, _]`", decl.name.name)
                } else {
                    format!("`{}` never fails; return `{ok_name}`", decl.name.name)
                };
                self.hints.push(SemaError::hint(suggestion, hint_span));
            }
        } else {
            self.enum_names[info.enum_id.0] = member_names.join(" | ");
        }

        crate::hir::compute_copy_and_drop_flags(&mut self.struct_defs, &mut self.enum_defs);

        if decl.vis == Visibility::Pub && !info.is_test_block {
            let ok_name = self.type_name(&info.ok_ty);
            let fix = match member_names.as_slice() {
                [] => {
                    if info.ok_ty == Type::Void {
                        "remove `-> Result[void, _]` because this function never fails".to_string()
                    } else {
                        format!("change the return type to `-> {ok_name}`")
                    }
                }
                [only] => format!("write `-> Result[{ok_name}, {only}]`"),
                many => format!(
                    "write an explicit error enum holding {} (e.g. `-> Result[{ok_name}, MyError]`)",
                    many.join(", ")
                ),
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "`pub fn {}` cannot use inferred error type `Result[{ok_name}, _]`",
                        decl.name.name
                    ),
                    info.err_span,
                )
                .with_note("public functions must name their error type so callers have a stable contract")
                .with_fix(fix),
            );
        }
    }

    /// Matches a pattern inside `Err(...)` against an inferred error-set enum `eid`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_error_set_pattern(
        &mut self,
        eid: EnumId,
        pat: &Pattern,
        pkg: Option<&Ident>,
        qualifier: Option<&Ident>,
        name: &Ident,
        args: Option<&[Pattern]>,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if let Some(p) = pkg {
            self.mark_pkg_used(&p.name);
        }
        let members = self.error_set_member_types(eid);
        if let Some(q) = qualifier {
            let full_q = match pkg {
                Some(p) => format!("{}.{}", p.name, q.name),
                None => q.name.clone(),
            };
            for (v_idx, member_ty) in members.iter().enumerate() {
                if let Type::Enum(m_eid) = *member_ty {
                    let m_name = &self.enum_names[m_eid.0];
                    let is_match = full_q == *m_name
                        || (pkg.is_none()
                            && q.name == self.enum_defs[m_eid.0].name
                            && self.enum_defs[m_eid.0].pkg == self.active_pkg_prefix());
                    if is_match {
                        let inner = self.check_enum_variant_pattern(
                            m_eid,
                            (pkg, qualifier),
                            name,
                            args,
                            pat.span,
                            ctx,
                        );
                        return HirPattern::EnumVariant {
                            enum_id: eid,
                            variant_idx: v_idx,
                            args: vec![inner],
                        };
                    }
                }
            }
            let set_desc = self.enum_names[eid.0].clone();
            self.errors.push(
                SemaError::new(
                    format!("`{full_q}` is not in the inferred error set `{set_desc}`"),
                    q.span,
                )
                .with_fix(format!("match one of `{set_desc}` or use `default:`")),
            );
            return HirPattern::Wildcard;
        }

        // Unqualified variant name (e.g. `Err(Bad)`): check if a unique member enum has that variant.
        let mut matched: Vec<(usize, EnumId)> = Vec::new();
        for (v_idx, member_ty) in members.iter().enumerate() {
            if let Type::Enum(m_eid) = *member_ty
                && self.enum_defs[m_eid.0]
                    .variants
                    .iter()
                    .any(|v| v.name == name.name)
            {
                matched.push((v_idx, m_eid));
            }
        }
        if matched.len() == 1 {
            let (v_idx, m_eid) = matched[0];
            let inner =
                self.check_enum_variant_pattern(m_eid, (None, None), name, args, pat.span, ctx);
            return HirPattern::EnumVariant {
                enum_id: eid,
                variant_idx: v_idx,
                args: vec![inner],
            };
        }

        let set_desc = self.enum_names[eid.0].clone();
        self.errors.push(
            SemaError::new(
                format!("`{}` does not match any error in `{set_desc}`", name.name),
                pat.span,
            )
            .with_fix(format!("qualify with the error enum name from `{set_desc}`")),
        );
        HirPattern::Wildcard
    }

    /// Formats a wildcard witness for an inferred error-set member type cleanly.
    pub(super) fn format_error_set_member_witness(&self, ty: &Type) -> String {
        if let Type::Enum(m_eid) = *ty {
            let edef = &self.enum_defs[m_eid.0];
            if let Some(first) = edef.variants.first() {
                let ename = &self.enum_names[m_eid.0];
                if first.fields.is_empty() {
                    return format!("{ename}.{}", first.name);
                }
                let wilds = vec!["_"; first.fields.len()].join(", ");
                return format!("{ename}.{}({wilds})", first.name);
            }
        }
        "_".to_string()
    }

    /// Finds every 1-field variant of `target_enum` whose sole payload type equals `incoming`.
    fn find_wrapping_variants(&self, target_enum: EnumId, incoming: &Type) -> Vec<usize> {
        self.enum_defs[target_enum.0]
            .variants
            .iter()
            .enumerate()
            .filter(|(_, v)| v.fields.len() == 1 && v.fields[0].ty == *incoming)
            .map(|(idx, _)| idx)
            .collect()
    }

    /// Handles `?` wrapping into a written enum `target_enum` (both single errors and
    /// per-member wrapping from an inferred error set `Result[T, _]`, `EXP-10`).
    pub(super) fn check_try_wrap_into_written_enum(
        &mut self,
        hir_inner: crate::hir::HirExpr,
        ok_ty: Type,
        err_ty: Type,
        target_enum: EnumId,
        inner_text: &str,
        span: Span,
    ) -> crate::hir::HirExpr {
        let to_name = self.enum_names[target_enum.0].clone();
        if let Type::Enum(src_enum) = err_ty
            && self.is_error_set_enum(src_enum)
        {
            return self.check_try_wrap_set_into_enum(
                hir_inner, ok_ty, src_enum, target_enum, &to_name, inner_text, span,
            );
        }

        let from_name = self.type_name(&err_ty);
        let matches = self.find_wrapping_variants(target_enum, &err_ty);
        if matches.len() == 1 {
            return crate::hir::HirExpr {
                kind: crate::hir::HirExprKind::Try {
                    expr: Box::new(hir_inner),
                    kind: crate::hir::HirTryKind::ResultWrap {
                        err_ty,
                        target_enum,
                        variant_idx: matches[0],
                    },
                },
                ty: ok_ty,
                span,
            };
        }
        if matches.len() > 1 {
            let vnames: Vec<String> = matches
                .iter()
                .map(|&i| format!("{to_name}.{}", self.enum_defs[target_enum.0].variants[i].name))
                .collect();
            self.errors.push(
                SemaError::new(
                    format!(
                        "`?` is ambiguous: `{to_name}` has multiple variants holding `{from_name}` ({})",
                        vnames.join(", ")
                    ),
                    span,
                )
                .with_fix(format!(
                    "write `{inner_text} or e {{ return Err({}(e)) }}`",
                    vnames[0]
                )),
            );
            return super::expr::hir_error(span);
        }

        let suggested = suggest_variant_name(&from_name);
        self.errors.push(
            SemaError::new(
                format!(
                    "`?` cannot return error `{from_name}` from a function returning `{to_name}`"
                ),
                span,
            )
            .with_fix(format!(
                "add `{suggested}(err: {from_name})` to `enum {to_name}`, or write `{inner_text} or e {{ return Err(...) }}`"
            )),
        );
        super::expr::hir_error(span)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_try_wrap_set_into_enum(
        &mut self,
        hir_inner: crate::hir::HirExpr,
        ok_ty: Type,
        src_enum: EnumId,
        target_enum: EnumId,
        to_name: &str,
        inner_text: &str,
        span: Span,
    ) -> crate::hir::HirExpr {
        let members = self.error_set_member_types(src_enum);
        let mut variant_map = Vec::with_capacity(members.len());
        let mut missing: Vec<String> = Vec::new();
        let mut ambiguous: Vec<(String, Vec<String>)> = Vec::new();

        for m_ty in &members {
            let matches = self.find_wrapping_variants(target_enum, m_ty);
            match matches.as_slice() {
                [only] => variant_map.push(*only),
                [] => missing.push(self.type_name(m_ty)),
                many => {
                    let vnames = many
                        .iter()
                        .map(|&i| {
                            format!("{to_name}.{}", self.enum_defs[target_enum.0].variants[i].name)
                        })
                        .collect();
                    ambiguous.push((self.type_name(m_ty), vnames));
                }
            }
        }

        if missing.is_empty() && ambiguous.is_empty() {
            return crate::hir::HirExpr {
                kind: crate::hir::HirExprKind::Try {
                    expr: Box::new(hir_inner),
                    kind: crate::hir::HirTryKind::ResultWrapSet {
                        source_enum: src_enum,
                        target_enum,
                        variant_map,
                    },
                },
                ty: ok_ty,
                span,
            };
        }
        if !missing.is_empty() {
            let missing_desc = missing
                .iter()
                .map(|m| format!("`{m}`"))
                .collect::<Vec<_>>()
                .join(", ");
            let suggested: Vec<String> = missing
                .iter()
                .map(|m| format!("{}(err: {m})", suggest_variant_name(m)))
                .collect();
            self.errors.push(
                SemaError::new(
                    format!(
                        "`?` cannot wrap inferred error set into `{to_name}`: missing variant for {missing_desc}"
                    ),
                    span,
                )
                .with_fix(format!(
                    "add `{}` to `enum {to_name}`",
                    suggested.join("`, `")
                )),
            );
        }
        for (m_name, vnames) in ambiguous {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`?` is ambiguous: `{to_name}` has multiple variants holding `{m_name}` ({})",
                        vnames.join(", ")
                    ),
                    span,
                )
                .with_fix(format!("handle `{inner_text}` with `switch` to pick a variant")),
            );
        }
        super::expr::hir_error(span)
    }
}

fn suggest_variant_name(ty_name: &str) -> String {
    let base = if let Some((pkg, name)) = ty_name.split_once('.') {
        if name == "Error" { pkg } else { name }
    } else {
        ty_name
    };
    let mut chars = base.chars();
    match chars.next() {
        Some(first) => format!("{}{}", first.to_ascii_uppercase(), chars.as_str()),
        None => "Wrap".to_string(),
    }
}
