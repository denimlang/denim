//! Contract resolution in sema: `type` aliases with rules, `Result`/`Option`
//! return rules, function top-contract splitting, and struct invariants.

use std::collections::{HashMap, HashSet};

use denim_syntax::ast::{
    BinaryOp, EnumDecl, FnDecl, StructDecl, TypeDecl, TypeExpr, TypeKind, TypeRule, TypeRuleKind,
    Visibility,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirDistinct, HirExpr, HirExprKind, HirField, HirFn, HirMethod, HirReturnRule,
    HirRule, HirRuleKind, HirStmt, HirStmtKind, HirStructInvariant,
};
use crate::hir_walk::{HirNode, walk_block_nodes, walk_expr};
use crate::types::{DistinctId, EnumId, FnId, LocalId, StructId, Type, TypeOwner};

use super::Checker;
use super::context::{EvalState, FnContext, LocalOrigin, TypeDefInfo};
use super::std_pkgs::PkgExports;
use super::types::is_builtin_type_name;

impl<'a> Checker<'a> {
    /// Pass 1: register a `[pub] type Name = T` declaration in `type_map`.
    pub(super) fn register_type_decl<'src>(
        &mut self,
        file_idx: usize,
        decl: &'src TypeDecl,
        out: &mut Vec<(usize, &'src TypeDecl)>,
    ) {
        if self.reject_reserved_builtin_name(&decl.name, "a type", true) {
            return;
        }
        let name = &decl.name.name;
        if let Some(prev) = self.type_map.get(name) {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` is already defined as a type"),
                    decl.name.span,
                )
                .with_secondary(prev.span, "first defined here")
                .with_fix("rename or remove one of the definitions"),
            );
        } else if let Some(&sid) = self.struct_map.get(name) {
            let prev = self.struct_defs[sid.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{name}` is already defined as a struct"),
                    decl.name.span,
                )
                .with_secondary(prev, "struct defined here")
                .with_fix("choose a different name"),
            );
        } else if let Some(&eid) = self.enum_map.get(name) {
            let prev = self.enum_defs[eid.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{name}` is already defined as an enum"),
                    decl.name.span,
                )
                .with_secondary(prev, "enum defined here")
                .with_fix("choose a different name"),
            );
        } else if is_builtin_type_name(name) {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` is a built-in type and cannot be redefined"),
                    decl.name.span,
                )
                .with_fix("choose a different type name"),
            );
        } else {
            let display_name = self.format_decl_display_name(name);
            let distinct_id = if decl.is_distinct {
                let id = DistinctId(self.distinct_defs.len());
                self.distinct_names.push(display_name.clone());
                self.distinct_defs.push(HirDistinct {
                    id,
                    vis: decl.vis,
                    pkg: self.active_pkg_prefix(),
                    name: name.clone(),
                    base_ty: Type::Error,
                    repr_ty: Type::Error,
                    rule: None,
                    elem_rule: None,
                    eq_fn: None,
                    hash_fn: None,
                    is_copy: true,
                    needs_drop: false,
                    span: decl.name.span,
                });
                Some(id)
            } else {
                None
            };
            self.type_map.insert(
                name.clone(),
                TypeDefInfo {
                    display_name,
                    distinct_id,
                    base_ty: Type::Error,
                    rule: None,
                    elem_rule: None,
                    span: decl.name.span,
                },
            );
            self.record_def(decl.name.span, decl.name.span);
            out.push((file_idx, decl));
        }
    }

    /// Pass 2a.5: resolves all `type Name = [distinct] T [rule]` definitions in dependency order.
    pub(super) fn resolve_all_type_decls(
        &mut self,
        types: &[(usize, &TypeDecl)],
        file_imports: &[HashMap<String, PkgExports>],
    ) {
        let name_to_idx: HashMap<&str, usize> = types
            .iter()
            .enumerate()
            .map(|(i, (_, d))| (d.name.name.as_str(), i))
            .collect();
        let mut states = vec![EvalState::Unvisited; types.len()];
        for idx in 0..types.len() {
            if states[idx] == EvalState::Unvisited {
                self.resolve_type_decl_in_order(
                    idx,
                    types,
                    &name_to_idx,
                    file_imports,
                    &mut states,
                );
            }
        }
    }

    fn resolve_type_decl_in_order(
        &mut self,
        idx: usize,
        types: &[(usize, &TypeDecl)],
        name_to_idx: &HashMap<&str, usize>,
        file_imports: &[HashMap<String, PkgExports>],
        states: &mut [EvalState],
    ) {
        states[idx] = EvalState::Visiting;
        let (f_idx, decl) = types[idx];
        let mut deps = Vec::new();
        collect_named_type_deps(&decl.ty, &mut deps);
        let mut cyclic = false;
        for dep_name in deps {
            if let Some(&dep_idx) = name_to_idx.get(dep_name) {
                match states[dep_idx] {
                    EvalState::Visiting => {
                        cyclic = true;
                        self.errors.push(
                            SemaError::new(
                                format!("type `{}` refers to itself in a cycle", decl.name.name),
                                decl.ty.span,
                            )
                            .with_fix("break the cycle"),
                        );
                    }
                    EvalState::Unvisited => {
                        self.resolve_type_decl_in_order(
                            dep_idx,
                            types,
                            name_to_idx,
                            file_imports,
                            states,
                        );
                    }
                    EvalState::Done => {}
                }
            }
        }
        if !file_imports.is_empty() {
            self.activate_file(file_imports, f_idx);
        }
        if !cyclic {
            self.resolve_type_decl(decl);
        }
        states[idx] = EvalState::Done;
    }

    /// Pass 2a.5 helper: resolve the underlying type and optional rule of a `type Name = [distinct] T [rule]`.
    pub(super) fn resolve_type_decl(&mut self, decl: &TypeDecl) {
        let base_ty = self.resolve_type(&decl.ty);
        let mut ctx = FnContext::new(None, None, Type::Void);
        let rule = self
            .extract_value_rule(&decl.ty, &base_ty, &mut ctx, &decl.name.name)
            .map(|mut r| {
                r.text = retitle_rule_subject(&r.text, &decl.name.name);
                r
            });
        let elem_rule = self.extract_elem_rule(&decl.ty, &base_ty, &mut ctx);
        let repr_ty = self.peel_distinct(&base_ty).clone();
        if let Some(info) = self.type_map.get_mut(&decl.name.name) {
            info.base_ty = base_ty.clone();
            info.rule = rule.clone();
            info.elem_rule = elem_rule.clone();
            if let Some(did) = info.distinct_id
                && let Some(ddef) = self.distinct_defs.get_mut(did.0)
            {
                ddef.base_ty = base_ty.peel_alias().clone();
                ddef.repr_ty = repr_ty;
                ddef.rule = rule;
                ddef.elem_rule = elem_rule;
            }
        }
    }

    /// Extracts a value rule from an inline rule or a named ruled `type` alias.
    pub(super) fn extract_value_rule(
        &mut self,
        ty_expr: &TypeExpr,
        val_ty: &Type,
        ctx: &mut FnContext,
        subject_name: &str,
    ) -> Option<HirRule> {
        if val_ty.is_error() {
            return None;
        }
        match &ty_expr.kind {
            TypeKind::Ruled { rule, .. } => self.check_inline_rule(rule, val_ty, ctx, subject_name),
            TypeKind::Named(ident) => self
                .type_map
                .get(&ident.name)
                .and_then(|td| td.rule.clone()),
            TypeKind::Qualified(qt) => self
                .pkg_exports
                .get(&qt.pkg.name)
                .and_then(|ex| ex.types.get(&qt.name.name))
                .and_then(|td| td.rule.clone()),
            _ => None,
        }
    }

    /// Extracts an element rule from `[]CodeLen`, `[..]CodeLen`, `[N]CodeLen`, or `[]int in 0..=15`.
    pub(super) fn extract_elem_rule(
        &mut self,
        ty_expr: &TypeExpr,
        resolved_ty: &Type,
        ctx: &mut FnContext,
    ) -> Option<HirRule> {
        match (&ty_expr.kind, resolved_ty.peel_alias()) {
            (
                TypeKind::View { elem: elem_ast }
                | TypeKind::List { elem: elem_ast }
                | TypeKind::Array { elem: elem_ast, .. },
                Type::View(elem_ty) | Type::List(elem_ty) | Type::Array { elem: elem_ty, .. },
            ) => self.extract_value_rule(elem_ast, elem_ty, ctx, "elem"),
            (TypeKind::Named(ident), _) => self
                .type_map
                .get(&ident.name)
                .and_then(|td| td.elem_rule.clone()),
            (TypeKind::Qualified(qt), _) => self
                .pkg_exports
                .get(&qt.pkg.name)
                .and_then(|ex| ex.types.get(&qt.name.name))
                .and_then(|td| td.elem_rule.clone()),
            _ => None,
        }
    }

    /// Extracts a return rule (direct/element or inside `Result`/`Option`).
    pub(super) fn extract_return_rule(
        &mut self,
        ret_ast: &TypeExpr,
        ret_ty: &Type,
        ctx: &mut FnContext,
    ) -> Option<HirReturnRule> {
        if ret_ty.is_error() {
            return None;
        }
        if let TypeKind::Generic(g) = &ret_ast.kind {
            if g.name.name == "Result"
                && g.args.len() == 2
                && let Type::Result { ok, .. } = ret_ty.peel_alias()
            {
                return self
                    .extract_value_rule(&g.args[0], ok, ctx, "result")
                    .map(HirReturnRule::ResultOk);
            }
            if g.name.name == "Option"
                && g.args.len() == 1
                && let Type::Option(inner) = ret_ty.peel_alias()
            {
                return self
                    .extract_value_rule(&g.args[0], inner, ctx, "result")
                    .map(HirReturnRule::OptionSome);
            }
        }
        if let Some(r) = self.extract_value_rule(ret_ast, ret_ty, ctx, "result") {
            return Some(HirReturnRule::Value(r));
        }
        self.extract_elem_rule(ret_ast, ret_ty, ctx)
            .map(HirReturnRule::Elem)
    }

    fn check_inline_rule(
        &mut self,
        rule: &TypeRule,
        val_ty: &Type,
        ctx: &mut FnContext,
        subject_name: &str,
    ) -> Option<HirRule> {
        let raw_rule = self.slice(rule.span).trim();
        let text = format!("{subject_name} {raw_rule}");
        let repr = self.peel_distinct(val_ty).clone();
        if repr.is_float() {
            let ty_name = self.type_name(val_ty);
            self.errors.push(
                SemaError::new(
                    format!("floats carry no rules; `{ty_name}` cannot have `{raw_rule}`"),
                    rule.span,
                )
                .with_fix("remove the rule and check float values explicitly with `if`"),
            );
            return None;
        }
        match &rule.kind {
            TypeRuleKind::Range { lo, hi, inclusive } => {
                if !matches!(repr, Type::Int(_)) {
                    let ty_name = self.type_name(val_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("range rule `in ..` requires an integer type, got `{ty_name}`"),
                            rule.span,
                        )
                        .with_hint("use `in a..b` or `in a..=b` only on integer types"),
                    );
                    return None;
                }
                let lo_raw = self.check_expr(lo, Some(val_ty), ctx);
                let lo_hir = self.coerce_or_error(lo_raw, val_ty);
                let hi_raw = self.check_expr(hi, Some(val_ty), ctx);
                let hi_hir = self.coerce_or_error(hi_raw, val_ty);
                self.check_assert_purity(&lo_hir);
                self.check_assert_purity(&hi_hir);
                Some(HirRule {
                    kind: HirRuleKind::Range {
                        lo: Box::new(lo_hir),
                        hi: Box::new(hi_hir),
                        inclusive: *inclusive,
                    },
                    text,
                    span: rule.span,
                })
            }
            TypeRuleKind::Cmp { op, rhs } => {
                let ordered = matches!(
                    op,
                    BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq
                );
                let valid = if ordered {
                    matches!(repr, Type::Int(_))
                } else {
                    matches!(repr, Type::Int(_) | Type::Bool)
                };
                if !valid {
                    let ty_name = self.type_name(val_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("comparison rule `{raw_rule}` cannot apply to `{ty_name}`"),
                            rule.span,
                        )
                        .with_hint("type comparison rules require an integer type"),
                    );
                    return None;
                }
                let rhs_raw = self.check_expr(rhs, Some(val_ty), ctx);
                let rhs_hir = self.coerce_or_error(rhs_raw, val_ty);
                self.check_assert_purity(&rhs_hir);
                Some(HirRule {
                    kind: HirRuleKind::Cmp {
                        op: *op,
                        rhs: Box::new(rhs_hir),
                    },
                    text,
                    span: rule.span,
                })
            }
        }
    }

    /// Pass 2d helper: resolves parameter rules (each sees only earlier parameters + `self`)
    /// and the return rule (sees all parameters + `self`).
    pub(super) fn resolve_fn_signature_rules(&mut self, fid: FnId, decl: &FnDecl) {
        let sig = self.fn_sigs[fid.0].clone();
        let mut ctx = FnContext::new(sig.owner, sig.receiver, sig.return_type.clone());
        let later_param_names: Vec<String> = sig.params.iter().map(|p| p.name.clone()).collect();

        let mut param_rules: Vec<(Option<HirRule>, Option<HirRule>)> =
            Vec::with_capacity(sig.params.len());
        for (idx, (p_ast, p_sig)) in decl.params.iter().zip(&sig.params).enumerate() {
            // Check if this parameter's inline rule references any later parameter before resolving.
            let later: HashSet<&str> = later_param_names[idx + 1..]
                .iter()
                .map(String::as_str)
                .collect();
            let err_before = self.errors.len();
            let rule = self.extract_value_rule(&p_ast.ty, &p_sig.ty, &mut ctx, &p_sig.name);
            let elem_rule = self.extract_elem_rule(&p_ast.ty, &p_sig.ty, &mut ctx);
            for err in &mut self.errors[err_before..] {
                if let Some(bad) = later
                    .iter()
                    .find(|&&n| err.message.contains(&format!("`{n}`")))
                {
                    err.message = format!(
                        "rule on parameter `{}` can only reference earlier parameters, not `{bad}`",
                        p_sig.name
                    );
                    err.hint = Some(
                        "reorder parameters so the referenced parameter comes first".to_string(),
                    );
                }
            }
            param_rules.push((rule, elem_rule));
            let _ = ctx.declare_with_mode(
                p_sig.name.clone(),
                p_sig.mutable,
                p_sig.mode,
                p_sig.ty.clone(),
                p_sig.span,
                LocalOrigin::Param,
            );
        }

        let return_rule = decl
            .return_type
            .as_ref()
            .and_then(|rt| self.extract_return_rule(rt, &sig.return_type, &mut ctx));

        for (p_sig, (rule, elem_rule)) in self.fn_sigs[fid.0].params.iter_mut().zip(param_rules) {
            p_sig.rule = rule;
            p_sig.elem_rule = elem_rule;
        }
        self.fn_sigs[fid.0].return_rule = return_rule;
    }

    /// Pass 2g: type-checks struct field rules and `assert(...)` / `test assert(...)` invariants.
    pub(super) fn resolve_struct_contracts(&mut self, sid: StructId, decl: &StructDecl) {
        let tps = self.struct_defs[sid.0].type_params.clone();
        if !tps.is_empty() {
            self.push_type_params(&tps);
        }
        let mut ctx = FnContext::new(Some(TypeOwner::Struct(sid)), None, Type::Void);
        ctx.struct_field_scope = Some(sid);

        let field_count = self.struct_defs[sid.0].fields.len();
        let mut extra_read_only: HashSet<usize> = HashSet::new();
        let mut any_rule = false;

        for f_idx in 0..field_count {
            let f_name = self.struct_defs[sid.0].fields[f_idx].name.clone();
            let f_ty = self.struct_defs[sid.0].fields[f_idx].ty.clone();
            let Some(ast_field) = decl.fields.iter().find(|f| f.name.name == f_name) else {
                continue;
            };
            let rule = self.extract_value_rule(&ast_field.ty, &f_ty, &mut ctx, &f_name);
            let elem_rule = self.extract_elem_rule(&ast_field.ty, &f_ty, &mut ctx);
            let mut deps = Vec::new();
            if let Some(ref r) = rule {
                any_rule = true;
                extra_read_only.insert(f_idx);
                collect_rule_self_fields(r, sid, &mut deps);
                for &d in &deps {
                    extra_read_only.insert(d);
                }
            }
            if elem_rule.is_some() {
                any_rule = true;
                extra_read_only.insert(f_idx);
            }
            let fdef = &mut self.struct_defs[sid.0].fields[f_idx];
            fdef.rule = rule;
            fdef.elem_rule = elem_rule;
            fdef.rule_deps = deps;
        }

        let mut invariants = Vec::with_capacity(decl.rules.len());
        for srule in &decl.rules {
            let cond = self.check_expr(&srule.cond, Some(&Type::Bool), &mut ctx);
            if !cond.ty.is_error() && cond.ty != Type::Bool {
                let got = self.type_name(&cond.ty);
                self.errors.push(
                    SemaError::new(
                        format!("struct `assert` condition must be `bool`, got `{got}`"),
                        cond.span,
                    )
                    .with_hint("write a boolean condition inside `assert(...)`"),
                );
                continue;
            }
            self.check_assert_purity(&cond);
            let mut refs = Vec::new();
            collect_expr_self_fields(&cond, sid, &mut refs);
            for &r in &refs {
                extra_read_only.insert(r);
            }
            any_rule = true;
            invariants.push(HirStructInvariant {
                is_test: srule.is_test,
                cond,
                referenced_fields: refs,
                walks_list: false,
                text: self.slice(srule.cond.span).trim().to_string(),
                span: srule.span,
            });
        }

        let sdef = &mut self.struct_defs[sid.0];
        sdef.invariants = invariants;
        if any_rule {
            sdef.has_rules = true;
        }
        for idx in extra_read_only {
            if let Some(f) = sdef.fields.get_mut(idx) {
                f.read_only_outside = true;
            }
        }
        if !tps.is_empty() {
            self.pop_type_params();
        }
    }

    /// Pass 2g: type-checks value rules on enum variant payload fields (e.g. `Code(code: int in 0..=255)`).
    pub(super) fn resolve_enum_contracts(&mut self, eid: EnumId, decl: &EnumDecl) {
        let tps = self.enum_defs[eid.0].type_params.clone();
        if !tps.is_empty() {
            self.push_type_params(&tps);
        }
        let mut ctx = FnContext::new(None, None, Type::Void);
        let variant_count = self.enum_defs[eid.0].variants.len();
        for v_idx in 0..variant_count {
            let v_name = self.enum_defs[eid.0].variants[v_idx].name.clone();
            let Some(ast_variant) = decl.variants.iter().find(|v| v.name.name == v_name) else {
                continue;
            };
            let field_count = self.enum_defs[eid.0].variants[v_idx].fields.len();
            for f_idx in 0..field_count {
                let f_name = self.enum_defs[eid.0].variants[v_idx].fields[f_idx]
                    .name
                    .clone();
                let f_ty = self.enum_defs[eid.0].variants[v_idx].fields[f_idx]
                    .ty
                    .clone();
                let Some(ast_field) = ast_variant.fields.iter().find(|f| f.name.name == f_name)
                else {
                    continue;
                };
                let rule = self.extract_value_rule(&ast_field.ty, &f_ty, &mut ctx, &f_name);
                self.enum_defs[eid.0].variants[v_idx].fields[f_idx].rule = rule;
            }
        }
        if !tps.is_empty() {
            self.pop_type_params();
        }
    }

    /// Pass 4 helper: marks looping functions and struct invariants whose condition transitively
    /// calls a looping function so runtime build counts report `(N walk a list)`.
    pub(super) fn compute_struct_invariant_walks_list(&mut self, functions: &mut [HirFn]) {
        let mut has_loop: HashSet<FnId> = HashSet::new();
        let mut call_graph: HashMap<FnId, Vec<FnId>> = HashMap::new();
        for f in functions.iter() {
            let mut direct_loop = false;
            let mut callees = Vec::new();
            collect_loops_and_calls(&f.body, &mut direct_loop, &mut callees);
            if direct_loop {
                has_loop.insert(f.id);
            }
            call_graph.insert(f.id, callees);
        }
        loop {
            let mut changed = false;
            for (&fid, callees) in &call_graph {
                if !has_loop.contains(&fid) && callees.iter().any(|c| has_loop.contains(c)) {
                    has_loop.insert(fid);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for f in functions.iter_mut() {
            f.has_loop = has_loop.contains(&f.id);
        }
        for s in &mut self.struct_defs {
            for inv in &mut s.invariants {
                let mut walks = false;
                walk_expr(&inv.cond, &mut |e| match &e.kind {
                    HirExprKind::Call { callee, .. } if has_loop.contains(callee) => {
                        walks = true;
                    }
                    HirExprKind::MethodCall {
                        method: HirMethod::User(fid),
                        ..
                    } if has_loop.contains(fid) => {
                        walks = true;
                    }
                    _ => {}
                });
                inv.walks_list = walks;
            }
        }
    }

    /// Splits "the top" of a function: the exact leading contiguous run of
    /// non-test `assert(...)`, `defer assert(...)`, and ghost local declarations.
    /// Emits a `hint` if a `pub fn` places a plain `assert` right after the top.
    pub(super) fn analyze_fn_top_contracts(
        &mut self,
        vis: Visibility,
        body: &HirBlock,
        ctx: &FnContext,
    ) -> usize {
        let ghosts = find_ghost_locals(body, ctx.locals.len());
        let mut top_end = 0usize;
        for stmt in &body.stmts {
            let is_top = match &stmt.kind {
                HirStmtKind::Assert { is_test: false, .. } => true,
                HirStmtKind::Defer(blk) => {
                    !blk.stmts.is_empty()
                        && blk
                            .stmts
                            .iter()
                            .all(|s| matches!(s.kind, HirStmtKind::Assert { is_test: false, .. }))
                }
                HirStmtKind::LocalDecl { local, .. } => ghosts.contains(local),
                _ => false,
            };
            if is_top {
                top_end += 1;
            } else {
                break;
            }
        }
        // An `assert` right below the top in a `pub fn` emits a `hint`,
        // only when it names nothing but parameters and top ghosts.
        if vis == Visibility::Pub
            && top_end + 1 < body.stmts.len()
            && let HirStmtKind::Assert {
                is_test: false,
                cond,
                ..
            } = &body.stmts[top_end + 1].kind
        {
            let mut non_top_locals = HashSet::new();
            let prev_block = HirBlock {
                stmts: vec![body.stmts[top_end].clone()],
                span: body.stmts[top_end].span,
            };
            walk_block_nodes(&prev_block, &mut |node| {
                if let HirNode::Stmt(s) = node
                    && let HirStmtKind::LocalDecl { local, .. } = s.kind
                {
                    non_top_locals.insert(local);
                }
            });
            let mut uses_non_top = false;
            walk_expr(cond, &mut |e| {
                if let HirExprKind::Local(lid) = e.kind
                    && non_top_locals.contains(&lid)
                {
                    uses_non_top = true;
                }
            });
            if !uses_non_top {
                self.hints.push(
                    SemaError::hint(
                        "this `assert` is below the top of the `pub fn`, so callers will not check it",
                        body.stmts[top_end + 1].span,
                    )
                    .with_hint("move it to the top of the function to make it a caller requirement"),
                );
            }
        }
        top_end
    }

    pub(super) fn lookup_alias_type_def(&self, alias_name: &str) -> Option<&TypeDefInfo> {
        if let Some(td) = self.type_map.get(alias_name) {
            return Some(td);
        }
        if let Some((pkg, name)) = alias_name.split_once('.') {
            if let Some(td) = self.pkg_exports.get(pkg).and_then(|ex| ex.types.get(name)) {
                return Some(td);
            }
            if let Some(td) = self
                .compiled_pkg_exports
                .get(pkg)
                .and_then(|ex| ex.types.get(name))
            {
                return Some(td);
            }
        }
        None
    }

    pub(super) fn scalar_type_rule(&self, ty: &Type) -> Option<HirRule> {
        match ty {
            Type::Alias { name, target } => self
                .lookup_alias_type_def(name)
                .and_then(|td| td.rule.clone())
                .or_else(|| self.scalar_type_rule(target)),
            Type::Distinct(did) => self
                .distinct_defs
                .get(did.0)
                .and_then(|d| d.rule.clone().or_else(|| self.scalar_type_rule(&d.base_ty))),
            _ => None,
        }
    }

    pub(super) fn collection_type_elem_rule(&self, ty: &Type) -> Option<HirRule> {
        match ty {
            Type::Alias { name, target } => self
                .lookup_alias_type_def(name)
                .and_then(|td| td.elem_rule.clone())
                .or_else(|| self.collection_type_elem_rule(target)),
            Type::Distinct(did) => self.distinct_defs.get(did.0).and_then(|d| {
                d.elem_rule
                    .clone()
                    .or_else(|| self.collection_type_elem_rule(&d.base_ty))
            }),
            Type::View(elem) | Type::List(elem) | Type::Array { elem, .. } => {
                self.scalar_type_rule(elem)
            }
            _ => None,
        }
    }

    pub(super) fn view_or_opt_type_elem_rule(&self, ty: &Type) -> Option<HirRule> {
        if let Some(r) = self.collection_type_elem_rule(ty) {
            return Some(r);
        }
        match self.peel_distinct(ty) {
            Type::Option(inner) => self.collection_type_elem_rule(inner),
            _ => None,
        }
    }

    pub(super) fn is_collection_type(&self, ty: &Type) -> bool {
        matches!(
            self.peel_distinct(ty),
            Type::Array { .. } | Type::List(_) | Type::View(_)
        )
    }

    pub(super) fn infer_expr_elem_rule_info(
        &self,
        expr: &HirExpr,
        ctx: &FnContext,
    ) -> Option<(HirRule, bool)> {
        let direct = match &expr.kind {
            HirExprKind::ListZero { elem_rule, .. } | HirExprKind::ArrayZero { elem_rule, .. } => {
                elem_rule.as_deref().cloned().map(|r| (r, false))
            }
            HirExprKind::Local(lid) => ctx.locals.get(lid.0).and_then(|l| {
                let inferred = ctx
                    .local_elem_rule_inferred
                    .get(lid.0)
                    .copied()
                    .unwrap_or(false);
                l.elem_rule.clone().map(|r| (r, inferred))
            }),
            HirExprKind::Const(cid) => self
                .const_infos
                .get(cid.0)
                .and_then(|c| c.elem_rule.clone().map(|r| (r, c.elem_rule_inferred))),
            HirExprKind::Field {
                object,
                field: HirField::StructField(field_idx),
            } => {
                if let Type::Struct(struct_id) = object.ty.peel_alias() {
                    self.struct_defs
                        .get(struct_id.0)
                        .and_then(|s| s.fields.get(*field_idx))
                        .and_then(|f| {
                            f.elem_rule
                                .clone()
                                .or_else(|| self.collection_type_elem_rule(&f.ty))
                        })
                        .map(|r| (r, false))
                } else {
                    None
                }
            }
            HirExprKind::Call { callee, .. } => match self
                .fn_sigs
                .get(callee.0)
                .and_then(|s| s.return_rule.as_ref())
            {
                Some(HirReturnRule::Elem(r)) => Some((r.clone(), false)),
                _ => None,
            },
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::OptionSome(inner)
            | HirExprKind::Slice { object: inner, .. } => {
                self.infer_expr_elem_rule_info(inner, ctx)
            }
            HirExprKind::BindElse {
                expr: inner,
                fallback,
            } => match fallback.as_ref() {
                crate::hir::HirOrFallback::Block { .. } => {
                    self.infer_expr_elem_rule_info(inner, ctx)
                }
                crate::hir::HirOrFallback::Default(def) => {
                    match (
                        self.infer_expr_elem_rule_info(inner, ctx),
                        self.infer_expr_elem_rule_info(def, ctx),
                    ) {
                        (Some((r1, c1)), Some((r2, c2))) if hir_rules_same(&r1, &r2) => {
                            Some((r1, c1 || c2))
                        }
                        _ => None,
                    }
                }
            },
            _ => None,
        };
        direct.or_else(|| {
            self.view_or_opt_type_elem_rule(&expr.ty)
                .map(|r| (r, false))
        })
    }

    /// Infers the element rule carried by a collection expression (for `[..]CodeLen`, `[]CodeLen`, etc.).
    pub(super) fn infer_expr_elem_rule(&self, expr: &HirExpr, ctx: &FnContext) -> Option<HirRule> {
        self.infer_expr_elem_rule_info(expr, ctx).map(|(r, _)| r)
    }

    pub(super) fn binding_elem_rule_from_init(
        &self,
        init: &HirExpr,
        binding_ty: &Type,
        is_mut: bool,
        ctx: &FnContext,
    ) -> (Option<HirRule>, bool) {
        if !self.is_collection_type(binding_ty) {
            return (None, false);
        }
        if let Some((rule, from_const)) = self.infer_expr_elem_rule_info(init, ctx) {
            if is_mut && from_const {
                return (self.collection_type_elem_rule(binding_ty), false);
            }
            return (Some(rule), from_const);
        }
        (self.collection_type_elem_rule(binding_ty), false)
    }
}

pub(super) fn hir_rules_same(a: &HirRule, b: &HirRule) -> bool {
    match (&a.kind, &b.kind) {
        (
            HirRuleKind::Range {
                lo: l1,
                hi: h1,
                inclusive: inc1,
            },
            HirRuleKind::Range {
                lo: l2,
                hi: h2,
                inclusive: inc2,
            },
        ) => inc1 == inc2 && hir_rule_exprs_same(l1, l2) && hir_rule_exprs_same(h1, h2),
        (HirRuleKind::Cmp { op: op1, rhs: r1 }, HirRuleKind::Cmp { op: op2, rhs: r2 }) => {
            op1 == op2 && hir_rule_exprs_same(r1, r2)
        }
        _ => false,
    }
}

fn hir_rule_exprs_same(a: &HirExpr, b: &HirExpr) -> bool {
    match (&a.kind, &b.kind) {
        (HirExprKind::IntLit(x), HirExprKind::IntLit(y)) => x == y,
        (HirExprKind::BoolLit(x), HirExprKind::BoolLit(y)) => x == y,
        (HirExprKind::Local(x), HirExprKind::Local(y)) => x == y,
        (HirExprKind::Const(x), HirExprKind::Const(y)) => x == y,
        (HirExprKind::SelfRef, HirExprKind::SelfRef) => true,
        (HirExprKind::Widen { expr: inner, .. }, _) => hir_rule_exprs_same(inner, b),
        (_, HirExprKind::Widen { expr: inner, .. }) => hir_rule_exprs_same(a, inner),
        (HirExprKind::Unary { op: op1, expr: e1 }, HirExprKind::Unary { op: op2, expr: e2 }) => {
            op1 == op2 && hir_rule_exprs_same(e1, e2)
        }
        (
            HirExprKind::Binary {
                op: op1,
                lhs: l1,
                rhs: r1,
            },
            HirExprKind::Binary {
                op: op2,
                lhs: l2,
                rhs: r2,
            },
        ) => op1 == op2 && hir_rule_exprs_same(l1, l2) && hir_rule_exprs_same(r1, r2),
        (
            HirExprKind::Field {
                object: o1,
                field: f1,
            },
            HirExprKind::Field {
                object: o2,
                field: f2,
            },
        ) => f1 == f2 && hir_rule_exprs_same(o1, o2),
        _ => a == b,
    }
}

fn retitle_rule_subject(text: &str, new_name: &str) -> String {
    if let Some((_, rest)) = text.split_once(' ') {
        return format!("{new_name} {rest}");
    }
    text.to_string()
}

fn collect_rule_self_fields(rule: &HirRule, sid: StructId, out: &mut Vec<usize>) {
    match &rule.kind {
        HirRuleKind::Range { lo, hi, .. } => {
            collect_expr_self_fields(lo, sid, out);
            collect_expr_self_fields(hi, sid, out);
        }
        HirRuleKind::Cmp { rhs, .. } => collect_expr_self_fields(rhs, sid, out),
    }
}

fn collect_expr_self_fields(expr: &HirExpr, sid: StructId, out: &mut Vec<usize>) {
    walk_expr(expr, &mut |e| {
        if let HirExprKind::Field {
            object,
            field: HirField::StructField(field_idx),
        } = &e.kind
            && object.ty == Type::Struct(sid)
            && matches!(object.kind, HirExprKind::SelfRef)
            && !out.contains(field_idx)
        {
            out.push(*field_idx);
        }
    });
}

fn collect_loops_and_calls(block: &HirBlock, has_loop: &mut bool, callees: &mut Vec<FnId>) {
    for stmt in &block.stmts {
        collect_stmt_loops_and_calls(stmt, has_loop, callees);
    }
}

fn collect_stmt_loops_and_calls(stmt: &HirStmt, has_loop: &mut bool, callees: &mut Vec<FnId>) {
    match &stmt.kind {
        HirStmtKind::For { body, .. } => {
            *has_loop = true;
            collect_loops_and_calls(body, has_loop, callees);
        }
        HirStmtKind::If {
            branches,
            else_block,
        } => {
            for b in branches {
                collect_expr_calls(&b.cond, callees);
                collect_loops_and_calls(&b.body, has_loop, callees);
            }
            if let Some(eb) = else_block {
                collect_loops_and_calls(eb, has_loop, callees);
            }
        }
        HirStmtKind::Switch(sw) => {
            collect_expr_calls(&sw.scrutinee, callees);
            for c in &sw.cases {
                collect_loops_and_calls(&c.body, has_loop, callees);
                if let Some(v) = &c.value {
                    collect_expr_calls(v, callees);
                }
            }
        }
        HirStmtKind::Defer(b) => collect_loops_and_calls(b, has_loop, callees),
        HirStmtKind::With { value, body, .. } | HirStmtKind::WithContext { value, body, .. } => {
            collect_expr_calls(value, callees);
            collect_loops_and_calls(body, has_loop, callees);
        }
        HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Expr(value) => {
            collect_expr_calls(value, callees);
        }
        HirStmtKind::Assign { target, value, .. } => {
            collect_expr_calls(target, callees);
            collect_expr_calls(value, callees);
        }
        HirStmtKind::Assert { cond, .. } => collect_expr_calls(cond, callees),
        HirStmtKind::Return(Some(e)) => collect_expr_calls(e, callees),
        HirStmtKind::Return(None)
        | HirStmtKind::DeclareLater { .. }
        | HirStmtKind::Break
        | HirStmtKind::Continue => {}
    }
}

fn collect_expr_calls(expr: &HirExpr, callees: &mut Vec<FnId>) {
    walk_expr(expr, &mut |e| match &e.kind {
        HirExprKind::Call { callee, .. } => callees.push(*callee),
        HirExprKind::MethodCall {
            method: HirMethod::User(fid),
            ..
        } => callees.push(*fid),
        _ => {}
    });
}

fn find_ghost_locals(body: &HirBlock, local_count: usize) -> HashSet<LocalId> {
    let mut non_assert_reads: HashSet<LocalId> = HashSet::new();
    let mut assert_reads: HashSet<LocalId> = HashSet::new();
    let mut decl_inits: HashMap<LocalId, &HirExpr> = HashMap::new();
    collect_ghost_reads_block(
        body,
        false,
        &mut non_assert_reads,
        &mut assert_reads,
        &mut decl_inits,
    );
    // Propagate non-assert reads backward through local initializers.
    loop {
        let mut changed = false;
        for (&lid, init) in &decl_inits {
            if non_assert_reads.contains(&lid) {
                walk_expr(init, &mut |e| {
                    if let HirExprKind::Local(src) = e.kind
                        && non_assert_reads.insert(src)
                    {
                        changed = true;
                    }
                });
            }
        }
        if !changed {
            break;
        }
    }
    let mut ghosts = HashSet::new();
    for idx in 0..local_count {
        let lid = LocalId(idx);
        if decl_inits.contains_key(&lid)
            && assert_reads.contains(&lid)
            && !non_assert_reads.contains(&lid)
        {
            ghosts.insert(lid);
        }
    }
    ghosts
}

fn collect_ghost_reads_block<'a>(
    block: &'a HirBlock,
    in_assert: bool,
    non_assert: &mut HashSet<LocalId>,
    in_assert_reads: &mut HashSet<LocalId>,
    decl_inits: &mut HashMap<LocalId, &'a HirExpr>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                decl_inits.insert(*local, value);
                if in_assert {
                    collect_local_reads(value, in_assert_reads);
                }
            }
            HirStmtKind::Assert { cond, .. } => collect_local_reads(cond, in_assert_reads),
            HirStmtKind::Defer(b) => {
                let all_asserts = !b.stmts.is_empty()
                    && b.stmts
                        .iter()
                        .all(|s| matches!(s.kind, HirStmtKind::Assert { .. }));
                collect_ghost_reads_block(
                    b,
                    in_assert || all_asserts,
                    non_assert,
                    in_assert_reads,
                    decl_inits,
                );
            }
            HirStmtKind::Assign { target, value, .. } => {
                collect_local_reads(target, non_assert);
                collect_local_reads(value, non_assert);
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    collect_local_reads(&b.cond, non_assert);
                    collect_ghost_reads_block(
                        &b.body,
                        in_assert,
                        non_assert,
                        in_assert_reads,
                        decl_inits,
                    );
                }
                if let Some(eb) = else_block {
                    collect_ghost_reads_block(
                        eb,
                        in_assert,
                        non_assert,
                        in_assert_reads,
                        decl_inits,
                    );
                }
            }
            HirStmtKind::For { body, .. } => {
                collect_ghost_reads_block(body, in_assert, non_assert, in_assert_reads, decl_inits);
            }
            HirStmtKind::Switch(sw) => {
                collect_local_reads(&sw.scrutinee, non_assert);
                for c in &sw.cases {
                    collect_ghost_reads_block(
                        &c.body,
                        in_assert,
                        non_assert,
                        in_assert_reads,
                        decl_inits,
                    );
                    if let Some(v) = &c.value {
                        collect_local_reads(v, non_assert);
                    }
                }
            }
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => {
                collect_local_reads(value, non_assert);
                collect_ghost_reads_block(body, in_assert, non_assert, in_assert_reads, decl_inits);
            }
            HirStmtKind::Return(Some(e)) | HirStmtKind::Expr(e) => {
                collect_local_reads(e, non_assert);
            }
            HirStmtKind::Return(None)
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => {}
        }
    }
}

fn collect_local_reads(expr: &HirExpr, out: &mut HashSet<LocalId>) {
    walk_expr(expr, &mut |e| {
        if let HirExprKind::Local(lid) = e.kind {
            out.insert(lid);
        }
    });
}

fn collect_named_type_deps<'a>(ty: &'a TypeExpr, out: &mut Vec<&'a str>) {
    match &ty.kind {
        TypeKind::Named(ident) => out.push(ident.name.as_str()),
        TypeKind::Qualified(_) => {}
        TypeKind::Generic(g) => {
            for arg in &g.args {
                collect_named_type_deps(arg, out);
            }
        }
        TypeKind::Array { elem, .. } | TypeKind::View { elem } | TypeKind::List { elem } => {
            collect_named_type_deps(elem, out)
        }
        TypeKind::Ref { inner } | TypeKind::Weak { inner } => {
            collect_named_type_deps(inner, out);
        }
        TypeKind::Fn(ft) => {
            for p in &ft.params {
                collect_named_type_deps(&p.ty, out);
            }
            if let Some(ret) = &ft.return_type {
                collect_named_type_deps(ret, out);
            }
        }
        TypeKind::Ruled { base, .. } => collect_named_type_deps(base, out),
    }
}
