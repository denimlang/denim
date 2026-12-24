//! Non-blocking hints for unused private items within a package.

use std::collections::HashSet;

use denim_syntax::ast::{FnDecl, Visibility};

use crate::diagnostic::SemaError;
use crate::hir::{HirConst, HirExpr, HirExprKind, HirFn, HirGlobal, HirMethod, HirPattern};
use crate::hir_walk::{HirNode, collect_ast_item_ref_idents, walk_block_nodes, walk_expr_nodes};
use crate::types::{ConstId, DistinctId, EnumId, FnId, GlobalId, StructId, Type, TypeOwner};

use super::Checker;
use super::decls::CollectedDecls;
use super::packages::PackageInput;

#[derive(Default)]
struct UsedItems {
    fns: HashSet<FnId>,
    consts: HashSet<ConstId>,
    globals: HashSet<GlobalId>,
    structs: HashSet<StructId>,
    enums: HashSet<EnumId>,
    distincts: HashSet<DistinctId>,
    type_names: HashSet<String>,
    ast_idents: HashSet<String>,
}

impl UsedItems {
    fn record_type(&mut self, ty: &Type) {
        match ty {
            Type::Struct(sid) => {
                self.structs.insert(*sid);
            }
            Type::Enum(eid) => {
                self.enums.insert(*eid);
            }
            Type::Distinct(did) => {
                self.distincts.insert(*did);
            }
            Type::Alias { name, target } => {
                self.type_names.insert(name.clone());
                self.record_type(target);
            }
            Type::Array { elem, .. }
            | Type::View(elem)
            | Type::List(elem)
            | Type::Option(elem)
            | Type::Ref(elem)
            | Type::Weak(elem)
            | Type::Ptr(elem)
            | Type::MutPtr(elem)
            | Type::RawPtr(elem)
            | Type::RawMutPtr(elem)
            | Type::Atomic(elem)
            | Type::Lock(elem) => self.record_type(elem),
            Type::Result { ok, err } => {
                self.record_type(ok);
                self.record_type(err);
            }
            Type::Fn { params, ret, .. } => {
                for p in params {
                    self.record_type(&p.ty);
                }
                self.record_type(ret);
            }
            Type::Int(_)
            | Type::Float(_)
            | Type::Bool
            | Type::String
            | Type::Void
            | Type::Never
            | Type::Cap(_)
            | Type::TypeParam { .. }
            | Type::Error => {}
        }
    }

    fn record_pattern(&mut self, pat: &HirPattern) {
        match pat {
            HirPattern::EnumVariant { enum_id, args, .. } => {
                self.enums.insert(*enum_id);
                for a in args {
                    self.record_pattern(a);
                }
            }
            HirPattern::OptionSome(inner) | HirPattern::ResultErr(inner) => {
                self.record_pattern(inner);
            }
            HirPattern::ResultOk(Some(inner)) => self.record_pattern(inner),
            HirPattern::Wildcard
            | HirPattern::Binding(_)
            | HirPattern::BoolLit(_)
            | HirPattern::IntRange { .. }
            | HirPattern::StringLit(_)
            | HirPattern::OptionNone
            | HirPattern::ResultOk(None) => {}
        }
    }

    fn record_expr(
        &mut self,
        expr: &HirExpr,
        current_fn: Option<FnId>,
        self_owner: Option<TypeOwner>,
    ) {
        walk_expr_nodes(expr, &mut |node| {
            self.record_hir_node(node, current_fn, self_owner)
        });
    }

    fn record_hir_node(
        &mut self,
        node: HirNode<'_>,
        current_fn: Option<FnId>,
        self_owner: Option<TypeOwner>,
    ) {
        match node {
            HirNode::Stmt(stmt) => match &stmt.kind {
                crate::hir::HirStmtKind::Switch(sw) => {
                    for c in &sw.cases {
                        for p in &c.patterns {
                            self.record_pattern(p);
                        }
                    }
                }
                crate::hir::HirStmtKind::For {
                    kind:
                        crate::hir::HirForKind::ForCursor {
                            start_fn, next_fn, ..
                        },
                    ..
                } => {
                    if current_fn != Some(*start_fn) {
                        self.fns.insert(*start_fn);
                    }
                    if current_fn != Some(*next_fn) {
                        self.fns.insert(*next_fn);
                    }
                }
                _ => {}
            },
            HirNode::Expr(expr) => {
                if !is_self_owner_type(&expr.ty, self_owner) {
                    self.record_type(&expr.ty);
                }
                match &expr.kind {
                    HirExprKind::Call { callee, .. }
                    | HirExprKind::GenericCall { callee, .. }
                    | HirExprKind::FnRef(callee) => {
                        if current_fn != Some(*callee) {
                            self.fns.insert(*callee);
                        }
                    }
                    HirExprKind::MethodCall {
                        method:
                            HirMethod::User(fid)
                            | HirMethod::UserGeneric { fn_id: fid, .. }
                            | HirMethod::ConceptDispatched(fid),
                        ..
                    } => {
                        if current_fn != Some(*fid) {
                            self.fns.insert(*fid);
                        }
                    }
                    HirExprKind::Const(cid) => {
                        self.consts.insert(*cid);
                    }
                    HirExprKind::Global(gid) => {
                        self.globals.insert(*gid);
                    }
                    HirExprKind::StructLit { struct_id, .. } => {
                        self.structs.insert(*struct_id);
                    }
                    HirExprKind::EnumVariant { enum_id, .. } => {
                        self.enums.insert(*enum_id);
                    }
                    HirExprKind::SizeOf(ty)
                    | HirExprKind::AlignOf(ty)
                    | HirExprKind::PtrCast { to: ty, .. } => {
                        self.record_type(ty);
                    }
                    HirExprKind::Switch(sw) => {
                        for c in &sw.cases {
                            for p in &c.patterns {
                                self.record_pattern(p);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn is_self_owner_type(ty: &Type, owner: Option<TypeOwner>) -> bool {
    match (ty, owner) {
        (Type::Struct(a), Some(TypeOwner::Struct(b))) => *a == b,
        (Type::Enum(a), Some(TypeOwner::Enum(b))) => *a == b,
        (Type::Distinct(a), Some(TypeOwner::Distinct(b))) => *a == b,
        _ => false,
    }
}

fn package_has_entry_point(
    pkg: &PackageInput,
    decls: &CollectedDecls<'_>,
    methods: &[(usize, FnId, &FnDecl)],
) -> bool {
    if pkg.name.is_some() {
        return true;
    }
    if decls
        .free_fns
        .iter()
        .any(|(_, _, d)| d.name.name == "main" || d.vis == Visibility::Pub)
        || methods.iter().any(|(_, _, d)| d.vis == Visibility::Pub)
        || decls
            .structs
            .iter()
            .any(|(_, _, d)| d.vis == Visibility::Pub)
        || decls.enums.iter().any(|(_, _, d)| d.vis == Visibility::Pub)
        || decls.types.iter().any(|(_, d)| d.vis == Visibility::Pub)
        || decls
            .consts
            .iter()
            .any(|(_, _, d)| d.vis == Visibility::Pub)
        || decls
            .globals
            .iter()
            .any(|(_, _, d)| d.vis == Visibility::Pub)
    {
        return true;
    }
    pkg.files.iter().any(|f| {
        f.items
            .iter()
            .any(|it| matches!(it, denim_syntax::ast::Item::Test(_)))
    })
}

impl<'a> Checker<'a> {
    /// Emits non-blocking hints for private items declared in `pkg` that are never referenced.
    fn mark_instantiated_templates_used(&self, used: &mut UsedItems) {
        let tmpl_structs: Vec<StructId> = used
            .structs
            .iter()
            .filter_map(|sid| {
                self.struct_defs[sid.0]
                    .template
                    .as_ref()
                    .map(|(tid, _)| *tid)
            })
            .collect();
        used.structs.extend(tmpl_structs);
        let tmpl_enums: Vec<EnumId> = used
            .enums
            .iter()
            .filter_map(|eid| self.enum_defs[eid.0].template.as_ref().map(|(tid, _)| *tid))
            .collect();
        used.enums.extend(tmpl_enums);
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn report_unused_private_items(
        &mut self,
        pkg: &PackageInput,
        is_test_build: bool,
        decls: &CollectedDecls<'_>,
        methods: &[(usize, FnId, &FnDecl)],
        pkg_fns: &[HirFn],
        pkg_consts: &[HirConst],
        pkg_globals: &[HirGlobal],
    ) {
        if self.checking_std_pkg.is_some() || !package_has_entry_point(pkg, decls, methods) {
            return;
        }
        let mut used = UsedItems::default();
        used.fns.extend(self.concept_used_fns.iter().copied());
        collect_ast_item_ref_idents(&pkg.files, !is_test_build, &mut used.ast_idents);

        for f in pkg_fns {
            let self_owner = f.owner;
            for p in &f.params {
                if !is_self_owner_type(&p.ty, self_owner) {
                    used.record_type(&p.ty);
                }
            }
            if !is_self_owner_type(&f.return_type, self_owner) {
                used.record_type(&f.return_type);
            }
            for loc in &f.locals {
                if !is_self_owner_type(&loc.ty, self_owner) {
                    used.record_type(&loc.ty);
                }
            }
            walk_block_nodes(&f.body, &mut |node| {
                used.record_hir_node(node, Some(f.id), self_owner);
            });
        }
        for c in pkg_consts {
            used.record_type(&c.ty);
            used.record_expr(&c.value, None, None);
        }
        for g in pkg_globals {
            used.record_type(&g.ty);
            used.record_expr(&g.value, None, None);
        }
        for &(_, sid, _) in &decls.structs {
            let fields: Vec<Type> = self.struct_defs[sid.0]
                .fields
                .iter()
                .map(|f| f.ty.clone())
                .collect();
            for ty in &fields {
                if !is_self_owner_type(ty, Some(TypeOwner::Struct(sid))) {
                    used.record_type(ty);
                }
            }
            let invs: Vec<HirExpr> = self.struct_defs[sid.0]
                .invariants
                .iter()
                .map(|i| i.cond.clone())
                .collect();
            for inv in &invs {
                used.record_expr(inv, None, Some(TypeOwner::Struct(sid)));
            }
        }
        self.mark_instantiated_templates_used(&mut used);
        for &(_, eid, _) in &decls.enums {
            let fields: Vec<Type> = self.enum_defs[eid.0]
                .variants
                .iter()
                .flat_map(|v| v.fields.iter().map(|f| f.ty.clone()))
                .collect();
            for ty in &fields {
                if !is_self_owner_type(ty, Some(TypeOwner::Enum(eid))) {
                    used.record_type(ty);
                }
            }
        }
        for &(_, fid, _) in methods {
            if (self.is_eq_fn_sig(&self.fn_sigs[fid.0])
                || self.is_hash_fn_sig(&self.fn_sigs[fid.0])
                || self.is_drop_or_clone_fn_sig(&self.fn_sigs[fid.0]))
                && let Some(owner) = self.fn_sigs[fid.0].owner
            {
                let owner_used = match owner {
                    TypeOwner::Struct(sid) => {
                        used.structs.contains(&sid)
                            || self.struct_defs[sid.0].vis == Visibility::Pub
                    }
                    TypeOwner::Enum(eid) => {
                        used.enums.contains(&eid) || self.enum_defs[eid.0].vis == Visibility::Pub
                    }
                    TypeOwner::Distinct(did) => {
                        used.distincts.contains(&did)
                            || self.distinct_defs[did.0].vis == Visibility::Pub
                    }
                    _ => false,
                };
                if owner_used {
                    used.fns.insert(fid);
                }
            }
            if used.fns.contains(&fid)
                && let Some(owner) = self.fn_sigs[fid.0].owner
            {
                match owner {
                    TypeOwner::Struct(sid) => {
                        used.structs.insert(sid);
                    }
                    TypeOwner::Enum(eid) => {
                        used.enums.insert(eid);
                    }
                    TypeOwner::Distinct(did) => {
                        used.distincts.insert(did);
                    }
                    TypeOwner::BuiltinString
                    | TypeOwner::BuiltinAlloc
                    | TypeOwner::BuiltinBytes
                    | TypeOwner::BuiltinInt(_) => {}
                }
            }
        }

        self.emit_unused_private_hints(decls, methods, &used);
    }

    fn emit_unused_private_hints(
        &mut self,
        decls: &CollectedDecls<'_>,
        methods: &[(usize, FnId, &FnDecl)],
        used: &UsedItems,
    ) {
        for &(_, fid, decl) in &decls.free_fns {
            if decl.vis == Visibility::Private
                && decl.name.name != "main"
                && !used.fns.contains(&fid)
                && !used.ast_idents.contains(&decl.name.name)
            {
                self.hints.push(SemaError::hint(
                    format!("unused function `{}`", decl.name.name),
                    decl.name.span,
                ));
            }
        }
        for &(_, fid, decl) in methods {
            if decl.vis == Visibility::Private
                && !used.fns.contains(&fid)
                && !used.ast_idents.contains(&decl.name.name)
            {
                let owner_name = match self.fn_sigs[fid.0].owner {
                    Some(TypeOwner::Struct(sid)) => self.struct_defs[sid.0].name.clone(),
                    Some(TypeOwner::Enum(eid)) => self.enum_defs[eid.0].name.clone(),
                    Some(TypeOwner::Distinct(did)) => self.distinct_defs[did.0].name.clone(),
                    Some(TypeOwner::BuiltinString) => "string".to_string(),
                    Some(TypeOwner::BuiltinAlloc) => "Alloc".to_string(),
                    Some(TypeOwner::BuiltinBytes) => "[]u8".to_string(),
                    Some(TypeOwner::BuiltinInt(k)) => k.name().to_string(),
                    None => String::new(),
                };
                self.hints.push(SemaError::hint(
                    format!("unused method `{owner_name}.{}`", decl.name.name),
                    decl.name.span,
                ));
            }
        }
        for &(_, cid, decl) in &decls.consts {
            if decl.vis == Visibility::Private
                && !used.consts.contains(&cid)
                && !used.ast_idents.contains(&decl.name.name)
            {
                self.hints.push(SemaError::hint(
                    format!("unused constant `{}`", decl.name.name),
                    decl.name.span,
                ));
            }
        }
        for &(_, cid, decl) in &decls.concepts {
            if decl.vis == Visibility::Private && !self.used_concepts.contains(&cid) {
                self.hints.push(SemaError::hint(
                    format!("unused concept `{}`", decl.name.name),
                    decl.name.span,
                ));
            }
        }
        for &(_, gid, decl) in &decls.globals {
            if decl.vis == Visibility::Private
                && !used.globals.contains(&gid)
                && !used.ast_idents.contains(&decl.name.name)
            {
                self.hints.push(SemaError::hint(
                    format!("unused global `{}`", decl.name.name),
                    decl.name.span,
                ));
            }
        }
        for &(_, sid, decl) in &decls.structs {
            if decl.vis == Visibility::Private
                && !used.structs.contains(&sid)
                && !used.ast_idents.contains(&decl.name.name)
            {
                self.hints.push(SemaError::hint(
                    format!("unused struct `{}`", decl.name.name),
                    decl.name.span,
                ));
            }
        }
        for &(_, eid, decl) in &decls.enums {
            if decl.vis == Visibility::Private
                && !used.enums.contains(&eid)
                && !used.ast_idents.contains(&decl.name.name)
            {
                self.hints.push(SemaError::hint(
                    format!("unused enum `{}`", decl.name.name),
                    decl.name.span,
                ));
            }
        }
        for &(_, decl) in &decls.types {
            if decl.vis == Visibility::Private {
                let is_used = used.type_names.contains(&decl.name.name)
                    || used.ast_idents.contains(&decl.name.name)
                    || self
                        .type_map
                        .get(&decl.name.name)
                        .and_then(|td| td.distinct_id)
                        .is_some_and(|did| used.distincts.contains(&did));
                if !is_used {
                    self.hints.push(SemaError::hint(
                        format!("unused type `{}`", decl.name.name),
                        decl.name.span,
                    ));
                }
            }
        }
    }
}
