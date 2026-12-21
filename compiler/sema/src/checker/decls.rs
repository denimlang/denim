//! Top-level declaration collection, pass orchestration, and function/global checking.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{
    ConceptDecl, ConstDecl, EnumDecl, Expr, ExprKind, FnDecl, GlobalDecl, ImplBlock, Item,
    SourceFile, StructDecl, TypeDecl,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    ConstValue, HirConst, HirEnum, HirEnumField, HirEnumVariant, HirFieldDef, HirGlobal, HirStruct,
};
use crate::types::{
    CapKind, ConceptId, ConstId, EnumId, FnId, GlobalId, IntKind, StructId, Type, TypeOwner,
};

use super::Checker;
use super::context::{ConstInfo, EvalState, FnContext, FnSigInfo, GlobalInfo};
use super::std_pkgs::PkgExports;
use super::types::{contains_capability, is_builtin_type_name};

pub(super) struct CollectedDecls<'src> {
    pub(super) concepts: Vec<(usize, ConceptId, &'src ConceptDecl)>,
    pub(super) structs: Vec<(usize, StructId, &'src StructDecl)>,
    pub(super) enums: Vec<(usize, EnumId, &'src EnumDecl)>,
    pub(super) types: Vec<(usize, &'src TypeDecl)>,
    pub(super) consts: Vec<(usize, ConstId, &'src ConstDecl)>,
    pub(super) globals: Vec<(usize, GlobalId, &'src GlobalDecl)>,
    pub(super) free_fns: Vec<(usize, FnId, &'src FnDecl)>,
}

impl<'a> Checker<'a> {
    pub(super) fn collect_top_level_items<'src>(
        &mut self,
        files: &'src [SourceFile],
    ) -> CollectedDecls<'src> {
        let mut decls = CollectedDecls {
            concepts: Vec::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            types: Vec::new(),
            consts: Vec::new(),
            globals: Vec::new(),
            free_fns: Vec::new(),
        };

        for (file_idx, file) in files.iter().enumerate() {
            for item in &file.items {
                match item {
                    Item::Use(_) => {}
                    Item::Concept(c) => {
                        self.register_concept_decl(file_idx, c, &mut decls.concepts);
                    }
                    Item::Struct(s) => self.register_struct_decl(file_idx, s, &mut decls.structs),
                    Item::Enum(e) => self.register_enum_decl(file_idx, e, &mut decls.enums),
                    Item::Type(t) => self.register_type_decl(file_idx, t, &mut decls.types),
                    Item::Const(c) => self.register_const_decl(file_idx, c, &mut decls.consts),
                    Item::Fn(f) => self.register_fn_decl(file_idx, f, &mut decls.free_fns),
                    Item::Global(g) => self.register_global_decl(file_idx, g, &mut decls.globals),
                    Item::Impl(_) | Item::Test(_) => {}
                }
            }
        }

        decls
    }

    pub(super) fn format_decl_display_name(&self, name: &str) -> String {
        if let Some(pkg) = self.checking_std_pkg {
            return format!("{}.{name}", pkg.name());
        }
        if !self.current_pkg_is_root
            && let Some(ref pkg) = self.current_pkg_display
        {
            return format!("{pkg}.{name}");
        }
        name.to_string()
    }

    fn register_struct_decl<'src>(
        &mut self,
        file_idx: usize,
        s: &'src StructDecl,
        out: &mut Vec<(usize, StructId, &'src StructDecl)>,
    ) {
        if self.reject_reserved_builtin_name(&s.name, "a struct", true) {
            return;
        }
        if let Some(&prev_id) = self.struct_map.get(&s.name.name) {
            let prev_span = self.struct_defs[prev_id.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a struct", s.name.name),
                    s.name.span,
                )
                .with_secondary(prev_span, "first defined here")
                .with_fix("rename or remove one of the definitions"),
            );
        } else if let Some(&prev_eid) = self.enum_map.get(&s.name.name) {
            let prev_span = self.enum_defs[prev_eid.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as an enum", s.name.name),
                    s.name.span,
                )
                .with_secondary(prev_span, "enum defined here")
                .with_fix("choose a different name"),
            );
        } else if let Some(prev_td) = self.type_map.get(&s.name.name) {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a type", s.name.name),
                    s.name.span,
                )
                .with_secondary(prev_td.span, "type defined here")
                .with_fix("choose a different name"),
            );
        } else if is_builtin_type_name(&s.name.name) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` is a built-in type and cannot be redefined",
                        s.name.name
                    ),
                    s.name.span,
                )
                .with_fix("choose a different struct name"),
            );
        } else {
            let id = StructId(self.struct_defs.len());
            let display_name = self.format_decl_display_name(&s.name.name);
            let is_gen = !s.type_params.is_empty();
            self.struct_map.insert(s.name.name.clone(), id);
            self.struct_names.push(display_name);
            self.struct_defs.push(HirStruct {
                id,
                vis: s.vis,
                pkg: self.active_pkg_prefix(),
                name: s.name.name.clone(),
                type_params: Vec::new(),
                is_generic_template: is_gen,
                c_name: None,
                template: None,
                fields: Vec::new(),
                invariants: Vec::new(),
                is_resource: false,
                is_cursor: false,
                has_rules: !s.rules.is_empty(),
                eq_fn: None,
                hash_fn: None,
                drop_fn: None,
                clone_fn: None,
                try_clone_fn: None,
                is_copy: true,
                needs_drop: false,
                span: s.name.span,
            });
            out.push((file_idx, id, s));
        }
    }

    fn register_enum_decl<'src>(
        &mut self,
        file_idx: usize,
        e: &'src EnumDecl,
        out: &mut Vec<(usize, EnumId, &'src EnumDecl)>,
    ) {
        if self.reject_reserved_builtin_name(&e.name, "an enum", true) {
            return;
        }
        if let Some(&prev_id) = self.enum_map.get(&e.name.name) {
            let prev_span = self.enum_defs[prev_id.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as an enum", e.name.name),
                    e.name.span,
                )
                .with_secondary(prev_span, "first defined here")
                .with_fix("rename or remove one of the definitions"),
            );
        } else if let Some(&prev_sid) = self.struct_map.get(&e.name.name) {
            let prev_span = self.struct_defs[prev_sid.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a struct", e.name.name),
                    e.name.span,
                )
                .with_secondary(prev_span, "struct defined here")
                .with_fix("choose a different name"),
            );
        } else if let Some(prev_td) = self.type_map.get(&e.name.name) {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a type", e.name.name),
                    e.name.span,
                )
                .with_secondary(prev_td.span, "type defined here")
                .with_fix("choose a different name"),
            );
        } else if is_builtin_type_name(&e.name.name) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` is a built-in type and cannot be redefined",
                        e.name.name
                    ),
                    e.name.span,
                )
                .with_fix("choose a different enum name"),
            );
        } else {
            let id = EnumId(self.enum_defs.len());
            let display_name = self.format_decl_display_name(&e.name.name);
            let is_gen = !e.type_params.is_empty();
            self.enum_map.insert(e.name.name.clone(), id);
            self.enum_names.push(display_name);
            self.enum_defs.push(HirEnum {
                id,
                vis: e.vis,
                pkg: self.active_pkg_prefix(),
                name: e.name.name.clone(),
                type_params: Vec::new(),
                is_generic_template: is_gen,
                c_name: None,
                template: None,
                variants: Vec::new(),
                is_error_set: false,
                eq_fn: None,
                hash_fn: None,
                drop_fn: None,
                clone_fn: None,
                try_clone_fn: None,
                is_copy: true,
                needs_drop: false,
                span: e.name.span,
            });
            out.push((file_idx, id, e));
        }
    }

    fn register_const_decl<'src>(
        &mut self,
        file_idx: usize,
        c: &'src ConstDecl,
        out: &mut Vec<(usize, ConstId, &'src ConstDecl)>,
    ) {
        if let Some(&prev_id) = self.const_map.get(&c.name.name) {
            let prev_span = self.const_infos[prev_id.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a constant", c.name.name),
                    c.name.span,
                )
                .with_secondary(prev_span, "first defined here")
                .with_fix("rename or remove one of the definitions"),
            );
        } else if let Some(&prev_fn) = self.fn_map.get(&c.name.name) {
            let prev_span = self.fn_sigs[prev_fn.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a function", c.name.name),
                    c.name.span,
                )
                .with_secondary(prev_span, "function defined here")
                .with_fix("choose a different name"),
            );
        } else {
            let id = ConstId(self.const_infos.len());
            self.const_map.insert(c.name.name.clone(), id);
            self.const_infos.push(ConstInfo {
                name: c.name.name.clone(),
                ty: Type::Error,
                elem_rule: None,
                elem_rule_inferred: false,
                const_val: None,
                span: c.name.span,
            });
            out.push((file_idx, id, c));
        }
    }

    fn register_fn_decl<'src>(
        &mut self,
        file_idx: usize,
        f: &'src FnDecl,
        out: &mut Vec<(usize, FnId, &'src FnDecl)>,
    ) {
        if !(self.checking_std_pkg.is_some() && f.vis == denim_syntax::ast::Visibility::Pub)
            && self.reject_reserved_builtin_name(&f.name, "a function", false)
        {
            return;
        }
        if let Some(&prev_id) = self.fn_map.get(&f.name.name) {
            let prev_span = self.fn_sigs[prev_id.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a function", f.name.name),
                    f.name.span,
                )
                .with_secondary(prev_span, "first defined here")
                .with_fix("rename or remove one of the definitions"),
            );
        } else if let Some(&prev_c) = self.const_map.get(&f.name.name) {
            let prev_span = self.const_infos[prev_c.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a constant", f.name.name),
                    f.name.span,
                )
                .with_secondary(prev_span, "constant defined here")
                .with_fix("choose a different name"),
            );
        } else {
            let id = FnId(self.fn_sigs.len());
            let is_gen = !f.type_params.is_empty();
            self.fn_map.insert(f.name.name.clone(), id);
            self.fn_sigs.push(FnSigInfo {
                vis: f.vis,
                pkg: self.active_pkg_prefix(),
                owner: None,
                name: f.name.name.clone(),
                is_unsafe: f.is_unsafe,
                type_params: Vec::new(),
                is_generic_template: is_gen,
                receiver: f.receiver,
                params: Vec::new(),
                return_type: Type::Void,
                return_rule: None,
                span: f.name.span,
            });
            out.push((file_idx, id, f));
        }
    }

    fn register_global_decl<'src>(
        &mut self,
        file_idx: usize,
        g: &'src GlobalDecl,
        out: &mut Vec<(usize, GlobalId, &'src GlobalDecl)>,
    ) {
        if let Some(&prev_id) = self.global_map.get(&g.name.name) {
            let prev_span = self.global_infos[prev_id.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a global", g.name.name),
                    g.name.span,
                )
                .with_secondary(prev_span, "first defined here")
                .with_fix("rename or remove one of the definitions"),
            );
        } else if let Some(&prev_c) = self.const_map.get(&g.name.name) {
            let prev_span = self.const_infos[prev_c.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a constant", g.name.name),
                    g.name.span,
                )
                .with_secondary(prev_span, "constant defined here")
                .with_fix("choose a different name"),
            );
        } else if let Some(&prev_fn) = self.fn_map.get(&g.name.name) {
            let prev_span = self.fn_sigs[prev_fn.0].span;
            self.errors.push(
                SemaError::new(
                    format!("`{}` is already defined as a function", g.name.name),
                    g.name.span,
                )
                .with_secondary(prev_span, "function defined here")
                .with_fix("choose a different name"),
            );
        } else {
            let id = GlobalId(self.global_infos.len());
            self.global_map.insert(g.name.name.clone(), id);
            self.global_infos.push(GlobalInfo {
                name: g.name.name.clone(),
                ty: Type::Error,
                span: g.name.span,
            });
            out.push((file_idx, id, g));
        }
    }

    pub(super) fn resolve_const_declared_types(
        &mut self,
        consts: &[(usize, ConstId, &ConstDecl)],
        file_imports: &[HashMap<String, PkgExports>],
    ) -> Vec<Option<Type>> {
        let mut declared = Vec::with_capacity(consts.len());
        for &(f_idx, cid, decl) in consts {
            self.activate_file(file_imports, f_idx);
            let dt = decl.ty.as_ref().map(|t| self.resolve_type(t));
            if let Some(ref ty) = dt {
                self.const_infos[cid.0].ty = ty.clone();
            } else if matches!(self.const_infos[cid.0].const_val, Some(ConstValue::Int(_))) {
                self.const_infos[cid.0].ty = Type::Int(IntKind::Int);
            }
            declared.push(dt);
        }
        declared
    }

    pub(super) fn collect_and_resolve_impl_methods<'src>(
        &mut self,
        files: &'src [SourceFile],
    ) -> Vec<(usize, FnId, &'src FnDecl)> {
        self.collect_and_resolve_impl_methods_with_imports(files, &[])
    }

    pub(super) fn collect_and_resolve_impl_methods_with_imports<'src>(
        &mut self,
        files: &'src [SourceFile],
        file_imports: &[HashMap<String, PkgExports>],
    ) -> Vec<(usize, FnId, &'src FnDecl)> {
        let mut method_ast = Vec::new();
        for (file_idx, file) in files.iter().enumerate() {
            if !file_imports.is_empty() {
                self.activate_file(file_imports, file_idx);
            }
            for item in &file.items {
                if let Item::Impl(imp) = item {
                    if self.checking_std_pkg.is_some()
                        && CapKind::from_name(&imp.target.name).is_some()
                    {
                        continue;
                    }
                    self.collect_impl_block_methods(file_idx, imp, &mut method_ast);
                }
            }
        }
        self.mark_cursor_structs();
        self.populate_eq_fns();
        self.populate_hash_fns();
        self.populate_drop_and_clone_fns();
        crate::hir::compute_copy_and_drop_flags(
            &mut self.struct_defs,
            &mut self.enum_defs,
            &mut self.distinct_defs,
        );
        method_ast
    }

    fn mark_cursor_structs(&mut self) {
        for idx in 0..self.struct_defs.len() {
            let sid = crate::types::StructId(idx);
            if self.struct_defs[idx].template.is_some() {
                continue;
            }
            let owner = TypeOwner::Struct(sid);
            let has_start = self
                .method_map
                .get(&(owner, "start".to_string()))
                .is_some_and(|&fid| {
                    let sig = &self.fn_sigs[fid.0];
                    sig.receiver.is_some_and(|r| !r.mutable)
                        && sig.params.is_empty()
                        && sig.type_params.is_empty()
                });
            let has_next = self
                .method_map
                .get(&(owner, "next".to_string()))
                .is_some_and(|&fid| {
                    let sig = &self.fn_sigs[fid.0];
                    sig.receiver.is_some_and(|r| r.mutable)
                        && sig.params.is_empty()
                        && sig.type_params.is_empty()
                        && matches!(sig.return_type.peel_alias(), Type::Option(_))
                });
            if has_start && has_next {
                self.struct_defs[idx].is_cursor = true;
            }
        }
        for idx in 0..self.struct_defs.len() {
            if let Some((tmpl_sid, _)) = self.struct_defs[idx].template {
                self.struct_defs[idx].is_cursor = self.struct_defs[tmpl_sid.0].is_cursor;
            }
        }
    }

    fn resolve_impl_owner(&mut self, imp: &ImplBlock) -> Option<TypeOwner> {
        if let Some(ref pkg) = imp.target_pkg {
            self.mark_pkg_used_at(&pkg.name, pkg.span);
            let full = format!("{}.{}", pkg.name, imp.target.name);
            let span = Span::new(pkg.span.start, imp.target.span.end);
            self.errors.push(
                SemaError::new(
                    format!("cannot add `impl` methods to external type `{full}`"),
                    span,
                )
                .with_fix(format!(
                    "write a helper function or wrap `{full}` in a local struct"
                )),
            );
            return None;
        }
        if let Some(&sid) = self.struct_map.get(&imp.target.name) {
            self.record_def(imp.target.span, self.struct_defs[sid.0].span);
            return Some(TypeOwner::Struct(sid));
        }
        if let Some(&eid) = self.enum_map.get(&imp.target.name) {
            self.record_def(imp.target.span, self.enum_defs[eid.0].span);
            return Some(TypeOwner::Enum(eid));
        }
        if let Some(td) = self.type_map.get(&imp.target.name).cloned() {
            if let Some(did) = td.distinct_id {
                self.record_def(imp.target.span, td.span);
                return Some(TypeOwner::Distinct(did));
            }
            self.report_impl_on_alias(&imp.target, &td);
            return None;
        }
        if self.checking_std_pkg == Some(crate::std_lib::StdPkg::Core) {
            if imp.target.name == "string" {
                return Some(TypeOwner::BuiltinString);
            }
            if imp.target.name == "[]u8" {
                return Some(TypeOwner::BuiltinBytes);
            }
            if let Some(kind) = IntKind::from_name(&imp.target.name) {
                return Some(TypeOwner::BuiltinInt(kind));
            }
        }
        let is_core_type = self.core_exports().is_some_and(|core| {
            core.structs.contains_key(&imp.target.name)
                || core.enums.contains_key(&imp.target.name)
                || core.types.contains_key(&imp.target.name)
        });
        if is_builtin_type_name(&imp.target.name)
            || imp.target.name.starts_with("[]")
            || is_core_type
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot add `impl` methods to built-in type `{}`",
                        imp.target.name
                    ),
                    imp.target.span,
                )
                .with_fix("write a plain function or wrap the type in a local struct"),
            );
            return None;
        }
        self.errors.push(
            SemaError::new(
                format!("cannot add methods to unknown type `{}`", imp.target.name),
                imp.target.span,
            )
            .with_fix(format!(
                "define `struct {} {{ ... }}` or `enum {} {{ ... }}` first",
                imp.target.name, imp.target.name
            )),
        );
        None
    }

    fn collect_impl_block_methods<'src>(
        &mut self,
        file_idx: usize,
        imp: &'src ImplBlock,
        out: &mut Vec<(usize, FnId, &'src FnDecl)>,
    ) {
        let Some(owner) = self.resolve_impl_owner(imp) else {
            return;
        };
        let owner_tps = self.validate_impl_type_params(owner, imp);
        let owner_is_gen = !owner_tps.is_empty();
        if owner_is_gen {
            self.push_type_params(&owner_tps);
        }

        for method in &imp.methods {
            if self.method_collides_with_member(owner, &imp.target.name, method) {
                continue;
            }
            if let Some(&prev_fid) = self.method_map.get(&(owner, method.name.name.clone())) {
                let prev_span = self.fn_sigs[prev_fid.0].span;
                self.errors.push(
                    SemaError::new(
                        format!(
                            "method `{}` is already defined on `{}`",
                            method.name.name, imp.target.name
                        ),
                        method.name.span,
                    )
                    .with_secondary(prev_span, "first defined here")
                    .with_fix("rename or remove one of the methods"),
                );
                continue;
            }

            let fid = FnId(self.fn_sigs.len());
            let is_gen = owner_is_gen || !method.type_params.is_empty();
            self.method_map
                .insert((owner, method.name.name.clone()), fid);
            self.fn_sigs.push(FnSigInfo {
                vis: method.vis,
                pkg: self.active_pkg_prefix(),
                owner: Some(owner),
                name: method.name.name.clone(),
                is_unsafe: method.is_unsafe,
                type_params: Vec::new(),
                is_generic_template: is_gen,
                receiver: method.receiver,
                params: Vec::new(),
                return_type: Type::Void,
                return_rule: None,
                span: method.name.span,
            });
            self.resolve_fn_signature(fid, method);
            out.push((file_idx, fid, method));
        }

        if owner_is_gen {
            self.pop_type_params();
        }
    }

    fn validate_impl_type_params(
        &mut self,
        owner: TypeOwner,
        imp: &ImplBlock,
    ) -> Vec<crate::types::TypeParamId> {
        let decl_tps = match owner {
            TypeOwner::Struct(sid) => self.struct_defs[sid.0].type_params.clone(),
            TypeOwner::Enum(eid) => self.enum_defs[eid.0].type_params.clone(),
            _ => Vec::new(),
        };
        if decl_tps.is_empty() {
            if !imp.type_params.is_empty() {
                self.errors.push(
                    SemaError::new(
                        format!("`{}` is not a generic type", imp.target.name),
                        imp.type_params[0].span,
                    )
                    .with_fix(format!("write `impl {}` without `[...]`", imp.target.name)),
                );
            }
            return Vec::new();
        }
        let expected_names: Vec<String> = decl_tps
            .iter()
            .map(|id| self.type_params[id.0].name.clone())
            .collect();
        let expected_list = expected_names.join(", ");
        if imp.type_params.len() != decl_tps.len() {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`impl {}` must repeat its {} type parameter(s)",
                        imp.target.name,
                        decl_tps.len()
                    ),
                    imp.target.span,
                )
                .with_fix(format!("write `impl {}[{expected_list}]`", imp.target.name)),
            );
            return decl_tps;
        }
        for (got, want) in imp.type_params.iter().zip(expected_names.iter()) {
            if got.name.name != *want {
                let is_concrete = is_builtin_type_name(&got.name.name)
                    || self.struct_map.contains_key(&got.name.name)
                    || self.enum_map.contains_key(&got.name.name)
                    || self.type_map.contains_key(&got.name.name);
                let msg = if is_concrete {
                    format!(
                        "cannot write `impl` for concrete type `{}` on generic `{}`",
                        got.name.name, imp.target.name
                    )
                } else {
                    format!(
                        "`impl {}` must repeat the declaration's type parameter `{want}`, got `{}`",
                        imp.target.name, got.name.name
                    )
                };
                self.errors.push(
                    SemaError::new(msg, got.name.span)
                        .with_fix(format!("write `impl {}[{expected_list}]`", imp.target.name)),
                );
            }
        }
        decl_tps
    }

    fn method_collides_with_member(
        &mut self,
        owner: TypeOwner,
        target_name: &str,
        method: &FnDecl,
    ) -> bool {
        match owner {
            TypeOwner::Struct(owner_id) => {
                if let Some(field) = self.struct_defs[owner_id.0]
                    .fields
                    .iter()
                    .find(|f| f.name == method.name.name)
                {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "method `{}` has the same name as field `{}` on `{}`",
                                method.name.name, field.name, target_name
                            ),
                            method.name.span,
                        )
                        .with_secondary(field.span, "field defined here")
                        .with_fix("rename the method or the field"),
                    );
                    return true;
                }
            }
            TypeOwner::Enum(owner_id) => {
                if let Some(variant) = self.enum_defs[owner_id.0]
                    .variants
                    .iter()
                    .find(|v| v.name == method.name.name)
                {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "method `{}` has the same name as variant `{}` on `{}`",
                                method.name.name, variant.name, target_name
                            ),
                            method.name.span,
                        )
                        .with_secondary(variant.span, "variant defined here")
                        .with_fix("rename the method or the variant"),
                    );
                    return true;
                }
            }
            TypeOwner::Distinct(_)
            | TypeOwner::BuiltinString
            | TypeOwner::BuiltinBytes
            | TypeOwner::BuiltinInt(_) => {}
        }
        false
    }

    fn report_impl_on_alias(
        &mut self,
        target: &denim_syntax::ast::Ident,
        td: &super::context::TypeDefInfo,
    ) {
        let local_target = match td.base_ty.peel_alias() {
            Type::Struct(sid) if self.struct_defs[sid.0].pkg == self.active_pkg_prefix() => {
                Some(self.struct_defs[sid.0].name.clone())
            }
            Type::Enum(eid) if self.enum_defs[eid.0].pkg == self.active_pkg_prefix() => {
                Some(self.enum_defs[eid.0].name.clone())
            }
            Type::Distinct(did) if self.distinct_defs[did.0].pkg == self.active_pkg_prefix() => {
                Some(self.distinct_defs[did.0].name.clone())
            }
            _ => None,
        };
        let mut err = SemaError::new(
            format!("cannot add `impl` methods to type alias `{}`", target.name),
            target.span,
        )
        .with_secondary(td.span, "alias defined here");
        if let Some(base_name) = local_target {
            err = err.with_code_fix(target.span, base_name);
        } else {
            let base = self.type_name(&td.base_ty);
            err = err.with_hint(format!(
                "make `{}` a distinct type with `type {} = distinct {base}`, or write a plain function",
                target.name, target.name
            ));
        }
        self.errors.push(err);
    }

    pub(super) fn check_all_consts(
        &mut self,
        const_ast: &[(usize, ConstId, &ConstDecl)],
        declared_const_tys: &[Option<Type>],
        file_imports: &[HashMap<String, PkgExports>],
    ) -> Vec<HirConst> {
        let mut const_hir_slots: Vec<Option<HirConst>> = vec![None; const_ast.len()];
        let mut const_check_state = vec![EvalState::Unvisited; const_ast.len()];
        let mut const_deps: Vec<Vec<usize>> = Vec::with_capacity(const_ast.len());
        for &(_, _, decl) in const_ast {
            let mut deps = Vec::new();
            self.collect_const_deps(&decl.value, const_ast, &mut deps);
            const_deps.push(deps);
        }
        for idx in 0..const_ast.len() {
            self.check_const_in_order(
                idx,
                const_ast,
                declared_const_tys,
                &const_deps,
                file_imports,
                &mut const_check_state,
                &mut const_hir_slots,
            );
        }
        const_hir_slots
            .into_iter()
            .map(|c| c.expect("every const declaration was checked"))
            .collect()
    }

    pub(super) fn resolve_struct_fields(&mut self, sid: StructId, decl: &StructDecl) {
        let tp_ids = self.register_type_params(&decl.type_params);
        self.struct_defs[sid.0].type_params = tp_ids.clone();
        if !tp_ids.is_empty() {
            self.push_type_params(&tp_ids);
        }
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut fields = Vec::with_capacity(decl.fields.len());
        let mut rule_named: HashSet<String> = HashSet::new();
        for rule in &decl.rules {
            collect_rule_field_names(&rule.cond, &mut rule_named);
        }

        for field in &decl.fields {
            if let Some(&prev_span) = seen.get(&field.name.name) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "field `{}` is already defined on struct `{}`",
                            field.name.name, decl.name.name
                        ),
                        field.name.span,
                    )
                    .with_secondary(prev_span, "first defined here")
                    .with_fix("rename or remove the duplicate field"),
                );
                continue;
            }
            seen.insert(field.name.name.clone(), field.name.span);
            let ty = self.resolve_type(&field.ty);
            let read_only_outside = rule_named.contains(&field.name.name);
            let enters_type_param = !Self::type_is_generic_view(&ty) && ty.contains_type_param();
            fields.push(HirFieldDef {
                vis: field.vis,
                name: field.name.name.clone(),
                ty,
                rule: None,
                elem_rule: None,
                rule_deps: Vec::new(),
                read_only_outside,
                enters_type_param,
                span: field.name.span,
            });
        }

        if !tp_ids.is_empty() {
            self.pop_type_params();
        }
        self.struct_defs[sid.0].fields = fields;
    }

    pub(super) fn resolve_enum_variants(&mut self, eid: EnumId, decl: &EnumDecl) {
        let tp_ids = self.register_type_params(&decl.type_params);
        self.enum_defs[eid.0].type_params = tp_ids.clone();
        if decl.variants.is_empty() {
            self.errors.push(
                SemaError::new(
                    format!("enum `{}` must have at least one case", decl.name.name),
                    decl.name.span,
                )
                .with_fix(format!(
                    "add at least one case inside `enum {} {{ ... }}`",
                    decl.name.name
                )),
            );
            return;
        }
        if !tp_ids.is_empty() {
            self.push_type_params(&tp_ids);
        }
        let mut seen_variants: HashMap<String, Span> = HashMap::new();
        let mut variants = Vec::with_capacity(decl.variants.len());

        for variant in &decl.variants {
            if let Some(&prev_span) = seen_variants.get(&variant.name.name) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "variant `{}` is already defined on enum `{}`",
                            variant.name.name, decl.name.name
                        ),
                        variant.name.span,
                    )
                    .with_secondary(prev_span, "first defined here")
                    .with_fix("rename or remove the duplicate variant"),
                );
                continue;
            }
            seen_variants.insert(variant.name.name.clone(), variant.name.span);

            let mut seen_fields: HashMap<String, Span> = HashMap::new();
            let mut fields = Vec::with_capacity(variant.fields.len());
            for field in &variant.fields {
                if let Some(&prev_span) = seen_fields.get(&field.name.name) {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "field `{}` is already defined on `{}.{}`",
                                field.name.name, decl.name.name, variant.name.name
                            ),
                            field.name.span,
                        )
                        .with_secondary(prev_span, "first defined here")
                        .with_fix("rename one of the fields"),
                    );
                    continue;
                }
                seen_fields.insert(field.name.name.clone(), field.name.span);
                let ty = self.resolve_type(&field.ty);
                let enters_type_param =
                    !Self::type_is_generic_view(&ty) && ty.contains_type_param();
                fields.push(HirEnumField {
                    name: field.name.name.clone(),
                    ty,
                    rule: None,
                    enters_type_param,
                    span: field.span,
                });
            }

            variants.push(HirEnumVariant {
                name: variant.name.name.clone(),
                fields,
                span: variant.name.span,
            });
        }

        if !tp_ids.is_empty() {
            self.pop_type_params();
        }
        self.enum_defs[eid.0].variants = variants;
    }

    pub(super) fn check_global_decl(&mut self, gid: GlobalId, decl: &GlobalDecl) -> HirGlobal {
        let declared_ty = decl.ty.as_ref().map(|t| self.resolve_type(t));
        let mut ctx = FnContext::new(None, None, Type::Void);
        let raw_val = self.check_expr(&decl.value, declared_ty.as_ref(), &mut ctx);
        let val = if let Some(ref dt) = declared_ty {
            self.coerce_or_error(raw_val, dt)
        } else {
            raw_val
        };
        let final_ty = declared_ty.unwrap_or_else(|| val.ty.clone());

        if !final_ty.is_error() {
            if contains_capability(
                &final_ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            ) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "top-level `mut` global `{}` cannot hold a capability",
                            decl.name.name
                        ),
                        decl.span,
                    )
                    .with_fix("remove the global and swap or pass the capability locally"),
                );
            } else if !matches!(final_ty, Type::Atomic(_) | Type::Lock(_)) {
                let ty_name = self.type_name(&final_ty);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "top-level `mut` global `{}` must be `Atomic[T]` or `Lock[T]`, got `{ty_name}`",
                            decl.name.name
                        ),
                        decl.span,
                    )
                    .with_fix(format!(
                        "wrap it in `Atomic[{ty_name}]` or `Lock[{ty_name}]`, or use `const` if it does not change"
                    )),
                );
            }
        }

        self.global_infos[gid.0].ty = final_ty.clone();
        HirGlobal {
            id: gid,
            vis: decl.vis,
            pkg: self.active_pkg_prefix(),
            name: decl.name.name.clone(),
            ty: final_ty,
            value: val,
            span: decl.span,
        }
    }
}

/// Collects every identifier (or `self.<field>`) referenced inside a struct `assert(...)` rule.
fn collect_rule_field_names(expr: &Expr, out: &mut HashSet<String>) {
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Ident(id) => {
                out.insert(id.name.clone());
            }
            ExprKind::Field { object, field } => {
                if let ExprKind::Ident(id) = &object.kind
                    && id.name == "self"
                {
                    out.insert(field.name.clone());
                }
                stack.push(object);
            }
            ExprKind::Group(inner)
            | ExprKind::Unary { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Ref(inner)
            | ExprKind::Weak(inner)
            | ExprKind::Own(inner) => stack.push(inner),
            ExprKind::Binary { lhs, rhs, .. } => {
                stack.push(rhs);
                stack.push(lhs);
            }
            ExprKind::Call { callee, args } => {
                for a in args {
                    stack.push(&a.value);
                }
                stack.push(callee);
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                for a in args {
                    stack.push(&a.value);
                }
                stack.push(receiver);
            }
            ExprKind::Index { object, index } => {
                stack.push(index);
                stack.push(object);
            }
            ExprKind::Range { start, end, .. } => {
                if let Some(s) = start {
                    stack.push(s);
                }
                if let Some(end_e) = end {
                    stack.push(end_e);
                }
            }
            _ => {}
        }
    }
}
