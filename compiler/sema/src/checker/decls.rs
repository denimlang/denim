//! Top-level declaration collection, pass orchestration, and function/global checking.

use std::collections::HashMap;

use proto_syntax::Span;
use proto_syntax::ast::{
    ConstDecl, EnumDecl, FnDecl, GlobalDecl, ImplBlock, Item, SourceFile, StructDecl,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    ConstValue, HirConst, HirEnum, HirEnumField, HirEnumVariant, HirFieldDef, HirGlobal, HirModule,
    HirStruct,
};
use crate::types::{CapKind, ConstId, EnumId, FnId, GlobalId, IntKind, StructId, Type, TypeOwner};

use super::Checker;
use super::context::{ConstInfo, EvalState, FnContext, FnSigInfo, GlobalInfo};
use super::types::{contains_capability, is_builtin_type_name};

pub(super) struct CollectedDecls<'src> {
    pub(super) structs: Vec<(StructId, &'src StructDecl)>,
    pub(super) enums: Vec<(EnumId, &'src EnumDecl)>,
    pub(super) consts: Vec<(ConstId, &'src ConstDecl)>,
    pub(super) globals: Vec<(GlobalId, &'src GlobalDecl)>,
    pub(super) free_fns: Vec<(FnId, &'src FnDecl)>,
}

impl<'a> Checker<'a> {
    pub(super) fn check_file(&mut self, file: &SourceFile) -> HirModule {
        // Pass 0: Load built-in `std.<pkg>` packages named by `use std.<pkg>`.
        let std_functions = self.load_imported_std_packages(file);

        // Pass 1: Collect top-level struct, enum, const, global, and free-fn names.
        let decls = self.collect_top_level_items(file);

        // Pass 2a: Pre-evaluate integer constants (with cycle detection) so array sizes
        // like `[MAX_BITS + 1]u16` work in struct fields, signatures, and const types.
        let mut const_eval_state = vec![EvalState::Unvisited; decls.consts.len()];
        for idx in 0..decls.consts.len() {
            self.eval_const_decl_int(idx, &decls.consts, &mut const_eval_state);
        }

        // Pass 2b: Resolve struct fields and enum variants, and check for invalid type cycles.
        for &(sid, decl) in &decls.structs {
            self.resolve_struct_fields(sid, decl);
        }
        for &(eid, decl) in &decls.enums {
            self.resolve_enum_variants(eid, decl);
        }
        self.check_recursive_types();
        self.check_ref_leak_cycles();
        self.check_storable_container_fields();
        crate::hir::compute_copy_and_drop_flags(&mut self.struct_defs, &mut self.enum_defs);

        // Pass 2c: Pre-populate declared / integer const types so forward references
        // between constants resolve in any order.
        let declared_const_tys = self.resolve_const_declared_types(&decls.consts);

        // Pass 2d: Resolve free function signatures and collect + resolve `impl` methods
        // BEFORE checking `const` initializers so a non-const function call inside a `const`
        // sees the real function signature instead of a placeholder `void`.
        for &(fid, decl) in &decls.free_fns {
            self.resolve_fn_signature(fid, decl);
            if decl.name.name == "main" {
                self.check_main_signature(fid, decl);
            }
        }
        let method_ast = self.collect_and_resolve_impl_methods(file);

        // Pass 2e: Check every `const` initializer in dependency order (with cycle detection).
        let hir_consts = self.check_all_consts(&decls.consts, &declared_const_tys);

        // Pass 2f: Check top-level `mut` globals (`STM-13`: only `Atomic[T]` and `Lock[T]`).
        let mut hir_globals = Vec::with_capacity(decls.globals.len());
        for &(gid, decl) in &decls.globals {
            hir_globals.push(self.check_global_decl(gid, decl));
        }

        // Pass 3: Type-check all function and method bodies into typed HIR.
        let mut hir_functions =
            Vec::with_capacity(std_functions.len() + decls.free_fns.len() + method_ast.len());
        hir_functions.extend(std_functions);
        for (fid, decl) in decls.free_fns.into_iter().chain(method_ast) {
            hir_functions.push(self.check_fn_body(fid, decl));
        }

        // Pass 3b: Transitive purity check for `assert` / `test assert` conditions (`CNT-05`, `STM-13`).
        self.check_impure_asserts(&hir_functions);

        // Pass 3c: Static check forbidding allocation inside `with Alloc.none` (`CAP-05`).
        self.check_alloc_none_blocks(&hir_functions);

        // Pass 3d: Reject unused `use std.<pkg>` imports with a delete-line fix.
        self.report_unused_imports();

        HirModule {
            structs: self.struct_defs.clone(),
            enums: self.enum_defs.clone(),
            consts: hir_consts,
            globals: hir_globals,
            functions: hir_functions,
        }
    }

    pub(super) fn collect_top_level_items<'src>(&mut self, file: &'src SourceFile) -> CollectedDecls<'src> {
        let mut decls = CollectedDecls {
            structs: Vec::new(),
            enums: Vec::new(),
            consts: Vec::new(),
            globals: Vec::new(),
            free_fns: Vec::new(),
        };

        for item in &file.items {
            match item {
                Item::Use(_) => {}
                Item::Struct(s) => self.register_struct_decl(s, &mut decls.structs),
                Item::Enum(e) => self.register_enum_decl(e, &mut decls.enums),
                Item::Const(c) => self.register_const_decl(c, &mut decls.consts),
                Item::Fn(f) => self.register_fn_decl(f, &mut decls.free_fns),
                Item::Global(g) => self.register_global_decl(g, &mut decls.globals),
                Item::Impl(_) => {}
            }
        }

        decls
    }

    fn register_struct_decl<'src>(
        &mut self,
        s: &'src StructDecl,
        out: &mut Vec<(StructId, &'src StructDecl)>,
    ) {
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
        } else if is_builtin_type_name(&s.name.name) {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a built-in type and cannot be redefined", s.name.name),
                    s.name.span,
                )
                .with_fix("choose a different struct name"),
            );
        } else {
            let id = StructId(self.struct_defs.len());
            let display_name = match self.checking_std_pkg {
                Some(pkg) => format!("{}.{}", pkg.name(), s.name.name),
                None => s.name.name.clone(),
            };
            self.struct_map.insert(s.name.name.clone(), id);
            self.struct_names.push(display_name);
            self.struct_defs.push(HirStruct {
                id,
                vis: s.vis,
                pkg: self.checking_std_pkg.map(|p| p.c_prefix().to_string()),
                name: s.name.name.clone(),
                fields: Vec::new(),
                is_resource: false,
                is_copy: true,
                needs_drop: false,
                span: s.name.span,
            });
            out.push((id, s));
        }
    }

    fn register_enum_decl<'src>(
        &mut self,
        e: &'src EnumDecl,
        out: &mut Vec<(EnumId, &'src EnumDecl)>,
    ) {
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
        } else if is_builtin_type_name(&e.name.name) {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a built-in type and cannot be redefined", e.name.name),
                    e.name.span,
                )
                .with_fix("choose a different enum name"),
            );
        } else {
            let id = EnumId(self.enum_defs.len());
            let display_name = match self.checking_std_pkg {
                Some(pkg) => format!("{}.{}", pkg.name(), e.name.name),
                None => e.name.name.clone(),
            };
            self.enum_map.insert(e.name.name.clone(), id);
            self.enum_names.push(display_name);
            self.enum_defs.push(HirEnum {
                id,
                vis: e.vis,
                pkg: self.checking_std_pkg.map(|p| p.c_prefix().to_string()),
                name: e.name.name.clone(),
                variants: Vec::new(),
                is_copy: true,
                needs_drop: false,
                span: e.name.span,
            });
            out.push((id, e));
        }
    }

    fn register_const_decl<'src>(
        &mut self,
        c: &'src ConstDecl,
        out: &mut Vec<(ConstId, &'src ConstDecl)>,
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
                const_val: None,
                span: c.name.span,
            });
            out.push((id, c));
        }
    }

    fn register_fn_decl<'src>(
        &mut self,
        f: &'src FnDecl,
        out: &mut Vec<(FnId, &'src FnDecl)>,
    ) {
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
            self.fn_map.insert(f.name.name.clone(), id);
            self.fn_sigs.push(FnSigInfo {
                vis: f.vis,
                pkg: self.checking_std_pkg.map(|p| p.c_prefix().to_string()),
                owner: None,
                name: f.name.name.clone(),
                receiver: f.receiver,
                params: Vec::new(),
                return_type: Type::Void,
                span: f.name.span,
            });
            out.push((id, f));
        }
    }

    fn register_global_decl<'src>(
        &mut self,
        g: &'src GlobalDecl,
        out: &mut Vec<(GlobalId, &'src GlobalDecl)>,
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
            out.push((id, g));
        }
    }

    fn resolve_const_declared_types(&mut self, consts: &[(ConstId, &ConstDecl)]) -> Vec<Option<Type>> {
        let mut declared = Vec::with_capacity(consts.len());
        for &(cid, decl) in consts {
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
        file: &'src SourceFile,
    ) -> Vec<(FnId, &'src FnDecl)> {
        let mut method_ast = Vec::new();
        for item in &file.items {
            if let Item::Impl(imp) = item {
                if self.checking_std_pkg.is_some() && CapKind::from_name(&imp.target.name).is_some()
                {
                    continue;
                }
                self.collect_impl_block_methods(imp, &mut method_ast);
            }
        }
        method_ast
    }

    fn collect_impl_block_methods<'src>(
        &mut self,
        imp: &'src ImplBlock,
        out: &mut Vec<(FnId, &'src FnDecl)>,
    ) {
        let owner = if let Some(&sid) = self.struct_map.get(&imp.target.name) {
            TypeOwner::Struct(sid)
        } else if let Some(&eid) = self.enum_map.get(&imp.target.name) {
            TypeOwner::Enum(eid)
        } else {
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
            return;
        };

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
            self.method_map
                .insert((owner, method.name.name.clone()), fid);
            self.fn_sigs.push(FnSigInfo {
                vis: method.vis,
                pkg: self.checking_std_pkg.map(|p| p.c_prefix().to_string()),
                owner: Some(owner),
                name: method.name.name.clone(),
                receiver: method.receiver,
                params: Vec::new(),
                return_type: Type::Void,
                span: method.name.span,
            });
            self.resolve_fn_signature(fid, method);
            out.push((fid, method));
        }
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
        }
        false
    }

    fn check_all_consts(
        &mut self,
        const_ast: &[(ConstId, &ConstDecl)],
        declared_const_tys: &[Option<Type>],
    ) -> Vec<HirConst> {
        let mut const_hir_slots: Vec<Option<HirConst>> = vec![None; const_ast.len()];
        let mut const_check_state = vec![EvalState::Unvisited; const_ast.len()];
        let mut const_deps: Vec<Vec<usize>> = Vec::with_capacity(const_ast.len());
        for &(_, decl) in const_ast {
            let mut deps = Vec::new();
            self.collect_const_deps(&decl.value, &mut deps);
            const_deps.push(deps);
        }
        for idx in 0..const_ast.len() {
            self.check_const_in_order(
                idx,
                const_ast,
                declared_const_tys,
                &const_deps,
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
        let mut seen: HashMap<String, Span> = HashMap::new();
        let mut fields = Vec::with_capacity(decl.fields.len());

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
            fields.push(HirFieldDef {
                vis: field.vis,
                name: field.name.name.clone(),
                ty,
                span: field.name.span,
            });
        }

        self.struct_defs[sid.0].fields = fields;
    }

    pub(super) fn resolve_enum_variants(&mut self, eid: EnumId, decl: &EnumDecl) {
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
                fields.push(HirEnumField {
                    name: field.name.name.clone(),
                    ty,
                    span: field.span,
                });
            }

            variants.push(HirEnumVariant {
                name: variant.name.name.clone(),
                fields,
                span: variant.span,
            });
        }

        self.enum_defs[eid.0].variants = variants;
    }

    fn check_global_decl(&mut self, gid: GlobalId, decl: &GlobalDecl) -> HirGlobal {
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
            if contains_capability(&final_ty, &self.struct_defs, &self.enum_defs) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "top-level `mut` global `{}` cannot hold a capability",
                            decl.name.name
                        ),
                        decl.span,
                    )
                    .with_note("capabilities cannot be stored in top-level `mut` globals")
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
                    .with_note("unsynchronized mutable globals are not allowed")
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
            name: decl.name.name.clone(),
            ty: final_ty,
            value: val,
            span: decl.span,
        }
    }
}
