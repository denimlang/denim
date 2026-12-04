//! Built-in `std.<pkg>` package loading and std-only runtime intrinsic checking (M4a).

use std::collections::HashMap;

use proto_syntax::Span;
use proto_syntax::ast::{CallArg, Item, ParamMode, SourceFile, UseDecl, Visibility};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirFn};
use crate::std_lib::StdPkg;
use crate::types::{CapKind, EnumId, FnId, IntKind, StdIntrinsic, StructId, Type};

use super::Checker;
use super::context::{FnContext, FnSigInfo, ParamSig};
use super::expr::hir_error;

/// Public items exported by a loaded built-in `std.<pkg>` package.
#[derive(Debug, Default, Clone)]
pub(super) struct PkgExports {
    pub(super) fns: HashMap<String, FnId>,
    pub(super) structs: HashMap<String, StructId>,
    pub(super) enums: HashMap<String, EnumId>,
    pub(super) cap_methods: HashMap<(CapKind, String), FnId>,
}

impl<'a> Checker<'a> {
    /// Parses and checks every `use std.<pkg>` imported by `file`, returning their HIR functions
    /// in `FnId` order before user declarations are registered.
    pub(super) fn load_imported_std_packages(&mut self, file: &SourceFile) -> Vec<HirFn> {
        let mut std_fns = Vec::new();
        for item in &file.items {
            let Item::Use(use_decl) = item else {
                continue;
            };
            self.process_use_decl(use_decl, &mut std_fns);
        }
        std_fns
    }

    fn process_use_decl(&mut self, decl: &UseDecl, out_fns: &mut Vec<HirFn>) {
        if decl.path.len() == 2 && decl.path[0].name == "std" {
            let pkg_name = &decl.path[1].name;
            let Some(pkg) = StdPkg::from_name(pkg_name) else {
                self.errors.push(
                    SemaError::new(
                        format!("unknown standard library package `std.{pkg_name}`"),
                        decl.span,
                    )
                    .with_fix("available built-in packages are `std.io`, `std.os`, `std.fs`, and `std.sim`"),
                );
                return;
            };
            if self.imported_pkgs.contains_key(pkg.name()) {
                return;
            }
            self.imported_pkgs.insert(pkg.name().to_string(), pkg);
            let parsed = proto_syntax::parse(pkg.source());
            debug_assert!(
                parsed.errors.is_empty(),
                "built-in std.{} failed to parse: {:?}",
                pkg.name(),
                parsed.errors
            );
            self.check_std_package(pkg, &parsed.file, out_fns);
        } else {
            let path_text: Vec<&str> = decl.path.iter().map(|id| id.name.as_str()).collect();
            self.errors.push(
                SemaError::new(
                    format!(
                        "`use {}` is not built yet (M4c, TYP-25)",
                        path_text.join(".")
                    ),
                    decl.span,
                )
                .with_fix("only built-in `use std.<pkg>` imports are supported today"),
            );
        }
    }

    fn check_std_package(&mut self, pkg: StdPkg, file: &SourceFile, out_fns: &mut Vec<HirFn>) {
        let saved_source = self.source;
        let saved_structs = std::mem::take(&mut self.struct_map);
        let saved_enums = std::mem::take(&mut self.enum_map);
        let saved_fns = std::mem::take(&mut self.fn_map);
        self.source = pkg.source();
        self.checking_std_pkg = Some(pkg);

        let decls = self.collect_top_level_items(file);
        for &(sid, decl) in &decls.structs {
            self.resolve_struct_fields(sid, decl);
            if pkg == StdPkg::Io && decl.name.name == "Stream" {
                self.struct_defs[sid.0].is_resource = true;
            }
        }
        for &(eid, decl) in &decls.enums {
            self.resolve_enum_variants(eid, decl);
        }
        crate::hir::compute_copy_and_drop_flags(&mut self.struct_defs, &mut self.enum_defs);

        for &(fid, decl) in &decls.free_fns {
            self.resolve_fn_signature(fid, decl);
        }
        let mut method_ast = self.collect_and_resolve_impl_methods(file);
        let cap_method_ast = self.collect_std_cap_impl_methods(pkg, file);
        let mut exports = PkgExports::default();

        for &(sid, decl) in &decls.structs {
            if decl.vis == Visibility::Pub {
                exports.structs.insert(decl.name.name.clone(), sid);
            }
        }
        for &(eid, decl) in &decls.enums {
            if decl.vis == Visibility::Pub {
                exports.enums.insert(decl.name.name.clone(), eid);
            }
        }
        for &(fid, decl) in &decls.free_fns {
            if decl.vis == Visibility::Pub {
                exports.fns.insert(decl.name.name.clone(), fid);
            }
        }
        for (kind, mname, fid, decl) in cap_method_ast {
            if decl.vis == Visibility::Pub {
                exports.cap_methods.insert((kind, mname), fid);
            }
            method_ast.push((fid, decl));
        }

        for (fid, decl) in decls.free_fns.into_iter().chain(method_ast) {
            out_fns.push(self.check_fn_body(fid, decl));
        }

        self.pkg_exports.insert(pkg.name().to_string(), exports);
        self.checking_std_pkg = None;
        self.source = saved_source;
        self.struct_map = saved_structs;
        self.enum_map = saved_enums;
        self.fn_map = saved_fns;
    }

    fn collect_std_cap_impl_methods<'src>(
        &mut self,
        pkg: StdPkg,
        file: &'src SourceFile,
    ) -> Vec<(CapKind, String, FnId, &'src proto_syntax::ast::FnDecl)> {
        let mut out = Vec::new();
        for item in &file.items {
            let Item::Impl(imp) = item else {
                continue;
            };
            let Some(kind) = CapKind::from_name(&imp.target.name) else {
                continue;
            };
            for method in &imp.methods {
                let fid = FnId(self.fn_sigs.len());
                self.fn_sigs.push(FnSigInfo {
                    vis: method.vis,
                    pkg: Some(pkg.c_prefix().to_string()),
                    owner: None,
                    name: format!("{}_{}", kind.name(), method.name.name),
                    receiver: None,
                    params: Vec::new(),
                    return_type: Type::Void,
                    span: method.name.span,
                });
                self.resolve_fn_signature(fid, method);
                out.push((kind, method.name.name.clone(), fid, method));
            }
        }
        out
    }

    pub(super) fn report_unimported_std_pkg(&mut self, pkg_name: &str, span: Span) {
        self.errors.push(
            SemaError::new(
                format!("package `std.{pkg_name}` is not imported"),
                span,
            )
            .with_fix(format!("add `use std.{pkg_name}` at the top of the file")),
        );
    }

    pub(super) fn check_std_intrinsic_call(
        &mut self,
        kind: StdIntrinsic,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let (param_sigs, ret_ty) = self.std_intrinsic_sig(kind, span);
        if ret_ty.is_error() {
            return hir_error(span);
        }
        let hir_args = self.check_call_args("__rt_intrinsic", &param_sigs, args, span, ctx);
        HirExpr {
            kind: HirExprKind::StdIntrinsic {
                kind,
                args: hir_args,
            },
            ty: ret_ty,
            span,
        }
    }

    fn std_intrinsic_sig(&self, kind: StdIntrinsic, span: Span) -> (Vec<ParamSig>, Type) {
        let p = |name: &str, mode: ParamMode, ty: Type| ParamSig {
            mutable: mode.is_mut(),
            mode,
            name: name.to_string(),
            ty,
            span,
        };
        let io_stream = || self.struct_map.get("Stream").copied().map_or(Type::Error, Type::Struct);
        let local_err = || self.enum_map.get("Error").copied().map_or(Type::Error, Type::Enum);
        let res = |ok: Type, err: Type| Type::Result {
            ok: Box::new(ok),
            err: Box::new(err),
        };

        match kind {
            StdIntrinsic::IoStdout | StdIntrinsic::IoStderr | StdIntrinsic::IoStdin => {
                (Vec::new(), io_stream())
            }
            StdIntrinsic::StreamWrite => (
                vec![
                    p("fd", ParamMode::Read, Type::Int(IntKind::Int)),
                    p("data", ParamMode::Read, Type::String),
                ],
                res(Type::Int(IntKind::Int), local_err()),
            ),
            StdIntrinsic::StreamRead => (
                vec![
                    p("fd", ParamMode::Read, Type::Int(IntKind::Int)),
                    p("buf", ParamMode::Mut, Type::View(Box::new(Type::Int(IntKind::U8)))),
                ],
                res(Type::Int(IntKind::Int), local_err()),
            ),
            StdIntrinsic::StreamClose => (
                vec![p("stream", ParamMode::Own, io_stream())],
                res(Type::Void, local_err()),
            ),
            StdIntrinsic::OsArgs => (Vec::new(), Type::View(Box::new(Type::String))),
            StdIntrinsic::OsVar => (
                vec![p("name", ParamMode::Read, Type::String)],
                Type::Option(Box::new(Type::String)),
            ),
            StdIntrinsic::FsRead => (
                vec![p("path", ParamMode::Read, Type::String)],
                res(Type::String, local_err()),
            ),
            StdIntrinsic::FsWrite => (
                vec![
                    p("path", ParamMode::Read, Type::String),
                    p("data", ParamMode::Read, Type::String),
                ],
                res(Type::Void, local_err()),
            ),
            StdIntrinsic::SimFsFromPair => (
                vec![
                    p("path", ParamMode::Read, Type::String),
                    p("content", ParamMode::Read, Type::String),
                ],
                Type::Cap(CapKind::Fs),
            ),
        }
    }
}
