//! Built-in `std.<pkg>` package loading and std-only runtime intrinsic checking (M4a).

use std::collections::HashMap;

use denim_syntax::Span;
use denim_syntax::ast::{CallArg, ParamMode, SourceFile, Visibility};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirFn};
use crate::std_lib::StdPkg;
use crate::types::{
    CapKind, ConceptId, ConstId, EnumId, FloatKind, FnId, IntKind, StdIntrinsic, StructId, Type,
};

use super::Checker;
use super::context::{FnContext, ParamSig, TypeDefInfo};
use super::expr::hir_error;

/// Public items exported by a loaded package (`std.<pkg>` or manifest dependency).
#[derive(Debug, Default, Clone)]
pub(super) struct PkgExports {
    pub(super) fns: HashMap<String, FnId>,
    pub(super) structs: HashMap<String, StructId>,
    pub(super) enums: HashMap<String, EnumId>,
    pub(super) consts: HashMap<String, ConstId>,
    pub(super) types: HashMap<String, TypeDefInfo>,
    pub(super) concepts: HashMap<String, ConceptId>,
    pub(super) is_std: bool,
    pub(super) is_error: bool,
    pub(super) use_span: Option<Span>,
    pub(super) private_names: std::collections::HashSet<String>,
}

impl<'a> Checker<'a> {
    pub(super) fn ensure_core_loaded(&mut self) {
        if self.loading_core
            || self.checking_std_pkg == Some(StdPkg::Core)
            || self.std_cache.contains_key(&StdPkg::Core)
        {
            return;
        }
        self.loading_core = true;
        let mut core_fns = Vec::new();
        self.ensure_std_pkg_loaded(StdPkg::Core, &mut core_fns);
        self.deferred_std_fns.extend(core_fns);
        self.loading_core = false;
    }

    pub(super) fn core_exports(&mut self) -> Option<PkgExports> {
        if self.loading_core || matches!(self.checking_std_pkg, Some(StdPkg::Core | StdPkg::Utf8)) {
            return None;
        }
        self.ensure_core_loaded();
        self.std_cache.get(&StdPkg::Core).cloned()
    }

    pub(super) fn ensure_os_kind_enum(&mut self) -> Option<EnumId> {
        if self.checking_std_pkg == Some(StdPkg::Os) {
            return self.enum_map.get("Kind").copied();
        }
        if let Some(exports) = self.std_cache.get(&StdPkg::Os) {
            return exports.enums.get("Kind").copied();
        }
        let mut os_fns = Vec::new();
        let exports = self.ensure_std_pkg_loaded(StdPkg::Os, &mut os_fns);
        self.deferred_std_fns.extend(os_fns);
        exports.enums.get("Kind").copied()
    }

    pub(super) fn ensure_std_pkg_loaded(
        &mut self,
        pkg: StdPkg,
        out_fns: &mut Vec<HirFn>,
    ) -> PkgExports {
        if let Some(exports) = self.std_cache.get(&pkg) {
            return exports.clone();
        }
        let (files, source_in_map) = if let Some(overrides) = self.std_sources.get(&pkg).cloned() {
            let mut parsed_files = Vec::with_capacity(overrides.len());
            for (base_offset, src) in &overrides {
                let parsed = denim_syntax::parse_with_offset(src, *base_offset);
                for err in parsed.errors {
                    self.errors.push(SemaError::new(err.message, err.span));
                }
                parsed_files.push(parsed.file);
            }
            (parsed_files, true)
        } else {
            let sources = pkg.sources();
            let offsets = self.std_offsets.get(&pkg);
            let all_in_map = offsets.is_some_and(|v| v.len() == sources.len());
            let mut parsed_files = Vec::with_capacity(sources.len());
            for (idx, &(_name, src)) in sources.iter().enumerate() {
                let base_offset = offsets.and_then(|v| v.get(idx).copied()).unwrap_or(0);
                let parsed = denim_syntax::parse_with_offset(src, base_offset);
                debug_assert!(
                    parsed.errors.is_empty(),
                    "built-in std.{} failed to parse: {:?}",
                    pkg.name(),
                    parsed.errors
                );
                parsed_files.push(parsed.file);
            }
            (parsed_files, all_in_map)
        };
        let exports = self.check_std_package(pkg, &files, source_in_map, out_fns);
        self.std_cache.insert(pkg, exports.clone());
        exports
    }

    fn check_std_package(
        &mut self,
        pkg: StdPkg,
        files: &[SourceFile],
        source_in_map: bool,
        out_fns: &mut Vec<HirFn>,
    ) -> PkgExports {
        let saved_source = self.source;
        let saved_checking_std_pkg = self.checking_std_pkg;
        let saved_int_width = self.active_int_width;
        let saved_hints = std::mem::take(&mut self.hints);
        let saved_active_type_params = std::mem::take(&mut self.active_type_params);
        let saved_concepts = std::mem::take(&mut self.concept_map);
        let saved_structs = std::mem::take(&mut self.struct_map);
        let saved_enums = std::mem::take(&mut self.enum_map);
        let saved_types = std::mem::take(&mut self.type_map);
        let saved_consts = std::mem::take(&mut self.const_map);
        let saved_globals = std::mem::take(&mut self.global_map);
        let saved_fns = std::mem::take(&mut self.fn_map);
        let saved_pkg_exports = std::mem::take(&mut self.pkg_exports);
        let saved_file_used_pkgs = std::mem::take(&mut self.file_used_pkgs);
        let saved_active_file_idx = self.active_file_idx;
        if !source_in_map {
            self.source = pkg.source();
        }
        self.checking_std_pkg = Some(pkg);
        self.active_int_width = crate::types::IntWidth::Portable32Or64;
        self.active_file_idx = 0;

        let exports = self.check_std_package_items(pkg, files, out_fns);

        self.checking_std_pkg = saved_checking_std_pkg;
        self.active_int_width = saved_int_width;
        self.source = saved_source;
        self.hints = saved_hints;
        self.active_type_params = saved_active_type_params;
        self.concept_map = saved_concepts;
        self.struct_map = saved_structs;
        self.enum_map = saved_enums;
        self.type_map = saved_types;
        self.const_map = saved_consts;
        self.global_map = saved_globals;
        self.fn_map = saved_fns;
        self.pkg_exports = saved_pkg_exports;
        self.file_used_pkgs = saved_file_used_pkgs;
        self.active_file_idx = saved_active_file_idx;
        exports
    }

    fn load_std_pkg_imports(&mut self, files: &[SourceFile], out_fns: &mut Vec<HirFn>) {
        for file in files {
            for item in &file.items {
                if let denim_syntax::ast::Item::Use(decl) = item
                    && decl.path.len() == 2
                    && decl.path[0].name == "std"
                {
                    let dep_name = &decl.path[1].name;
                    if let Some(dep_pkg) = StdPkg::from_name(dep_name) {
                        let dep_exports = self.ensure_std_pkg_loaded(dep_pkg, out_fns);
                        self.pkg_exports.insert(dep_name.clone(), dep_exports);
                    }
                }
            }
        }
    }

    fn check_std_package_items(
        &mut self,
        pkg: StdPkg,
        files: &[SourceFile],
        out_fns: &mut Vec<HirFn>,
    ) -> PkgExports {
        self.load_std_pkg_imports(files, out_fns);
        let decls = self.collect_top_level_items(files);
        for &(_, cid, decl) in &decls.concepts {
            self.resolve_concept_methods(cid, decl);
        }
        for &(_, sid, decl) in &decls.structs {
            self.resolve_struct_fields(sid, decl);
            self.mark_std_struct_flags(pkg, sid, &decl.name.name);
        }
        for &(_, eid, decl) in &decls.enums {
            self.resolve_enum_variants(eid, decl);
            self.resolve_enum_contracts(eid, decl);
        }
        crate::hir::compute_copy_and_drop_flags(
            &mut self.struct_defs,
            &mut self.enum_defs,
            &mut self.distinct_defs,
        );

        let std_file_imports = vec![self.pkg_exports.clone(); files.len()];
        let mut const_eval_state = vec![super::context::EvalState::Unvisited; decls.consts.len()];
        for idx in 0..decls.consts.len() {
            self.eval_const_decl_int(idx, &decls.consts, &mut const_eval_state);
        }
        let declared_const_tys =
            self.resolve_const_declared_types(&decls.consts, &std_file_imports);
        for &(_, fid, decl) in &decls.free_fns {
            self.resolve_fn_signature(fid, decl);
        }
        let method_ast = self.collect_and_resolve_impl_methods(files);
        let pkg_consts =
            self.check_all_consts(&decls.consts, &declared_const_tys, &std_file_imports);
        self.deferred_std_consts.extend(pkg_consts);
        for &(_, sid, decl) in &decls.structs {
            self.resolve_struct_contracts(sid, decl);
        }
        for &(_, eid, decl) in &decls.enums {
            self.resolve_enum_contracts(eid, decl);
        }
        self.propagate_instantiated_contracts();

        let exports = collect_std_pkg_exports(&decls);
        for (file_idx, fid, decl) in decls.free_fns.into_iter().chain(method_ast) {
            self.active_file_idx = file_idx;
            out_fns.push(self.check_fn_body(fid, decl));
        }
        exports
    }

    pub(super) fn report_unimported_pkg(&mut self, pkg_name: &str, span: Span) -> bool {
        if self.current_pkg_test_deps.contains_key(pkg_name) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "package `{pkg_name}` is listed in `[test-deps]` and can only be used inside `test` blocks"
                    ),
                    span,
                )
                .with_fix(format!(
                    "move `{pkg_name}` to `[deps]` in `package.toml` or use it inside a `test \"...\" {{ }}` block"
                )),
            );
            return true;
        }
        if self.current_pkg_deps.contains_key(pkg_name) {
            self.errors.push(
                SemaError::new(format!("package `{pkg_name}` is not imported"), span)
                    .with_fix(format!("add `use {pkg_name}` at the top of the file")),
            );
            return true;
        }
        if StdPkg::from_name(pkg_name).is_some() {
            self.report_unimported_std_pkg(pkg_name, span);
            return true;
        }
        false
    }

    fn mark_std_struct_flags(&mut self, pkg: StdPkg, sid: crate::types::StructId, name: &str) {
        if (pkg == StdPkg::Io && name == "Stream")
            || (pkg == StdPkg::Fs && name == "Dir")
            || (pkg == StdPkg::Sim && name == "Disk")
            || (pkg == StdPkg::Mem && matches!(name, "Arena" | "FixedBuf" | "Limit"))
        {
            self.struct_defs[sid.0].is_resource = true;
        }
    }

    pub(super) fn report_unimported_std_pkg(&mut self, pkg_name: &str, span: Span) {
        self.errors.push(
            SemaError::new(format!("package `std.{pkg_name}` is not imported"), span)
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
        let (param_sigs, ret_ty) = if is_int_op_intrinsic(kind) {
            self.int_op_intrinsic_sig(kind, args, span, ctx)
        } else {
            self.std_intrinsic_sig(kind, span)
        };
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

    /// `__rt_int_sat_*(a, b) -> T` and `__rt_int_checked_*(a, b) -> Option[T]` work on any
    /// trapping integer `T`, including an `Int`-bound type parameter, so each `std.math`
    /// helper is written once as `[T: Int]`. `T` is the type of `a`, probed without
    /// keeping its diagnostics because `check_call_args` checks `a` again.
    fn int_op_intrinsic_sig(
        &mut self,
        kind: StdIntrinsic,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> (Vec<ParamSig>, Type) {
        let operand_ty = args.first().map(|first| {
            let saved_errs = self.errors.len();
            let saved_hints = self.hints.len();
            let probed = self.check_expr(&first.value, None, ctx);
            self.errors.truncate(saved_errs);
            self.hints.truncate(saved_hints);
            probed.ty
        });
        let is_trapping_int = |ty: &Type| match ty.peel_alias() {
            Type::Int(k) => !k.is_wrapping(),
            Type::TypeParam { id, .. } => {
                self.type_param_bound(*id) == Some(crate::types::ConceptBound::Int)
            }
            _ => false,
        };
        let Some(operand_ty) = operand_ty.filter(is_trapping_int) else {
            self.errors.push(
                SemaError::new(
                    "integer intrinsic expects two values of one trapping integer type",
                    span,
                )
                .with_fix("pass two values of the same `[T: Int]` type"),
            );
            return (Vec::new(), Type::Error);
        };
        let params = vec![
            ParamSig::plain(ParamMode::Read, "a", operand_ty.clone(), span),
            ParamSig::plain(ParamMode::Read, "b", operand_ty.clone(), span),
        ];
        let ret_ty = match kind {
            StdIntrinsic::IntSatAdd | StdIntrinsic::IntSatSub | StdIntrinsic::IntSatMul => {
                operand_ty
            }
            _ => Type::Option(Box::new(operand_ty)),
        };
        (params, ret_ty)
    }

    fn std_intrinsic_sig(&self, kind: StdIntrinsic, span: Span) -> (Vec<ParamSig>, Type) {
        let p = |name: &str, mode: ParamMode, ty: Type| ParamSig::plain(mode, name, ty, span);
        let r = |name: &str, ty: Type| p(name, ParamMode::Read, ty);
        let int_ty = Type::Int(IntKind::Int);
        let bytes_view = Type::View(Box::new(Type::Int(IntKind::U8)));
        let io_stream = || {
            self.struct_map
                .get("Stream")
                .copied()
                .map_or(Type::Error, Type::Struct)
        };
        let local_enum = |name: &str| {
            self.enum_map
                .get(name)
                .copied()
                .map_or(Type::Error, Type::Enum)
        };
        let local_err = || local_enum("Error");
        let local_struct = |name: &str| {
            self.struct_map
                .get(name)
                .copied()
                .map_or(Type::Error, Type::Struct)
        };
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
                    r("fd", int_ty.clone()),
                    r("sim", int_ty.clone()),
                    r("data", bytes_view),
                ],
                res(int_ty, local_err()),
            ),
            StdIntrinsic::StreamRead => (
                vec![
                    r("fd", int_ty.clone()),
                    r("sim", int_ty.clone()),
                    p("buf", ParamMode::Mut, bytes_view),
                ],
                res(int_ty, local_err()),
            ),
            StdIntrinsic::StreamClose => (
                vec![p("stream", ParamMode::Own, io_stream())],
                res(Type::Void, local_err()),
            ),
            StdIntrinsic::StreamIsTty => {
                (vec![r("fd", int_ty.clone()), r("sim", int_ty)], Type::Bool)
            }
            StdIntrinsic::OsArgs => (Vec::new(), Type::View(Box::new(Type::String))),
            StdIntrinsic::OsCwd => (Vec::new(), Type::String),
            StdIntrinsic::OsVar => (
                vec![r("name", Type::String)],
                Type::Option(Box::new(Type::String)),
            ),
            StdIntrinsic::OsVars => (Vec::new(), Type::List(Box::new(local_struct("Var")))),
            StdIntrinsic::OsEuid => (Vec::new(), Type::Option(Box::new(Type::Int(IntKind::U32)))),
            StdIntrinsic::OsExit => (vec![r("code", int_ty)], Type::Never),
            StdIntrinsic::FsExists
            | StdIntrinsic::FsIsDir
            | StdIntrinsic::FsStat
            | StdIntrinsic::FsRead
            | StdIntrinsic::FsWrite
            | StdIntrinsic::FsList
            | StdIntrinsic::FsOpen
            | StdIntrinsic::FsCreate
            | StdIntrinsic::FsOpenAppend
            | StdIntrinsic::FsDir
            | StdIntrinsic::FsDirNext
            | StdIntrinsic::FsDirClose
            | StdIntrinsic::FsMkdir
            | StdIntrinsic::FsMkdirAll
            | StdIntrinsic::FsRemove
            | StdIntrinsic::FsRemoveAll
            | StdIntrinsic::FsRename
            | StdIntrinsic::FsCopy
            | StdIntrinsic::FsCopyAll
            | StdIntrinsic::FsLink
            | StdIntrinsic::FsReadLink
            | StdIntrinsic::FsSetMode
            | StdIntrinsic::FsSetLen
            | StdIntrinsic::FsRealPath
            | StdIntrinsic::FsTempDir
            | StdIntrinsic::FsMakeTempDir => self.std_fs_intrinsic_sig(kind, span),
            StdIntrinsic::ProcRun => (
                vec![r("cmd", local_struct("Cmd"))],
                res(local_struct("Output"), local_err()),
            ),
            StdIntrinsic::ProcStatus => (
                vec![r("cmd", local_struct("Cmd"))],
                res(local_enum("Exit"), local_err()),
            ),
            StdIntrinsic::SimDiskNew => (Vec::new(), int_ty),
            StdIntrinsic::SimDiskAdd => (
                vec![
                    r("handle", int_ty.clone()),
                    r("path", Type::String),
                    r("content", Type::String),
                ],
                int_ty,
            ),
            StdIntrinsic::SimDiskFs => (vec![r("handle", int_ty)], Type::Cap(CapKind::Fs)),
            _ => self.std_core_and_mem_intrinsic_sig(kind, span),
        }
    }

    fn std_core_and_mem_intrinsic_sig(
        &self,
        kind: StdIntrinsic,
        span: Span,
    ) -> (Vec<ParamSig>, Type) {
        let p = |name: &str, mode: ParamMode, ty: Type| ParamSig::plain(mode, name, ty, span);
        let r = |name: &str, ty: Type| p(name, ParamMode::Read, ty);
        let int_ty = Type::Int(IntKind::Int);
        let bytes_view = Type::View(Box::new(Type::Int(IntKind::U8)));
        let bytes_list = Type::List(Box::new(Type::Int(IntKind::U8)));
        match kind {
            StdIntrinsic::MemHeap | StdIntrinsic::AllocNone => {
                (Vec::new(), Type::Cap(CapKind::Alloc))
            }
            StdIntrinsic::MemArenaNew | StdIntrinsic::MemFixedNew | StdIntrinsic::MemLimitNew => {
                (vec![r("cap", int_ty.clone())], int_ty)
            }
            StdIntrinsic::MemArenaAlloc
            | StdIntrinsic::MemFixedAlloc
            | StdIntrinsic::MemLimitAlloc => (vec![r("handle", int_ty)], Type::Cap(CapKind::Alloc)),
            StdIntrinsic::MemArenaReset | StdIntrinsic::MemFixedReset => {
                (vec![r("handle", int_ty)], Type::Void)
            }
            StdIntrinsic::MemLimitUsed => (vec![r("handle", int_ty.clone())], int_ty),
            StdIntrinsic::BytesToStr => (vec![r("bytes", bytes_view)], Type::String),
            StdIntrinsic::ListCap => (vec![p("list", ParamMode::Mut, bytes_list)], int_ty),
            StdIntrinsic::FmtWriterWriteStr => {
                (vec![r("ptr", int_ty), r("s", Type::String)], Type::Void)
            }
            StdIntrinsic::FmtWriterWriteBytes => {
                (vec![r("ptr", int_ty), r("b", bytes_view)], Type::Void)
            }
            StdIntrinsic::FmtWriterWriteByte => (
                vec![r("ptr", int_ty), r("b", Type::Int(IntKind::U8))],
                Type::Void,
            ),
            StdIntrinsic::BytesIntoStr => {
                (vec![p("buf", ParamMode::Mut, bytes_list)], Type::String)
            }
            StdIntrinsic::ParseF64 => {
                let err_ty = self
                    .enum_map
                    .get("ParseError")
                    .copied()
                    .map_or(Type::Error, Type::Enum);
                (
                    vec![r("s", Type::String)],
                    Type::Result {
                        ok: Box::new(Type::Float(FloatKind::F64)),
                        err: Box::new(err_ty),
                    },
                )
            }
            _ => unreachable!("unexpected core/mem intrinsic: {kind:?}"),
        }
    }

    fn std_fs_intrinsic_sig(&self, kind: StdIntrinsic, span: Span) -> (Vec<ParamSig>, Type) {
        let p = |name: &str, mode: ParamMode, ty: Type| ParamSig::plain(mode, name, ty, span);
        let r = |name: &str, ty: Type| p(name, ParamMode::Read, ty);
        let int_ty = Type::Int(IntKind::Int);
        let local_err = self
            .enum_map
            .get("Error")
            .copied()
            .map_or(Type::Error, Type::Enum);
        let local_struct = |name: &str| {
            self.struct_map
                .get(name)
                .copied()
                .map_or(Type::Error, Type::Struct)
        };
        let io_stream = self
            .pkg_exports
            .get("io")
            .and_then(|e| e.structs.get("Stream"))
            .copied()
            .map_or(Type::Error, Type::Struct);
        let res = |ok: Type| Type::Result {
            ok: Box::new(ok),
            err: Box::new(local_err.clone()),
        };
        match kind {
            StdIntrinsic::FsExists | StdIntrinsic::FsIsDir => {
                (vec![r("path", Type::String)], Type::Bool)
            }
            StdIntrinsic::FsStat => (vec![r("path", Type::String)], res(local_struct("Info"))),
            StdIntrinsic::FsRead => (vec![r("path", Type::String)], res(Type::String)),
            StdIntrinsic::FsWrite => (
                vec![r("path", Type::String), r("data", Type::String)],
                res(Type::Void),
            ),
            StdIntrinsic::FsList => (
                vec![r("path", Type::String)],
                res(Type::List(Box::new(local_struct("DirEntry")))),
            ),
            StdIntrinsic::FsOpen | StdIntrinsic::FsCreate | StdIntrinsic::FsOpenAppend => {
                (vec![r("path", Type::String)], res(io_stream))
            }
            StdIntrinsic::FsDir => (vec![r("path", Type::String)], res(local_struct("Dir"))),
            StdIntrinsic::FsDirNext => (
                vec![r("handle", int_ty)],
                Type::Option(Box::new(local_struct("DirEntry"))),
            ),
            StdIntrinsic::FsDirClose => (
                vec![p("dir", ParamMode::Own, local_struct("Dir"))],
                res(Type::Void),
            ),
            StdIntrinsic::FsMkdir
            | StdIntrinsic::FsMkdirAll
            | StdIntrinsic::FsRemove
            | StdIntrinsic::FsRemoveAll => (vec![r("path", Type::String)], res(Type::Void)),
            StdIntrinsic::FsRename | StdIntrinsic::FsCopy | StdIntrinsic::FsCopyAll => (
                vec![r("from", Type::String), r("to", Type::String)],
                res(Type::Void),
            ),
            StdIntrinsic::FsLink => (
                vec![r("target", Type::String), r("at", Type::String)],
                res(Type::Void),
            ),
            StdIntrinsic::FsReadLink | StdIntrinsic::FsRealPath => {
                (vec![r("path", Type::String)], res(Type::String))
            }
            StdIntrinsic::FsSetMode => (
                vec![r("path", Type::String), r("mode", Type::Int(IntKind::U32))],
                res(Type::Void),
            ),
            StdIntrinsic::FsSetLen => (
                vec![r("path", Type::String), r("len", Type::Int(IntKind::I64))],
                res(Type::Void),
            ),
            StdIntrinsic::FsTempDir => (Vec::new(), Type::String),
            StdIntrinsic::FsMakeTempDir => (vec![r("prefix", Type::String)], res(Type::String)),
            _ => unreachable!("unexpected fs intrinsic: {kind:?}"),
        }
    }
}

fn collect_std_pkg_exports(decls: &super::decls::CollectedDecls<'_>) -> PkgExports {
    let mut exports = PkgExports {
        is_std: true,
        ..PkgExports::default()
    };

    for &(_, sid, decl) in &decls.structs {
        if decl.vis == Visibility::Pub {
            exports.structs.insert(decl.name.name.clone(), sid);
        } else {
            exports.private_names.insert(decl.name.name.clone());
        }
    }
    for &(_, eid, decl) in &decls.enums {
        if decl.vis == Visibility::Pub {
            exports.enums.insert(decl.name.name.clone(), eid);
        } else {
            exports.private_names.insert(decl.name.name.clone());
        }
    }
    for &(_, fid, decl) in &decls.free_fns {
        if decl.vis == Visibility::Pub {
            exports.fns.insert(decl.name.name.clone(), fid);
        } else {
            exports.private_names.insert(decl.name.name.clone());
        }
    }

    exports
}

pub(super) fn full_line_span(source: &str, span: Span) -> Span {
    let bytes = source.as_bytes();
    let start = span.start.min(bytes.len());
    let line_start = bytes[..start]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |pos| pos + 1);
    let mut line_end = span.end.min(bytes.len());
    while line_end < bytes.len() && bytes[line_end] != b'\n' {
        line_end += 1;
    }
    if line_end < bytes.len() && bytes[line_end] == b'\n' {
        line_end += 1;
    }
    Span::new(line_start, line_end)
}

const fn is_int_op_intrinsic(kind: StdIntrinsic) -> bool {
    matches!(
        kind,
        StdIntrinsic::IntSatAdd
            | StdIntrinsic::IntSatSub
            | StdIntrinsic::IntSatMul
            | StdIntrinsic::IntCheckedAdd
            | StdIntrinsic::IntCheckedSub
            | StdIntrinsic::IntCheckedMul
    )
}
