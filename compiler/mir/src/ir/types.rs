//! Core MIR types, module/function definitions, and type queries.

use std::collections::HashSet;

use denim_sema::hir::ConstValue;
use denim_sema::{
    CapKind, ConstId, DistinctId, EnumId, FloatKind, FnId, GlobalId, HirTypeParam, IntKind,
    IntWidth, ParamMode, Span, StructId, TypeOwner, TypeParamId,
};

use super::stmt::{MirStmt, Place, Terminator};

/// Identifier of a basic block within a MIR function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BlockId(pub usize);

/// Identifier of a local variable, parameter, or temporary within a MIR function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MirLocalId(pub usize);

/// Source file range inside a concatenated `SourceMap`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirSourceFile {
    pub name: String,
    pub start: usize,
    pub end: usize,
    /// 1-based line number in the combined source where this file starts.
    pub start_line: u32,
}

/// A lowered MIR module ready for checking, lowering, or C code generation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirModule {
    pub file_name: String,
    /// Combined source text lowered into this module (used for diagnostic and trap snippets).
    pub source: String,
    /// Per-file byte/line ranges when lowered from a multi-file `SourceMap` (empty for single-file).
    pub source_files: Vec<MirSourceFile>,
    pub structs: Vec<MirStruct>,
    pub enums: Vec<MirEnum>,
    pub distincts: Vec<MirDistinct>,
    pub consts: Vec<MirConst>,
    pub globals: Vec<MirGlobal>,
    pub functions: Vec<MirFn>,
    pub tests: Vec<MirTest>,
    pub entry_fn: Option<FnId>,
    /// True when emitting a `denim test` harness binary.
    pub test_harness: bool,
    /// True when the build contains any package with `targets = ["64-bit"]`.
    pub pin_64_bit: bool,
    /// Every `unsafe fn` and `unsafe { ... }` block in the module.
    pub unsafe_sites: Vec<MirUnsafeSite>,
    /// The C functions of facts files and the calls of them.
    pub c_bindings: MirCBindings,
    /// The locals a raw pointer may be writing to.
    pub exposure: crate::MirExposure,
}

/// The C functions a program declares and calls.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MirCBindings {
    pub externs: Vec<MirExtern>,
    pub calls: Vec<MirCCall>,
}

/// One `extern fn`: the `MirFn` at `fn_id` has a signature and no blocks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirExtern {
    pub fn_id: FnId,
    /// The C package whose facts file declares it.
    pub pkg: String,
    /// The package's name in messages.
    pub shown: String,
    pub c_name: String,
    /// The `caps [..]` line; `None` means it may use any capability.
    pub caps: Option<Vec<String>>,
    pub span: Span,
}

/// One call of a C function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirCCall {
    pub name: String,
    pub span: Span,
}

impl MirModule {
    /// The `unsafe fn`s and blocks of the program and its packages, std left out.
    pub fn own_unsafe_sites(&self) -> impl Iterator<Item = &MirUnsafeSite> {
        self.unsafe_sites.iter().filter(|s| !s.is_std)
    }

    /// The line of an `extern fn` in its facts file, once `source_files` is set.
    #[must_use]
    pub fn extern_line(&self, ext: &MirExtern) -> u32 {
        let start = ext.span.start;
        let lines_before = |end: usize| {
            self.source.as_bytes()[..end.min(self.source.len())]
                .iter()
                .filter(|&&b| b == b'\n')
                .count()
        };
        let file_start = self
            .source_files
            .iter()
            .find(|f| f.start <= start && start <= f.end)
            .map_or(0, |f| f.start);
        u32::try_from(lines_before(start) - lines_before(file_start)).map_or(0, |n| n + 1)
    }
}

/// Whether a recorded unsafe site is an `unsafe fn` or an `unsafe { ... }` block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirUnsafeSiteKind {
    Fn,
    Block,
}

/// One `unsafe fn` or `unsafe { ... }` block recorded for `denim report`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirUnsafeSite {
    pub kind: MirUnsafeSiteKind,
    pub name: String,
    pub pkg: Option<String>,
    pub span: Span,
    pub line: u32,
    /// The site is in std, which is counted apart from the program's own.
    pub is_std: bool,
}

/// A lowered `test "name" { ... }` entry point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirTest {
    pub name: String,
    pub fn_id: FnId,
    pub span: Span,
}

/// A lowered top-level mutable global (`Atomic[T]` or `Lock[T]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirGlobal {
    pub id: GlobalId,
    pub pkg: Option<String>,
    pub name: String,
    pub ty: MirType,
    /// Synthesized zero-arg function that evaluates the global's initial value.
    pub init_fn: FnId,
}

impl MirModule {
    /// Resolves `(span, combined_line)` (falling back to `fn_span` for synthetic statements)
    /// into its true source file name and 1-based file-local line number.
    #[must_use]
    pub fn resolve_loc(&self, span: Span, combined_line: u32, fn_span: Span) -> (&str, u32) {
        if self.source_files.is_empty() {
            return (&self.file_name, combined_line);
        }
        let offset = if span.start != 0 || span.end != 0 {
            span.start
        } else {
            fn_span.start
        };
        let entry = self
            .source_files
            .iter()
            .find(|f| offset >= f.start && offset <= f.end)
            .or_else(|| self.source_files.last());
        let Some(f) = entry else {
            return (&self.file_name, combined_line);
        };
        let local_line = if combined_line >= f.start_line && combined_line > 0 {
            combined_line - f.start_line + 1
        } else {
            combined_line
        };
        (&f.name, local_line)
    }

    /// Returns a trimmed single-line source snippet for `span`, or `None` if unavailable or too long.
    #[must_use]
    pub fn source_expr(&self, span: Span) -> Option<&str> {
        let raw = self.source.get(span.start..span.end)?.trim();
        if raw.is_empty() || raw.contains('\n') || raw.len() > 60 {
            return None;
        }
        Some(raw)
    }

    /// Returns `true` if `ty` owns nothing and copies freely,
    /// reading the `is_copy` flags decided by `denim-sema`.
    #[must_use]
    pub fn is_copy_type(&self, ty: &MirType) -> bool {
        ty.is_copy(&self.structs, &self.enums)
    }

    /// Returns `true` if `ty` owns resources that need cleanup on drop,
    /// reading the `needs_drop` flags decided by `denim-sema`.
    #[must_use]
    pub fn needs_drop(&self, ty: &MirType) -> bool {
        ty.needs_drop(&self.structs, &self.enums)
    }

    /// Whether `ty` holds an `Atomic` or `Lock` in place, so a read must reach the original.
    #[must_use]
    pub fn holds_cell(&self, ty: &MirType) -> bool {
        holds_cell(ty, &self.structs, &self.enums)
    }

    /// Returns `true` if dropping a value of `ty` can run a `drop` written in Denim,
    /// which may read whatever that value borrows.
    #[must_use]
    pub fn drop_runs_user_code(&self, ty: &MirType) -> bool {
        self.drop_runs_user_code_inner(ty, &mut HashSet::new(), &mut HashSet::new())
    }

    fn drop_runs_user_code_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::Array { elem: inner, .. }
            | MirType::Option(inner)
            | MirType::List { elem: inner }
            | MirType::Ref { inner }
            | MirType::Lock { inner }
            | MirType::Atomic { inner } => self.drop_runs_user_code_inner(inner, vs, ve),
            MirType::Result { ok, err } => {
                self.drop_runs_user_code_inner(ok, vs, ve)
                    || self.drop_runs_user_code_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                vs.insert(*sid)
                    && self.structs.get(sid.0).is_some_and(|s| {
                        (s.declares_drop && !s.is_std_resource_struct())
                            || s.fields
                                .iter()
                                .any(|f| self.drop_runs_user_code_inner(&f.ty, vs, ve))
                    })
            }
            MirType::Enum(eid) => {
                ve.insert(*eid)
                    && self.enums.get(eid.0).is_some_and(|e| {
                        e.declares_drop
                            || e.variants
                                .iter()
                                .flat_map(|v| &v.fields)
                                .any(|f| self.drop_runs_user_code_inner(&f.ty, vs, ve))
                    })
            }
            _ => false,
        }
    }

    /// Returns `true` if `ty` is a capability or reaches one through fields, elements or
    /// variants. A capability such as `Alloc` borrows whatever made it, even a plain number.
    #[must_use]
    pub fn holds_cap(&self, ty: &MirType) -> bool {
        self.holds_cap_inner(ty, false, &mut HashSet::new(), &mut HashSet::new())
    }

    /// Like `holds_cap`, but stops at a type with a custom `clone`: what a clone of such a
    /// part keeps is decided by that function.
    #[must_use]
    pub fn holds_cap_outside_custom_clone(&self, ty: &MirType) -> bool {
        self.holds_cap_inner(ty, true, &mut HashSet::new(), &mut HashSet::new())
    }

    fn holds_cap_inner(
        &self,
        ty: &MirType,
        skip_custom_clone: bool,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        let skip = skip_custom_clone;
        match ty {
            MirType::Cap(_) => true,
            MirType::Array { elem: inner, .. }
            | MirType::Option(inner)
            | MirType::List { elem: inner }
            | MirType::Ref { inner }
            | MirType::Lock { inner }
            | MirType::Atomic { inner }
            | MirType::Ptr(inner)
            | MirType::ViewPtr { inner, .. } => self.holds_cap_inner(inner, skip, vs, ve),
            MirType::Result { ok, err } => {
                self.holds_cap_inner(ok, skip, vs, ve) || self.holds_cap_inner(err, skip, vs, ve)
            }
            MirType::Struct(sid) => {
                vs.insert(*sid)
                    && self.structs.get(sid.0).is_some_and(|s| {
                        !(skip && (s.clone_fn.is_some() || s.try_clone_fn.is_some()))
                            && s.fields
                                .iter()
                                .any(|f| self.holds_cap_inner(&f.ty, skip, vs, ve))
                    })
            }
            MirType::Enum(eid) => {
                ve.insert(*eid)
                    && self.enums.get(eid.0).is_some_and(|e| {
                        !(skip && (e.clone_fn.is_some() || e.try_clone_fn.is_some()))
                            && e.variants
                                .iter()
                                .flat_map(|v| &v.fields)
                                .any(|f| self.holds_cap_inner(&f.ty, skip, vs, ve))
                    })
            }
            _ => false,
        }
    }

    /// Returns `true` if `ty` is a view `[]T` or contains any view transitively.
    #[must_use]
    pub fn is_view_type(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.is_view_type_inner(ty, &mut vs, &mut ve)
    }

    /// Returns `true` if `ty` may hold a borrowed view, pointer, or string view.
    #[must_use]
    pub fn ty_may_borrow(&self, ty: &MirType) -> bool {
        ty.may_borrow(&self.structs, &self.enums)
    }

    fn is_view_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::View { .. } | MirType::ViewPtr { .. } => true,
            MirType::Ptr(inner)
            | MirType::Array { elem: inner, .. }
            | MirType::Option(inner)
            | MirType::List { elem: inner }
            | MirType::Ref { inner }
            | MirType::Weak { inner }
            | MirType::Lock { inner }
            | MirType::Atomic { inner } => self.is_view_type_inner(inner, vs, ve),
            MirType::Result { ok: a, err: b } => {
                self.is_view_type_inner(a, vs, ve) || self.is_view_type_inner(b, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return false;
                }
                self.structs.get(sid.0).is_some_and(|s| {
                    s.fields
                        .iter()
                        .any(|f| self.is_view_type_inner(&f.ty, vs, ve))
                })
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return false;
                }
                self.enums.get(eid.0).is_some_and(|e| {
                    e.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|f| self.is_view_type_inner(&f.ty, vs, ve))
                    })
                })
            }
            _ => false,
        }
    }

    /// Returns `true` if `ty` is a value that holds a type parameter and no view,
    /// such as `T`, `Option[T]`, `[..]T` or `Result[T, E]`: a value entering
    /// a type parameter borrows nothing, so such a value borrows nothing either.
    #[must_use]
    pub fn holds_type_param_without_view(&self, ty: &MirType) -> bool {
        ty.contains_type_param() && !self.is_view_type(ty) && !ty.contains_fn_or_cap()
    }

    /// Returns `true` if struct `sid` is a view struct.
    #[must_use]
    pub fn is_view_struct(&self, sid: StructId) -> bool {
        self.is_view_type(&MirType::Struct(sid))
    }

    /// Returns `true` if `fid` is a user-defined custom `eq` method on any struct, enum, or distinct type.
    #[must_use]
    pub fn is_custom_eq_fn(&self, fid: FnId) -> bool {
        self.structs.iter().any(|s| s.eq_fn == Some(fid))
            || self.enums.iter().any(|e| e.eq_fn == Some(fid))
            || self.distincts.iter().any(|d| d.eq_fn == Some(fid))
    }

    /// Returns `true` if `ty` is a `MutPtr[T]` or contains one transitively.
    #[must_use]
    pub fn contains_mut_ptr(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.contains_mut_ptr_inner(ty, &mut vs, &mut ve)
    }

    fn contains_mut_ptr_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::ViewPtr { mutable: true, .. } | MirType::RawMutPtr(_) | MirType::RawPtr(_) => {
                true
            }
            MirType::Ptr(inner)
            | MirType::Array { elem: inner, .. }
            | MirType::Option(inner)
            | MirType::List { elem: inner }
            | MirType::Ref { inner }
            | MirType::Weak { inner }
            | MirType::Lock { inner }
            | MirType::Atomic { inner } => self.contains_mut_ptr_inner(inner, vs, ve),
            MirType::Result { ok: a, err: b } => {
                self.contains_mut_ptr_inner(a, vs, ve) || self.contains_mut_ptr_inner(b, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return false;
                }
                self.structs.get(sid.0).is_some_and(|s| {
                    s.fields
                        .iter()
                        .any(|f| self.contains_mut_ptr_inner(&f.ty, vs, ve))
                })
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return false;
                }
                self.enums.get(eid.0).is_some_and(|e| {
                    e.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|f| self.contains_mut_ptr_inner(&f.ty, vs, ve))
                    })
                })
            }
            _ => false,
        }
    }

    /// Collects all functions transitively called or referenced from `roots` and global initializers.
    #[must_use]
    pub fn collect_reachable_fns(&self, roots: &[FnId]) -> HashSet<FnId> {
        let mut reachable = HashSet::new();
        let mut stack: Vec<FnId> = roots.to_vec();
        for g in &self.globals {
            stack.push(g.init_fn);
        }
        let push_op = |op: &super::Operand, stack: &mut Vec<FnId>, reachable: &HashSet<FnId>| {
            if let super::Operand::FnRef(fid) = op
                && !reachable.contains(fid)
            {
                stack.push(*fid);
            }
        };
        while let Some(fid) = stack.pop() {
            if !reachable.insert(fid) {
                continue;
            }
            let Some(f) = self.functions.get(fid.0) else {
                continue;
            };
            self.push_drop_fns_in_type(&f.return_type, &mut stack, &reachable);
            for loc in &f.locals {
                self.push_drop_fns_in_type(&loc.ty, &mut stack, &reachable);
            }
            for bb in &f.blocks {
                for stmt in &bb.stmts {
                    match stmt {
                        super::MirStmt::Call { callee, args, .. } => {
                            if !reachable.contains(callee) {
                                stack.push(*callee);
                            }
                            for a in args {
                                push_op(a, &mut stack, &reachable);
                            }
                        }
                        super::MirStmt::CallIndirect { callee, args, .. } => {
                            push_op(callee, &mut stack, &reachable);
                            for a in args {
                                push_op(a, &mut stack, &reachable);
                            }
                        }
                        super::MirStmt::Assign { rvalue, .. } => {
                            rvalue.visit_operands(|op| push_op(op, &mut stack, &reachable));
                            self.push_implicit_fns_in_rvalue(rvalue, &mut stack, &reachable);
                        }
                        super::MirStmt::Check { fact, .. } => {
                            if let super::CheckFact::Panic { parts }
                            | super::CheckFact::Assert { message: parts, .. } = fact.as_ref()
                            {
                                push_format_part_fns(parts, &mut stack, &reachable);
                            }
                        }
                        super::MirStmt::Print { parts, .. } => {
                            push_format_part_fns(parts, &mut stack, &reachable);
                        }
                        super::MirStmt::ListPush { value, .. }
                        | super::MirStmt::ListInsert { value, .. }
                        | super::MirStmt::AtomicStore { value, .. }
                        | super::MirStmt::LockSet { value, .. }
                        | super::MirStmt::RawWrite { value, .. } => {
                            push_op(value, &mut stack, &reachable);
                        }
                        _ => {}
                    }
                }
                if let super::Terminator::Return(Some(op)) = &bb.terminator {
                    push_op(op, &mut stack, &reachable);
                }
            }
        }
        reachable
    }

    /// Pushes the functions that `rvalue` calls without naming them in an operand: a closure's
    /// body, and the `eq`, `clone`, formatting and writer functions of the types it works on.
    pub(crate) fn push_implicit_fns_in_rvalue(
        &self,
        rvalue: &super::Rvalue,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        match rvalue {
            super::Rvalue::MakeClosure { fn_id, .. } => {
                if !reachable.contains(fn_id) {
                    stack.push(*fn_id);
                }
                self.push_closure_clone_fns(*fn_id, stack, reachable);
            }
            super::Rvalue::Binary {
                op: denim_sema::BinaryOp::Eq | denim_sema::BinaryOp::NotEq,
                operand_ty,
                ..
            } => self.push_eq_fns_in_type(operand_ty, stack, reachable),
            super::Rvalue::ValueClone { ty, .. }
            | super::Rvalue::ValueTryClone { ty, .. }
            | super::Rvalue::CloneIn { ty, .. }
            | super::Rvalue::TryCloneIn { ty, .. }
            | super::Rvalue::ListClone { elem_ty: ty, .. }
            | super::Rvalue::ListTryClone { elem_ty: ty, .. }
            | super::Rvalue::RefMakeMut { inner_ty: ty, .. }
            | super::Rvalue::RefTryMakeMut { inner_ty: ty, .. } => {
                self.push_clone_fns_in_type(ty, stack, reachable);
            }
            super::Rvalue::Format { kind, parts } => {
                if let super::FormatKind::Writer { write_fn, .. } = kind
                    && !reachable.contains(write_fn)
                {
                    stack.push(*write_fn);
                }
                push_format_part_fns(parts, stack, reachable);
            }
            _ => {}
        }
    }

    /// Pushes all custom `eq` functions reachable from structural equality on `ty`.
    pub fn push_eq_fns_in_type(
        &self,
        ty: &MirType,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.push_eq_fns_in_type_inner(ty, &mut vs, &mut ve, stack, reachable);
    }

    fn push_eq_fns_in_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        match ty {
            MirType::Array { elem: inner, .. }
            | MirType::View { elem: inner }
            | MirType::List { elem: inner }
            | MirType::Option(inner)
            | MirType::Ref { inner }
            | MirType::Ptr(inner)
            | MirType::ViewPtr { inner, .. } => {
                self.push_eq_fns_in_type_inner(inner, vs, ve, stack, reachable);
            }
            MirType::Result { ok, err } => {
                self.push_eq_fns_in_type_inner(ok, vs, ve, stack, reachable);
                self.push_eq_fns_in_type_inner(err, vs, ve, stack, reachable);
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return;
                }
                if let Some(s) = self.structs.get(sid.0) {
                    if let Some(fid) = s.eq_fn {
                        if !reachable.contains(&fid) {
                            stack.push(fid);
                        }
                        return;
                    }
                    for f in &s.fields {
                        self.push_eq_fns_in_type_inner(&f.ty, vs, ve, stack, reachable);
                    }
                }
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                if let Some(e) = self.enums.get(eid.0) {
                    if let Some(fid) = e.eq_fn {
                        if !reachable.contains(&fid) {
                            stack.push(fid);
                        }
                        return;
                    }
                    for v in &e.variants {
                        for f in &v.fields {
                            self.push_eq_fns_in_type_inner(&f.ty, vs, ve, stack, reachable);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Pushes all custom `drop` functions reachable when dropping a value of type `ty`.
    pub fn push_drop_fns_in_type(
        &self,
        ty: &MirType,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.push_drop_fns_in_type_inner(ty, &mut vs, &mut ve, stack, reachable);
    }

    fn push_drop_fns_in_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        match ty {
            MirType::Array { elem: inner, .. }
            | MirType::View { elem: inner }
            | MirType::List { elem: inner }
            | MirType::Option(inner)
            | MirType::Ref { inner }
            | MirType::Weak { inner }
            | MirType::Lock { inner }
            | MirType::Atomic { inner }
            | MirType::Ptr(inner)
            | MirType::ViewPtr { inner, .. } => {
                self.push_drop_fns_in_type_inner(inner, vs, ve, stack, reachable);
            }
            MirType::Result { ok, err } => {
                self.push_drop_fns_in_type_inner(ok, vs, ve, stack, reachable);
                self.push_drop_fns_in_type_inner(err, vs, ve, stack, reachable);
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return;
                }
                if let Some(s) = self.structs.get(sid.0) {
                    if !s.is_std_resource_struct()
                        && let Some(fid) = s.drop_fn
                        && !reachable.contains(&fid)
                    {
                        stack.push(fid);
                    }
                    for f in &s.fields {
                        self.push_drop_fns_in_type_inner(&f.ty, vs, ve, stack, reachable);
                    }
                }
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                if let Some(e) = self.enums.get(eid.0) {
                    if let Some(fid) = e.drop_fn
                        && !reachable.contains(&fid)
                    {
                        stack.push(fid);
                    }
                    for v in &e.variants {
                        for f in &v.fields {
                            self.push_drop_fns_in_type_inner(&f.ty, vs, ve, stack, reachable);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Cloning an `own` closure clones each value it captured, so their `clone` functions are needed.
    pub fn push_closure_clone_fns(
        &self,
        closure: FnId,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        let func = &self.functions[closure.0];
        if func.is_own_closure {
            for c in &func.closure_captures {
                self.push_clone_fns_in_type(&c.ty, stack, reachable);
            }
        }
    }

    /// Pushes all custom `clone` / `try_clone` functions reachable when cloning `ty`.
    pub fn push_clone_fns_in_type(
        &self,
        ty: &MirType,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.push_clone_fns_in_type_inner(ty, &mut vs, &mut ve, stack, reachable);
    }

    fn push_clone_fns_in_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        stack: &mut Vec<FnId>,
        reachable: &HashSet<FnId>,
    ) {
        match ty {
            MirType::Array { elem: inner, .. }
            | MirType::View { elem: inner }
            | MirType::List { elem: inner }
            | MirType::Option(inner)
            | MirType::Ptr(inner)
            | MirType::ViewPtr { inner, .. } => {
                self.push_clone_fns_in_type_inner(inner, vs, ve, stack, reachable);
            }
            MirType::Result { ok, err } => {
                self.push_clone_fns_in_type_inner(ok, vs, ve, stack, reachable);
                self.push_clone_fns_in_type_inner(err, vs, ve, stack, reachable);
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return;
                }
                if let Some(s) = self.structs.get(sid.0) {
                    if s.clone_fn.is_some() || s.try_clone_fn.is_some() {
                        if let Some(fid) = s.clone_fn
                            && !reachable.contains(&fid)
                        {
                            stack.push(fid);
                        }
                        if let Some(fid) = s.try_clone_fn
                            && !reachable.contains(&fid)
                        {
                            stack.push(fid);
                        }
                        return;
                    }
                    for f in &s.fields {
                        self.push_clone_fns_in_type_inner(&f.ty, vs, ve, stack, reachable);
                    }
                }
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                if let Some(e) = self.enums.get(eid.0) {
                    if e.clone_fn.is_some() || e.try_clone_fn.is_some() {
                        if let Some(fid) = e.clone_fn
                            && !reachable.contains(&fid)
                        {
                            stack.push(fid);
                        }
                        if let Some(fid) = e.try_clone_fn
                            && !reachable.contains(&fid)
                        {
                            stack.push(fid);
                        }
                        return;
                    }
                    for v in &e.variants {
                        for f in &v.fields {
                            self.push_clone_fns_in_type_inner(&f.ty, vs, ve, stack, reachable);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Returns `true` if `ty` or a value it holds defines `drop` and no `clone`, so no copy of
    /// it can be written.
    #[must_use]
    pub fn drops_without_clone(&self, ty: &MirType) -> bool {
        self.drops_without_clone_inner(ty, &mut HashSet::new(), &mut HashSet::new())
    }

    fn drops_without_clone_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::Array { elem: inner, .. }
            | MirType::List { elem: inner }
            | MirType::Option(inner) => self.drops_without_clone_inner(inner, vs, ve),
            MirType::Result { ok, err } => {
                self.drops_without_clone_inner(ok, vs, ve)
                    || self.drops_without_clone_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                vs.insert(*sid)
                    && self.structs.get(sid.0).is_some_and(|s| {
                        s.clone_fn.is_none()
                            && s.try_clone_fn.is_none()
                            && (s.declares_drop
                                || s.fields
                                    .iter()
                                    .any(|f| self.drops_without_clone_inner(&f.ty, vs, ve)))
                    })
            }
            MirType::Enum(eid) => {
                ve.insert(*eid)
                    && self.enums.get(eid.0).is_some_and(|e| {
                        e.clone_fn.is_none()
                            && e.try_clone_fn.is_none()
                            && (e.declares_drop
                                || e.variants
                                    .iter()
                                    .flat_map(|v| &v.fields)
                                    .any(|f| self.drops_without_clone_inner(&f.ty, vs, ve)))
                    })
            }
            _ => false,
        }
    }

    /// Returns `true` if `ty` or any transitively owned component defines custom `clone`/`try_clone`.
    #[must_use]
    pub fn has_custom_clone(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.has_custom_clone_inner(ty, &mut vs, &mut ve)
    }

    fn has_custom_clone_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::Array { elem: inner, .. }
            | MirType::List { elem: inner }
            | MirType::Option(inner)
            | MirType::Ptr(inner) => self.has_custom_clone_inner(inner, vs, ve),
            MirType::Result { ok, err } => {
                self.has_custom_clone_inner(ok, vs, ve) || self.has_custom_clone_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return false;
                }
                self.structs.get(sid.0).is_some_and(|s| {
                    s.clone_fn.is_some()
                        || s.try_clone_fn.is_some()
                        || s.fields
                            .iter()
                            .any(|f| self.has_custom_clone_inner(&f.ty, vs, ve))
                })
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return false;
                }
                self.enums.get(eid.0).is_some_and(|e| {
                    e.clone_fn.is_some()
                        || e.try_clone_fn.is_some()
                        || e.variants.iter().any(|v| {
                            v.fields
                                .iter()
                                .any(|f| self.has_custom_clone_inner(&f.ty, vs, ve))
                        })
                })
            }
            _ => false,
        }
    }
}

fn push_format_part_fns(
    parts: &[super::MirPrintPart],
    stack: &mut Vec<FnId>,
    reachable: &HashSet<FnId>,
) {
    for p in parts {
        if let super::MirPrintPart::Value {
            format_fn: Some(fid),
            ..
        } = p
            && !reachable.contains(fid)
        {
            stack.push(*fid);
        }
    }
}

/// Metadata for a lowered `type Name = distinct T` declaration (used for method naming/mangling).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirDistinct {
    pub id: DistinctId,
    pub pkg: Option<String>,
    pub name: String,
    pub eq_fn: Option<FnId>,
}

/// A lowered enum layout (tagged union).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEnum {
    pub id: EnumId,
    pub pkg: Option<String>,
    pub name: String,
    pub is_generic_template: bool,
    pub c_name: Option<String>,
    pub variants: Vec<MirEnumVariant>,
    /// True iff this enum was synthesized for an inferred error set `Result[T, _]`.
    pub is_error_set: bool,
    /// Decided by `denim-sema`: true iff this enum owns nothing.
    pub is_copy: bool,
    /// Decided by `denim-sema`: true iff this enum owns resources needing drop.
    pub needs_drop: bool,
    pub eq_fn: Option<FnId>,
    pub drop_fn: Option<FnId>,
    /// The type declares a `drop`. Unlike `drop_fn` this holds for an instance inside a
    /// generic body, whose `drop` is not compiled yet.
    pub declares_drop: bool,
    pub clone_fn: Option<FnId>,
    pub try_clone_fn: Option<FnId>,
}

/// One variant of a lowered MIR enum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEnumVariant {
    pub name: String,
    pub fields: Vec<MirField>,
}

/// A lowered struct layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirStruct {
    pub id: StructId,
    pub pkg: Option<String>,
    pub name: String,
    pub is_generic_template: bool,
    pub c_name: Option<String>,
    pub fields: Vec<MirField>,
    /// True for runtime-owned resource handles like `io.Stream` that close on drop.
    pub is_resource: bool,
    /// Decided by `denim-sema`: true iff this struct owns nothing.
    pub is_copy: bool,
    /// Decided by `denim-sema`: true iff this struct owns resources needing drop.
    pub needs_drop: bool,
    pub eq_fn: Option<FnId>,
    pub drop_fn: Option<FnId>,
    /// The type declares a `drop`. Unlike `drop_fn` this holds for an instance inside a
    /// generic body, whose `drop` is not compiled yet.
    pub declares_drop: bool,
    pub clone_fn: Option<FnId>,
    pub try_clone_fn: Option<FnId>,
    /// Synthetic `__check_rule_S` function checking all rules of this struct, if any.
    pub rule_check_fn: Option<FnId>,
    /// Ordered list of rules checked by `rule_check_fn`.
    pub rules: Vec<MirStructRule>,
    /// Field indices participating in any field rule, field element rule, or struct invariant.
    pub ruled_fields: Vec<usize>,
    /// Field indices referenced by another field's rule or by a struct-level invariant.
    pub cross_ruled_fields: Vec<usize>,
}

/// Bound operand inside a struct rule (`MirStructRule`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStructBound {
    Int(i128, IntKind),
    Const(ConstId),
    Field(usize),
}

/// One rule checked by a struct's synthetic `__check_rule_S` function, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStructRule {
    FieldCmp {
        field_idx: usize,
        op: MirRuleCmpOp,
        rhs: MirStructBound,
    },
    FieldRange {
        field_idx: usize,
        lo: MirStructBound,
        hi: MirStructBound,
        inclusive: bool,
    },
    FieldElem {
        field_idx: usize,
        callee: FnId,
        spec: MirElemRuleSpec,
        extra_args: Vec<MirStructBound>,
    },
    Invariant {
        head_stmts: Vec<MirStmt>,
        head_terminator: Option<Terminator>,
        tail_blocks: Vec<BasicBlock>,
        continue_block: Option<BlockId>,
        local_count: usize,
    },
}

impl MirStruct {
    /// Returns `true` for the runtime-backed `std` resource handles whose C drop
    /// body is emitted directly by `cgen` instead of calling their empty `drop` stub.
    #[must_use]
    pub fn is_std_resource_struct(&self) -> bool {
        matches!(
            (self.pkg.as_deref(), self.name.as_str()),
            (Some("std_io"), "Stream") | (Some("std_fs"), "SimDir") | (Some("std_sim"), "Disk")
        )
    }

    /// Returns `true` if `field_idx` participates in any rule or invariant of this struct.
    #[must_use]
    pub fn is_ruled_field(&self, field_idx: usize) -> bool {
        self.ruled_fields.contains(&field_idx)
    }

    /// Returns `true` if `field_idx` affects another field's rule or a struct-level invariant.
    #[must_use]
    pub fn is_cross_ruled_field(&self, field_idx: usize) -> bool {
        self.cross_ruled_fields.contains(&field_idx)
    }
}

/// Comparison operator inside a lowered element rule (`MirElemRule::Cmp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MirRuleCmpOp {
    Eq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
}

/// Bound operand inside a lowered element rule (`MirElemRule`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirRuleBound {
    Int(i128),
    Local(MirLocalId),
    SelfField(usize),
    Place(Place),
}

/// Canonical element rule carried by a collection local, field, constant, or return.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirElemRule {
    Range {
        lo: MirRuleBound,
        hi: MirRuleBound,
        inclusive: bool,
    },
    Cmp {
        op: MirRuleCmpOp,
        rhs: MirRuleBound,
    },
    Nested {
        depth: u8,
        inner: Box<MirElemRule>,
    },
}

/// Bound operand inside a synthetic element-rule check function (`MirElemRuleSpec`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MirElemBoundSpec {
    Int(i128),
    Param(usize),
}

/// Canonical element rule checked by a synthetic `__check_elem_rule_*` function.
/// Parameter 0 is the element value; any `Param(k)` bounds are extra read parameters.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MirElemRuleSpec {
    Range {
        lo: MirElemBoundSpec,
        hi: MirElemBoundSpec,
        inclusive: bool,
    },
    Cmp {
        op: MirRuleCmpOp,
        rhs: MirElemBoundSpec,
    },
}

/// One field of a MIR struct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirField {
    pub name: String,
    pub ty: MirType,
    pub elem_rule: Option<MirElemRule>,
    /// True if this field's type in the generic template was or contained a type parameter `T`.
    pub enters_type_param: bool,
}

/// A lowered top-level constant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirConst {
    pub id: ConstId,
    pub pkg: Option<String>,
    pub name: String,
    pub ty: MirType,
    pub elem_rule: Option<MirElemRule>,
    pub init: MirConstInit,
}

/// Compile-time constant initializer representable directly in C11.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirConstInit {
    Int(i128, IntKind),
    Float(u64, FloatKind),
    Bool(bool),
    String(String),
    Array {
        elem_ty: MirType,
        elems: Vec<MirConstInit>,
    },
    ArrayZero {
        len: usize,
        elem_ty: MirType,
    },
    Struct {
        struct_id: StructId,
        fields: Vec<(usize, MirConstInit)>,
    },
    EnumVariant {
        enum_id: EnumId,
        variant_idx: usize,
        args: Vec<MirConstInit>,
    },
    OptionSome(Box<MirConstInit>),
    OptionNone,
    ResultOk(Option<Box<MirConstInit>>),
    ResultErr(Box<MirConstInit>),
}

impl MirConstInit {
    #[must_use]
    pub fn from_const_value(val: &ConstValue, ty: &MirType) -> Option<Self> {
        match (val, ty) {
            (ConstValue::Int(v), MirType::Int(k)) => Some(Self::Int(*v, *k)),
            (ConstValue::Float(bits, fk), MirType::Float(tk)) if fk == tk => {
                Some(Self::Float(*bits, *fk))
            }
            (ConstValue::Bool(b), MirType::Bool) => Some(Self::Bool(*b)),
            (ConstValue::String(s), MirType::String) => Some(Self::String(s.clone())),
            _ => None,
        }
    }
}

/// One parameter type inside a `MirType::Fn`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MirFnParamType {
    pub mode: ParamMode,
    pub ty: MirType,
}

/// Concrete types in MIR.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MirType {
    Int(IntKind),
    Float(FloatKind),
    Bool,
    String,
    Void,
    Array {
        len: usize,
        elem: Box<MirType>,
    },
    View {
        elem: Box<MirType>,
    },
    /// Growable owned heap list (`[..]T`).
    List {
        elem: Box<MirType>,
    },
    /// ARC-managed shared reference (`ref T`).
    Ref {
        inner: Box<MirType>,
    },
    /// Non-owning weak reference (`weak T`).
    Weak {
        inner: Box<MirType>,
    },
    /// Atomic scalar cell (`Atomic[T]`).
    Atomic {
        inner: Box<MirType>,
    },
    /// Mutex-guarded interior cell (`Lock[T]`).
    Lock {
        inner: Box<MirType>,
    },
    /// Function or closure value (`fn(...) -> R` or `mut fn(...) -> R`).
    Fn {
        is_mut: bool,
        params: Vec<MirFnParamType>,
        ret: Box<MirType>,
    },
    Struct(StructId),
    Enum(EnumId),
    Option(Box<MirType>),
    Result {
        ok: Box<MirType>,
        err: Box<MirType>,
    },
    /// Mutable borrow pointer used for `mut` parameters, `mut self`, and `for mut` bindings.
    Ptr(Box<MirType>),
    /// User-level borrowed pointer (`Ptr[T]` when `mutable == false`, `MutPtr[T]` when `true`).
    ViewPtr {
        inner: Box<MirType>,
        mutable: bool,
    },
    /// Raw non-null const pointer (`RawPtr[T]`, `const T*`).
    RawPtr(Box<MirType>),
    /// Raw non-null mutable pointer (`RawMutPtr[T]`, `T*`).
    RawMutPtr(Box<MirType>),
    /// Built-in capability handle (`Fs`, `Net`, `Proc`, `Vars`, `Clock`, `Random`, `Alloc`).
    Cap(CapKind),
    /// Generic type parameter (appears only inside `is_generic_template` functions).
    TypeParam {
        id: TypeParamId,
        is_copy: bool,
    },
}

impl MirType {
    /// Returns `true` if `self` is a `View`, `ViewPtr`, `String`, a capability, or transitively
    /// contains one.
    #[must_use]
    pub fn may_borrow(&self, structs: &[MirStruct], enums: &[MirEnum]) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.may_borrow_inner(structs, enums, &mut vs, &mut ve)
    }

    fn may_borrow_inner(
        &self,
        structs: &[MirStruct],
        enums: &[MirEnum],
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match self {
            Self::View { .. }
            | Self::ViewPtr { .. }
            | Self::String
            | Self::RawPtr(_)
            | Self::RawMutPtr(_)
            | Self::Cap(_) => true,
            Self::Ptr(inner)
            | Self::Array { elem: inner, .. }
            | Self::Option(inner)
            | Self::List { elem: inner }
            | Self::Ref { inner }
            | Self::Weak { inner }
            | Self::Lock { inner }
            | Self::Atomic { inner } => inner.may_borrow_inner(structs, enums, vs, ve),
            Self::Result { ok: a, err: b } => {
                a.may_borrow_inner(structs, enums, vs, ve)
                    || b.may_borrow_inner(structs, enums, vs, ve)
            }
            Self::Struct(sid) => {
                if !vs.insert(*sid) {
                    return false;
                }
                structs.get(sid.0).is_some_and(|s| {
                    s.fields
                        .iter()
                        .any(|f| f.ty.may_borrow_inner(structs, enums, vs, ve))
                })
            }
            Self::Enum(eid) => {
                if !ve.insert(*eid) {
                    return false;
                }
                enums.get(eid.0).is_some_and(|e| {
                    e.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|f| f.ty.may_borrow_inner(structs, enums, vs, ve))
                    })
                })
            }
            _ => false,
        }
    }

    /// Returns `true` if `self` is or contains a `TypeParam`.
    #[must_use]
    pub fn contains_type_param(&self) -> bool {
        match self {
            Self::TypeParam { .. } => true,
            Self::Array { elem: inner, .. }
            | Self::View { elem: inner }
            | Self::List { elem: inner }
            | Self::Ref { inner }
            | Self::Weak { inner }
            | Self::Atomic { inner }
            | Self::Lock { inner }
            | Self::Option(inner)
            | Self::Ptr(inner)
            | Self::ViewPtr { inner, .. }
            | Self::RawPtr(inner)
            | Self::RawMutPtr(inner) => inner.contains_type_param(),
            Self::Result { ok: a, err: b } => a.contains_type_param() || b.contains_type_param(),
            Self::Fn { params, ret, .. } => {
                params.iter().any(|p| p.ty.contains_type_param()) || ret.contains_type_param()
            }
            _ => false,
        }
    }

    /// Returns `true` if `self` is or contains a function value or a capability,
    /// either of which may borrow.
    #[must_use]
    pub fn contains_fn_or_cap(&self) -> bool {
        match self {
            Self::Fn { .. } | Self::Cap(_) => true,
            Self::Array { elem: inner, .. }
            | Self::View { elem: inner }
            | Self::List { elem: inner }
            | Self::Ref { inner }
            | Self::Weak { inner }
            | Self::Atomic { inner }
            | Self::Lock { inner }
            | Self::Option(inner)
            | Self::Ptr(inner)
            | Self::ViewPtr { inner, .. }
            | Self::RawPtr(inner)
            | Self::RawMutPtr(inner) => inner.contains_fn_or_cap(),
            Self::Result { ok: a, err: b } => a.contains_fn_or_cap() || b.contains_fn_or_cap(),
            _ => false,
        }
    }

    #[must_use]
    pub const fn as_int(&self) -> Option<IntKind> {
        match self {
            Self::Int(k) => Some(*k),
            _ => None,
        }
    }

    #[must_use]
    pub const fn as_float(&self) -> Option<FloatKind> {
        match self {
            Self::Float(k) => Some(*k),
            _ => None,
        }
    }

    /// Returns `true` if this type owns nothing and copies freely,
    /// reading the `is_copy` flags decided by `denim-sema` on struct/enum declarations.
    #[must_use]
    pub fn is_copy(&self, structs: &[MirStruct], enums: &[MirEnum]) -> bool {
        match self {
            Self::Int(_)
            | Self::Float(_)
            | Self::Bool
            | Self::Void
            | Self::View { .. }
            | Self::Ptr(_)
            | Self::ViewPtr { mutable: false, .. }
            | Self::RawPtr(_)
            | Self::RawMutPtr(_) => true,
            Self::ViewPtr { mutable: true, .. } => false,
            Self::String
            | Self::List { .. }
            | Self::Ref { .. }
            | Self::Weak { .. }
            | Self::Atomic { .. }
            | Self::Lock { .. }
            | Self::Fn { .. }
            | Self::Cap(_) => false,
            Self::Array { elem, .. } | Self::Option(elem) => elem.is_copy(structs, enums),
            Self::Result { ok, err } => ok.is_copy(structs, enums) && err.is_copy(structs, enums),
            Self::Struct(sid) => structs.get(sid.0).is_none_or(|s| s.is_copy),
            Self::Enum(eid) => enums.get(eid.0).is_none_or(|e| e.is_copy),
            Self::TypeParam { is_copy, .. } => *is_copy,
        }
    }

    /// Returns `true` if this type owns resources needing cleanup on drop,
    /// reading the `needs_drop` flags decided by `denim-sema` on struct/enum declarations.
    #[must_use]
    pub fn needs_drop(&self, structs: &[MirStruct], enums: &[MirEnum]) -> bool {
        match self {
            Self::String
            | Self::List { .. }
            | Self::Ref { .. }
            | Self::Weak { .. }
            | Self::Fn { .. }
            | Self::Cap(_) => true,
            Self::Lock { inner } | Self::Array { elem: inner, .. } | Self::Option(inner) => {
                inner.needs_drop(structs, enums)
            }
            Self::Result { ok, err } => {
                ok.needs_drop(structs, enums) || err.needs_drop(structs, enums)
            }
            Self::Struct(sid) => structs.get(sid.0).is_some_and(|s| s.needs_drop),
            Self::Enum(eid) => enums.get(eid.0).is_some_and(|e| e.needs_drop),
            Self::TypeParam { is_copy, .. } => !*is_copy,
            _ => false,
        }
    }
}

/// Metadata for one captured variable in a synthesized closure function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirClosureCapture {
    pub local: MirLocalId,
    pub name: String,
    pub ty: MirType,
    pub mutable: bool,
    pub by_move: bool,
}

/// Provenance recorded on a monomorphized concrete MIR copy of a generic function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirInstantiation {
    pub template_fn: FnId,
    pub call_span: Span,
    pub call_line: u32,
}

/// A MIR function represented as a control-flow graph of basic blocks.
/// Pure, side-effect-free entry assumption atom extracted from `EntryAssume` checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirFactAtom {
    Place(Place),
    Len(Place),
    Int(i128, IntKind),
    Shl(Box<MirFactAtom>, Box<MirFactAtom>, IntKind),
}

/// Pure comparison guaranteed to hold on function entry (for backend `assume` hints).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEntryFact {
    pub lhs: MirFactAtom,
    pub op: denim_sema::BinaryOp,
    pub rhs: MirFactAtom,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFn {
    pub id: FnId,
    pub vis_pub: bool,
    pub pkg: Option<String>,
    pub name: String,
    pub owner: Option<TypeOwner>,
    pub is_generic_template: bool,
    pub type_params: Vec<HirTypeParam>,
    pub c_name: Option<String>,
    pub instantiated_from: Option<MirInstantiation>,
    pub params: Vec<MirLocalId>,
    /// Passing mode for each entry in `params` (`Read`, `Mut`, or `Own`).
    pub param_modes: Vec<ParamMode>,
    /// True for each `own` parameter whose template type was or contained a type parameter `T`.
    pub param_enters_type_param: Vec<bool>,
    pub return_type: MirType,
    /// True if this closure returns into a generic type parameter `T`.
    pub returns_type_param: bool,
    /// True if this function declares an explicit return rule.
    pub has_declared_return_rule: bool,
    /// Lowered element rule on a returned collection (`-> [..]CodeLen`), if any.
    pub return_elem_rule: Option<MirElemRule>,
    /// True if this function is part of a built-in `std.*` package.
    pub is_std: bool,
    /// `int` width rule of the package that defines this function.
    pub int_width: IntWidth,
    /// True if this function is a synthesized `test "name" { ... }` body.
    pub is_test: bool,
    pub locals: Vec<MirLocal>,
    pub blocks: Vec<BasicBlock>,
    /// True if synthesized from an arrow closure.
    pub is_closure: bool,
    /// True if synthesized from an `own (...) => ...` closure.
    pub is_own_closure: bool,
    /// Captures passed via the closure environment pointer (empty for normal fns).
    pub closure_captures: Vec<MirClosureCapture>,
    /// True if synthesized as a top-level global initializer.
    pub is_global_init: bool,
    /// If `Some(sid)`, this is the synthetic `__check_rule_S` function for struct `sid`.
    pub rule_check_struct: Option<StructId>,
    /// If `Some(spec)`, this is a synthetic `__check_elem_rule_*` function checking one
    /// element against `spec`.
    pub rule_check_elem: Option<MirElemRuleSpec>,
    /// If `Some(spec)`, this is a synthetic `__check_coll_rule_*` function checking every
    /// element of a collection against `spec`.
    pub rule_check_coll: Option<MirElemRuleSpec>,
    /// `(entry_bb, after_bb)` regions for `test assert(...)` statements so `denim-lower`
    /// can bypass the entire condition evaluation and its checks in non-test builds.
    pub test_assert_regions: Vec<(BlockId, BlockId)>,
    /// `(entry_bb, after_bb)` regions for prover-only `EntryAssume` instantiations so
    /// `denim-lower` bypasses them unconditionally before C codegen.
    pub entry_assume_regions: Vec<(BlockId, BlockId)>,
    /// Pure entry comparisons extracted from `EntryAssume` checks before erasure.
    pub entry_facts: Vec<MirEntryFact>,
    /// What the source asks of a caller, in order: the span of each parameter whose type has a
    /// rule and of each top `assert`. The `EntryAssume` checks they become carry the same span.
    pub written_reqs: Vec<Span>,
    pub span: Span,
    /// 1-based source line where this function or closure begins.
    pub decl_line: u32,
}

impl MirFn {
    /// Whether what it needs is checked inside it, since the compiler calls it where nobody
    /// wrote a call, see [`denim_sema::hir::is_called_by_compiler`].
    #[must_use]
    pub fn checks_its_own_requirements(&self) -> bool {
        self.owner.is_some() && denim_sema::hir::is_called_by_compiler(&self.name)
    }

    /// Returns `true` if this function is a synthetic struct-rule or element-rule check helper.
    #[must_use]
    pub fn is_rule_check_fn(&self) -> bool {
        self.rule_check_struct.is_some()
            || self.rule_check_elem.is_some()
            || self.rule_check_coll.is_some()
    }

    /// Human-readable name for user-facing reports and diagnostics (never `__closure_N`).
    #[must_use]
    pub fn display_name(&self, structs: &[MirStruct], enums: &[MirEnum]) -> String {
        self.display_name_with_distincts(structs, enums, &[])
    }

    /// Human-readable name including `distinct` type owners.
    #[must_use]
    pub fn display_name_with_distincts(
        &self,
        structs: &[MirStruct],
        enums: &[MirEnum],
        distincts: &[MirDistinct],
    ) -> String {
        if self.is_closure {
            return format!("the closure on line {}", self.decl_line);
        }
        if self.is_global_init
            && let Some(gname) = self.name.strip_prefix("__global_init_")
        {
            return format!("global `{gname}`");
        }
        match self.owner {
            Some(TypeOwner::Struct(sid)) => format!("{}.{}", structs[sid.0].name, self.name),
            Some(TypeOwner::Enum(eid)) => format!("{}.{}", enums[eid.0].name, self.name),
            Some(TypeOwner::Distinct(did)) => distincts.get(did.0).map_or_else(
                || self.name.clone(),
                |d| format!("{}.{}", d.name, self.name),
            ),
            Some(TypeOwner::BuiltinString) => format!("string.{}", self.name),
            Some(TypeOwner::BuiltinAlloc) => format!("Alloc.{}", self.name),
            Some(TypeOwner::BuiltinBytes) => format!("[]u8.{}", self.name),
            Some(TypeOwner::BuiltinInt(k)) => format!("{}.{}", k.name(), self.name),
            None => self.name.clone(),
        }
    }
}

/// A local slot (parameter, user local, or compiler temporary).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirLocal {
    pub id: MirLocalId,
    pub name: String,
    pub ty: MirType,
    pub is_param: bool,
    pub is_temp: bool,
    pub is_mut: bool,
    pub mode: ParamMode,
    /// True if `denim-check` classifies this local as ghost.
    pub is_ghost: bool,
    /// True if this local was bound by `with [mut] name := ...`.
    pub is_with_loan: bool,
    /// True if this local is a read-only borrowed alias (`for`, read-only `with`, non-temp `switch`)
    /// that does not own its value and cannot be moved out of.
    pub is_borrowed: bool,
    /// Cleanup-order declaration depth (`spec/core-soundness.md`): 0 for globals/params/captures,
    /// 1 at fn body entry, +1 per nested block/with/loop/arm, and +1 after each local destructor
    /// or `defer`; statement temporaries sit at `stmt_depth + 1` without raising the outer depth.
    pub decl_depth: u32,
    /// Original source expression text for compiler temporaries (used in proof reports
    /// so compiler-made names like `_t6` never leak into user-facing diagnostics).
    pub source_expr: Option<String>,
    pub elem_rule: Option<MirElemRule>,
    pub decl_span: Span,
    pub decl_line: u32,
}

/// One basic block in a MIR function's CFG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: BlockId,
    pub stmts: Vec<MirStmt>,
    pub terminator: Terminator,
    /// 1-based source line of `terminator` (0 if synthetic).
    pub term_line: u32,
    /// Exact source span of `terminator` (e.g. `return v`).
    pub term_span: Span,
    /// Active scoped allocator (`with Alloc = a`) holder local at entry to this block.
    pub alloc_holder: Option<MirLocalId>,
    /// True if this block executes inside `with Alloc.none { ... }`.
    pub in_alloc_none: bool,
}

/// Whether `ty` holds an `Atomic` or `Lock` in place (not behind a list, `ref` or pointer).
#[must_use]
pub fn holds_cell(ty: &MirType, structs: &[MirStruct], enums: &[MirEnum]) -> bool {
    match ty {
        MirType::Atomic { .. } | MirType::Lock { .. } => true,
        MirType::Array { elem: inner, .. } | MirType::Option(inner) => {
            holds_cell(inner, structs, enums)
        }
        MirType::Result { ok, err } => {
            holds_cell(ok, structs, enums) || holds_cell(err, structs, enums)
        }
        MirType::Struct(sid) => structs[sid.0]
            .fields
            .iter()
            .any(|f| holds_cell(&f.ty, structs, enums)),
        MirType::Enum(eid) => enums[eid.0]
            .variants
            .iter()
            .any(|v| v.fields.iter().any(|f| holds_cell(&f.ty, structs, enums))),
        _ => false,
    }
}
