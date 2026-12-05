//! Lowering checked HIR into CFG MIR with 1-based source line numbers.

mod builder;
mod calls;
mod closure;
mod consts;
mod contracts;
mod control;
mod expr;
mod loops;
mod methods;
mod places;
mod stmt;
mod switch;

use std::collections::HashMap;

use proto_sema::hir::{HirBlock, HirFn, HirGlobal, HirModule, HirStmt, HirStmtKind};
use proto_sema::{FnId, ParamMode, Type};

use crate::ir::{
    MirConst, MirEnum, MirEnumVariant, MirField, MirFn, MirFnParamType, MirGlobal, MirModule,
    MirStruct, MirTest, MirType,
};

use self::builder::{DeferScope, FnBuilder, LoopTargets, ScopeCleanup};
use self::consts::lower_const;

/// Lowers a type-checked `HirModule` into `MirModule`.
#[must_use]
pub fn lower(file_name: impl Into<String>, source: &str, hir: &HirModule) -> MirModule {
    let line_index = LineIndex::new(source);
    let file_name = file_name.into();
    let structs = lower_structs(hir);
    let enums = lower_enums(hir);
    let consts: Vec<MirConst> = hir
        .consts
        .iter()
        .map(|c| lower_const(c, &hir.consts))
        .collect();
    let (fn_sigs, entry_fn) = collect_fn_sigs(hir);

    let base_fn_count = hir.functions.len();
    let mut extra_fns: Vec<MirFn> = Vec::new();
    let mut next_loan_id: u32 = 1;

    let test_fn_ids: std::collections::HashSet<FnId> = hir.tests.iter().map(|t| t.fn_id).collect();
    let mut functions: Vec<MirFn> = hir
        .functions
        .iter()
        .map(|f| {
            let builder = FnBuilder::new(
                f,
                hir,
                source,
                &structs,
                &enums,
                &line_index,
                &fn_sigs,
                base_fn_count,
                &mut extra_fns,
                &mut next_loan_id,
            );
            let mut mf = builder.lower_fn(f);
            if test_fn_ids.contains(&f.id) {
                mf.is_test = true;
            }
            mf
        })
        .collect();

    let globals = lower_globals(
        hir,
        source,
        &structs,
        &enums,
        &line_index,
        &fn_sigs,
        base_fn_count,
        &mut extra_fns,
        &mut next_loan_id,
    );
    functions.extend(extra_fns);

    let tests = hir
        .tests
        .iter()
        .map(|t| MirTest {
            name: t.name.clone(),
            fn_id: t.fn_id,
            span: t.span,
        })
        .collect();

    MirModule {
        file_name,
        structs,
        enums,
        consts,
        globals,
        functions,
        tests,
        entry_fn,
        test_harness: false,
    }
}

fn lower_structs(hir: &HirModule) -> Vec<MirStruct> {
    hir.structs
        .iter()
        .map(|s| MirStruct {
            id: s.id,
            pkg: s.pkg.clone(),
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|f| MirField {
                    name: f.name.clone(),
                    ty: lower_type(&f.ty),
                })
                .collect(),
            is_resource: s.is_resource,
            is_copy: s.is_copy,
            needs_drop: s.needs_drop,
        })
        .collect()
}

fn lower_enums(hir: &HirModule) -> Vec<MirEnum> {
    hir.enums
        .iter()
        .map(|e| MirEnum {
            id: e.id,
            pkg: e.pkg.clone(),
            name: e.name.clone(),
            variants: e
                .variants
                .iter()
                .map(|v| MirEnumVariant {
                    name: v.name.clone(),
                    fields: v
                        .fields
                        .iter()
                        .map(|f| MirField {
                            name: f.name.clone(),
                            ty: lower_type(&f.ty),
                        })
                        .collect(),
                })
                .collect(),
            is_error_set: e.is_error_set,
            is_copy: e.is_copy,
            needs_drop: e.needs_drop,
        })
        .collect()
}

pub(super) struct FnSigs {
    pub(super) param_modes: HashMap<FnId, Vec<ParamMode>>,
    pub(super) receiver_mut: HashMap<FnId, bool>,
    pub(super) receiver_mode: HashMap<FnId, ParamMode>,
}

fn collect_fn_sigs(hir: &HirModule) -> (FnSigs, Option<FnId>) {
    let mut param_modes = HashMap::new();
    let mut receiver_mut = HashMap::new();
    let mut receiver_mode = HashMap::new();
    let mut entry_fn = hir.entry_fn;
    for f in &hir.functions {
        if entry_fn.is_none() && f.owner.is_none() && f.name == "main" {
            entry_fn = Some(f.id);
        }
        param_modes.insert(f.id, f.params.iter().map(|p| p.mode).collect());
        receiver_mut.insert(f.id, f.receiver.is_some_and(|r| r.mutable));
        receiver_mode.insert(f.id, f.receiver.map_or(ParamMode::Read, |r| r.mode));
    }
    (
        FnSigs {
            param_modes,
            receiver_mut,
            receiver_mode,
        },
        entry_fn,
    )
}

#[allow(clippy::too_many_arguments)]
fn lower_globals(
    hir: &HirModule,
    source: &str,
    structs: &[MirStruct],
    enums: &[MirEnum],
    line_index: &LineIndex,
    fn_sigs: &FnSigs,
    base_fn_count: usize,
    extra_fns: &mut Vec<MirFn>,
    next_loan_id: &mut u32,
) -> Vec<MirGlobal> {
    let mut globals = Vec::with_capacity(hir.globals.len());
    for g in &hir.globals {
        let init_fn_id = FnId(base_fn_count + extra_fns.len());
        let init_fn = lower_global_init_fn(
            init_fn_id,
            g,
            hir,
            source,
            structs,
            enums,
            line_index,
            fn_sigs,
            base_fn_count,
            extra_fns,
            next_loan_id,
        );
        extra_fns.push(init_fn);
        globals.push(MirGlobal {
            id: g.id,
            pkg: g.pkg.clone(),
            name: g.name.clone(),
            ty: lower_type(&g.ty),
            init_fn: init_fn_id,
        });
    }
    globals
}

#[allow(clippy::too_many_arguments)]
fn lower_global_init_fn(
    id: FnId,
    g: &HirGlobal,
    hir: &HirModule,
    source: &str,
    structs: &[MirStruct],
    enums: &[MirEnum],
    line_index: &LineIndex,
    fn_sigs: &FnSigs,
    base_fn_count: usize,
    extra_fns: &mut Vec<MirFn>,
    next_loan_id: &mut u32,
) -> MirFn {
    let dummy_fn = HirFn {
        id,
        vis: g.vis,
        pkg: g.pkg.clone(),
        owner: None,
        name: format!("__global_init_{}", g.name),
        receiver: None,
        params: Vec::new(),
        return_type: g.ty.clone(),
        return_rule: None,
        top_stmt_count: 0,
        locals: Vec::new(),
        body: HirBlock {
            stmts: vec![HirStmt {
                kind: HirStmtKind::Return(Some(g.value.clone())),
                span: g.span,
            }],
            span: g.span,
        },
        span: g.span,
    };
    let builder = FnBuilder::new(
        &dummy_fn,
        hir,
        source,
        structs,
        enums,
        line_index,
        fn_sigs,
        base_fn_count,
        extra_fns,
        next_loan_id,
    );
    let mut mir_fn = builder.lower_fn(&dummy_fn);
    mir_fn.is_global_init = true;
    mir_fn
}

pub(super) struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    fn new(source: &str) -> Self {
        let mut line_starts = vec![0];
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self { line_starts }
    }

    /// Returns the 1-based line number for `byte_offset`.
    pub(super) fn line_of(&self, byte_offset: usize) -> u32 {
        let idx = self.line_starts.partition_point(|&start| start <= byte_offset);
        u32::try_from(idx.max(1)).unwrap_or(u32::MAX)
    }
}

pub(super) fn lower_type(ty: &Type) -> MirType {
    match ty {
        Type::Int(k) => MirType::Int(*k),
        Type::Bool => MirType::Bool,
        Type::String => MirType::String,
        Type::Void | Type::Never | Type::Error => MirType::Void,
        Type::Array { len, elem } => MirType::Array {
            len: *len,
            elem: Box::new(lower_type(elem)),
        },
        Type::View(elem) => MirType::View {
            elem: Box::new(lower_type(elem)),
        },
        Type::List(elem) => MirType::List {
            elem: Box::new(lower_type(elem)),
        },
        Type::Ref(inner) => MirType::Ref {
            inner: Box::new(lower_type(inner)),
        },
        Type::Weak(inner) => MirType::Weak {
            inner: Box::new(lower_type(inner)),
        },
        Type::Atomic(inner) => MirType::Atomic {
            inner: Box::new(lower_type(inner)),
        },
        Type::Lock(inner) => MirType::Lock {
            inner: Box::new(lower_type(inner)),
        },
        Type::Fn {
            is_mut,
            params,
            ret,
        } => MirType::Fn {
            is_mut: *is_mut,
            params: params
                .iter()
                .map(|p| MirFnParamType {
                    mode: p.mode,
                    ty: lower_type(&p.ty),
                })
                .collect(),
            ret: Box::new(lower_type(ret)),
        },
        Type::Struct(id) => MirType::Struct(*id),
        Type::Enum(id) => MirType::Enum(*id),
        Type::Option(inner) => MirType::Option(Box::new(lower_type(inner))),
        Type::Result { ok, err } => MirType::Result {
            ok: Box::new(lower_type(ok)),
            err: Box::new(lower_type(err)),
        },
        Type::Cap(kind) => MirType::Cap(*kind),
    }
}
