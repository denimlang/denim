//! Lowering checked HIR into CFG MIR with 1-based source line numbers.

mod builder;
mod calls;
mod closure;
mod conds;
mod consts;
mod contracts;
mod control;
mod distinct_eq;
mod expr;
mod key_hash;
mod loops;
mod loops_term;
mod methods;
mod places;
pub(crate) mod recursion;
mod stmt;
mod switch;

pub use recursion::{stack_needs, unproved_std_recursion};

use std::collections::HashMap;

use denim_sema::hir::{
    HirBlock, HirDistinct, HirFn, HirGlobal, HirModule, HirStmt, HirStmtKind, HirUnsafeSiteKind,
};
use denim_sema::{FnId, LocalId, ParamMode, Span, Type};

use crate::ir::{
    BlockId, MirCBindings, MirCCall, MirConst, MirDistinct, MirEnum, MirEnumVariant, MirExtern,
    MirField, MirFn, MirFnParamType, MirGlobal, MirLocalId, MirModule, MirStruct, MirTest, MirType,
    MirUnsafeSite, MirUnsafeSiteKind,
};

use self::builder::{DeferScope, FnBuilder, LoopTargets, ScopeCleanup};
use self::consts::lower_const;

/// Options controlling MIR lowering.
#[derive(Debug, Clone, Copy, Default)]
pub struct LowerOptions {
    /// Emit linear back-edge termination checks on `for cond` / `for {}` loops, and the same
    /// checks on recursive calls outside std.
    /// Enabled only under `[checks] unproved = "error"` so default builds never trap `for {}` loops.
    pub check_termination: bool,
    /// Also emit termination checks on `std` loops (used when checking `std` itself under `unproved = "error"`).
    pub check_std_termination: bool,
}

/// Program point inside a MIR function where a hover target span was lowered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HoverProbeResult {
    pub block: BlockId,
    pub stmt_idx: usize,
}

/// Output of lowering a single HIR function with a hover probe (used only by `--hover`).
pub struct SingleFnLower {
    pub module: MirModule,
    pub hover_point: Option<HoverProbeResult>,
    pub local_map: HashMap<LocalId, (MirLocalId, bool)>,
    pub self_local: Option<(MirLocalId, bool)>,
}

/// Lowers only `target_fn` (leaving empty stubs for other functions) while recording the
/// exact `(block, stmt_idx)` where `hover_probe` was lowered.
#[must_use]
pub fn lower_single_fn_with_probe(
    file_name: impl Into<String>,
    source: &str,
    hir: &HirModule,
    target_fn: FnId,
    hover_probe: Span,
) -> SingleFnLower {
    let line_index = LineIndex::new(source);
    let file_name = file_name.into();
    let structs = lower_structs(hir);
    let enums = lower_enums(hir);
    let distincts = lower_distincts(hir);
    let consts: Vec<MirConst> = hir
        .consts
        .iter()
        .map(|c| lower_const(c, &hir.consts, &hir.distincts, &hir.type_alias_rules))
        .collect();
    let (fn_sigs, entry_fn) = collect_fn_sigs(hir);

    let base_fn_count = hir.functions.len();
    let mut extra_fns: Vec<MirFn> = Vec::new();
    let mut wrapper_map: HashMap<FnId, FnId> = HashMap::new();
    let mut elem_rule_fns: HashMap<contracts::elems::ElemRuleFnKey, FnId> = HashMap::new();
    let mut next_loan_id: u32 = 1;

    let mut hover_point = None;
    let mut local_map = HashMap::new();
    let mut self_local = None;

    let mut functions: Vec<MirFn> = hir
        .functions
        .iter()
        .map(|f| {
            if f.id == target_fn {
                let mut builder = FnBuilder::new(
                    f,
                    hir,
                    source,
                    &structs,
                    &enums,
                    &line_index,
                    &fn_sigs,
                    base_fn_count,
                    &mut extra_fns,
                    &mut wrapper_map,
                    &mut elem_rule_fns,
                    &mut next_loan_id,
                );
                builder.hover_probe = Some(hover_probe);
                let meta = builder.lower_fn_with_meta(f);
                hover_point = meta.hover_point;
                local_map = meta.local_map;
                self_local = meta.self_local;
                meta.func
            } else {
                stub_mir_fn(f, &hir.distincts, &line_index)
            }
        })
        .collect();
    functions.extend(extra_fns);

    let module = MirModule {
        file_name,
        source: source.to_string(),
        source_files: Vec::new(),
        structs,
        enums,
        distincts,
        consts,
        globals: Vec::new(),
        functions,
        tests: Vec::new(),
        entry_fn,
        test_harness: false,
        pin_64_bit: hir.pin_64_bit,
        unsafe_sites: Vec::new(),
        c_bindings: MirCBindings::default(),
        exposure: crate::MirExposure::default(),
    };
    SingleFnLower {
        module,
        hover_point,
        local_map,
        self_local,
    }
}

fn stub_mir_fn(f: &HirFn, distincts: &[HirDistinct], line_index: &LineIndex) -> MirFn {
    MirFn {
        id: f.id,
        vis_pub: f.vis == denim_sema::Visibility::Pub,
        pkg: f.pkg.clone(),
        name: f.name.clone(),
        owner: f.owner,
        is_generic_template: f.is_generic_template,
        type_params: f
            .type_params
            .iter()
            .map(|id| denim_sema::HirTypeParam {
                id: *id,
                name: String::new(),
                bound: None,
                span: f.span,
            })
            .collect(),
        c_name: f.c_name.clone(),
        instantiated_from: f
            .instantiated_from
            .as_ref()
            .map(|i| crate::ir::MirInstantiation {
                template_fn: i.template_fn,
                call_span: i.call_span,
                call_line: 0,
            }),
        params: Vec::new(),
        param_modes: Vec::new(),
        param_enters_type_param: Vec::new(),
        return_type: lower_type(&f.return_type, distincts),
        returns_type_param: false,
        has_declared_return_rule: f.return_rule.is_some(),
        return_elem_rule: None,
        is_std: f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")),
        int_width: f.int_width,
        is_test: false,
        locals: Vec::new(),
        blocks: Vec::new(),
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        entry_facts: Vec::new(),
        written_reqs: Vec::new(),
        span: f.span,
        decl_line: line_index.line_of(f.span.start),
    }
}

/// Lowers a type-checked `HirModule` into `MirModule` with default options.
#[must_use]
pub fn lower(file_name: impl Into<String>, source: &str, hir: &HirModule) -> MirModule {
    lower_with_options(file_name, source, hir, LowerOptions::default())
}

/// Lowers a type-checked `HirModule` into `MirModule` with explicit options.
#[must_use]
pub fn lower_with_options(
    file_name: impl Into<String>,
    source: &str,
    hir: &HirModule,
    options: LowerOptions,
) -> MirModule {
    let line_index = LineIndex::new(source);
    let file_name = file_name.into();
    let mut structs = lower_structs(hir);
    let enums = lower_enums(hir);
    let distincts = lower_distincts(hir);
    let consts: Vec<MirConst> = hir
        .consts
        .iter()
        .map(|c| lower_const(c, &hir.consts, &hir.distincts, &hir.type_alias_rules))
        .collect();
    let (fn_sigs, entry_fn) = collect_fn_sigs(hir);

    let base_fn_count = hir.functions.len();
    let mut extra_fns: Vec<MirFn> = Vec::new();
    let mut wrapper_map: HashMap<FnId, FnId> = HashMap::new();
    let mut elem_rule_fns: HashMap<contracts::elems::ElemRuleFnKey, FnId> = HashMap::new();
    let mut next_loan_id: u32 = 1;

    contracts::structs::build_struct_rule_check_fns(
        hir,
        source,
        &mut structs,
        &enums,
        &line_index,
        &fn_sigs,
        base_fn_count,
        &mut extra_fns,
        &mut wrapper_map,
        &mut elem_rule_fns,
        &mut next_loan_id,
    );

    let test_fn_ids: std::collections::HashSet<FnId> = hir.tests.iter().map(|t| t.fn_id).collect();
    let mut functions: Vec<MirFn> = hir
        .functions
        .iter()
        .map(|f| {
            let mut builder = FnBuilder::new(
                f,
                hir,
                source,
                &structs,
                &enums,
                &line_index,
                &fn_sigs,
                base_fn_count,
                &mut extra_fns,
                &mut wrapper_map,
                &mut elem_rule_fns,
                &mut next_loan_id,
            );
            builder.check_termination = options.check_termination;
            builder.check_std_termination = options.check_std_termination;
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
        &mut wrapper_map,
        &mut elem_rule_fns,
        &mut next_loan_id,
    );
    functions.extend(extra_fns);
    // A C function has parameters and no body. Without blocks, the prover and the
    // certifier know nothing about what it returns or writes.
    for c in &hir.c_externs {
        functions[c.fn_id.0].blocks.clear();
    }

    let tests = hir
        .tests
        .iter()
        .map(|t| MirTest {
            name: t.name.clone(),
            fn_id: t.fn_id,
            span: t.span,
        })
        .collect();

    let mut module = MirModule {
        file_name,
        source: source.to_string(),
        source_files: Vec::new(),
        structs,
        enums,
        distincts,
        consts,
        globals,
        functions,
        tests,
        entry_fn,
        test_harness: false,
        pin_64_bit: hir.pin_64_bit,
        unsafe_sites: lower_unsafe_sites(hir, &line_index),
        c_bindings: lower_c_bindings(hir),
        exposure: crate::MirExposure::default(),
    };
    if options.check_termination {
        recursion::add_recursion_checks(&mut module);
    }
    module.exposure = crate::exposure::analyze(&module);
    module
}

fn lower_c_bindings(hir: &HirModule) -> MirCBindings {
    MirCBindings {
        externs: hir
            .c_externs
            .iter()
            .map(|c| MirExtern {
                fn_id: c.fn_id,
                pkg: c.pkg.clone(),
                shown: c.shown.clone(),
                c_name: c.c_name.clone(),
                caps: c.caps.clone(),
                span: c.span,
            })
            .collect(),
        calls: hir
            .c_calls
            .iter()
            .map(|c| MirCCall {
                name: c.name.clone(),
                span: c.span,
            })
            .collect(),
    }
}

fn lower_unsafe_sites(hir: &HirModule, line_index: &LineIndex) -> Vec<MirUnsafeSite> {
    hir.unsafe_sites
        .iter()
        .map(|s| MirUnsafeSite {
            kind: match s.kind {
                HirUnsafeSiteKind::Fn => MirUnsafeSiteKind::Fn,
                HirUnsafeSiteKind::Block => MirUnsafeSiteKind::Block,
            },
            name: s.name.clone(),
            pkg: s.pkg.clone(),
            span: s.span,
            line: line_index.line_of(s.span.start),
            is_std: s.is_std,
        })
        .collect()
}

pub(super) fn pkg_int_width(hir: &HirModule, pkg: Option<&str>) -> denim_sema::IntWidth {
    if let Some(f) = hir.functions.iter().find(|f| f.pkg.as_deref() == pkg) {
        return f.int_width;
    }
    if pkg.is_none() && hir.pin_64_bit {
        denim_sema::IntWidth::Pin64
    } else {
        denim_sema::IntWidth::Portable32Or64
    }
}

fn lower_structs(hir: &HirModule) -> Vec<MirStruct> {
    hir.structs
        .iter()
        .map(|s| MirStruct {
            id: s.id,
            pkg: s.pkg.clone(),
            name: s.name.clone(),
            is_generic_template: s.is_generic_template,
            c_name: s.c_name.clone(),
            fields: s
                .fields
                .iter()
                .map(|f| MirField {
                    name: f.name.clone(),
                    ty: lower_type(&f.ty, &hir.distincts),
                    elem_rule: if s.is_generic_template {
                        None
                    } else {
                        contracts::elems::lower_static_hir_elem_rule(
                            f.elem_rule.as_ref(),
                            &f.ty,
                            &hir.consts,
                            &hir.distincts,
                            &hir.type_alias_rules,
                            Some(&s.fields),
                        )
                    },
                    enters_type_param: f.enters_type_param,
                })
                .collect(),
            is_resource: s.is_resource,
            is_copy: s.is_copy,
            needs_drop: s.needs_drop,
            eq_fn: concrete_hook_fn(hir, s.is_generic_template, s.eq_fn),
            drop_fn: concrete_hook_fn(hir, s.is_generic_template, s.drop_fn),
            declares_drop: s.drop_fn.is_some(),
            clone_fn: concrete_hook_fn(hir, s.is_generic_template, s.clone_fn),
            try_clone_fn: concrete_hook_fn(hir, s.is_generic_template, s.try_clone_fn),
            rule_check_fn: None,
            rules: Vec::new(),
            ruled_fields: Vec::new(),
            cross_ruled_fields: Vec::new(),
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
            is_generic_template: e.is_generic_template,
            c_name: e.c_name.clone(),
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
                            ty: lower_type(&f.ty, &hir.distincts),
                            elem_rule: if e.is_generic_template {
                                None
                            } else {
                                contracts::elems::lower_static_hir_elem_rule(
                                    None,
                                    &f.ty,
                                    &hir.consts,
                                    &hir.distincts,
                                    &hir.type_alias_rules,
                                    None,
                                )
                            },
                            enters_type_param: f.enters_type_param,
                        })
                        .collect(),
                })
                .collect(),
            is_error_set: e.is_error_set,
            is_copy: e.is_copy,
            needs_drop: e.needs_drop,
            eq_fn: concrete_hook_fn(hir, e.is_generic_template, e.eq_fn),
            drop_fn: concrete_hook_fn(hir, e.is_generic_template, e.drop_fn),
            declares_drop: e.drop_fn.is_some(),
            clone_fn: concrete_hook_fn(hir, e.is_generic_template, e.clone_fn),
            try_clone_fn: concrete_hook_fn(hir, e.is_generic_template, e.try_clone_fn),
        })
        .collect()
}

fn concrete_hook_fn(hir: &HirModule, is_template_type: bool, fid: Option<FnId>) -> Option<FnId> {
    let id = fid?;
    if !is_template_type
        && hir
            .functions
            .get(id.0)
            .is_some_and(|f| f.is_generic_template)
    {
        return None;
    }
    Some(id)
}

fn lower_distincts(hir: &HirModule) -> Vec<MirDistinct> {
    hir.distincts
        .iter()
        .map(|d| MirDistinct {
            id: d.id,
            pkg: d.pkg.clone(),
            name: d.name.clone(),
            eq_fn: d.eq_fn,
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
    wrapper_map: &mut HashMap<FnId, FnId>,
    elem_rule_fns: &mut HashMap<contracts::elems::ElemRuleFnKey, FnId>,
    next_loan_id: &mut u32,
) -> Vec<MirGlobal> {
    let mut globals = Vec::with_capacity(hir.globals.len());
    for g in &hir.globals {
        let slot_idx = extra_fns.len();
        let init_fn_id = FnId(base_fn_count + slot_idx);
        extra_fns.push(MirFn {
            id: init_fn_id,
            vis_pub: false,
            pkg: g.pkg.clone(),
            name: format!("__global_init_{}", g.name),
            owner: None,
            is_generic_template: false,
            type_params: Vec::new(),
            c_name: None,
            instantiated_from: None,
            params: Vec::new(),
            param_modes: Vec::new(),
            param_enters_type_param: Vec::new(),
            return_type: MirType::Void,
            returns_type_param: false,
            has_declared_return_rule: false,
            return_elem_rule: None,
            is_std: false,
            int_width: pkg_int_width(hir, g.pkg.as_deref()),
            is_test: false,
            locals: Vec::new(),
            blocks: Vec::new(),
            is_closure: false,
            is_own_closure: false,
            closure_captures: Vec::new(),
            is_global_init: true,
            rule_check_struct: None,
            rule_check_elem: None,
            rule_check_coll: None,
            test_assert_regions: Vec::new(),
            entry_assume_regions: Vec::new(),
            entry_facts: Vec::new(),
            written_reqs: Vec::new(),
            span: g.span,
            decl_line: line_index.line_of(g.span.start),
        });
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
            wrapper_map,
            elem_rule_fns,
            next_loan_id,
        );
        extra_fns[slot_idx] = init_fn;
        globals.push(MirGlobal {
            id: g.id,
            pkg: g.pkg.clone(),
            name: g.name.clone(),
            ty: lower_type(&g.ty, &hir.distincts),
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
    wrapper_map: &mut HashMap<FnId, FnId>,
    elem_rule_fns: &mut HashMap<contracts::elems::ElemRuleFnKey, FnId>,
    next_loan_id: &mut u32,
) -> MirFn {
    let dummy_fn = HirFn {
        id,
        vis: g.vis,
        pkg: g.pkg.clone(),
        owner: None,
        name: format!("__global_init_{}", g.name),
        is_unsafe: false,
        type_params: Vec::new(),
        is_generic_template: false,
        c_name: None,
        instantiated_from: None,
        receiver: None,
        params: Vec::new(),
        return_type: g.ty.clone(),
        return_rule: None,
        top_stmt_count: 0,
        has_loop: false,
        locals: Vec::new(),
        body: HirBlock {
            stmts: vec![HirStmt {
                kind: HirStmtKind::Return(Some(g.value.clone())),
                span: g.span,
            }],
            span: g.span,
        },
        int_width: pkg_int_width(hir, g.pkg.as_deref()),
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
        wrapper_map,
        elem_rule_fns,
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
        let idx = self
            .line_starts
            .partition_point(|&start| start <= byte_offset);
        u32::try_from(idx.max(1)).unwrap_or(u32::MAX)
    }
}

pub(super) fn lower_type(ty: &Type, distincts: &[HirDistinct]) -> MirType {
    match ty {
        Type::Int(k) => MirType::Int(*k),
        Type::Float(k) => MirType::Float(*k),
        Type::Bool => MirType::Bool,
        Type::String => MirType::String,
        Type::Void | Type::Never | Type::Error => MirType::Void,
        Type::Array { len, elem } => MirType::Array {
            len: *len,
            elem: Box::new(lower_type(elem, distincts)),
        },
        Type::View(elem) => MirType::View {
            elem: Box::new(lower_type(elem, distincts)),
        },
        Type::List(elem) => MirType::List {
            elem: Box::new(lower_type(elem, distincts)),
        },
        Type::Ref(inner) => MirType::Ref {
            inner: Box::new(lower_type(inner, distincts)),
        },
        Type::Weak(inner) => MirType::Weak {
            inner: Box::new(lower_type(inner, distincts)),
        },
        Type::Ptr(inner) => MirType::ViewPtr {
            inner: Box::new(lower_type(inner, distincts)),
            mutable: false,
        },
        Type::MutPtr(inner) => MirType::ViewPtr {
            inner: Box::new(lower_type(inner, distincts)),
            mutable: true,
        },
        Type::RawPtr(inner) => MirType::RawPtr(Box::new(lower_type(inner, distincts))),
        Type::RawMutPtr(inner) => MirType::RawMutPtr(Box::new(lower_type(inner, distincts))),
        Type::Atomic(inner) => MirType::Atomic {
            inner: Box::new(lower_type(inner, distincts)),
        },
        Type::Lock(inner) => MirType::Lock {
            inner: Box::new(lower_type(inner, distincts)),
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
                    ty: lower_type(&p.ty, distincts),
                })
                .collect(),
            ret: Box::new(lower_type(ret, distincts)),
        },
        Type::Struct(id) => MirType::Struct(*id),
        Type::Enum(id) => MirType::Enum(*id),
        Type::Distinct(did) => distincts
            .get(did.0)
            .map_or(MirType::Void, |d| lower_type(&d.repr_ty, distincts)),
        Type::Alias { target, .. } => lower_type(target, distincts),
        Type::Option(inner) => MirType::Option(Box::new(lower_type(inner, distincts))),
        Type::Result { ok, err } => MirType::Result {
            ok: Box::new(lower_type(ok, distincts)),
            err: Box::new(lower_type(err, distincts)),
        },
        Type::Cap(kind) => MirType::Cap(*kind),
        Type::TypeParam { id, is_copy, .. } => MirType::TypeParam {
            id: *id,
            is_copy: *is_copy,
        },
    }
}
