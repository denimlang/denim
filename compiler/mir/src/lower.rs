//! Lowering checked HIR into CFG MIR with 1-based source line numbers.

use std::collections::{HashMap, HashSet};

use proto_sema::hir::{
    HirBlock, HirClosure, HirConst, HirExpr, HirExprKind, HirField, HirFn, HirForKind, HirGlobal,
    HirMethod, HirModule, HirOrFallback, HirPattern, HirStmt, HirStmtKind, HirStringPart,
    HirSwitch, HirTryKind,
};
use proto_sema::{
    AssignOp, BinaryOp, EnumId, FnId, IntKind, LocalId, ParamMode, Span, StructId, Type,
    TypeOwner, UnaryOp,
};

use crate::ir::{
    BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, LoanKind,
    MirCaptureInit, MirClosureCapture, MirConst, MirConstInit, MirEnum, MirEnumVariant, MirField,
    MirFn, MirFnParamType, MirGlobal, MirLocal, MirLocalId, MirModule, MirPrintPart, MirStmt,
    MirStruct, MirType, Operand, PayloadKind, Place, PlaceBase, Projection, Rvalue, Terminator,
};

/// Lowers a type-checked `HirModule` into `MirModule`.
#[must_use]
pub fn lower(file_name: impl Into<String>, source: &str, hir: &HirModule) -> MirModule {
    let line_index = LineIndex::new(source);
    let file_name = file_name.into();

    let structs: Vec<MirStruct> = hir
        .structs
        .iter()
        .map(|s| MirStruct {
            id: s.id,
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|f| MirField {
                    name: f.name.clone(),
                    ty: lower_type(&f.ty),
                })
                .collect(),
        })
        .collect();

    let enums: Vec<MirEnum> = hir
        .enums
        .iter()
        .map(|e| MirEnum {
            id: e.id,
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
        })
        .collect();

    let consts: Vec<MirConst> = hir
        .consts
        .iter()
        .map(|c| lower_const(c, &hir.consts))
        .collect();

    let mut fn_param_mut = HashMap::new();
    let mut fn_param_modes = HashMap::new();
    let mut fn_receiver_mut = HashMap::new();
    let mut fn_receiver_mode = HashMap::new();
    let mut entry_fn = None;
    for f in &hir.functions {
        if f.owner.is_none() && f.name == "main" {
            entry_fn = Some(f.id);
        }
        fn_param_mut.insert(
            f.id,
            f.params.iter().map(|p| p.mutable).collect::<Vec<_>>(),
        );
        fn_param_modes.insert(
            f.id,
            f.params.iter().map(|p| p.mode).collect::<Vec<_>>(),
        );
        fn_receiver_mut.insert(f.id, f.receiver.is_some_and(|r| r.mutable));
        fn_receiver_mode.insert(
            f.id,
            f.receiver.map_or(ParamMode::Read, |r| r.mode),
        );
    }

    let base_fn_count = hir.functions.len();
    let mut extra_fns: Vec<MirFn> = Vec::new();
    let mut next_loan_id: u32 = 1;

    let mut functions: Vec<MirFn> = hir
        .functions
        .iter()
        .map(|f| {
            let builder = FnBuilder::new(
                f,
                source,
                &structs,
                &enums,
                &line_index,
                &fn_param_mut,
                &fn_param_modes,
                &fn_receiver_mut,
                &fn_receiver_mode,
                base_fn_count,
                &mut extra_fns,
                &mut next_loan_id,
            );
            builder.lower_fn(f)
        })
        .collect();

    let mut globals: Vec<MirGlobal> = Vec::with_capacity(hir.globals.len());
    for g in &hir.globals {
        let init_fn_id = FnId(base_fn_count + extra_fns.len());
        let init_fn = lower_global_init_fn(
            init_fn_id,
            g,
            source,
            &structs,
            &enums,
            &line_index,
            &fn_param_mut,
            &fn_param_modes,
            &fn_receiver_mut,
            &fn_receiver_mode,
            base_fn_count,
            &mut extra_fns,
            &mut next_loan_id,
        );
        extra_fns.push(init_fn);
        globals.push(MirGlobal {
            id: g.id,
            name: g.name.clone(),
            ty: lower_type(&g.ty),
            init_fn: init_fn_id,
        });
    }

    functions.extend(extra_fns);

    MirModule {
        file_name,
        structs,
        enums,
        consts,
        globals,
        functions,
        entry_fn,
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_global_init_fn(
    id: FnId,
    g: &HirGlobal,
    source: &str,
    structs: &[MirStruct],
    enums: &[MirEnum],
    line_index: &LineIndex,
    fn_param_mut: &HashMap<FnId, Vec<bool>>,
    fn_param_modes: &HashMap<FnId, Vec<ParamMode>>,
    fn_receiver_mut: &HashMap<FnId, bool>,
    fn_receiver_mode: &HashMap<FnId, ParamMode>,
    base_fn_count: usize,
    extra_fns: &mut Vec<MirFn>,
    next_loan_id: &mut u32,
) -> MirFn {
    let dummy_fn = HirFn {
        id,
        vis: g.vis,
        owner: None,
        name: format!("__global_init_{}", g.name),
        receiver: None,
        params: Vec::new(),
        return_type: g.ty.clone(),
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
        source,
        structs,
        enums,
        line_index,
        fn_param_mut,
        fn_param_modes,
        fn_receiver_mut,
        fn_receiver_mode,
        base_fn_count,
        extra_fns,
        next_loan_id,
    );
    let mut mir_fn = builder.lower_fn(&dummy_fn);
    mir_fn.is_global_init = true;
    mir_fn
}

struct LineIndex {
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
    fn line_of(&self, byte_offset: usize) -> u32 {
        let idx = self.line_starts.partition_point(|&start| start <= byte_offset);
        u32::try_from(idx.max(1)).unwrap_or(u32::MAX)
    }
}

fn lower_type(ty: &Type) -> MirType {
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
        Type::Env => MirType::Env,
        Type::Out => MirType::Out,
    }
}

fn lower_const(c: &HirConst, all_consts: &[HirConst]) -> MirConst {
    let ty = lower_type(&c.ty);
    let init = c
        .const_val
        .as_ref()
        .and_then(|cv| MirConstInit::from_const_value(cv, &ty))
        .unwrap_or_else(|| lower_const_expr(&c.value, &ty, all_consts));

    MirConst {
        id: c.id,
        name: c.name.clone(),
        ty,
        init,
    }
}

fn eval_const_int_mir(expr: &HirExpr, all_consts: &[HirConst]) -> Option<i128> {
    match &expr.kind {
        HirExprKind::IntLit(v) => Some(*v),
        HirExprKind::Const(cid) => match all_consts.get(cid.0).and_then(|c| c.const_val.as_ref()) {
            Some(proto_sema::hir::ConstValue::Int(v)) => Some(*v),
            _ => all_consts
                .get(cid.0)
                .and_then(|c| eval_const_int_mir(&c.value, all_consts)),
        },
        HirExprKind::Widen { expr: inner, .. } => eval_const_int_mir(inner, all_consts),
        HirExprKind::Convert {
            expr: inner, to, ..
        } => {
            let v = eval_const_int_mir(inner, all_consts)?;
            if to.is_wrapping() {
                Some(to.wrap_value(v))
            } else {
                Some(v)
            }
        }
        HirExprKind::Unary { op, expr: inner } => {
            let v = eval_const_int_mir(inner, all_consts)?;
            let k = expr.ty.as_int()?;
            match op {
                UnaryOp::Neg => v.checked_neg(),
                UnaryOp::BitNot => {
                    if k.is_signed() {
                        Some(!v)
                    } else {
                        Some(k.wrap_value(!v))
                    }
                }
                UnaryOp::Not => None,
            }
        }
        HirExprKind::Binary { op, lhs, rhs } => {
            let a = eval_const_int_mir(lhs, all_consts)?;
            let b = eval_const_int_mir(rhs, all_consts)?;
            let k = expr.ty.as_int()?;
            if k.is_wrapping() {
                let ua = u64::try_from(k.wrap_value(a)).ok()?;
                let ub = u64::try_from(k.wrap_value(b)).ok()?;
                let raw: u64 = match op {
                    BinaryOp::Add => ua.wrapping_add(ub),
                    BinaryOp::Sub => ua.wrapping_sub(ub),
                    BinaryOp::Mul => ua.wrapping_mul(ub),
                    BinaryOp::Div if ub != 0 => ua / ub,
                    BinaryOp::Rem if ub != 0 => ua % ub,
                    BinaryOp::BitAnd => ua & ub,
                    BinaryOp::BitOr => ua | ub,
                    BinaryOp::BitXor => ua ^ ub,
                    BinaryOp::Shl => ua.wrapping_shl(u32::try_from(b).ok()?),
                    BinaryOp::Shr => ua >> u32::try_from(b).ok()?,
                    _ => return None,
                };
                return Some(k.wrap_value(i128::from(raw)));
            }
            match op {
                BinaryOp::Add => a.checked_add(b),
                BinaryOp::Sub => a.checked_sub(b),
                BinaryOp::Mul => a.checked_mul(b),
                BinaryOp::Div if b != 0 => a.checked_div(b),
                BinaryOp::Rem if b != 0 => a.checked_rem(b),
                BinaryOp::BitAnd => Some(a & b),
                BinaryOp::BitOr => Some(a | b),
                BinaryOp::BitXor => Some(a ^ b),
                BinaryOp::Shl => a.checked_shl(u32::try_from(b).ok()?),
                BinaryOp::Shr => Some(a >> u32::try_from(b).ok()?),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_bool_mir(expr: &HirExpr, all_consts: &[HirConst]) -> Option<bool> {
    match &expr.kind {
        HirExprKind::BoolLit(b) => Some(*b),
        HirExprKind::Const(cid) => match all_consts.get(cid.0).and_then(|c| c.const_val.as_ref()) {
            Some(proto_sema::hir::ConstValue::Bool(b)) => Some(*b),
            _ => all_consts
                .get(cid.0)
                .and_then(|c| eval_const_bool_mir(&c.value, all_consts)),
        },
        HirExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(!eval_const_bool_mir(inner, all_consts)?),
        HirExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => {
                Some(eval_const_bool_mir(lhs, all_consts)? && eval_const_bool_mir(rhs, all_consts)?)
            }
            BinaryOp::Or => {
                Some(eval_const_bool_mir(lhs, all_consts)? || eval_const_bool_mir(rhs, all_consts)?)
            }
            BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                let a = eval_const_int_mir(lhs, all_consts)?;
                let b = eval_const_int_mir(rhs, all_consts)?;
                Some(match op {
                    BinaryOp::Lt => a < b,
                    BinaryOp::LtEq => a <= b,
                    BinaryOp::Gt => a > b,
                    BinaryOp::GtEq => a >= b,
                    _ => unreachable!(),
                })
            }
            BinaryOp::Eq | BinaryOp::NotEq => {
                let eq = if lhs.ty.as_int().is_some() {
                    eval_const_int_mir(lhs, all_consts)? == eval_const_int_mir(rhs, all_consts)?
                } else if lhs.ty == Type::Bool {
                    eval_const_bool_mir(lhs, all_consts)? == eval_const_bool_mir(rhs, all_consts)?
                } else if lhs.ty == Type::String {
                    eval_const_str_mir(lhs, all_consts)? == eval_const_str_mir(rhs, all_consts)?
                } else {
                    return None;
                };
                Some(if *op == BinaryOp::Eq { eq } else { !eq })
            }
            _ => None,
        },
        _ => None,
    }
}

fn eval_const_str_mir(expr: &HirExpr, all_consts: &[HirConst]) -> Option<String> {
    match &expr.kind {
        HirExprKind::StringLit(s) => Some(s.clone()),
        HirExprKind::Const(cid) => match all_consts.get(cid.0).and_then(|c| c.const_val.as_ref()) {
            Some(proto_sema::hir::ConstValue::String(s)) => Some(s.clone()),
            _ => all_consts
                .get(cid.0)
                .and_then(|c| eval_const_str_mir(&c.value, all_consts)),
        },
        _ => None,
    }
}

fn lower_const_expr(expr: &HirExpr, ty: &MirType, all_consts: &[HirConst]) -> MirConstInit {
    match &expr.kind {
        HirExprKind::IntLit(v) => MirConstInit::Int(*v, ty.as_int().unwrap_or(IntKind::Int)),
        HirExprKind::BoolLit(b) => MirConstInit::Bool(*b),
        HirExprKind::StringLit(s) => MirConstInit::String(s.clone()),
        HirExprKind::Const(cid) => {
            if let Some(c) = all_consts.get(cid.0) {
                if let Some(cv) = &c.const_val
                    && let Some(init) = MirConstInit::from_const_value(cv, ty)
                {
                    return init;
                }
                return lower_const_expr(&c.value, ty, all_consts);
            }
            MirConstInit::Int(0, IntKind::Int)
        }
        HirExprKind::Widen { expr: inner, to, .. }
        | HirExprKind::Convert { expr: inner, to, .. } => {
            if let Some(v) = eval_const_int_mir(expr, all_consts) {
                MirConstInit::Int(v, *to)
            } else {
                lower_const_expr(inner, &MirType::Int(*to), all_consts)
            }
        }
        HirExprKind::Unary { .. } | HirExprKind::Binary { .. } => {
            if let Some(k) = ty.as_int()
                && let Some(v) = eval_const_int_mir(expr, all_consts)
            {
                return MirConstInit::Int(v, k);
            }
            if *ty == MirType::Bool
                && let Some(b) = eval_const_bool_mir(expr, all_consts)
            {
                return MirConstInit::Bool(b);
            }
            MirConstInit::Int(0, IntKind::Int)
        }
        HirExprKind::ArrayLit(elems) => {
            let elem_ty = match ty {
                MirType::Array { elem, .. } => (**elem).clone(),
                _ => MirType::Int(IntKind::Int),
            };
            let lowered = elems
                .iter()
                .map(|e| lower_const_expr(e, &elem_ty, all_consts))
                .collect();
            MirConstInit::Array {
                elem_ty,
                elems: lowered,
            }
        }
        HirExprKind::ArrayZero { len, elem } => MirConstInit::ArrayZero {
            len: *len,
            elem_ty: lower_type(elem),
        },
        HirExprKind::StructLit { struct_id, fields } => {
            let lowered = fields
                .iter()
                .map(|(idx, e)| (*idx, lower_const_expr(e, &lower_type(&e.ty), all_consts)))
                .collect();
            MirConstInit::Struct {
                struct_id: *struct_id,
                fields: lowered,
            }
        }
        HirExprKind::EnumVariant {
            enum_id,
            variant_idx,
            args,
        } => {
            let lowered = args
                .iter()
                .map(|a| lower_const_expr(a, &lower_type(&a.ty), all_consts))
                .collect();
            MirConstInit::EnumVariant {
                enum_id: *enum_id,
                variant_idx: *variant_idx,
                args: lowered,
            }
        }
        HirExprKind::OptionSome(inner) => {
            let inner_ty = match ty {
                MirType::Option(t) => (**t).clone(),
                _ => lower_type(&inner.ty),
            };
            MirConstInit::OptionSome(Box::new(lower_const_expr(inner, &inner_ty, all_consts)))
        }
        HirExprKind::OptionNone => MirConstInit::OptionNone,
        HirExprKind::ResultOk(opt_inner) => {
            let ok_ty = match ty {
                MirType::Result { ok, .. } => (**ok).clone(),
                _ => MirType::Void,
            };
            MirConstInit::ResultOk(
                opt_inner
                    .as_deref()
                    .map(|e| Box::new(lower_const_expr(e, &ok_ty, all_consts))),
            )
        }
        HirExprKind::ResultErr(inner) => {
            let err_ty = match ty {
                MirType::Result { err, .. } => (**err).clone(),
                _ => lower_type(&inner.ty),
            };
            MirConstInit::ResultErr(Box::new(lower_const_expr(inner, &err_ty, all_consts)))
        }
        _ => MirConstInit::Int(0, IntKind::Int),
    }
}

#[derive(Clone, Copy)]
struct LoopTargets {
    break_bb: BlockId,
    continue_bb: BlockId,
    defer_scope_depth: usize,
}

#[derive(Clone)]
enum ScopeCleanup {
    Defer(HirBlock),
    LiveEnd(MirLocalId),
    LoanEnd(u32),
}

struct DeferScope {
    cleanups: Vec<ScopeCleanup>,
}

struct FnBuilder<'a, 'b> {
    source: &'a str,
    structs: &'a [MirStruct],
    enums: &'a [MirEnum],
    line_index: &'a LineIndex,
    fn_param_mut: &'a HashMap<FnId, Vec<bool>>,
    fn_param_modes: &'a HashMap<FnId, Vec<ParamMode>>,
    fn_receiver_mut: &'a HashMap<FnId, bool>,
    fn_receiver_mode: &'a HashMap<FnId, ParamMode>,
    base_fn_count: usize,
    extra_fns: &'b mut Vec<MirFn>,
    next_loan_id: &'b mut u32,

    locals: Vec<MirLocal>,
    immutable_locals: HashSet<MirLocalId>,
    params: Vec<MirLocalId>,
    param_modes: Vec<ParamMode>,
    hir_local_map: HashMap<LocalId, (MirLocalId, bool)>,
    self_local: Option<(MirLocalId, bool, MirType)>,
    return_type: MirType,

    blocks: Vec<BasicBlock>,
    current_bb: BlockId,
    terminated: bool,
    loop_stack: Vec<LoopTargets>,
    defer_scopes: Vec<DeferScope>,
    /// Loans owned by temporary borrowing closures evaluated as call arguments;
    /// ended immediately after the enclosing `Call` / `CallIndirect` completes.
    call_temp_loans: Vec<Vec<u32>>,
    /// `(entry_bb, after_bb)` regions for `test assert(...)` so non-test builds skip them entirely.
    test_assert_regions: Vec<(BlockId, BlockId)>,
    temp_counter: usize,
    current_line: u32,
    current_span: Span,
}

impl<'a, 'b> FnBuilder<'a, 'b> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        hir_fn: &HirFn,
        source: &'a str,
        structs: &'a [MirStruct],
        enums: &'a [MirEnum],
        line_index: &'a LineIndex,
        fn_param_mut: &'a HashMap<FnId, Vec<bool>>,
        fn_param_modes: &'a HashMap<FnId, Vec<ParamMode>>,
        fn_receiver_mut: &'a HashMap<FnId, bool>,
        fn_receiver_mode: &'a HashMap<FnId, ParamMode>,
        base_fn_count: usize,
        extra_fns: &'b mut Vec<MirFn>,
        next_loan_id: &'b mut u32,
    ) -> Self {
        let mut builder = Self {
            source,
            structs,
            enums,
            line_index,
            fn_param_mut,
            fn_param_modes,
            fn_receiver_mut,
            fn_receiver_mode,
            base_fn_count,
            extra_fns,
            next_loan_id,
            locals: Vec::new(),
            immutable_locals: HashSet::new(),
            params: Vec::new(),
            param_modes: Vec::new(),
            hir_local_map: HashMap::new(),
            self_local: None,
            return_type: lower_type(&hir_fn.return_type),
            blocks: Vec::new(),
            current_bb: BlockId(0),
            terminated: false,
            loop_stack: Vec::new(),
            defer_scopes: Vec::new(),
            call_temp_loans: Vec::new(),
            test_assert_regions: Vec::new(),
            temp_counter: 0,
            current_line: 0,
            current_span: Span::new(0, 0),
        };

        let entry = builder.new_block();
        builder.current_bb = entry;

        // Add `self` / `mut self` / `own self` as the first parameter for methods.
        if let (Some(owner), Some(recv)) = (hir_fn.owner, hir_fn.receiver) {
            let owner_ty = match owner {
                TypeOwner::Struct(sid) => MirType::Struct(sid),
                TypeOwner::Enum(eid) => MirType::Enum(eid),
            };
            let param_ty = if recv.mutable {
                MirType::Ptr(Box::new(owner_ty.clone()))
            } else {
                owner_ty.clone()
            };
            let id = builder.alloc_local_full(
                "self".to_string(),
                param_ty,
                true,
                false,
                recv.mutable,
                recv.mode,
                false,
                None,
                recv.span,
            );
            builder.params.push(id);
            builder.param_modes.push(recv.mode);
            builder.self_local = Some((id, recv.mutable, owner_ty));
        }

        // Add explicit parameters.
        for p in &hir_fn.params {
            let base_ty = lower_type(&p.ty);
            // Every `mut` parameter (including `[]T` views) is passed by pointer so both
            // element mutations and view rebinding (`v = other`) update the caller's variable.
            let by_ptr = p.mutable;
            let param_ty = if by_ptr {
                MirType::Ptr(Box::new(base_ty))
            } else {
                base_ty
            };
            let id = builder.alloc_local_full(
                p.name.clone(),
                param_ty,
                true,
                false,
                p.mutable,
                p.mode,
                false,
                None,
                p.span,
            );
            if !p.mutable {
                builder.immutable_locals.insert(id);
            }
            builder.params.push(id);
            builder.param_modes.push(p.mode);
            builder.hir_local_map.insert(p.local_id, (id, by_ptr));
        }

        builder
    }

    fn is_copy_type(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.is_copy_type_inner(ty, &mut vs, &mut ve)
    }

    fn is_copy_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::Int(_)
            | MirType::Bool
            | MirType::String
            | MirType::Void
            | MirType::View { .. }
            | MirType::Ptr(_)
            | MirType::Env
            | MirType::Out => true,
            MirType::List { .. }
            | MirType::Ref { .. }
            | MirType::Weak { .. }
            | MirType::Atomic { .. }
            | MirType::Lock { .. }
            | MirType::Fn { .. } => false,
            MirType::Array { elem, .. } | MirType::Option(elem) => {
                self.is_copy_type_inner(elem, vs, ve)
            }
            MirType::Result { ok, err } => {
                self.is_copy_type_inner(ok, vs, ve) && self.is_copy_type_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return true;
                }
                self.structs
                    .get(sid.0)
                    .is_none_or(|s| s.fields.iter().all(|f| self.is_copy_type_inner(&f.ty, vs, ve)))
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return true;
                }
                self.enums.get(eid.0).is_none_or(|e| {
                    e.variants
                        .iter()
                        .all(|v| v.fields.iter().all(|f| self.is_copy_type_inner(&f.ty, vs, ve)))
                })
            }
        }
    }

    fn needs_drop(&self, ty: &MirType) -> bool {
        !self.is_copy_type(ty) && !matches!(ty, MirType::Atomic { .. })
    }

    fn fresh_loan_id(&mut self) -> u32 {
        let id = *self.next_loan_id;
        *self.next_loan_id += 1;
        id
    }

    fn push_live_end(&mut self, id: MirLocalId) {
        if let Some(scope) = self.defer_scopes.last_mut() {
            scope.cleanups.push(ScopeCleanup::LiveEnd(id));
        }
    }

    fn push_loan_end(&mut self, loan_id: u32) {
        if let Some(scope) = self.defer_scopes.last_mut() {
            scope.cleanups.push(ScopeCleanup::LoanEnd(loan_id));
        }
    }

    fn alloc_local(&mut self, name: String, ty: MirType, is_param: bool, is_temp: bool) -> MirLocalId {
        self.alloc_local_with_source(name, ty, is_param, is_temp, None)
    }

    fn alloc_local_with_source(
        &mut self,
        name: String,
        ty: MirType,
        is_param: bool,
        is_temp: bool,
        source_expr: Option<String>,
    ) -> MirLocalId {
        self.alloc_local_full(
            name,
            ty,
            is_param,
            is_temp,
            false,
            ParamMode::Read,
            false,
            source_expr,
            Span::new(0, 0),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_local_full(
        &mut self,
        name: String,
        ty: MirType,
        is_param: bool,
        is_temp: bool,
        is_mut: bool,
        mode: ParamMode,
        is_with_loan: bool,
        source_expr: Option<String>,
        decl_span: Span,
    ) -> MirLocalId {
        let id = MirLocalId(self.locals.len());
        let decl_line = if decl_span.start > 0 || decl_span.end > 0 {
            self.line_index.line_of(decl_span.start)
        } else {
            self.current_line
        };
        self.locals.push(MirLocal {
            id,
            name,
            ty,
            is_param,
            is_temp,
            is_mut,
            mode,
            is_ghost: false,
            is_with_loan,
            is_borrowed: false,
            scope_depth: u32::try_from(self.defer_scopes.len()).unwrap_or(u32::MAX),
            source_expr,
            decl_span,
            decl_line,
        });
        id
    }

    fn alloc_temp(&mut self, ty: MirType) -> MirLocalId {
        self.alloc_temp_named(ty, None)
    }

    fn alloc_temp_named(&mut self, ty: MirType, source_expr: Option<String>) -> MirLocalId {
        let n = self.temp_counter;
        self.temp_counter += 1;
        let should_drop = self.needs_drop(&ty);
        let id = self.alloc_local_with_source(format!("_t{n}"), ty, false, true, source_expr);
        if should_drop {
            self.push_live_end(id);
        }
        id
    }

    fn source_expr_for_span(&self, span: Span) -> Option<String> {
        let raw = self.source.get(span.start..span.end)?.trim();
        if raw.is_empty() || raw.contains('\n') || raw.len() > 60 {
            return None;
        }
        Some(raw.to_string())
    }

    fn place_source_name(&self, place: &Place) -> Option<String> {
        let mut s = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                let loc = &self.locals[id.0];
                if loc.is_temp {
                    loc.source_expr.clone()?
                } else {
                    loc.name.clone()
                }
            }
            PlaceBase::Global(gid) => format!("global#{}", gid.0),
        };
        for proj in &place.projections {
            match proj {
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let fname = &self.structs[struct_id.0].fields[*field_idx].name;
                    s.push('.');
                    s.push_str(fname);
                }
                Projection::Index { index, .. } => {
                    let idx_s = self.operand_source_name(index)?;
                    s.push('[');
                    s.push_str(&idx_s);
                    s.push(']');
                }
                Projection::RefDeref { .. } => {}
            }
        }
        Some(s)
    }

    fn operand_source_name(&self, op: &Operand) -> Option<String> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place_source_name(p),
            Operand::ConstInt(v, _) => Some(v.to_string()),
            Operand::ConstBool(b) => Some(b.to_string()),
            Operand::ConstString(s) => Some(format!("{s:?}")),
            Operand::ConstRef(_) | Operand::AddrOf(_) | Operand::FnRef(_) => None,
        }
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            terminator: Terminator::Unreachable,
            term_line: 0,
            term_span: Span::new(0, 0),
        });
        id
    }

    fn switch_to(&mut self, bb: BlockId) {
        self.current_bb = bb;
        self.terminated = false;
    }

    fn emit_assign(&mut self, place: Place, rvalue: Rvalue) {
        self.emit(MirStmt::Assign {
            place,
            rvalue: Box::new(rvalue),
            span: self.current_span,
            line: self.current_line,
        });
    }

    fn terminate_branch(&mut self, cond: Operand, then_bb: BlockId, else_bb: BlockId) {
        self.terminate(Terminator::Branch {
            cond,
            then_bb,
            else_bb,
            line: self.current_line,
        });
    }

    fn emit_check(&mut self, kind: CheckKind, span: Span, fact: CheckFact) {
        let line = self.line_index.line_of(span.start);
        self.emit(MirStmt::Check {
            kind,
            span,
            line,
            fact: Box::new(fact),
            proved: false,
        });
    }

    fn emit_checked_binary(
        &mut self,
        dest: Place,
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        operand_ty: MirType,
        span: Span,
    ) {
        let result_ty = dest.ty.clone();
        if let Some(k) = result_ty.as_int() {
            match op {
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul if !k.is_wrapping() => {
                    self.emit_check(
                        CheckKind::Overflow,
                        span,
                        CheckFact::ArithNoOverflow {
                            op,
                            kind: k,
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                        },
                    );
                }
                BinaryOp::Div | BinaryOp::Rem => {
                    self.emit_check(
                        CheckKind::DivZero,
                        span,
                        CheckFact::NonZero {
                            kind: k,
                            divisor: rhs.clone(),
                            is_rem: op == BinaryOp::Rem,
                        },
                    );
                    if k.is_signed() {
                        self.emit_check(
                            CheckKind::Overflow,
                            span,
                            CheckFact::DivNoOverflow {
                                kind: k,
                                lhs: lhs.clone(),
                                rhs: rhs.clone(),
                            },
                        );
                    }
                }
                BinaryOp::Shl => {
                    self.emit_check(
                        CheckKind::ShiftRange,
                        span,
                        CheckFact::ShiftInRange {
                            kind: k,
                            shift: rhs.clone(),
                        },
                    );
                    if !k.is_wrapping() {
                        self.emit_check(
                            CheckKind::Overflow,
                            span,
                            CheckFact::ShlNoOverflow {
                                kind: k,
                                lhs: lhs.clone(),
                                rhs: rhs.clone(),
                            },
                        );
                    }
                }
                BinaryOp::Shr => {
                    self.emit_check(
                        CheckKind::ShiftRange,
                        span,
                        CheckFact::ShiftInRange {
                            kind: k,
                            shift: rhs.clone(),
                        },
                    );
                }
                _ => {}
            }
        }
        self.emit_assign(
            dest,
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty,
            },
        );
    }

    fn container_len_operand(&mut self, place: &Place, container: IndexContainer) -> Operand {
        match container {
            IndexContainer::FixedArray(len) => {
                Operand::ConstInt(i128::try_from(len).unwrap_or(0), IntKind::Int)
            }
            IndexContainer::View | IndexContainer::List => {
                let int_ty = MirType::Int(IntKind::Int);
                let len_name = self.place_source_name(place).map(|p| format!("{p}.len"));
                let len_id = self.alloc_temp_named(int_ty.clone(), len_name);
                let len_place = Place::local(len_id, int_ty);
                let len_container = if container == IndexContainer::List {
                    LenContainer::List
                } else {
                    LenContainer::View
                };
                self.emit_assign(
                    len_place.clone(),
                    Rvalue::Len {
                        place: place.clone(),
                        container: len_container,
                    },
                );
                Operand::Copy(len_place)
            }
        }
    }

    fn emit(&mut self, stmt: MirStmt) {
        if !self.terminated {
            self.blocks[self.current_bb.0].stmts.push(stmt);
        }
    }

    fn terminate(&mut self, term: Terminator) {
        if !self.terminated {
            self.blocks[self.current_bb.0].terminator = term;
            self.blocks[self.current_bb.0].term_line = self.current_line;
            self.blocks[self.current_bb.0].term_span = self.current_span;
            self.terminated = true;
        }
    }

    fn lower_fn(mut self, hir_fn: &HirFn) -> MirFn {
        // Outer function scope holds `own` parameters so they drop at function exit.
        let mut param_cleanups = Vec::new();
        for (&pid, &mode) in self.params.iter().zip(self.param_modes.iter()) {
            if mode == ParamMode::Own && self.needs_drop(&self.locals[pid.0].ty) {
                param_cleanups.push(ScopeCleanup::LiveEnd(pid));
            }
        }
        self.defer_scopes.push(DeferScope {
            cleanups: param_cleanups,
        });
        self.lower_block(&hir_fn.body, hir_fn);
        let top_scope = self
            .defer_scopes
            .pop()
            .expect("function scope push/pop balanced");
        if !self.terminated && !top_scope.cleanups.is_empty() {
            let cleanups: Vec<ScopeCleanup> = top_scope.cleanups.into_iter().rev().collect();
            self.run_scope_cleanups(&cleanups, hir_fn);
        }
        if !self.terminated {
            if self.return_type == MirType::Void {
                self.terminate(Terminator::Return(None));
            } else {
                self.terminate(Terminator::Unreachable);
            }
        }

        MirFn {
            id: hir_fn.id,
            name: hir_fn.name.clone(),
            owner: hir_fn.owner,
            params: self.params,
            param_modes: self.param_modes,
            return_type: self.return_type,
            locals: self.locals,
            blocks: self.blocks,
            is_closure: false,
            is_own_closure: false,
            closure_captures: Vec::new(),
            is_global_init: false,
            test_assert_regions: self.test_assert_regions,
            span: hir_fn.span,
        }
    }

    fn lower_block(&mut self, block: &HirBlock, hir_fn: &HirFn) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
        });
        for stmt in &block.stmts {
            if self.terminated {
                break;
            }
            self.lower_stmt(stmt, hir_fn);
        }
        let scope = self
            .defer_scopes
            .pop()
            .expect("defer_scopes push/pop balanced");
        if !self.terminated && !scope.cleanups.is_empty() {
            let cleanups: Vec<ScopeCleanup> = scope.cleanups.into_iter().rev().collect();
            self.run_scope_cleanups(&cleanups, hir_fn);
        }
    }

    fn has_any_cleanups(&self) -> bool {
        self.defer_scopes.iter().any(|s| !s.cleanups.is_empty())
    }

    fn collect_cleanups_from(&self, start_depth: usize) -> Vec<ScopeCleanup> {
        let mut out = Vec::new();
        for scope in self.defer_scopes[start_depth..].iter().rev() {
            for item in scope.cleanups.iter().rev() {
                out.push(item.clone());
            }
        }
        out
    }

    fn run_scope_cleanups(&mut self, cleanups: &[ScopeCleanup], hir_fn: &HirFn) {
        if cleanups.is_empty() || self.terminated {
            return;
        }
        let saved_scopes = std::mem::take(&mut self.defer_scopes);
        let saved_loops = std::mem::take(&mut self.loop_stack);
        for item in cleanups {
            if self.terminated {
                break;
            }
            match item {
                ScopeCleanup::Defer(blk) => self.lower_block(blk, hir_fn),
                ScopeCleanup::LiveEnd(lid) => self.emit(MirStmt::LiveEnd { local: *lid }),
                ScopeCleanup::LoanEnd(id) => self.emit(MirStmt::LoanEnd(*id)),
            }
        }
        self.loop_stack = saved_loops;
        self.defer_scopes = saved_scopes;
    }

    fn lower_stmt(&mut self, stmt: &HirStmt, hir_fn: &HirFn) {
        self.current_line = self.line_index.line_of(stmt.span.start);
        self.current_span = stmt.span;
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                let info = &hir_fn.locals[local.0];
                let ty = lower_type(&info.ty);
                if info.name == "_" {
                    self.lower_expr_stmt(value, hir_fn);
                    return;
                }
                let mir_id = self.alloc_local_full(
                    info.name.clone(),
                    ty.clone(),
                    false,
                    false,
                    info.mutable,
                    info.mode,
                    false,
                    None,
                    info.span,
                );
                if !info.mutable {
                    self.immutable_locals.insert(mir_id);
                }
                self.hir_local_map.insert(*local, (mir_id, false));
                let dest = Place::local(mir_id, ty.clone());
                self.lower_expr_into(value, dest, hir_fn);
                if self.is_view_or_opt_view(&ty) {
                    let borrowed = self.extract_view_borrow_places(value, hir_fn);
                    for bp in borrowed {
                        let loan_id = self.fresh_loan_id();
                        self.emit(MirStmt::LoanStart {
                            loan_id,
                            holder: mir_id,
                            target: bp,
                            mutable: info.mutable,
                            kind: LoanKind::View,
                            span: value.span,
                            line: self.current_line,
                        });
                        self.push_loan_end(loan_id);
                    }
                }
                if self.needs_drop(&ty) {
                    self.push_live_end(mir_id);
                }
            }
            HirStmtKind::Assign { target, op, value } => {
                let place = self.lower_place(target, hir_fn);
                if self.terminated {
                    return;
                }
                self.emit_ref_cow_if_needed(&place);
                if *op == AssignOp::Assign {
                    self.lower_expr_into(value, place, hir_fn);
                } else {
                    let bin_op = assign_to_binary(*op);
                    let lhs = if expr_may_mutate(value) {
                        self.snapshot_place_to_temp(place.clone())
                    } else {
                        Operand::Copy(place.clone())
                    };
                    let rhs = self.lower_expr_operand(value, hir_fn);
                    if self.terminated {
                        return;
                    }
                    let ty = place.ty.clone();
                    self.emit_checked_binary(place, bin_op, lhs, rhs, ty, stmt.span);
                }
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                let join_bb = self.new_block();
                let mut any_reaches_join = false;

                for (idx, br) in branches.iter().enumerate() {
                    self.current_line = self.line_index.line_of(br.cond.span.start);
                    let cond = self.lower_expr_operand(&br.cond, hir_fn);
                    if self.terminated {
                        break;
                    }
                    let then_bb = self.new_block();
                    let is_last = idx + 1 == branches.len();
                    let next_bb = if is_last && else_block.is_none() {
                        any_reaches_join = true;
                        join_bb
                    } else {
                        self.new_block()
                    };

                    self.terminate_branch(cond, then_bb, next_bb);

                    self.switch_to(then_bb);
                    self.lower_block(&br.body, hir_fn);
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }

                    if !is_last || else_block.is_some() {
                        self.switch_to(next_bb);
                    }
                }

                if let Some(eb) = else_block
                    && !self.terminated
                {
                    self.lower_block(eb, hir_fn);
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }
                }

                self.switch_to(join_bb);
                if !any_reaches_join {
                    self.terminated = true;
                }
            }
            HirStmtKind::For { kind, body } => match kind {
                HirForKind::Infinite => {
                    let header_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: header_bb,
                        defer_scope_depth: self.defer_scopes.len(),
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(header_bb));
                    }

                    self.switch_to(exit_bb);
                }
                HirForKind::While(cond_expr) => {
                    let header_bb = self.new_block();
                    let body_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    self.current_line = self.line_index.line_of(cond_expr.span.start);
                    let cond = self.lower_expr_operand(cond_expr, hir_fn);
                    if !self.terminated {
                        self.terminate_branch(cond, body_bb, exit_bb);
                    }

                    self.switch_to(body_bb);
                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: header_bb,
                        defer_scope_depth: self.defer_scopes.len(),
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(header_bb));
                    }

                    self.switch_to(exit_bb);
                }
                HirForKind::ForRange {
                    binding,
                    start,
                    end,
                    inclusive,
                } => {
                    let info = &hir_fn.locals[binding.0];
                    let elem_ty = lower_type(&info.ty);
                    let elem_k = elem_ty.as_int().unwrap_or(IntKind::Int);
                    let bind_id =
                        self.alloc_local(info.name.clone(), elem_ty.clone(), false, false);
                    self.hir_local_map.insert(*binding, (bind_id, false));
                    let end_name = self.source_expr_for_span(end.span);
                    let end_id = self.alloc_temp_named(elem_ty.clone(), end_name);

                    let start_op = self.lower_expr_operand(start, hir_fn);
                    self.emit_assign(
                        Place::local(bind_id, elem_ty.clone()),
                        Rvalue::Use(start_op),
                    );
                    let end_op = self.lower_expr_operand(end, hir_fn);
                    self.emit_assign(
                        Place::local(end_id, elem_ty.clone()),
                        Rvalue::Use(end_op),
                    );

                    let header_bb = self.new_block();
                    let body_bb = self.new_block();
                    let step_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    let cond_id = self.alloc_temp(MirType::Bool);
                    let cmp_op = if *inclusive {
                        BinaryOp::LtEq
                    } else {
                        BinaryOp::Lt
                    };
                    self.emit_assign(
                        Place::local(cond_id, MirType::Bool),
                        Rvalue::Binary {
                            op: cmp_op,
                            lhs: Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                            rhs: Operand::Copy(Place::local(end_id, elem_ty.clone())),
                            operand_ty: elem_ty.clone(),
                            result_ty: MirType::Bool,
                        },
                    );
                    self.terminate_branch(
                        Operand::Copy(Place::local(cond_id, MirType::Bool)),
                        body_bb,
                        exit_bb,
                    );

                    self.switch_to(body_bb);
                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: step_bb,
                        defer_scope_depth: self.defer_scopes.len(),
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(step_bb));
                    }

                    self.switch_to(step_bb);
                    self.current_line = self.line_index.line_of(stmt.span.start);
                    if *inclusive {
                        // Guard against overflowing `MAX` on the final inclusive iteration.
                        let done_id = self.alloc_temp(MirType::Bool);
                        self.emit_assign(
                            Place::local(done_id, MirType::Bool),
                            Rvalue::Binary {
                                op: BinaryOp::Eq,
                                lhs: Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                                rhs: Operand::Copy(Place::local(end_id, elem_ty.clone())),
                                operand_ty: elem_ty.clone(),
                                result_ty: MirType::Bool,
                            },
                        );
                        let inc_bb = self.new_block();
                        self.terminate_branch(
                            Operand::Copy(Place::local(done_id, MirType::Bool)),
                            exit_bb,
                            inc_bb,
                        );
                        self.switch_to(inc_bb);
                    }
                    self.emit_checked_binary(
                        Place::local(bind_id, elem_ty.clone()),
                        BinaryOp::Add,
                        Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                        Operand::ConstInt(1, elem_k),
                        elem_ty,
                        stmt.span,
                    );
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(exit_bb);
                }
                HirForKind::ForEach {
                    binding,
                    mutable,
                    iter,
                } => {
                    let iter_place = self.lower_as_addressable_place(iter, hir_fn);
                    if *mutable {
                        self.emit_ref_cow_if_needed(&iter_place);
                    }
                    let extra_view_targets = if matches!(iter_place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp)
                        || matches!(iter_place.ty, MirType::View { .. })
                    {
                        self.extract_view_borrow_places(iter, hir_fn)
                    } else {
                        Vec::new()
                    };
                    let (container, len_container, elem_ty) = match &iter_place.ty {
                        MirType::Array { len, elem } => (
                            IndexContainer::FixedArray(*len),
                            LenContainer::FixedArray(*len),
                            (**elem).clone(),
                        ),
                        MirType::View { elem } => (
                            IndexContainer::View,
                            LenContainer::View,
                            (**elem).clone(),
                        ),
                        MirType::List { elem } => (
                            IndexContainer::List,
                            LenContainer::List,
                            (**elem).clone(),
                        ),
                        _ => (
                            IndexContainer::View,
                            LenContainer::View,
                            MirType::Int(IntKind::Int),
                        ),
                    };

                    let int_ty = MirType::Int(IntKind::Int);
                    let len_name = self.place_source_name(&iter_place).map(|p| format!("{p}.len"));
                    let len_id = self.alloc_temp_named(int_ty.clone(), len_name);
                    self.emit_assign(
                        Place::local(len_id, int_ty.clone()),
                        Rvalue::Len {
                            place: iter_place.clone(),
                            container: len_container,
                        },
                    );
                    let idx_id = self.alloc_temp(int_ty.clone());
                    self.emit_assign(
                        Place::local(idx_id, int_ty.clone()),
                        Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
                    );

                    let info = &hir_fn.locals[binding.0];
                    let is_discard = info.name == "_";
                    let bind_ty = if *mutable {
                        MirType::Ptr(Box::new(elem_ty.clone()))
                    } else {
                        elem_ty.clone()
                    };
                    let bind_id = if is_discard {
                        None
                    } else {
                        let id = self.alloc_local_full(
                            info.name.clone(),
                            bind_ty.clone(),
                            false,
                            false,
                            *mutable,
                            if *mutable { ParamMode::Mut } else { ParamMode::Read },
                            false,
                            None,
                            info.span,
                        );
                        if !*mutable {
                            self.locals[id.0].is_borrowed = true;
                        }
                        self.hir_local_map.insert(*binding, (id, *mutable));
                        Some(id)
                    };
                    let for_loan_id = self.fresh_loan_id();
                    let holder_id = bind_id.unwrap_or(len_id);
                    self.emit(MirStmt::LoanStart {
                        loan_id: for_loan_id,
                        holder: holder_id,
                        target: iter_place.clone(),
                        mutable: *mutable,
                        kind: LoanKind::For,
                        span: stmt.span,
                        line: self.current_line,
                    });
                    let mut extra_for_loans = Vec::new();
                    for target in extra_view_targets {
                        if target != iter_place {
                            let lid = self.fresh_loan_id();
                            self.emit(MirStmt::LoanStart {
                                loan_id: lid,
                                holder: holder_id,
                                target,
                                mutable: *mutable,
                                kind: LoanKind::For,
                                span: stmt.span,
                                line: self.current_line,
                            });
                            extra_for_loans.push(lid);
                        }
                    }

                    let header_bb = self.new_block();
                    let body_bb = self.new_block();
                    let step_bb = self.new_block();
                    let exit_bb = self.new_block();
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(header_bb);
                    let cond_id = self.alloc_temp(MirType::Bool);
                    self.emit_assign(
                        Place::local(cond_id, MirType::Bool),
                        Rvalue::Binary {
                            op: BinaryOp::Lt,
                            lhs: Operand::Copy(Place::local(idx_id, int_ty.clone())),
                            rhs: Operand::Copy(Place::local(len_id, int_ty.clone())),
                            operand_ty: int_ty.clone(),
                            result_ty: MirType::Bool,
                        },
                    );
                    self.terminate_branch(
                        Operand::Copy(Place::local(cond_id, MirType::Bool)),
                        body_bb,
                        exit_bb,
                    );

                    self.switch_to(body_bb);
                    if let Some(bid) = bind_id {
                        let idx_op = Operand::Copy(Place::local(idx_id, int_ty.clone()));
                        let len_op = Operand::Copy(Place::local(len_id, int_ty.clone()));
                        self.emit_check(
                            CheckKind::Bounds,
                            stmt.span,
                            CheckFact::InBounds {
                                index: idx_op.clone(),
                                len: len_op,
                            },
                        );
                        let mut elem_place = iter_place;
                        elem_place.projections.push(Projection::Index {
                            index: idx_op,
                            elem_ty: elem_ty.clone(),
                            container,
                        });
                        elem_place.ty = elem_ty;
                        let elem_op = if *mutable {
                            Operand::AddrOf(elem_place)
                        } else {
                            Operand::Copy(elem_place)
                        };
                        self.emit_assign(
                            Place::local(bid, bind_ty),
                            Rvalue::Use(elem_op),
                        );
                    }

                    self.loop_stack.push(LoopTargets {
                        break_bb: exit_bb,
                        continue_bb: step_bb,
                        defer_scope_depth: self.defer_scopes.len(),
                    });
                    self.lower_block(body, hir_fn);
                    self.loop_stack.pop();
                    if !self.terminated {
                        self.terminate(Terminator::Goto(step_bb));
                    }

                    self.switch_to(step_bb);
                    self.emit_checked_binary(
                        Place::local(idx_id, int_ty.clone()),
                        BinaryOp::Add,
                        Operand::Copy(Place::local(idx_id, int_ty.clone())),
                        Operand::ConstInt(1, IntKind::Int),
                        int_ty,
                        stmt.span,
                    );
                    self.terminate(Terminator::Goto(header_bb));

                    self.switch_to(exit_bb);
                    for lid in extra_for_loans.into_iter().rev() {
                        self.emit(MirStmt::LoanEnd(lid));
                    }
                    self.emit(MirStmt::LoanEnd(for_loan_id));
                }
            },
            HirStmtKind::Switch(sw) => {
                self.lower_switch(sw, None, hir_fn);
            }
            HirStmtKind::Defer(blk) => {
                if let Some(scope) = self.defer_scopes.last_mut() {
                    scope.cleanups.push(ScopeCleanup::Defer(blk.clone()));
                }
            }
            HirStmtKind::With {
                local,
                mutable,
                value,
                body,
            } => {
                let info = &hir_fn.locals[local.0];
                let base_ty = lower_type(&info.ty);
                let is_struct_lit = matches!(value.kind, HirExprKind::StructLit { .. });
                let by_ptr = *mutable && !is_struct_lit;
                let mir_ty = if by_ptr {
                    MirType::Ptr(Box::new(base_ty.clone()))
                } else {
                    base_ty.clone()
                };
                let mir_id = self.alloc_local_full(
                    info.name.clone(),
                    mir_ty.clone(),
                    false,
                    false,
                    *mutable,
                    if *mutable { ParamMode::Mut } else { ParamMode::Read },
                    true,
                    None,
                    info.span,
                );
                if !*mutable {
                    self.immutable_locals.insert(mir_id);
                }
                self.hir_local_map.insert(*local, (mir_id, by_ptr));

                self.defer_scopes.push(DeferScope {
                    cleanups: Vec::new(),
                });
                if by_ptr {
                    let target_place = self.lower_place(value, hir_fn);
                    self.emit_ref_cow_if_needed(&target_place);
                    let loan_id = self.fresh_loan_id();
                    self.emit(MirStmt::LoanStart {
                        loan_id,
                        holder: mir_id,
                        target: target_place.clone(),
                        mutable: true,
                        kind: LoanKind::With,
                        span: value.span,
                        line: self.current_line,
                    });
                    self.push_loan_end(loan_id);
                    self.emit_assign(
                        Place::local(mir_id, mir_ty),
                        Rvalue::Use(Operand::AddrOf(target_place)),
                    );
                } else if is_struct_lit {
                    // View struct literal inside `with`: lower the literal FIRST, then register
                    // loans for any place borrowed into its view fields.
                    let dest = Place::local(mir_id, mir_ty);
                    self.lower_expr_into(value, dest, hir_fn);
                    if let HirExprKind::StructLit { fields, .. } = &value.kind {
                        for (_, fexpr) in fields {
                            for borrowed_place in self.extract_view_borrow_places(fexpr, hir_fn) {
                                let loan_id = self.fresh_loan_id();
                                self.emit(MirStmt::LoanStart {
                                    loan_id,
                                    holder: mir_id,
                                    target: borrowed_place,
                                    mutable: false,
                                    kind: LoanKind::With,
                                    span: fexpr.span,
                                    line: self.current_line,
                                });
                                self.push_loan_end(loan_id);
                            }
                        }
                    }
                    if self.needs_drop(&base_ty) {
                        self.push_live_end(mir_id);
                    }
                } else {
                    // Read-only place loan: `with s := place { ... }`
                    self.locals[mir_id.0].is_borrowed = true;
                    let target_place = self.lower_as_addressable_place(value, hir_fn);
                    let loan_id = self.fresh_loan_id();
                    self.emit(MirStmt::LoanStart {
                        loan_id,
                        holder: mir_id,
                        target: target_place.clone(),
                        mutable: false,
                        kind: LoanKind::With,
                        span: value.span,
                        line: self.current_line,
                    });
                    self.push_loan_end(loan_id);
                    // Borrow without moving ownership (no LiveEnd for `mir_id`).
                    self.emit_assign(
                        Place::local(mir_id, mir_ty),
                        Rvalue::Use(Operand::Copy(target_place)),
                    );
                }
                self.lower_block(body, hir_fn);
                let scope = self
                    .defer_scopes
                    .pop()
                    .expect("with defer_scope push/pop balanced");
                if !self.terminated && !scope.cleanups.is_empty() {
                    let cleanups: Vec<ScopeCleanup> = scope.cleanups.into_iter().rev().collect();
                    self.run_scope_cleanups(&cleanups, hir_fn);
                }
            }
            HirStmtKind::Assert { is_test, cond } => {
                if *is_test {
                    let test_entry_bb = self.new_block();
                    let after_bb = self.new_block();
                    self.terminate(Terminator::Goto(test_entry_bb));
                    self.switch_to(test_entry_bb);
                    let cond_op = self.lower_expr_operand(cond, hir_fn);
                    if !self.terminated {
                        self.emit_check(
                            CheckKind::TestAssert,
                            stmt.span,
                            CheckFact::Assert {
                                cond: cond_op,
                                is_test: true,
                            },
                        );
                        self.terminate(Terminator::Goto(after_bb));
                    }
                    self.test_assert_regions.push((test_entry_bb, after_bb));
                    self.switch_to(after_bb);
                } else {
                    let cond_op = self.lower_expr_operand(cond, hir_fn);
                    if !self.terminated {
                        self.emit_check(
                            CheckKind::Assert,
                            stmt.span,
                            CheckFact::Assert {
                                cond: cond_op,
                                is_test: false,
                            },
                        );
                    }
                }
            }
            HirStmtKind::Return(opt_expr) => {
                let mut op = opt_expr
                    .as_ref()
                    .map(|e| self.lower_expr_move(e, hir_fn));
                if !self.terminated && self.has_any_cleanups() {
                    // Evaluate and move return value BEFORE running defers/drops so defer
                    // mutations or destructors cannot overwrite or free the returned value.
                    if let Some(val) = op.take() {
                        let ret_ty = self.return_type.clone();
                        let ret_tmp = self.alloc_local_with_source(
                            format!("_t{}", self.temp_counter),
                            ret_ty.clone(),
                            false,
                            true,
                            None,
                        );
                        self.temp_counter += 1;
                        let place = Place::local(ret_tmp, ret_ty.clone());
                        self.emit_assign(place.clone(), Rvalue::Use(val));
                        op = Some(self.operand_for_move(place));
                    }
                    let cleanups = self.collect_cleanups_from(0);
                    self.run_scope_cleanups(&cleanups, hir_fn);
                }
                if !self.terminated {
                    self.terminate(Terminator::Return(op));
                }
            }
            HirStmtKind::Break => {
                if let Some(targets) = self.loop_stack.last().copied() {
                    let cleanups = self.collect_cleanups_from(targets.defer_scope_depth);
                    self.run_scope_cleanups(&cleanups, hir_fn);
                    if !self.terminated {
                        self.terminate(Terminator::Goto(targets.break_bb));
                    }
                }
            }
            HirStmtKind::Continue => {
                if let Some(targets) = self.loop_stack.last().copied() {
                    let cleanups = self.collect_cleanups_from(targets.defer_scope_depth);
                    self.run_scope_cleanups(&cleanups, hir_fn);
                    if !self.terminated {
                        self.terminate(Terminator::Goto(targets.continue_bb));
                    }
                }
            }
            HirStmtKind::Expr(expr) => {
                self.lower_expr_stmt(expr, hir_fn);
            }
        }
    }

    fn lower_expr_stmt(&mut self, expr: &HirExpr, hir_fn: &HirFn) {
        let prev_span = self.current_span;
        self.current_span = expr.span;
        self.current_line = self.line_index.line_of(expr.span.start);
        match &expr.kind {
            HirExprKind::MethodCall {
                method: HirMethod::OutPrint,
                args,
                ..
            } => {
                let parts = if let Some(arg) = args.first() {
                    self.lower_print_arg(&arg.value, hir_fn)
                } else {
                    Vec::new()
                };
                self.emit(MirStmt::Print { parts });
            }
            HirExprKind::Call { callee, args } => {
                self.call_temp_loans.push(Vec::new());
                let arg_spans: Vec<Span> = args.iter().map(|a| a.span).collect();
                let lowered_args = self.lower_call_args(*callee, args, hir_fn);
                let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
                self.emit(MirStmt::Call {
                    dest: None,
                    callee: *callee,
                    args: lowered_args,
                    arg_spans,
                    span: expr.span,
                    line: self.current_line,
                });
                for loan_id in temp_loans.into_iter().rev() {
                    self.emit(MirStmt::LoanEnd(loan_id));
                }
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.call_temp_loans.push(Vec::new());
                let arg_spans: Vec<Span> = args.iter().map(|a| a.span).collect();
                let callee_op = self.lower_callee_operand(callee, hir_fn);
                let (param_modes, ret_ty) = match lower_type(&callee.ty) {
                    MirType::Fn { params, ret, .. } => (
                        params.into_iter().map(|p| p.mode).collect::<Vec<_>>(),
                        *ret,
                    ),
                    _ => (Vec::new(), MirType::Void),
                };
                let lowered_args = self.lower_indirect_call_args(&param_modes, args, hir_fn);
                let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
                if !self.terminated {
                    self.emit(MirStmt::CallIndirect {
                        dest: None,
                        callee: callee_op,
                        args: lowered_args,
                        arg_spans,
                        arg_modes: param_modes,
                        ret_ty,
                        span: expr.span,
                        line: self.current_line,
                    });
                    for loan_id in temp_loans.into_iter().rev() {
                        self.emit(MirStmt::LoanEnd(loan_id));
                    }
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListPush,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let val = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListPush {
                        place,
                        elem_ty,
                        value: val,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListClear,
                ..
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                self.emit(MirStmt::ListClear {
                    place,
                    elem_ty,
                    span: expr.span,
                    line: self.current_line,
                });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListTruncate,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let new_len = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListTruncate {
                        place,
                        elem_ty,
                        new_len,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListReserve,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let cap = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListReserve {
                        place,
                        elem_ty,
                        cap,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::AtomicStore,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Atomic { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                let value = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::AtomicStore {
                        place,
                        inner_ty,
                        value,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::LockSet,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Lock { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                let value = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::LockSet {
                        place,
                        inner_ty,
                        value,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid),
                args,
            } => {
                self.call_temp_loans.push(Vec::new());
                let recv_op = self.lower_method_receiver(*fid, receiver, hir_fn);
                let mut arg_spans = Vec::with_capacity(args.len() + 1);
                arg_spans.push(receiver.span);
                arg_spans.extend(args.iter().map(|a| a.span));
                let mut lowered_args = Vec::with_capacity(args.len() + 1);
                lowered_args.push(recv_op);
                lowered_args.extend(self.lower_call_args(*fid, args, hir_fn));
                let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
                self.emit(MirStmt::Call {
                    dest: None,
                    callee: *fid,
                    args: lowered_args,
                    arg_spans,
                    span: expr.span,
                    line: self.current_line,
                });
                for loan_id in temp_loans.into_iter().rev() {
                    self.emit(MirStmt::LoanEnd(loan_id));
                }
            }
            _ => {
                let _ = self.lower_expr_operand(expr, hir_fn);
            }
        }
        self.current_span = prev_span;
    }

    fn lower_print_arg(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Vec<MirPrintPart> {
        match &expr.kind {
            HirExprKind::StringLit(s) => vec![MirPrintPart::Literal(s.clone())],
            HirExprKind::StringInterp(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for (i, part) in parts.iter().enumerate() {
                    match part {
                        HirStringPart::Literal(s) => out.push(MirPrintPart::Literal(s.clone())),
                        HirStringPart::Expr(e) => {
                            let op = self.lower_expr_operand(e, hir_fn);
                            if self.terminated {
                                return out;
                            }
                            let later_mut = parts[i + 1..].iter().any(|p| {
                                matches!(p, HirStringPart::Expr(ne) if expr_may_mutate(ne))
                            });
                            let op = if later_mut {
                                self.snapshot_operand_if_mutable_place(op)
                            } else {
                                op
                            };
                            out.push(MirPrintPart::Value {
                                operand: op,
                                ty: lower_type(&e.ty),
                            });
                        }
                    }
                }
                out
            }
            _ => {
                let op = self.lower_expr_operand(expr, hir_fn);
                vec![MirPrintPart::Value {
                    operand: op,
                    ty: lower_type(&expr.ty),
                }]
            }
        }
    }

    fn lower_place(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Place {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let (mir_id, is_deref) = self.hir_local_map[lid];
                let ty = lower_type(&expr.ty);
                if is_deref {
                    Place::deref(mir_id, ty)
                } else {
                    Place::local(mir_id, ty)
                }
            }
            HirExprKind::Global(gid) => Place {
                base: PlaceBase::Global(*gid),
                projections: Vec::new(),
                ty: lower_type(&expr.ty),
            },
            HirExprKind::RefDeref(inner) => {
                let mut base = self.lower_as_addressable_place(inner, hir_fn);
                let inner_ty = lower_type(&expr.ty);
                base.projections.push(Projection::RefDeref {
                    inner_ty: inner_ty.clone(),
                });
                base.ty = inner_ty;
                base
            }
            HirExprKind::SelfRef => {
                let (mir_id, is_mut, ty) = self
                    .self_local
                    .clone()
                    .expect("SelfRef only valid in method with receiver");
                if is_mut {
                    Place::deref(mir_id, ty)
                } else {
                    Place::local(mir_id, ty)
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(idx),
            } => {
                let mut base = self.lower_as_addressable_place(object, hir_fn);
                let struct_id = match base.ty {
                    MirType::Struct(sid) => sid,
                    _ => StructId(0),
                };
                let field_ty = self.structs[struct_id.0].fields[*idx].ty.clone();
                base.projections.push(Projection::Field {
                    struct_id,
                    field_idx: *idx,
                    field_ty: field_ty.clone(),
                });
                base.ty = field_ty;
                base
            }
            HirExprKind::Index { object, index } => {
                let mut base = self.lower_as_addressable_place(object, hir_fn);
                let raw_idx = self.lower_expr_operand(index, hir_fn);
                // Always snapshot non-constant index operands into a fresh temp local so
                // subsequent RHS evaluation (e.g. `a[i] = bump(mut i)`) cannot mutate the
                // index after the bounds check has already run.
                let idx_op = self.snapshot_operand_if_mutable_place(raw_idx);
                let (container, elem_ty) = match &base.ty {
                    MirType::Array { len, elem } => {
                        (IndexContainer::FixedArray(*len), (**elem).clone())
                    }
                    MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
                    MirType::List { elem } => (IndexContainer::List, (**elem).clone()),
                    _ => (IndexContainer::View, lower_type(&expr.ty)),
                };
                let len_op = self.container_len_operand(&base, container);
                self.emit_check(
                    CheckKind::Bounds,
                    expr.span,
                    CheckFact::InBounds {
                        index: idx_op.clone(),
                        len: len_op,
                    },
                );
                base.projections.push(Projection::Index {
                    index: idx_op,
                    elem_ty: elem_ty.clone(),
                    container,
                });
                base.ty = elem_ty;
                base
            }
            _ => self.lower_as_addressable_place(expr, hir_fn),
        }
    }

    fn lower_as_addressable_place(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Place {
        match &expr.kind {
            HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::SelfRef
            | HirExprKind::RefDeref(_)
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            }
            | HirExprKind::Index { .. } => self.lower_place(expr, hir_fn),
            _ => {
                let ty = lower_type(&expr.ty);
                let src_name = self.source_expr_for_span(expr.span);
                let temp = self.alloc_temp_named(ty.clone(), src_name);
                let place = Place::local(temp, ty);
                self.lower_expr_into(expr, place.clone(), hir_fn);
                place
            }
        }
    }

    fn emit_ref_cow_if_needed(&mut self, place: &Place) {
        for (idx, proj) in place.projections.iter().enumerate() {
            if let Projection::RefDeref { inner_ty } = proj {
                let ref_place = Place {
                    base: place.base,
                    projections: place.projections[..idx].to_vec(),
                    ty: MirType::Ref {
                        inner: Box::new(inner_ty.clone()),
                    },
                };
                self.emit(MirStmt::RefCow {
                    place: ref_place,
                    inner_ty: inner_ty.clone(),
                });
            }
        }
    }

    fn is_view_or_opt_view(&self, ty: &MirType) -> bool {
        match ty {
            MirType::View { .. } => true,
            MirType::Option(inner) => matches!(inner.as_ref(), MirType::View { .. }),
            MirType::Struct(sid) => self.structs[sid.0]
                .fields
                .iter()
                .any(|f| self.is_view_or_opt_view(&f.ty)),
            _ => false,
        }
    }

    /// Recursively extracts all underlying source buffer places borrowed by a view-producing
    /// expression (`C-08`: slices, coercions, view-returning calls, `Some`, `if`, `switch`,
    /// view structs) without re-evaluating side effects.
    fn extract_view_borrow_places(&self, expr: &HirExpr, hir_fn: &HirFn) -> Vec<Place> {
        let mut out = Vec::new();
        self.collect_view_borrow_places(expr, hir_fn, &mut out);
        out
    }

    fn collect_view_borrow_places(&self, expr: &HirExpr, hir_fn: &HirFn, out: &mut Vec<Place>) {
        match &expr.kind {
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::OptionSome(inner)
            | HirExprKind::RefDeref(inner) => {
                self.collect_view_borrow_places(inner, hir_fn, out);
            }
            HirExprKind::Slice { object, .. } => {
                self.collect_view_borrow_places(object, hir_fn, out);
            }
            HirExprKind::Local(lid) => {
                if let Some(&(mir_id, is_deref)) = self.hir_local_map.get(lid) {
                    let base_ty = lower_type(&hir_fn.locals[lid.0].ty);
                    let p = if is_deref {
                        Place::deref(mir_id, base_ty)
                    } else {
                        Place::local(mir_id, base_ty)
                    };
                    if !out.contains(&p) {
                        out.push(p);
                    }
                }
            }
            HirExprKind::SelfRef => {
                if let Some((sid, is_mut, ref owner_ty)) = self.self_local {
                    let p = if is_mut {
                        Place::deref(sid, owner_ty.clone())
                    } else {
                        Place::local(sid, owner_ty.clone())
                    };
                    if !out.contains(&p) {
                        out.push(p);
                    }
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(_),
            }
            | HirExprKind::Index { object, .. } => {
                self.collect_view_borrow_places(object, hir_fn, out);
            }
            HirExprKind::Call { args, .. } | HirExprKind::CallIndirect { args, .. } => {
                for a in args {
                    if self.expr_could_be_view_source(&a.value.ty) {
                        self.collect_view_borrow_places(&a.value, hir_fn, out);
                    }
                }
            }
            HirExprKind::MethodCall { receiver, args, .. } => {
                if self.expr_could_be_view_source(&receiver.ty) {
                    self.collect_view_borrow_places(receiver, hir_fn, out);
                }
                for a in args {
                    if self.expr_could_be_view_source(&a.value.ty) {
                        self.collect_view_borrow_places(&a.value, hir_fn, out);
                    }
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, fe) in fields {
                    if self.expr_could_be_view_source(&fe.ty) {
                        self.collect_view_borrow_places(fe, hir_fn, out);
                    }
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    self.collect_view_borrow_places(&b.value, hir_fn, out);
                }
                self.collect_view_borrow_places(&ie.else_expr, hir_fn, out);
            }
            HirExprKind::Switch(sw) => {
                for c in &sw.cases {
                    if let Some(v) = &c.value {
                        self.collect_view_borrow_places(v, hir_fn, out);
                    }
                }
            }
            _ => {}
        }
    }

    fn expr_could_be_view_source(&self, ty: &Type) -> bool {
        match ty {
            Type::View(_) | Type::Array { .. } | Type::List(_) => true,
            Type::Option(inner) | Type::Ref(inner) => self.expr_could_be_view_source(inner),
            Type::Struct(sid) => self.structs[sid.0]
                .fields
                .iter()
                .any(|f| self.is_view_or_opt_view(&f.ty) || matches!(f.ty, MirType::Array { .. } | MirType::List { .. })),
            _ => false,
        }
    }

    /// Lowers the callee of a `CallIndirect` (`f(...)`, `cbs[0](...)`, `s.cb(...)`).
    /// Calling a stored closure borrows it in place (`Operand::Copy`) rather than moving out (`H-05`).
    fn lower_callee_operand(&mut self, callee: &HirExpr, hir_fn: &HirFn) -> Operand {
        match &callee.kind {
            HirExprKind::Local(_)
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            }
            | HirExprKind::Index { .. }
            | HirExprKind::RefDeref(_) => {
                let place = self.lower_place(callee, hir_fn);
                Operand::Copy(place)
            }
            _ => self.lower_expr_operand(callee, hir_fn),
        }
    }

    fn operand_for_move(&self, place: Place) -> Operand {
        if self.is_copy_type(&place.ty) {
            Operand::Copy(place)
        } else {
            Operand::Move(place)
        }
    }

    fn lower_expr_move(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        if expr.ty.is_never() {
            let void_dest = Place::local(MirLocalId(0), MirType::Void);
            self.lower_expr_into(expr, void_dest, hir_fn);
            return Operand::ConstBool(false);
        }
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                Operand::ConstInt(*v, k)
            }
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::FnRef(fid) => Operand::FnRef(*fid),
            HirExprKind::Local(_) | HirExprKind::SelfRef => {
                let p = self.lower_place(expr, hir_fn);
                self.operand_for_move(p)
            }
            _ => {
                let ty = lower_type(&expr.ty);
                let src_name = self.source_expr_for_span(expr.span);
                let temp = self.alloc_temp_named(ty.clone(), src_name);
                let dest = Place::local(temp, ty);
                self.lower_expr_into(expr, dest.clone(), hir_fn);
                self.operand_for_move(dest)
            }
        }
    }

    fn snapshot_place_to_temp(&mut self, place: Place) -> Operand {
        let ty = place.ty.clone();
        let src_name = self.place_source_name(&place);
        let tmp = self.alloc_temp_named(ty.clone(), src_name);
        let dest = Place::local(tmp, ty);
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::Copy(place)));
        Operand::Copy(dest)
    }

    fn snapshot_operand_if_mutable_place(&mut self, op: Operand) -> Operand {
        match op {
            Operand::Copy(place) => {
                let is_immutable_local = matches!(
                    place.base,
                    crate::ir::PlaceBase::Local(id)
                        if self.locals[id.0].is_temp || self.immutable_locals.contains(&id)
                ) && place.projections.is_empty();
                if is_immutable_local {
                    Operand::Copy(place)
                } else {
                    self.snapshot_place_to_temp(place)
                }
            }
            other => other,
        }
    }

    fn lower_expr_operand(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        if expr.ty.is_never() {
            let void_dest = Place::local(MirLocalId(0), MirType::Void);
            self.lower_expr_into(expr, void_dest, hir_fn);
            return Operand::ConstBool(false);
        }
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                Operand::ConstInt(*v, k)
            }
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::FnRef(fid) => Operand::FnRef(*fid),
            HirExprKind::Local(_) | HirExprKind::SelfRef | HirExprKind::Global(_) => {
                Operand::Copy(self.lower_place(expr, hir_fn))
            }
            _ => {
                let ty = lower_type(&expr.ty);
                let src_name = self.source_expr_for_span(expr.span);
                let temp = self.alloc_temp_named(ty.clone(), src_name);
                let dest = Place::local(temp, ty);
                self.lower_expr_into(expr, dest.clone(), hir_fn);
                Operand::Copy(dest)
            }
        }
    }

    fn lower_expr_into(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        let prev_span = self.current_span;
        self.current_span = expr.span;
        self.lower_expr_into_inner(expr, dest, hir_fn);
        self.current_span = prev_span;
    }

    fn lower_expr_into_inner(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                self.emit_assign(dest, Rvalue::Use(Operand::ConstInt(*v, k)));
            }
            HirExprKind::BoolLit(b) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(*b)));
            }
            HirExprKind::StringLit(s) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstString(s.clone())));
            }
            HirExprKind::Const(cid) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstRef(*cid)));
            }
            HirExprKind::FnRef(fid) => {
                self.emit_assign(dest, Rvalue::Use(Operand::FnRef(*fid)));
            }
            HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Global(_)
            | HirExprKind::RefDeref(_)
            | HirExprKind::Index { .. }
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } => {
                let src = self.lower_place(expr, hir_fn);
                let op = self.operand_for_move(src);
                self.emit_assign(dest, Rvalue::Use(op));
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => {
                let place = self.lower_as_addressable_place(object, hir_fn);
                let container = match &place.ty {
                    MirType::Array { len, .. } => LenContainer::FixedArray(*len),
                    MirType::View { .. } => LenContainer::View,
                    MirType::List { .. } => LenContainer::List,
                    _ => LenContainer::String,
                };
                self.emit_assign(dest, Rvalue::Len { place, container });
            }
            HirExprKind::Field {
                field: HirField::EnvOut,
                ..
            } => {
                // `Out` is a zero-state capability value in M1.
            }
            HirExprKind::Unary { op, expr: inner } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                let ty = lower_type(&expr.ty);
                if *op == UnaryOp::Neg
                    && let Some(k) = ty.as_int()
                    && !k.is_wrapping()
                {
                    self.emit_check(
                        CheckKind::Overflow,
                        expr.span,
                        CheckFact::NegNoOverflow {
                            kind: k,
                            operand: operand.clone(),
                        },
                    );
                }
                self.emit_assign(
                    dest,
                    Rvalue::Unary {
                        op: *op,
                        operand,
                        ty,
                    },
                );
            }
            HirExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => {
                let lhs_op = self.lower_expr_operand(lhs, hir_fn);
                if self.terminated {
                    return;
                }
                let rhs_bb = self.new_block();
                let false_bb = self.new_block();
                let join_bb = self.new_block();
                self.terminate_branch(lhs_op, rhs_bb, false_bb);

                self.switch_to(rhs_bb);
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest.clone(), Rvalue::Use(rhs_op));
                    self.terminate(Terminator::Goto(join_bb));
                }

                self.switch_to(false_bb);
                self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(join_bb);
            }
            HirExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => {
                let lhs_op = self.lower_expr_operand(lhs, hir_fn);
                if self.terminated {
                    return;
                }
                let true_bb = self.new_block();
                let rhs_bb = self.new_block();
                let join_bb = self.new_block();
                self.terminate_branch(lhs_op, true_bb, rhs_bb);

                self.switch_to(true_bb);
                self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(rhs_bb);
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::Use(rhs_op));
                    self.terminate(Terminator::Goto(join_bb));
                }

                self.switch_to(join_bb);
            }
            HirExprKind::Binary { op, lhs, rhs } => {
                let raw_lhs = self.lower_expr_operand(lhs, hir_fn);
                if self.terminated {
                    return;
                }
                let lhs_op = if expr_may_mutate(rhs) {
                    self.snapshot_operand_if_mutable_place(raw_lhs)
                } else {
                    raw_lhs
                };
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                if self.terminated {
                    return;
                }
                let operand_ty = lower_type(&lhs.ty);
                self.emit_checked_binary(dest, *op, lhs_op, rhs_op, operand_ty, expr.span);
            }
            HirExprKind::Widen {
                expr: inner,
                from,
                to,
            } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                self.emit_assign(
                    dest,
                    Rvalue::Widen {
                        operand,
                        from: *from,
                        to: *to,
                    },
                );
            }
            HirExprKind::Convert {
                expr: inner,
                from,
                to,
            } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                if from.needs_runtime_conv_check(*to) {
                    self.emit_check(
                        CheckKind::ConvRange,
                        expr.span,
                        CheckFact::InIntRange {
                            value: operand.clone(),
                            from: *from,
                            to: *to,
                        },
                    );
                }
                self.emit_assign(
                    dest,
                    Rvalue::Convert {
                        operand,
                        from: *from,
                        to: *to,
                    },
                );
            }
            HirExprKind::ArrayToView(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let (len, elem_ty) = match &place.ty {
                    MirType::Array { len, elem } => (*len, (**elem).clone()),
                    _ => (0, MirType::Int(IntKind::Int)),
                };
                self.emit_assign(
                    dest,
                    Rvalue::ArrayToView {
                        place,
                        len,
                        elem_ty,
                    },
                );
            }
            HirExprKind::ListToView(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Int(IntKind::Int),
                };
                self.emit_assign(dest, Rvalue::ListToView { place, elem_ty });
            }
            HirExprKind::ListZero { elem } => {
                self.emit_assign(
                    dest,
                    Rvalue::ListZero {
                        elem_ty: lower_type(elem),
                    },
                );
            }
            HirExprKind::Ref(inner) => {
                let inner_ty = lower_type(&inner.ty);
                let value = self.lower_expr_move(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::RefNew { inner_ty, value });
                }
            }
            HirExprKind::Weak(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Ref { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::WeakNew { place, inner_ty });
            }
            HirExprKind::RefSame { lhs, rhs } => {
                let inner_ty = match lower_type(&lhs.ty) {
                    MirType::Ref { inner } => *inner,
                    other => other,
                };
                let l_op = self.lower_expr_operand(lhs, hir_fn);
                let r_op = self.lower_expr_operand(rhs, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::RefSame {
                            lhs: l_op,
                            rhs: r_op,
                            inner_ty,
                        },
                    );
                }
            }
            HirExprKind::AtomicNew(inner) => {
                let inner_ty = lower_type(&inner.ty);
                let value = self.lower_expr_operand(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::AtomicNew { inner_ty, value });
                }
            }
            HirExprKind::LockNew(inner) => {
                let inner_ty = lower_type(&inner.ty);
                let value = self.lower_expr_move(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::LockNew { inner_ty, value });
                }
            }
            HirExprKind::Closure(closure) => {
                self.lower_closure_into(closure, dest, hir_fn);
            }
            HirExprKind::Slice {
                object,
                start,
                end,
                inclusive,
            } => {
                let place = self.lower_as_addressable_place(object, hir_fn);
                let (container, elem_ty) = match &place.ty {
                    MirType::Array { len, elem } => {
                        (IndexContainer::FixedArray(*len), (**elem).clone())
                    }
                    MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
                    MirType::List { elem } => (IndexContainer::List, (**elem).clone()),
                    _ => (IndexContainer::View, MirType::Int(IntKind::Int)),
                };
                let len_op = self.container_len_operand(&place, container);
                let start_op = start.as_deref().map_or_else(
                    || Operand::ConstInt(0, IntKind::Int),
                    |s| {
                        let op = self.lower_expr_operand(s, hir_fn);
                        if end.as_deref().is_some_and(expr_may_mutate) {
                            self.snapshot_operand_if_mutable_place(op)
                        } else {
                            op
                        }
                    },
                );
                if self.terminated {
                    return;
                }
                let end_op = end
                    .as_deref()
                    .map_or_else(|| len_op.clone(), |e| self.lower_expr_operand(e, hir_fn));
                if self.terminated {
                    return;
                }
                self.emit_check(
                    CheckKind::Bounds,
                    expr.span,
                    CheckFact::SliceInBounds {
                        start: start_op.clone(),
                        end: end_op.clone(),
                        len: len_op,
                        inclusive: *inclusive,
                    },
                );
                self.emit_assign(
                    dest,
                    Rvalue::Slice {
                        place,
                        container,
                        elem_ty,
                        start: start_op,
                        end: end_op,
                        inclusive: *inclusive,
                    },
                );
            }
            HirExprKind::Call { callee, args } => {
                self.call_temp_loans.push(Vec::new());
                let arg_spans: Vec<Span> = args.iter().map(|a| a.span).collect();
                let lowered_args = self.lower_call_args(*callee, args, hir_fn);
                let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
                self.emit(MirStmt::Call {
                    dest: Some(dest),
                    callee: *callee,
                    args: lowered_args,
                    arg_spans,
                    span: expr.span,
                    line: self.current_line,
                });
                for loan_id in temp_loans.into_iter().rev() {
                    self.emit(MirStmt::LoanEnd(loan_id));
                }
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.call_temp_loans.push(Vec::new());
                let arg_spans: Vec<Span> = args.iter().map(|a| a.span).collect();
                let callee_op = self.lower_callee_operand(callee, hir_fn);
                let (param_modes, ret_ty) = match lower_type(&callee.ty) {
                    MirType::Fn { params, ret, .. } => (
                        params.into_iter().map(|p| p.mode).collect::<Vec<_>>(),
                        *ret,
                    ),
                    _ => (Vec::new(), MirType::Void),
                };
                let lowered_args = self.lower_indirect_call_args(&param_modes, args, hir_fn);
                let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
                if !self.terminated {
                    self.emit(MirStmt::CallIndirect {
                        dest: Some(dest),
                        callee: callee_op,
                        args: lowered_args,
                        arg_spans,
                        arg_modes: param_modes,
                        ret_ty,
                        span: expr.span,
                        line: self.current_line,
                    });
                    for loan_id in temp_loans.into_iter().rev() {
                        self.emit(MirStmt::LoanEnd(loan_id));
                    }
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListTryPush,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let err_enum = match &dest.ty {
                    MirType::Result { err, .. } => match err.as_ref() {
                        MirType::Enum(eid) => *eid,
                        _ => EnumId(0),
                    },
                    _ => EnumId(0),
                };
                let value = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::ListTryPush {
                            place,
                            elem_ty,
                            value,
                            err_enum,
                        },
                    );
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListPop,
                ..
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::ListPop { place, elem_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListTryReserve,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let err_enum = match &dest.ty {
                    MirType::Result { err, .. } => match err.as_ref() {
                        MirType::Enum(eid) => *eid,
                        _ => EnumId(0),
                    },
                    _ => EnumId(0),
                };
                let cap = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::ListTryReserve {
                            place,
                            elem_ty,
                            cap,
                            err_enum,
                        },
                    );
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListClone,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::ListClone { place, elem_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListTryClone,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let err_enum = match &dest.ty {
                    MirType::Result { err, .. } => match err.as_ref() {
                        MirType::Enum(eid) => *eid,
                        _ => EnumId(0),
                    },
                    _ => EnumId(0),
                };
                self.emit_assign(
                    dest,
                    Rvalue::ListTryClone {
                        place,
                        elem_ty,
                        err_enum,
                    },
                );
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::RefClone,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Ref { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::RefClone { place, inner_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::RefGet,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Ref { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::RefGet { place, inner_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::WeakUpgrade,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Weak { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::WeakUpgrade { place, inner_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::WeakClone,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Weak { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::WeakClone { place, inner_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::AtomicLoad,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Atomic { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::AtomicLoad { place, inner_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::AtomicAdd,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Atomic { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                let delta = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::AtomicAdd {
                            place,
                            inner_ty,
                            delta,
                        },
                    );
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::LockGet,
                ..
            } => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Lock { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::LockGet { place, inner_ty });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::LockReplace,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Lock { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                let value = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::LockReplace {
                            place,
                            inner_ty,
                            value,
                        },
                    );
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListPush,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let val = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListPush {
                        place,
                        elem_ty,
                        value: val,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListClear,
                ..
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                self.emit(MirStmt::ListClear {
                    place,
                    elem_ty,
                    span: expr.span,
                    line: self.current_line,
                });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListTruncate,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let new_len = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListTruncate {
                        place,
                        elem_ty,
                        new_len,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListReserve,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                let cap = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListReserve {
                        place,
                        elem_ty,
                        cap,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::AtomicStore,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Atomic { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                let value = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::AtomicStore {
                        place,
                        inner_ty,
                        value,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::LockSet,
                args,
            } => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Lock { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                let value = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::LockSet {
                        place,
                        inner_ty,
                        value,
                        span: expr.span,
                        line: self.current_line,
                    });
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid),
                args,
            } => {
                self.call_temp_loans.push(Vec::new());
                let raw_recv = self.lower_method_receiver(*fid, receiver, hir_fn);
                if self.terminated {
                    let _ = self.call_temp_loans.pop();
                    return;
                }
                let recv_op = if !self.fn_receiver_mut.get(fid).copied().unwrap_or(false)
                    && args.iter().any(|a| expr_may_mutate(&a.value))
                {
                    self.snapshot_operand_if_mutable_place(raw_recv)
                } else {
                    raw_recv
                };
                let mut arg_spans = Vec::with_capacity(args.len() + 1);
                arg_spans.push(receiver.span);
                arg_spans.extend(args.iter().map(|a| a.span));
                let mut lowered_args = Vec::with_capacity(args.len() + 1);
                lowered_args.push(recv_op);
                lowered_args.extend(self.lower_call_args(*fid, args, hir_fn));
                let temp_loans = self.call_temp_loans.pop().unwrap_or_default();
                if self.terminated {
                    return;
                }
                self.emit(MirStmt::Call {
                    dest: Some(dest),
                    callee: *fid,
                    args: lowered_args,
                    arg_spans,
                    span: expr.span,
                    line: self.current_line,
                });
                for loan_id in temp_loans.into_iter().rev() {
                    self.emit(MirStmt::LoanEnd(loan_id));
                }
            }
            HirExprKind::MethodCall {
                method: HirMethod::OutPrint,
                args,
                ..
            } => {
                let parts = if let Some(arg) = args.first() {
                    self.lower_print_arg(&arg.value, hir_fn)
                } else {
                    Vec::new()
                };
                if !self.terminated {
                    self.emit(MirStmt::Print { parts });
                }
            }
            HirExprKind::ArrayLit(elems) => {
                let elem_ty = match &dest.ty {
                    MirType::Array { elem, .. } => (**elem).clone(),
                    _ => MirType::Int(IntKind::Int),
                };
                let mut lowered = Vec::with_capacity(elems.len());
                for (i, e) in elems.iter().enumerate() {
                    let op = self.lower_expr_move(e, hir_fn);
                    if self.terminated {
                        return;
                    }
                    let op = if elems[i + 1..].iter().any(expr_may_mutate) {
                        self.snapshot_operand_if_mutable_place(op)
                    } else {
                        op
                    };
                    lowered.push(op);
                }
                self.emit_assign(
                    dest,
                    Rvalue::ArrayLit {
                        elem_ty,
                        elems: lowered,
                    },
                );
            }
            HirExprKind::ArrayZero { len, elem } => {
                self.emit_assign(
                    dest,
                    Rvalue::ArrayZero {
                        len: *len,
                        elem_ty: lower_type(elem),
                    },
                );
            }
            HirExprKind::StructLit { struct_id, fields } => {
                let mut lowered = Vec::with_capacity(fields.len());
                for (i, (idx, e)) in fields.iter().enumerate() {
                    let op = self.lower_expr_move(e, hir_fn);
                    if self.terminated {
                        return;
                    }
                    let op = if fields[i + 1..].iter().any(|(_, fe)| expr_may_mutate(fe)) {
                        self.snapshot_operand_if_mutable_place(op)
                    } else {
                        op
                    };
                    lowered.push((*idx, op));
                }
                self.emit_assign(
                    dest,
                    Rvalue::StructLit {
                        struct_id: *struct_id,
                        fields: lowered,
                    },
                );
            }
            HirExprKind::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                let mut lowered = Vec::with_capacity(args.len());
                for (i, e) in args.iter().enumerate() {
                    let op = self.lower_expr_move(e, hir_fn);
                    if self.terminated {
                        return;
                    }
                    let op = if args[i + 1..].iter().any(expr_may_mutate) {
                        self.snapshot_operand_if_mutable_place(op)
                    } else {
                        op
                    };
                    lowered.push(op);
                }
                self.emit_assign(
                    dest,
                    Rvalue::EnumLit {
                        enum_id: *enum_id,
                        variant_idx: *variant_idx,
                        args: lowered,
                    },
                );
            }
            HirExprKind::OptionSome(inner) => {
                let val = self.lower_expr_move(inner, hir_fn);
                self.emit_assign(dest, Rvalue::OptionSome(val));
            }
            HirExprKind::OptionNone => {
                self.emit_assign(dest, Rvalue::OptionNone);
            }
            HirExprKind::ResultOk(opt_inner) => {
                let val = opt_inner
                    .as_deref()
                    .map(|e| self.lower_expr_move(e, hir_fn));
                self.emit_assign(dest, Rvalue::ResultOk(val));
            }
            HirExprKind::ResultErr(inner) => {
                let val = self.lower_expr_move(inner, hir_fn);
                self.emit_assign(dest, Rvalue::ResultErr(val));
            }
            HirExprKind::If(ie) => {
                let join_bb = self.new_block();
                let mut any_reaches_join = false;

                for br in &ie.branches {
                    self.current_line = self.line_index.line_of(br.cond.span.start);
                    let cond = self.lower_expr_operand(&br.cond, hir_fn);
                    if self.terminated {
                        break;
                    }
                    let then_bb = self.new_block();
                    let next_bb = self.new_block();
                    self.terminate_branch(cond, then_bb, next_bb);

                    self.switch_to(then_bb);
                    self.current_line = self.line_index.line_of(br.value.span.start);
                    self.lower_expr_into(&br.value, dest.clone(), hir_fn);
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }

                    self.switch_to(next_bb);
                }

                if !self.terminated {
                    self.current_line = self.line_index.line_of(ie.else_expr.span.start);
                    self.lower_expr_into(&ie.else_expr, dest, hir_fn);
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }
                }

                self.switch_to(join_bb);
                if !any_reaches_join {
                    self.terminated = true;
                }
            }
            HirExprKind::Switch(sw) => {
                let opt_dest = if dest.ty == MirType::Void {
                    None
                } else {
                    Some(dest)
                };
                self.lower_switch(sw, opt_dest, hir_fn);
            }
            HirExprKind::Try { expr: inner, kind } => {
                let src_place = self.lower_as_addressable_place(inner, hir_fn);
                let int_ty = MirType::Int(IntKind::Int);
                let tag_id = self.alloc_temp(int_ty.clone());
                self.emit_assign(
                    Place::local(tag_id, int_ty.clone()),
                    Rvalue::ReadTag(src_place.clone()),
                );
                let ok_tag = match kind {
                    HirTryKind::Option => 1,
                    HirTryKind::Result { .. } => 0,
                };
                let is_ok_id = self.alloc_temp(MirType::Bool);
                self.emit_assign(
                    Place::local(is_ok_id, MirType::Bool),
                    Rvalue::Binary {
                        op: BinaryOp::Eq,
                        lhs: Operand::Copy(Place::local(tag_id, int_ty.clone())),
                        rhs: Operand::ConstInt(ok_tag, IntKind::Int),
                        operand_ty: int_ty,
                        result_ty: MirType::Bool,
                    },
                );

                let ok_bb = self.new_block();
                let fail_bb = self.new_block();
                self.terminate_branch(
                    Operand::Copy(Place::local(is_ok_id, MirType::Bool)),
                    ok_bb,
                    fail_bb,
                );

                // Failure path: propagate None or Err(e) directly out of the enclosing function.
                self.switch_to(fail_bb);
                let ret_ty = self.return_type.clone();
                let ret_tmp = self.alloc_local_with_source(
                    format!("_t{}", self.temp_counter),
                    ret_ty.clone(),
                    false,
                    true,
                    None,
                );
                self.temp_counter += 1;
                match kind {
                    HirTryKind::Option => {
                        self.emit_assign(Place::local(ret_tmp, ret_ty.clone()), Rvalue::OptionNone);
                    }
                    HirTryKind::Result { err_ty } => {
                        let mir_err_ty = lower_type(err_ty);
                        let move_err = !self.is_copy_type(&mir_err_ty);
                        let err_tmp = self.alloc_local_with_source(
                            format!("_t{}", self.temp_counter),
                            mir_err_ty.clone(),
                            false,
                            true,
                            None,
                        );
                        self.temp_counter += 1;
                        self.emit_assign(
                            Place::local(err_tmp, mir_err_ty.clone()),
                            Rvalue::ReadPayload {
                                place: src_place.clone(),
                                kind: PayloadKind::ResultErr,
                                field_idx: 0,
                                move_out: move_err,
                            },
                        );
                        let err_op = self.operand_for_move(Place::local(err_tmp, mir_err_ty));
                        self.emit_assign(
                            Place::local(ret_tmp, ret_ty.clone()),
                            Rvalue::ResultErr(err_op),
                        );
                    }
                }
                if self.has_any_cleanups() {
                    let cleanups = self.collect_cleanups_from(0);
                    self.run_scope_cleanups(&cleanups, hir_fn);
                }
                if !self.terminated {
                    let ret_op = self.operand_for_move(Place::local(ret_tmp, ret_ty));
                    self.terminate(Terminator::Return(Some(ret_op)));
                }

                // Success path: unwrap payload into `dest` (if non-void).
                self.switch_to(ok_bb);
                if dest.ty != MirType::Void {
                    let payload_kind = match kind {
                        HirTryKind::Option => PayloadKind::OptionSome,
                        HirTryKind::Result { .. } => PayloadKind::ResultOk,
                    };
                    let move_ok = !self.is_copy_type(&dest.ty);
                    self.emit_assign(
                        dest,
                        Rvalue::ReadPayload {
                            place: src_place,
                            kind: payload_kind,
                            field_idx: 0,
                            move_out: move_ok,
                        },
                    );
                }
            }
            HirExprKind::Or {
                expr: inner,
                fallback,
            } => {
                let src_place = self.lower_as_addressable_place(inner, hir_fn);
                let is_option = matches!(src_place.ty, MirType::Option(_));
                let int_ty = MirType::Int(IntKind::Int);
                let tag_id = self.alloc_temp(int_ty.clone());
                self.emit_assign(
                    Place::local(tag_id, int_ty.clone()),
                    Rvalue::ReadTag(src_place.clone()),
                );
                let ok_tag = if is_option { 1 } else { 0 };
                let is_ok_id = self.alloc_temp(MirType::Bool);
                self.emit_assign(
                    Place::local(is_ok_id, MirType::Bool),
                    Rvalue::Binary {
                        op: BinaryOp::Eq,
                        lhs: Operand::Copy(Place::local(tag_id, int_ty.clone())),
                        rhs: Operand::ConstInt(ok_tag, IntKind::Int),
                        operand_ty: int_ty,
                        result_ty: MirType::Bool,
                    },
                );

                let ok_bb = self.new_block();
                let fail_bb = self.new_block();
                let join_bb = self.new_block();
                self.terminate_branch(
                    Operand::Copy(Place::local(is_ok_id, MirType::Bool)),
                    ok_bb,
                    fail_bb,
                );

                self.switch_to(ok_bb);
                if dest.ty != MirType::Void {
                    let payload_kind = if is_option {
                        PayloadKind::OptionSome
                    } else {
                        PayloadKind::ResultOk
                    };
                    let move_ok = !self.is_copy_type(&dest.ty);
                    self.emit_assign(
                        dest.clone(),
                        Rvalue::ReadPayload {
                            place: src_place.clone(),
                            kind: payload_kind,
                            field_idx: 0,
                            move_out: move_ok,
                        },
                    );
                }
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(fail_bb);
                match fallback.as_ref() {
                    HirOrFallback::Default(def_expr) => {
                        self.lower_expr_into(def_expr, dest, hir_fn);
                        if !self.terminated {
                            self.terminate(Terminator::Goto(join_bb));
                        }
                    }
                    HirOrFallback::Block { err_local, body } => {
                        self.defer_scopes.push(DeferScope {
                            cleanups: Vec::new(),
                        });
                        if let Some(lid) = err_local {
                            let info = &hir_fn.locals[lid.0];
                            let err_ty = lower_type(&info.ty);
                            let mir_id = self.alloc_local_full(
                                info.name.clone(),
                                err_ty.clone(),
                                false,
                                false,
                                false,
                                ParamMode::Read,
                                false,
                                None,
                                info.span,
                            );
                            self.hir_local_map.insert(*lid, (mir_id, false));
                            let move_err = !self.is_copy_type(&err_ty);
                            self.emit_assign(
                                Place::local(mir_id, err_ty.clone()),
                                Rvalue::ReadPayload {
                                    place: src_place,
                                    kind: PayloadKind::ResultErr,
                                    field_idx: 0,
                                    move_out: move_err,
                                },
                            );
                            if self.needs_drop(&err_ty) {
                                self.push_live_end(mir_id);
                            }
                        }
                        self.lower_block(body, hir_fn);
                        let scope = self.defer_scopes.pop().expect("or scope balanced");
                        if !self.terminated && !scope.cleanups.is_empty() {
                            let cleanups: Vec<ScopeCleanup> =
                                scope.cleanups.into_iter().rev().collect();
                            self.run_scope_cleanups(&cleanups, hir_fn);
                        }
                        if !self.terminated {
                            self.terminate(Terminator::Goto(join_bb));
                        }
                    }
                }

                self.switch_to(join_bb);
            }
            HirExprKind::Panic { parts } => {
                let mut mir_parts = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        HirStringPart::Literal(s) => {
                            mir_parts.push(MirPrintPart::Literal(s.clone()));
                        }
                        HirStringPart::Expr(e) => {
                            let op = self.lower_expr_operand(e, hir_fn);
                            mir_parts.push(MirPrintPart::Value {
                                operand: op,
                                ty: lower_type(&e.ty),
                            });
                        }
                    }
                }
                self.emit_check(
                    CheckKind::Panic,
                    expr.span,
                    CheckFact::Panic { parts: mir_parts },
                );
                self.terminate(Terminator::Unreachable);
            }
            HirExprKind::StringInterp(_) | HirExprKind::Error => {}
        }
    }

    fn lower_switch(&mut self, sw: &HirSwitch, dest: Option<Place>, hir_fn: &HirFn) {
        let scrut_place = self.lower_as_addressable_place(&sw.scrutinee, hir_fn);
        let scrut_is_temp =
            matches!(scrut_place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
        let scrut_is_mut = sw.scrutinee_is_mut && !scrut_is_temp;
        let join_bb = self.new_block();
        let mut any_reaches_join = false;

        for (idx, case) in sw.cases.iter().enumerate() {
            let is_last = idx + 1 == sw.cases.len();
            if case.patterns.len() == 1 {
                let pat = &case.patterns[0];
                let need_last_range_fact = is_last && pat_has_int_range(pat);
                let unconditional = (is_last && !need_last_range_fact) || !pat_needs_test(pat);
                let next_bb = if unconditional {
                    None
                } else {
                    let nbb = self.new_block();
                    self.lower_pattern_test(&scrut_place, pat, nbb);
                    if need_last_range_fact {
                        self.blocks[nbb.0].terminator = Terminator::Unreachable;
                        None
                    } else {
                        Some(nbb)
                    }
                };

                self.defer_scopes.push(DeferScope {
                    cleanups: Vec::new(),
                });
                let mut bound_ids = Vec::new();
                self.lower_pattern_bind(
                    &scrut_place,
                    &scrut_place,
                    pat,
                    hir_fn,
                    false,
                    scrut_is_mut,
                    &mut bound_ids,
                );
                if !scrut_is_temp && !bound_ids.is_empty() {
                    let loan_id = self.fresh_loan_id();
                    self.emit(MirStmt::LoanStart {
                        loan_id,
                        holder: bound_ids[0],
                        target: scrut_place.clone(),
                        mutable: scrut_is_mut,
                        kind: LoanKind::Switch,
                        span: case.span,
                        line: self.line_index.line_of(case.span.start),
                    });
                    self.push_loan_end(loan_id);
                }
                self.lower_block(&case.body, hir_fn);
                let mut val_tmp_place: Option<Place> = None;
                if !self.terminated
                    && let (Some(d), Some(val)) = (&dest, &case.value)
                {
                    self.current_line = self.line_index.line_of(val.span.start);
                    let tmp_id = self.alloc_local_with_source(
                        format!("_t{}", self.temp_counter),
                        d.ty.clone(),
                        false,
                        true,
                        None,
                    );
                    self.temp_counter += 1;
                    let tmp_place = Place::local(tmp_id, d.ty.clone());
                    self.lower_expr_into(val, tmp_place.clone(), hir_fn);
                    val_tmp_place = Some(tmp_place);
                }
                let arm_scope = self
                    .defer_scopes
                    .pop()
                    .expect("switch arm defer_scope balanced");
                if !self.terminated && !arm_scope.cleanups.is_empty() {
                    let cleanups: Vec<ScopeCleanup> =
                        arm_scope.cleanups.into_iter().rev().collect();
                    self.run_scope_cleanups(&cleanups, hir_fn);
                }
                if !self.terminated {
                    if let (Some(d), Some(tmp_place)) = (&dest, val_tmp_place) {
                        let op = self.operand_for_move(tmp_place);
                        self.emit_assign(d.clone(), Rvalue::Use(op));
                    }
                    any_reaches_join = true;
                    self.terminate(Terminator::Goto(join_bb));
                }

                if let Some(nbb) = next_bb {
                    self.switch_to(nbb);
                } else {
                    break;
                }
            } else {
                let body_bb = self.new_block();
                let next_case_bb = if is_last { None } else { Some(self.new_block()) };
                let prealloc_ids = self.prealloc_pattern_bindings(
                    &case.patterns[0],
                    hir_fn,
                    scrut_is_temp,
                    scrut_is_mut,
                );

                let mut fell_through_unconditional = false;
                for (p_idx, pat) in case.patterns.iter().enumerate() {
                    let is_last_pat = p_idx + 1 == case.patterns.len();
                    let need_last_range_fact = is_last && is_last_pat && pat_has_int_range(pat);
                    let unconditional =
                        (is_last && is_last_pat && !need_last_range_fact) || !pat_needs_test(pat);
                    let fail_bb = if unconditional {
                        None
                    } else if !is_last_pat || need_last_range_fact {
                        Some(self.new_block())
                    } else {
                        next_case_bb
                    };

                    if let Some(fbb) = fail_bb {
                        self.lower_pattern_test(&scrut_place, pat, fbb);
                        if need_last_range_fact {
                            self.blocks[fbb.0].terminator = Terminator::Unreachable;
                        }
                    }
                    let mut ignored_ids = Vec::new();
                    self.lower_pattern_bind(
                        &scrut_place,
                        &scrut_place,
                        pat,
                        hir_fn,
                        true,
                        scrut_is_mut,
                        &mut ignored_ids,
                    );
                    self.terminate(Terminator::Goto(body_bb));

                    if let Some(fbb) = fail_bb {
                        if !is_last_pat {
                            self.switch_to(fbb);
                        }
                    } else {
                        fell_through_unconditional = true;
                        break;
                    }
                }

                self.switch_to(body_bb);
                self.defer_scopes.push(DeferScope {
                    cleanups: Vec::new(),
                });
                if !scrut_is_temp && !prealloc_ids.is_empty() {
                    let loan_id = self.fresh_loan_id();
                    self.emit(MirStmt::LoanStart {
                        loan_id,
                        holder: prealloc_ids[0],
                        target: scrut_place.clone(),
                        mutable: scrut_is_mut,
                        kind: LoanKind::Switch,
                        span: case.span,
                        line: self.line_index.line_of(case.span.start),
                    });
                    self.push_loan_end(loan_id);
                }
                self.lower_block(&case.body, hir_fn);
                let mut val_tmp_place: Option<Place> = None;
                if !self.terminated
                    && let (Some(d), Some(val)) = (&dest, &case.value)
                {
                    self.current_line = self.line_index.line_of(val.span.start);
                    let tmp_id = self.alloc_local_with_source(
                        format!("_t{}", self.temp_counter),
                        d.ty.clone(),
                        false,
                        true,
                        None,
                    );
                    self.temp_counter += 1;
                    let tmp_place = Place::local(tmp_id, d.ty.clone());
                    self.lower_expr_into(val, tmp_place.clone(), hir_fn);
                    val_tmp_place = Some(tmp_place);
                }
                let arm_scope = self
                    .defer_scopes
                    .pop()
                    .expect("switch arm defer_scope balanced");
                if !self.terminated && !arm_scope.cleanups.is_empty() {
                    let cleanups: Vec<ScopeCleanup> =
                        arm_scope.cleanups.into_iter().rev().collect();
                    self.run_scope_cleanups(&cleanups, hir_fn);
                }
                if !self.terminated {
                    if let (Some(d), Some(tmp_place)) = (&dest, val_tmp_place) {
                        let op = self.operand_for_move(tmp_place);
                        self.emit_assign(d.clone(), Rvalue::Use(op));
                    }
                    any_reaches_join = true;
                    self.terminate(Terminator::Goto(join_bb));
                }

                if let Some(nbb) = next_case_bb
                    && !fell_through_unconditional
                {
                    self.switch_to(nbb);
                } else {
                    break;
                }
            }
        }

        self.switch_to(join_bb);
        if !any_reaches_join {
            self.terminated = true;
        }
    }

    fn prealloc_pattern_bindings(
        &mut self,
        pat: &HirPattern,
        hir_fn: &HirFn,
        scrut_is_temp: bool,
        scrut_is_mut: bool,
    ) -> Vec<MirLocalId> {
        let mut out = Vec::new();
        self.prealloc_pattern_bindings_inner(pat, hir_fn, scrut_is_temp, scrut_is_mut, &mut out);
        out
    }

    fn prealloc_pattern_bindings_inner(
        &mut self,
        pat: &HirPattern,
        hir_fn: &HirFn,
        scrut_is_temp: bool,
        scrut_is_mut: bool,
        out: &mut Vec<MirLocalId>,
    ) {
        match pat {
            HirPattern::Wildcard
            | HirPattern::BoolLit(_)
            | HirPattern::IntRange { .. }
            | HirPattern::StringLit(_)
            | HirPattern::OptionNone => {}
            HirPattern::Binding(lid) => {
                if !self.hir_local_map.contains_key(lid) {
                    let info = &hir_fn.locals[lid.0];
                    let base_ty = lower_type(&info.ty);
                    let by_ptr = !scrut_is_temp && scrut_is_mut && info.mutable;
                    let mir_ty = if by_ptr {
                        MirType::Ptr(Box::new(base_ty))
                    } else {
                        base_ty
                    };
                    let mir_id = self.alloc_local_full(
                        info.name.clone(),
                        mir_ty,
                        false,
                        false,
                        info.mutable,
                        info.mode,
                        false,
                        None,
                        info.span,
                    );
                    if !scrut_is_temp && !by_ptr {
                        self.locals[mir_id.0].is_borrowed = true;
                    }
                    self.hir_local_map.insert(*lid, (mir_id, by_ptr));
                    out.push(mir_id);
                }
            }
            HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => {
                self.prealloc_pattern_bindings_inner(sub, hir_fn, scrut_is_temp, scrut_is_mut, out);
            }
            HirPattern::ResultOk(Some(sub)) => {
                self.prealloc_pattern_bindings_inner(sub, hir_fn, scrut_is_temp, scrut_is_mut, out);
            }
            HirPattern::ResultOk(None) => {}
            HirPattern::EnumVariant { args, .. } => {
                for a in args {
                    self.prealloc_pattern_bindings_inner(
                        a,
                        hir_fn,
                        scrut_is_temp,
                        scrut_is_mut,
                        out,
                    );
                }
            }
        }
    }

    fn payload_type(&self, place_ty: &MirType, kind: PayloadKind, field_idx: usize) -> MirType {
        match (kind, place_ty) {
            (PayloadKind::Enum { enum_id, variant_idx }, _) => {
                self.enums[enum_id.0].variants[variant_idx].fields[field_idx]
                    .ty
                    .clone()
            }
            (PayloadKind::OptionSome, MirType::Option(inner)) => (**inner).clone(),
            (PayloadKind::ResultOk, MirType::Result { ok, .. }) => (**ok).clone(),
            (PayloadKind::ResultErr, MirType::Result { err, .. }) => (**err).clone(),
            _ => MirType::Void,
        }
    }

    /// Tests whether `place` matches `pat`; branches to `fail_bb` on mismatch and
    /// leaves `self.current_bb` at the continuation block on match.
    fn lower_pattern_test(&mut self, place: &Place, pat: &HirPattern, fail_bb: BlockId) {
        match pat {
            HirPattern::Wildcard | HirPattern::Binding(_) => {}
            HirPattern::BoolLit(b) => {
                let cond_id = self.alloc_temp(MirType::Bool);
                self.emit_assign(
                    Place::local(cond_id, MirType::Bool),
                    Rvalue::Binary {
                        op: BinaryOp::Eq,
                        lhs: Operand::Copy(place.clone()),
                        rhs: Operand::ConstBool(*b),
                        operand_ty: MirType::Bool,
                        result_ty: MirType::Bool,
                    },
                );
                let ok_bb = self.new_block();
                self.terminate_branch(
                    Operand::Copy(Place::local(cond_id, MirType::Bool)),
                    ok_bb,
                    fail_bb,
                );
                self.switch_to(ok_bb);
            }
            HirPattern::IntRange { lo, hi } => {
                let int_k = place.ty.as_int().unwrap_or(IntKind::Int);
                let int_ty = MirType::Int(int_k);
                if lo == hi {
                    let cond_id = self.alloc_temp(MirType::Bool);
                    self.emit_assign(
                        Place::local(cond_id, MirType::Bool),
                        Rvalue::Binary {
                            op: BinaryOp::Eq,
                            lhs: Operand::Copy(place.clone()),
                            rhs: Operand::ConstInt(*lo, int_k),
                            operand_ty: int_ty,
                            result_ty: MirType::Bool,
                        },
                    );
                    let ok_bb = self.new_block();
                    self.terminate_branch(
                        Operand::Copy(Place::local(cond_id, MirType::Bool)),
                        ok_bb,
                        fail_bb,
                    );
                    self.switch_to(ok_bb);
                } else {
                    let ge_id = self.alloc_temp(MirType::Bool);
                    self.emit_assign(
                        Place::local(ge_id, MirType::Bool),
                        Rvalue::Binary {
                            op: BinaryOp::GtEq,
                            lhs: Operand::Copy(place.clone()),
                            rhs: Operand::ConstInt(*lo, int_k),
                            operand_ty: int_ty.clone(),
                            result_ty: MirType::Bool,
                        },
                    );
                    let mid_bb = self.new_block();
                    self.terminate_branch(
                        Operand::Copy(Place::local(ge_id, MirType::Bool)),
                        mid_bb,
                        fail_bb,
                    );
                    self.switch_to(mid_bb);

                    let le_id = self.alloc_temp(MirType::Bool);
                    self.emit_assign(
                        Place::local(le_id, MirType::Bool),
                        Rvalue::Binary {
                            op: BinaryOp::LtEq,
                            lhs: Operand::Copy(place.clone()),
                            rhs: Operand::ConstInt(*hi, int_k),
                            operand_ty: int_ty,
                            result_ty: MirType::Bool,
                        },
                    );
                    let ok_bb = self.new_block();
                    self.terminate_branch(
                        Operand::Copy(Place::local(le_id, MirType::Bool)),
                        ok_bb,
                        fail_bb,
                    );
                    self.switch_to(ok_bb);
                }
            }
            HirPattern::StringLit(s) => {
                let cond_id = self.alloc_temp(MirType::Bool);
                self.emit_assign(
                    Place::local(cond_id, MirType::Bool),
                    Rvalue::Binary {
                        op: BinaryOp::Eq,
                        lhs: Operand::Copy(place.clone()),
                        rhs: Operand::ConstString(s.clone()),
                        operand_ty: MirType::String,
                        result_ty: MirType::Bool,
                    },
                );
                let ok_bb = self.new_block();
                self.terminate_branch(
                    Operand::Copy(Place::local(cond_id, MirType::Bool)),
                    ok_bb,
                    fail_bb,
                );
                self.switch_to(ok_bb);
            }
            HirPattern::OptionNone => {
                self.emit_tag_test(place, 0, fail_bb);
            }
            HirPattern::OptionSome(sub) => {
                self.emit_tag_test(place, 1, fail_bb);
                if pat_needs_test(sub) {
                    let sub_ty = self.payload_type(&place.ty, PayloadKind::OptionSome, 0);
                    let sub_tmp = self.alloc_local_with_source(
                        format!("_t{}", self.temp_counter),
                        sub_ty.clone(),
                        false,
                        true,
                        None,
                    );
                    self.temp_counter += 1;
                    let sub_place = Place::local(sub_tmp, sub_ty);
                    self.emit_assign(
                        sub_place.clone(),
                        Rvalue::ReadPayload {
                            place: place.clone(),
                            kind: PayloadKind::OptionSome,
                            field_idx: 0,
                            move_out: false,
                        },
                    );
                    self.lower_pattern_test(&sub_place, sub, fail_bb);
                }
            }
            HirPattern::ResultOk(opt_sub) => {
                self.emit_tag_test(place, 0, fail_bb);
                if let Some(sub) = opt_sub
                    && pat_needs_test(sub)
                {
                    let sub_ty = self.payload_type(&place.ty, PayloadKind::ResultOk, 0);
                    let sub_tmp = self.alloc_local_with_source(
                        format!("_t{}", self.temp_counter),
                        sub_ty.clone(),
                        false,
                        true,
                        None,
                    );
                    self.temp_counter += 1;
                    let sub_place = Place::local(sub_tmp, sub_ty);
                    self.emit_assign(
                        sub_place.clone(),
                        Rvalue::ReadPayload {
                            place: place.clone(),
                            kind: PayloadKind::ResultOk,
                            field_idx: 0,
                            move_out: false,
                        },
                    );
                    self.lower_pattern_test(&sub_place, sub, fail_bb);
                }
            }
            HirPattern::ResultErr(sub) => {
                self.emit_tag_test(place, 1, fail_bb);
                if pat_needs_test(sub) {
                    let sub_ty = self.payload_type(&place.ty, PayloadKind::ResultErr, 0);
                    let sub_tmp = self.alloc_local_with_source(
                        format!("_t{}", self.temp_counter),
                        sub_ty.clone(),
                        false,
                        true,
                        None,
                    );
                    self.temp_counter += 1;
                    let sub_place = Place::local(sub_tmp, sub_ty);
                    self.emit_assign(
                        sub_place.clone(),
                        Rvalue::ReadPayload {
                            place: place.clone(),
                            kind: PayloadKind::ResultErr,
                            field_idx: 0,
                            move_out: false,
                        },
                    );
                    self.lower_pattern_test(&sub_place, sub, fail_bb);
                }
            }
            HirPattern::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                let tag = i128::try_from(*variant_idx).unwrap_or(0);
                self.emit_tag_test(place, tag, fail_bb);
                for (field_idx, sub) in args.iter().enumerate() {
                    if pat_needs_test(sub) {
                        let kind = PayloadKind::Enum {
                            enum_id: *enum_id,
                            variant_idx: *variant_idx,
                        };
                        let sub_ty = self.payload_type(&place.ty, kind, field_idx);
                        let sub_tmp = self.alloc_local_with_source(
                            format!("_t{}", self.temp_counter),
                            sub_ty.clone(),
                            false,
                            true,
                            None,
                        );
                        self.temp_counter += 1;
                        let sub_place = Place::local(sub_tmp, sub_ty);
                        self.emit_assign(
                            sub_place.clone(),
                            Rvalue::ReadPayload {
                                place: place.clone(),
                                kind,
                                field_idx,
                                move_out: false,
                            },
                        );
                        self.lower_pattern_test(&sub_place, sub, fail_bb);
                    }
                }
            }
        }
    }

    fn emit_tag_test(&mut self, place: &Place, expected_tag: i128, fail_bb: BlockId) {
        let int_ty = MirType::Int(IntKind::Int);
        let tag_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(tag_id, int_ty.clone()),
            Rvalue::ReadTag(place.clone()),
        );
        let cond_id = self.alloc_temp(MirType::Bool);
        self.emit_assign(
            Place::local(cond_id, MirType::Bool),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(Place::local(tag_id, int_ty.clone())),
                rhs: Operand::ConstInt(expected_tag, IntKind::Int),
                operand_ty: int_ty,
                result_ty: MirType::Bool,
            },
        );
        let ok_bb = self.new_block();
        self.terminate_branch(
            Operand::Copy(Place::local(cond_id, MirType::Bool)),
            ok_bb,
            fail_bb,
        );
        self.switch_to(ok_bb);
    }

    /// Binds all `HirPattern::Binding` leaves in `pat` from `place`.
    #[allow(clippy::too_many_arguments)]
    fn lower_pattern_bind(
        &mut self,
        scrut_root: &Place,
        place: &Place,
        pat: &HirPattern,
        hir_fn: &HirFn,
        use_preallocated: bool,
        scrut_is_mut: bool,
        bound_ids: &mut Vec<MirLocalId>,
    ) {
        match pat {
            HirPattern::Wildcard
            | HirPattern::BoolLit(_)
            | HirPattern::IntRange { .. }
            | HirPattern::StringLit(_)
            | HirPattern::OptionNone => {}
            HirPattern::Binding(lid) => {
                let info = &hir_fn.locals[lid.0];
                let ty = lower_type(&info.ty);
                let scrut_is_temp = matches!(scrut_root.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
                let by_ptr = !scrut_is_temp && scrut_is_mut && info.mutable;
                let mir_ty = if by_ptr {
                    MirType::Ptr(Box::new(ty.clone()))
                } else {
                    ty.clone()
                };
                let mir_id = if use_preallocated {
                    self.hir_local_map[lid].0
                } else {
                    let id = self.alloc_local_full(
                        info.name.clone(),
                        mir_ty.clone(),
                        false,
                        false,
                        info.mutable,
                        info.mode,
                        false,
                        None,
                        info.span,
                    );
                    if !scrut_is_temp && !by_ptr {
                        self.locals[id.0].is_borrowed = true;
                    }
                    self.hir_local_map.insert(*lid, (id, by_ptr));
                    id
                };
                bound_ids.push(mir_id);
                if by_ptr {
                    self.emit_ref_cow_if_needed(place);
                    self.emit_assign(
                        Place::local(mir_id, mir_ty),
                        Rvalue::Use(Operand::AddrOf(place.clone())),
                    );
                } else {
                    self.emit_assign(
                        Place::local(mir_id, mir_ty),
                        Rvalue::Use(Operand::Copy(place.clone())),
                    );
                }
            }
            HirPattern::OptionSome(sub) => {
                self.lower_payload_sub_bind(
                    scrut_root,
                    place,
                    PayloadKind::OptionSome,
                    0,
                    sub,
                    hir_fn,
                    use_preallocated,
                    scrut_is_mut,
                    bound_ids,
                );
            }
            HirPattern::ResultOk(Some(sub)) => {
                self.lower_payload_sub_bind(
                    scrut_root,
                    place,
                    PayloadKind::ResultOk,
                    0,
                    sub,
                    hir_fn,
                    use_preallocated,
                    scrut_is_mut,
                    bound_ids,
                );
            }
            HirPattern::ResultOk(None) => {}
            HirPattern::ResultErr(sub) => {
                self.lower_payload_sub_bind(
                    scrut_root,
                    place,
                    PayloadKind::ResultErr,
                    0,
                    sub,
                    hir_fn,
                    use_preallocated,
                    scrut_is_mut,
                    bound_ids,
                );
            }
            HirPattern::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                let kind = PayloadKind::Enum {
                    enum_id: *enum_id,
                    variant_idx: *variant_idx,
                };
                for (field_idx, sub) in args.iter().enumerate() {
                    self.lower_payload_sub_bind(
                        scrut_root,
                        place,
                        kind,
                        field_idx,
                        sub,
                        hir_fn,
                        use_preallocated,
                        scrut_is_mut,
                        bound_ids,
                    );
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_payload_sub_bind(
        &mut self,
        scrut_root: &Place,
        place: &Place,
        kind: PayloadKind,
        field_idx: usize,
        sub: &HirPattern,
        hir_fn: &HirFn,
        use_preallocated: bool,
        scrut_is_mut: bool,
        bound_ids: &mut Vec<MirLocalId>,
    ) {
        if !pat_has_bindings(sub) {
            return;
        }
        let root_is_temp =
            matches!(scrut_root.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
        if let HirPattern::Binding(lid) = sub {
            let info = &hir_fn.locals[lid.0];
            let ty = lower_type(&info.ty);
            let by_ptr = !root_is_temp && scrut_is_mut && info.mutable;
            let mir_ty = if by_ptr {
                MirType::Ptr(Box::new(ty.clone()))
            } else {
                ty.clone()
            };
            let mir_id = if use_preallocated {
                self.hir_local_map[lid].0
            } else {
                let id = self.alloc_local_full(
                    info.name.clone(),
                    mir_ty.clone(),
                    false,
                    false,
                    info.mutable,
                    info.mode,
                    false,
                    None,
                    info.span,
                );
                if !root_is_temp && !by_ptr {
                    self.locals[id.0].is_borrowed = true;
                }
                self.hir_local_map.insert(*lid, (id, by_ptr));
                id
            };
            bound_ids.push(mir_id);
            if by_ptr {
                self.emit_ref_cow_if_needed(place);
                self.emit_assign(
                    Place::local(mir_id, mir_ty),
                    Rvalue::AddrOfPayload {
                        place: place.clone(),
                        kind,
                        field_idx,
                    },
                );
                return;
            }
            let place_is_temp =
                matches!(place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
            let move_out = root_is_temp && place_is_temp && !self.is_copy_type(&ty);
            self.emit_assign(
                Place::local(mir_id, ty.clone()),
                Rvalue::ReadPayload {
                    place: place.clone(),
                    kind,
                    field_idx,
                    move_out,
                },
            );
            if move_out && self.needs_drop(&ty) {
                self.push_live_end(mir_id);
            }
            return;
        }
        let sub_ty = self.payload_type(&place.ty, kind, field_idx);
        if !root_is_temp && scrut_is_mut {
            self.emit_ref_cow_if_needed(place);
            let ptr_ty = MirType::Ptr(Box::new(sub_ty.clone()));
            let sub_tmp = self.alloc_local_with_source(
                format!("_t{}", self.temp_counter),
                ptr_ty.clone(),
                false,
                true,
                None,
            );
            self.temp_counter += 1;
            self.emit_assign(
                Place::local(sub_tmp, ptr_ty),
                Rvalue::AddrOfPayload {
                    place: place.clone(),
                    kind,
                    field_idx,
                },
            );
            let deref_place = Place::deref(sub_tmp, sub_ty);
            self.lower_pattern_bind(
                scrut_root,
                &deref_place,
                sub,
                hir_fn,
                use_preallocated,
                scrut_is_mut,
                bound_ids,
            );
            return;
        }
        let sub_tmp = self.alloc_local_with_source(
            format!("_t{}", self.temp_counter),
            sub_ty.clone(),
            false,
            true,
            None,
        );
        self.temp_counter += 1;
        let sub_place = Place::local(sub_tmp, sub_ty.clone());
        let place_is_temp =
            matches!(place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
        let move_out = root_is_temp && place_is_temp && !self.is_copy_type(&sub_ty);
        self.emit_assign(
            sub_place.clone(),
            Rvalue::ReadPayload {
                place: place.clone(),
                kind,
                field_idx,
                move_out,
            },
        );
        if move_out && self.needs_drop(&sub_ty) {
            self.push_live_end(sub_tmp);
        }
        self.lower_pattern_bind(
            scrut_root,
            &sub_place,
            sub,
            hir_fn,
            use_preallocated,
            scrut_is_mut,
            bound_ids,
        );
    }

    fn lower_closure_into(&mut self, closure: &HirClosure, dest: Place, hir_fn: &HirFn) {
        // Reserve a slot in `self.extra_fns` BEFORE lowering the closure body so nested
        // closures receive distinct sequential `FnId`s (`H-01`).
        let slot_idx = self.extra_fns.len();
        let fn_id = FnId(self.base_fn_count + slot_idx);
        self.extra_fns.push(MirFn {
            id: fn_id,
            name: format!("__closure_{}", fn_id.0),
            owner: None,
            params: Vec::new(),
            param_modes: Vec::new(),
            return_type: MirType::Void,
            locals: Vec::new(),
            blocks: Vec::new(),
            is_closure: true,
            is_own_closure: closure.is_own,
            closure_captures: Vec::new(),
            is_global_init: false,
            test_assert_regions: Vec::new(),
            span: closure.span,
        });
        let fn_ty = MirType::Fn {
            is_mut: closure.is_mut,
            params: closure
                .params
                .iter()
                .map(|p| MirFnParamType {
                    mode: p.mode,
                    ty: lower_type(&p.ty),
                })
                .collect(),
            ret: Box::new(lower_type(&closure.return_type)),
        };

        let mut capture_inits = Vec::with_capacity(closure.captures.len());
        let mut mir_captures = Vec::with_capacity(closure.captures.len());
        let mut pending_loans: Vec<(Place, bool, Span)> = Vec::new();

        // Prepare outer capture operands and collect loans for borrowing closures.
        for cap in &closure.captures {
            let (outer_mir_id, outer_is_deref) = self.hir_local_map[&cap.outer_local];
            let cap_ty = lower_type(&cap.ty);
            let outer_place = if outer_is_deref {
                Place::deref(outer_mir_id, cap_ty.clone())
            } else {
                Place::local(outer_mir_id, cap_ty.clone())
            };
            let operand = if closure.is_own {
                self.operand_for_move(outer_place.clone())
            } else {
                // Borrowing closure captures outer local by pointer (so mutations write through
                // and read captures don't copy owning types).
                Operand::AddrOf(outer_place.clone())
            };
            if !closure.is_own {
                pending_loans.push((outer_place.clone(), cap.mutated, cap.span));
            }
            capture_inits.push(MirCaptureInit {
                operand,
                outer_place,
                ty: cap_ty,
                mutable: cap.mutable,
                mutated: cap.mutated,
                by_move: closure.is_own,
                span: cap.span,
            });
        }

        // Synthesize the closure's MirFn body.
        let synthetic_hir = HirFn {
            id: fn_id,
            vis: hir_fn.vis,
            owner: None,
            name: format!("__closure_{}", fn_id.0),
            receiver: None,
            params: closure.params.clone(),
            return_type: closure.return_type.clone(),
            locals: closure.locals.clone(),
            body: closure.body.clone(),
            span: closure.span,
        };
        let mut cbuilder = FnBuilder::new(
            &synthetic_hir,
            self.source,
            self.structs,
            self.enums,
            self.line_index,
            self.fn_param_mut,
            self.fn_param_modes,
            self.fn_receiver_mut,
            self.fn_receiver_mode,
            self.base_fn_count,
            self.extra_fns,
            self.next_loan_id,
        );
        // Bind captured locals inside the closure function (by pointer for borrowing closures,
        // by value for `own` closures).
        for cap in &closure.captures {
            let cap_ty = lower_type(&cap.ty);
            let by_ptr = !closure.is_own;
            let local_ty = if by_ptr {
                MirType::Ptr(Box::new(cap_ty.clone()))
            } else {
                cap_ty.clone()
            };
            let mir_cap_id = cbuilder.alloc_local_full(
                cap.name.clone(),
                local_ty,
                false,
                false,
                cap.mutable,
                if cap.mutable { ParamMode::Mut } else { ParamMode::Read },
                false,
                None,
                cap.span,
            );
            cbuilder.hir_local_map.insert(cap.inner_local, (mir_cap_id, by_ptr));
            mir_captures.push(MirClosureCapture {
                local: mir_cap_id,
                name: cap.name.clone(),
                ty: cap_ty,
                mutable: cap.mutable,
                by_move: closure.is_own,
            });
        }
        let mut mir_fn = cbuilder.lower_fn(&synthetic_hir);
        mir_fn.is_closure = true;
        mir_fn.is_own_closure = closure.is_own;
        mir_fn.closure_captures = mir_captures;
        self.extra_fns[slot_idx] = mir_fn;

        let _ = hir_fn;
        let holder = match dest.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
            PlaceBase::Global(_) => MirLocalId(0),
        };
        self.emit_assign(
            dest,
            Rvalue::MakeClosure {
                fn_id,
                is_own: closure.is_own,
                mutates_capture: closure.mutates_capture,
                captures: capture_inits,
                fn_ty,
            },
        );
        for (target, mutable, cap_span) in pending_loans {
            let loan_id = self.fresh_loan_id();
            self.emit(MirStmt::LoanStart {
                loan_id,
                holder,
                target,
                mutable,
                kind: LoanKind::Closure,
                span: cap_span,
                line: self.line_index.line_of(cap_span.start),
            });
            let is_temp_holder = self.locals.get(holder.0).is_some_and(|l| l.is_temp);
            if is_temp_holder && let Some(call_frame) = self.call_temp_loans.last_mut() {
                call_frame.push(loan_id);
            } else {
                self.push_loan_end(loan_id);
            }
        }
    }

    fn lower_method_receiver(&mut self, fid: FnId, receiver: &HirExpr, hir_fn: &HirFn) -> Operand {
        let mode = self
            .fn_receiver_mode
            .get(&fid)
            .copied()
            .unwrap_or(ParamMode::Read);
        match mode {
            ParamMode::Mut => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                Operand::AddrOf(place)
            }
            ParamMode::Own => self.lower_expr_move(receiver, hir_fn),
            ParamMode::Read => self.lower_expr_operand(receiver, hir_fn),
        }
    }

    fn lower_call_args(
        &mut self,
        fid: FnId,
        args: &[proto_sema::hir::HirCallArg],
        hir_fn: &HirFn,
    ) -> Vec<Operand> {
        let modes = self.fn_param_modes.get(&fid).cloned();
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let mode = modes
                .as_ref()
                .and_then(|v| v.get(idx))
                .copied()
                .unwrap_or(arg.mode);
            let op = match mode {
                ParamMode::Mut => {
                    let place = self.lower_as_addressable_place(&arg.value, hir_fn);
                    self.emit_ref_cow_if_needed(&place);
                    Operand::AddrOf(place)
                }
                ParamMode::Own => self.lower_expr_move(&arg.value, hir_fn),
                ParamMode::Read => {
                    let raw = self.lower_expr_operand(&arg.value, hir_fn);
                    if args[idx + 1..].iter().any(|a| expr_may_mutate(&a.value)) {
                        self.snapshot_operand_if_mutable_place(raw)
                    } else {
                        raw
                    }
                }
            };
            if self.terminated {
                break;
            }
            out.push(op);
        }
        out
    }

    fn lower_indirect_call_args(
        &mut self,
        modes: &[ParamMode],
        args: &[proto_sema::hir::HirCallArg],
        hir_fn: &HirFn,
    ) -> Vec<Operand> {
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let mode = modes.get(idx).copied().unwrap_or(arg.mode);
            let op = match mode {
                ParamMode::Mut => {
                    let place = self.lower_as_addressable_place(&arg.value, hir_fn);
                    self.emit_ref_cow_if_needed(&place);
                    Operand::AddrOf(place)
                }
                ParamMode::Own => self.lower_expr_move(&arg.value, hir_fn),
                ParamMode::Read => {
                    let raw = self.lower_expr_operand(&arg.value, hir_fn);
                    if args[idx + 1..].iter().any(|a| expr_may_mutate(&a.value)) {
                        self.snapshot_operand_if_mutable_place(raw)
                    } else {
                        raw
                    }
                }
            };
            if self.terminated {
                break;
            }
            out.push(op);
        }
        out
    }
}

/// Returns `true` if evaluating `expr` could mutate a local (via a call, `or` block, or `match`).
fn expr_may_mutate(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Call { .. }
        | HirExprKind::CallIndirect { .. }
        | HirExprKind::MethodCall { .. }
        | HirExprKind::Switch(_)
        | HirExprKind::Or { .. }
        | HirExprKind::Try { .. }
        | HirExprKind::Panic { .. } => true,
        HirExprKind::If(ie) => {
            ie.branches
                .iter()
                .any(|b| expr_may_mutate(&b.cond) || expr_may_mutate(&b.value))
                || expr_may_mutate(&ie.else_expr)
        }
        HirExprKind::Unary { expr: inner, .. }
        | HirExprKind::Widen { expr: inner, .. }
        | HirExprKind::Convert { expr: inner, .. }
        | HirExprKind::ArrayToView(inner)
        | HirExprKind::ListToView(inner)
        | HirExprKind::Ref(inner)
        | HirExprKind::Weak(inner)
        | HirExprKind::RefDeref(inner)
        | HirExprKind::AtomicNew(inner)
        | HirExprKind::LockNew(inner)
        | HirExprKind::Field { object: inner, .. }
        | HirExprKind::OptionSome(inner)
        | HirExprKind::ResultErr(inner) => expr_may_mutate(inner),
        HirExprKind::RefSame { lhs, rhs } => expr_may_mutate(lhs) || expr_may_mutate(rhs),
        HirExprKind::ResultOk(opt) => opt.as_deref().is_some_and(expr_may_mutate),
        HirExprKind::Binary { lhs, rhs, .. } => expr_may_mutate(lhs) || expr_may_mutate(rhs),
        HirExprKind::Index { object, index } => expr_may_mutate(object) || expr_may_mutate(index),
        HirExprKind::Slice {
            object, start, end, ..
        } => {
            expr_may_mutate(object)
                || start.as_deref().is_some_and(expr_may_mutate)
                || end.as_deref().is_some_and(expr_may_mutate)
        }
        HirExprKind::ArrayLit(elems) | HirExprKind::EnumVariant { args: elems, .. } => {
            elems.iter().any(expr_may_mutate)
        }
        HirExprKind::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_may_mutate(e)),
        HirExprKind::StringInterp(parts) => parts
            .iter()
            .any(|p| matches!(p, HirStringPart::Expr(e) if expr_may_mutate(e))),
        HirExprKind::IntLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Local(_)
        | HirExprKind::Const(_)
        | HirExprKind::Global(_)
        | HirExprKind::SelfRef
        | HirExprKind::FnRef(_)
        | HirExprKind::Closure(_)
        | HirExprKind::ArrayZero { .. }
        | HirExprKind::ListZero { .. }
        | HirExprKind::OptionNone
        | HirExprKind::Error => false,
    }
}

const fn assign_to_binary(op: AssignOp) -> BinaryOp {
    match op {
        AssignOp::AddAssign => BinaryOp::Add,
        AssignOp::SubAssign => BinaryOp::Sub,
        AssignOp::MulAssign => BinaryOp::Mul,
        AssignOp::DivAssign => BinaryOp::Div,
        AssignOp::RemAssign => BinaryOp::Rem,
        AssignOp::BitAndAssign => BinaryOp::BitAnd,
        AssignOp::BitOrAssign => BinaryOp::BitOr,
        AssignOp::BitXorAssign => BinaryOp::BitXor,
        AssignOp::ShlAssign => BinaryOp::Shl,
        AssignOp::ShrAssign => BinaryOp::Shr,
        AssignOp::Assign => BinaryOp::Add,
    }
}

fn pat_needs_test(pat: &HirPattern) -> bool {
    !matches!(pat, HirPattern::Wildcard | HirPattern::Binding(_))
}

fn pat_has_int_range(pat: &HirPattern) -> bool {
    match pat {
        HirPattern::IntRange { .. } => true,
        HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => pat_has_int_range(sub),
        HirPattern::ResultOk(opt) => opt.as_deref().is_some_and(pat_has_int_range),
        HirPattern::EnumVariant { args, .. } => args.iter().any(pat_has_int_range),
        HirPattern::Wildcard
        | HirPattern::Binding(_)
        | HirPattern::BoolLit(_)
        | HirPattern::StringLit(_)
        | HirPattern::OptionNone => false,
    }
}

fn pat_has_bindings(pat: &HirPattern) -> bool {
    match pat {
        HirPattern::Wildcard
        | HirPattern::BoolLit(_)
        | HirPattern::IntRange { .. }
        | HirPattern::StringLit(_)
        | HirPattern::OptionNone => false,
        HirPattern::Binding(_) => true,
        HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => pat_has_bindings(sub),
        HirPattern::ResultOk(opt) => opt.as_deref().is_some_and(pat_has_bindings),
        HirPattern::EnumVariant { args, .. } => args.iter().any(pat_has_bindings),
    }
}
