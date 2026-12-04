//! Lowering checked HIR into CFG MIR with 1-based source line numbers.

use std::collections::HashMap;

use proto_sema::hir::{
    HirBlock, HirConst, HirExpr, HirExprKind, HirField, HirFn, HirForKind, HirMethod, HirModule,
    HirOrFallback, HirPattern, HirStmt, HirStmtKind, HirStringPart, HirSwitch, HirTryKind,
};
use proto_sema::{
    AssignOp, BinaryOp, FnId, IntKind, LocalId, Span, StructId, Type, TypeOwner, UnaryOp,
};

use crate::ir::{
    BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, MirConst,
    MirConstInit, MirEnum, MirEnumVariant, MirField, MirFn, MirLocal, MirLocalId, MirModule,
    MirPrintPart, MirStmt, MirStruct, MirType, Operand, PayloadKind, Place, Projection, Rvalue,
    Terminator,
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
    let mut fn_receiver_mut = HashMap::new();
    let mut entry_fn = None;
    for f in &hir.functions {
        if f.owner.is_none() && f.name == "main" {
            entry_fn = Some(f.id);
        }
        fn_param_mut.insert(
            f.id,
            f.params.iter().map(|p| p.mutable).collect::<Vec<_>>(),
        );
        fn_receiver_mut.insert(f.id, f.receiver.is_some_and(|r| r.mutable));
    }

    let functions: Vec<MirFn> = hir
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
                &fn_receiver_mut,
            );
            builder.lower_fn(f)
        })
        .collect();

    MirModule {
        file_name,
        structs,
        enums,
        consts,
        functions,
        entry_fn,
    }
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

struct DeferScope {
    defers: Vec<HirBlock>,
}

struct FnBuilder<'a> {
    source: &'a str,
    structs: &'a [MirStruct],
    enums: &'a [MirEnum],
    line_index: &'a LineIndex,
    fn_param_mut: &'a HashMap<FnId, Vec<bool>>,
    fn_receiver_mut: &'a HashMap<FnId, bool>,

    locals: Vec<MirLocal>,
    immutable_locals: std::collections::HashSet<MirLocalId>,
    params: Vec<MirLocalId>,
    hir_local_map: HashMap<LocalId, (MirLocalId, bool)>,
    self_local: Option<(MirLocalId, bool, MirType)>,
    return_type: MirType,

    blocks: Vec<BasicBlock>,
    current_bb: BlockId,
    terminated: bool,
    loop_stack: Vec<LoopTargets>,
    defer_scopes: Vec<DeferScope>,
    temp_counter: usize,
    current_line: u32,
}

impl<'a> FnBuilder<'a> {
    fn new(
        hir_fn: &HirFn,
        source: &'a str,
        structs: &'a [MirStruct],
        enums: &'a [MirEnum],
        line_index: &'a LineIndex,
        fn_param_mut: &'a HashMap<FnId, Vec<bool>>,
        fn_receiver_mut: &'a HashMap<FnId, bool>,
    ) -> Self {
        let mut builder = Self {
            source,
            structs,
            enums,
            line_index,
            fn_param_mut,
            fn_receiver_mut,
            locals: Vec::new(),
            immutable_locals: std::collections::HashSet::new(),
            params: Vec::new(),
            hir_local_map: HashMap::new(),
            self_local: None,
            return_type: lower_type(&hir_fn.return_type),
            blocks: Vec::new(),
            current_bb: BlockId(0),
            terminated: false,
            loop_stack: Vec::new(),
            defer_scopes: Vec::new(),
            temp_counter: 0,
            current_line: 0,
        };

        let entry = builder.new_block();
        builder.current_bb = entry;

        // Add `self` / `mut self` as the first parameter for methods.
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
            let id = builder.alloc_local("self".to_string(), param_ty, true, false);
            builder.params.push(id);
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
            let id = builder.alloc_local(p.name.clone(), param_ty, true, false);
            if !p.mutable {
                builder.immutable_locals.insert(id);
            }
            builder.params.push(id);
            builder.hir_local_map.insert(p.local_id, (id, by_ptr));
        }

        builder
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
        let id = MirLocalId(self.locals.len());
        self.locals.push(MirLocal {
            id,
            name,
            ty,
            is_param,
            is_temp,
            source_expr,
        });
        id
    }

    fn alloc_temp(&mut self, ty: MirType) -> MirLocalId {
        self.alloc_temp_named(ty, None)
    }

    fn alloc_temp_named(&mut self, ty: MirType, source_expr: Option<String>) -> MirLocalId {
        let n = self.temp_counter;
        self.temp_counter += 1;
        self.alloc_local_with_source(format!("_t{n}"), ty, false, true, source_expr)
    }

    fn source_expr_for_span(&self, span: Span) -> Option<String> {
        let raw = self.source.get(span.start..span.end)?.trim();
        if raw.is_empty() || raw.contains('\n') || raw.len() > 60 {
            return None;
        }
        Some(raw.to_string())
    }

    fn place_source_name(&self, place: &Place) -> Option<String> {
        let base_id = match place.base {
            crate::ir::PlaceBase::Local(id) | crate::ir::PlaceBase::Deref(id) => id,
        };
        let loc = &self.locals[base_id.0];
        let mut s = if loc.is_temp {
            loc.source_expr.clone()?
        } else {
            loc.name.clone()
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
            }
        }
        Some(s)
    }

    fn operand_source_name(&self, op: &Operand) -> Option<String> {
        match op {
            Operand::Copy(p) => self.place_source_name(p),
            Operand::ConstInt(v, _) => Some(v.to_string()),
            Operand::ConstBool(b) => Some(b.to_string()),
            Operand::ConstString(s) => Some(format!("{s:?}")),
            Operand::ConstRef(_) | Operand::AddrOf(_) => None,
        }
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            terminator: Terminator::Unreachable,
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
            IndexContainer::View => {
                let int_ty = MirType::Int(IntKind::Int);
                let len_name = self.place_source_name(place).map(|p| format!("{p}.len"));
                let len_id = self.alloc_temp_named(int_ty.clone(), len_name);
                let len_place = Place::local(len_id, int_ty);
                self.emit_assign(
                    len_place.clone(),
                    Rvalue::Len {
                        place: place.clone(),
                        container: LenContainer::View,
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
            self.terminated = true;
        }
    }

    fn lower_fn(mut self, hir_fn: &HirFn) -> MirFn {
        self.lower_block(&hir_fn.body, hir_fn);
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
            return_type: self.return_type,
            locals: self.locals,
            blocks: self.blocks,
        }
    }

    fn lower_block(&mut self, block: &HirBlock, hir_fn: &HirFn) {
        self.defer_scopes.push(DeferScope { defers: Vec::new() });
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
        if !self.terminated && !scope.defers.is_empty() {
            let defers: Vec<HirBlock> = scope.defers.into_iter().rev().collect();
            self.run_defer_blocks(&defers, hir_fn);
        }
    }

    fn has_any_defers(&self) -> bool {
        self.defer_scopes.iter().any(|s| !s.defers.is_empty())
    }

    fn collect_defers_from(&self, start_depth: usize) -> Vec<HirBlock> {
        let mut out = Vec::new();
        for scope in self.defer_scopes[start_depth..].iter().rev() {
            for blk in scope.defers.iter().rev() {
                out.push(blk.clone());
            }
        }
        out
    }

    fn run_defer_blocks(&mut self, defers: &[HirBlock], hir_fn: &HirFn) {
        if defers.is_empty() || self.terminated {
            return;
        }
        let saved_scopes = std::mem::take(&mut self.defer_scopes);
        let saved_loops = std::mem::take(&mut self.loop_stack);
        for blk in defers {
            if self.terminated {
                break;
            }
            self.lower_block(blk, hir_fn);
        }
        self.loop_stack = saved_loops;
        self.defer_scopes = saved_scopes;
    }

    fn lower_stmt(&mut self, stmt: &HirStmt, hir_fn: &HirFn) {
        self.current_line = self.line_index.line_of(stmt.span.start);
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                let info = &hir_fn.locals[local.0];
                let ty = lower_type(&info.ty);
                if info.name == "_" {
                    self.lower_expr_stmt(value, hir_fn);
                    return;
                }
                let mir_id = self.alloc_local(info.name.clone(), ty.clone(), false, false);
                if !info.mutable {
                    self.immutable_locals.insert(mir_id);
                }
                self.hir_local_map.insert(*local, (mir_id, false));
                let dest = Place::local(mir_id, ty);
                self.lower_expr_into(value, dest, hir_fn);
            }
            HirStmtKind::Assign { target, op, value } => {
                let place = self.lower_place(target, hir_fn);
                if self.terminated {
                    return;
                }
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
                        let id = self.alloc_local(info.name.clone(), bind_ty.clone(), false, false);
                        self.hir_local_map.insert(*binding, (id, *mutable));
                        Some(id)
                    };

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
                }
            },
            HirStmtKind::Switch(sw) => {
                self.lower_switch(sw, None, hir_fn);
            }
            HirStmtKind::Defer(blk) => {
                if let Some(scope) = self.defer_scopes.last_mut() {
                    scope.defers.push(blk.clone());
                }
            }
            HirStmtKind::Return(opt_expr) => {
                let mut op = opt_expr
                    .as_ref()
                    .map(|e| self.lower_expr_operand(e, hir_fn));
                if !self.terminated && self.has_any_defers() {
                    // Evaluate return value BEFORE running defers so defer mutations
                    // cannot overwrite the returned value.
                    if let Some(val) = op.take() {
                        let ret_ty = self.return_type.clone();
                        let ret_tmp = self.alloc_temp(ret_ty.clone());
                        let place = Place::local(ret_tmp, ret_ty);
                        self.emit_assign(place.clone(), Rvalue::Use(val));
                        op = Some(Operand::Copy(place));
                    }
                    let defers = self.collect_defers_from(0);
                    self.run_defer_blocks(&defers, hir_fn);
                }
                if !self.terminated {
                    self.terminate(Terminator::Return(op));
                }
            }
            HirStmtKind::Break => {
                if let Some(targets) = self.loop_stack.last().copied() {
                    let defers = self.collect_defers_from(targets.defer_scope_depth);
                    self.run_defer_blocks(&defers, hir_fn);
                    if !self.terminated {
                        self.terminate(Terminator::Goto(targets.break_bb));
                    }
                }
            }
            HirStmtKind::Continue => {
                if let Some(targets) = self.loop_stack.last().copied() {
                    let defers = self.collect_defers_from(targets.defer_scope_depth);
                    self.run_defer_blocks(&defers, hir_fn);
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
                let lowered_args = self.lower_call_args(*callee, args, hir_fn);
                self.emit(MirStmt::Call {
                    dest: None,
                    callee: *callee,
                    args: lowered_args,
                });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid),
                args,
            } => {
                let recv_op = self.lower_method_receiver(*fid, receiver, hir_fn);
                let mut lowered_args = Vec::with_capacity(args.len() + 1);
                lowered_args.push(recv_op);
                lowered_args.extend(self.lower_call_args(*fid, args, hir_fn));
                self.emit(MirStmt::Call {
                    dest: None,
                    callee: *fid,
                    args: lowered_args,
                });
            }
            _ => {
                let _ = self.lower_expr_operand(expr, hir_fn);
            }
        }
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
            | HirExprKind::SelfRef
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

    fn lower_operand_seq(&mut self, exprs: &[HirExpr], hir_fn: &HirFn) -> Option<Vec<Operand>> {
        let mut out = Vec::with_capacity(exprs.len());
        for (i, e) in exprs.iter().enumerate() {
            let op = self.lower_expr_operand(e, hir_fn);
            if self.terminated {
                return None;
            }
            let op = if exprs[i + 1..].iter().any(expr_may_mutate) {
                self.snapshot_operand_if_mutable_place(op)
            } else {
                op
            };
            out.push(op);
        }
        Some(out)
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
            HirExprKind::Local(_) | HirExprKind::SelfRef => {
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
            HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Index { .. }
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } => {
                let src = self.lower_place(expr, hir_fn);
                self.emit_assign(dest, Rvalue::Use(Operand::Copy(src)));
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => {
                let place = self.lower_as_addressable_place(object, hir_fn);
                let container = match &place.ty {
                    MirType::Array { len, .. } => LenContainer::FixedArray(*len),
                    MirType::View { .. } => LenContainer::View,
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
                let lowered_args = self.lower_call_args(*callee, args, hir_fn);
                self.emit(MirStmt::Call {
                    dest: Some(dest),
                    callee: *callee,
                    args: lowered_args,
                });
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid),
                args,
            } => {
                let raw_recv = self.lower_method_receiver(*fid, receiver, hir_fn);
                if self.terminated {
                    return;
                }
                let recv_op = if !self.fn_receiver_mut.get(fid).copied().unwrap_or(false)
                    && args.iter().any(|a| expr_may_mutate(&a.value))
                {
                    self.snapshot_operand_if_mutable_place(raw_recv)
                } else {
                    raw_recv
                };
                let mut lowered_args = Vec::with_capacity(args.len() + 1);
                lowered_args.push(recv_op);
                lowered_args.extend(self.lower_call_args(*fid, args, hir_fn));
                if self.terminated {
                    return;
                }
                self.emit(MirStmt::Call {
                    dest: Some(dest),
                    callee: *fid,
                    args: lowered_args,
                });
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
                let Some(lowered) = self.lower_operand_seq(elems, hir_fn) else {
                    return;
                };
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
                    let op = self.lower_expr_operand(e, hir_fn);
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
                let Some(lowered) = self.lower_operand_seq(args, hir_fn) else {
                    return;
                };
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
                let val = self.lower_expr_operand(inner, hir_fn);
                self.emit_assign(dest, Rvalue::OptionSome(val));
            }
            HirExprKind::OptionNone => {
                self.emit_assign(dest, Rvalue::OptionNone);
            }
            HirExprKind::ResultOk(opt_inner) => {
                let val = opt_inner
                    .as_deref()
                    .map(|e| self.lower_expr_operand(e, hir_fn));
                self.emit_assign(dest, Rvalue::ResultOk(val));
            }
            HirExprKind::ResultErr(inner) => {
                let val = self.lower_expr_operand(inner, hir_fn);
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
                let ret_tmp = self.alloc_temp(ret_ty.clone());
                match kind {
                    HirTryKind::Option => {
                        self.emit_assign(Place::local(ret_tmp, ret_ty.clone()), Rvalue::OptionNone);
                    }
                    HirTryKind::Result { err_ty } => {
                        let mir_err_ty = lower_type(err_ty);
                        let err_tmp = self.alloc_temp(mir_err_ty.clone());
                        self.emit_assign(
                            Place::local(err_tmp, mir_err_ty.clone()),
                            Rvalue::ReadPayload {
                                place: src_place.clone(),
                                kind: PayloadKind::ResultErr,
                                field_idx: 0,
                            },
                        );
                        self.emit_assign(
                            Place::local(ret_tmp, ret_ty.clone()),
                            Rvalue::ResultErr(Operand::Copy(Place::local(err_tmp, mir_err_ty))),
                        );
                    }
                }
                if self.has_any_defers() {
                    let defers = self.collect_defers_from(0);
                    self.run_defer_blocks(&defers, hir_fn);
                }
                if !self.terminated {
                    self.terminate(Terminator::Return(Some(Operand::Copy(Place::local(
                        ret_tmp, ret_ty,
                    )))));
                }

                // Success path: unwrap payload into `dest` (if non-void).
                self.switch_to(ok_bb);
                if dest.ty != MirType::Void {
                    let payload_kind = match kind {
                        HirTryKind::Option => PayloadKind::OptionSome,
                        HirTryKind::Result { .. } => PayloadKind::ResultOk,
                    };
                    self.emit_assign(
                        dest,
                        Rvalue::ReadPayload {
                            place: src_place,
                            kind: payload_kind,
                            field_idx: 0,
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
                    self.emit_assign(
                        dest.clone(),
                        Rvalue::ReadPayload {
                            place: src_place.clone(),
                            kind: payload_kind,
                            field_idx: 0,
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
                        if let Some(lid) = err_local {
                            let info = &hir_fn.locals[lid.0];
                            let err_ty = lower_type(&info.ty);
                            let mir_id =
                                self.alloc_local(info.name.clone(), err_ty.clone(), false, false);
                            self.hir_local_map.insert(*lid, (mir_id, false));
                            self.emit_assign(
                                Place::local(mir_id, err_ty),
                                Rvalue::ReadPayload {
                                    place: src_place,
                                    kind: PayloadKind::ResultErr,
                                    field_idx: 0,
                                },
                            );
                        }
                        self.lower_block(body, hir_fn);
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

                self.lower_pattern_bind(&scrut_place, pat, hir_fn, false);
                self.lower_block(&case.body, hir_fn);
                if !self.terminated {
                    if let (Some(d), Some(val)) = (&dest, &case.value) {
                        self.current_line = self.line_index.line_of(val.span.start);
                        self.lower_expr_into(val, d.clone(), hir_fn);
                    }
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }
                }

                if let Some(nbb) = next_bb {
                    self.switch_to(nbb);
                } else {
                    break;
                }
            } else {
                let body_bb = self.new_block();
                let next_case_bb = if is_last { None } else { Some(self.new_block()) };
                self.prealloc_pattern_bindings(&case.patterns[0], hir_fn);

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
                    self.lower_pattern_bind(&scrut_place, pat, hir_fn, true);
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
                self.lower_block(&case.body, hir_fn);
                if !self.terminated {
                    if let (Some(d), Some(val)) = (&dest, &case.value) {
                        self.current_line = self.line_index.line_of(val.span.start);
                        self.lower_expr_into(val, d.clone(), hir_fn);
                    }
                    if !self.terminated {
                        any_reaches_join = true;
                        self.terminate(Terminator::Goto(join_bb));
                    }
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

    fn prealloc_pattern_bindings(&mut self, pat: &HirPattern, hir_fn: &HirFn) {
        match pat {
            HirPattern::Wildcard
            | HirPattern::BoolLit(_)
            | HirPattern::IntRange { .. }
            | HirPattern::StringLit(_)
            | HirPattern::OptionNone => {}
            HirPattern::Binding(lid) => {
                if !self.hir_local_map.contains_key(lid) {
                    let info = &hir_fn.locals[lid.0];
                    let ty = lower_type(&info.ty);
                    let mir_id = self.alloc_local(info.name.clone(), ty, false, false);
                    self.hir_local_map.insert(*lid, (mir_id, false));
                }
            }
            HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => {
                self.prealloc_pattern_bindings(sub, hir_fn);
            }
            HirPattern::ResultOk(Some(sub)) => {
                self.prealloc_pattern_bindings(sub, hir_fn);
            }
            HirPattern::ResultOk(None) => {}
            HirPattern::EnumVariant { args, .. } => {
                for a in args {
                    self.prealloc_pattern_bindings(a, hir_fn);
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
                    let sub_tmp = self.alloc_temp(sub_ty.clone());
                    let sub_place = Place::local(sub_tmp, sub_ty);
                    self.emit_assign(
                        sub_place.clone(),
                        Rvalue::ReadPayload {
                            place: place.clone(),
                            kind: PayloadKind::OptionSome,
                            field_idx: 0,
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
                    let sub_tmp = self.alloc_temp(sub_ty.clone());
                    let sub_place = Place::local(sub_tmp, sub_ty);
                    self.emit_assign(
                        sub_place.clone(),
                        Rvalue::ReadPayload {
                            place: place.clone(),
                            kind: PayloadKind::ResultOk,
                            field_idx: 0,
                        },
                    );
                    self.lower_pattern_test(&sub_place, sub, fail_bb);
                }
            }
            HirPattern::ResultErr(sub) => {
                self.emit_tag_test(place, 1, fail_bb);
                if pat_needs_test(sub) {
                    let sub_ty = self.payload_type(&place.ty, PayloadKind::ResultErr, 0);
                    let sub_tmp = self.alloc_temp(sub_ty.clone());
                    let sub_place = Place::local(sub_tmp, sub_ty);
                    self.emit_assign(
                        sub_place.clone(),
                        Rvalue::ReadPayload {
                            place: place.clone(),
                            kind: PayloadKind::ResultErr,
                            field_idx: 0,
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
                        let sub_tmp = self.alloc_temp(sub_ty.clone());
                        let sub_place = Place::local(sub_tmp, sub_ty);
                        self.emit_assign(
                            sub_place.clone(),
                            Rvalue::ReadPayload {
                                place: place.clone(),
                                kind,
                                field_idx,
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
    fn lower_pattern_bind(
        &mut self,
        place: &Place,
        pat: &HirPattern,
        hir_fn: &HirFn,
        use_preallocated: bool,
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
                let mir_id = if use_preallocated {
                    self.hir_local_map[lid].0
                } else {
                    let id = self.alloc_local(info.name.clone(), ty.clone(), false, false);
                    self.hir_local_map.insert(*lid, (id, false));
                    id
                };
                self.emit_assign(
                    Place::local(mir_id, ty),
                    Rvalue::Use(Operand::Copy(place.clone())),
                );
            }
            HirPattern::OptionSome(sub) => {
                self.lower_payload_sub_bind(
                    place,
                    PayloadKind::OptionSome,
                    0,
                    sub,
                    hir_fn,
                    use_preallocated,
                );
            }
            HirPattern::ResultOk(Some(sub)) => {
                self.lower_payload_sub_bind(
                    place,
                    PayloadKind::ResultOk,
                    0,
                    sub,
                    hir_fn,
                    use_preallocated,
                );
            }
            HirPattern::ResultOk(None) => {}
            HirPattern::ResultErr(sub) => {
                self.lower_payload_sub_bind(
                    place,
                    PayloadKind::ResultErr,
                    0,
                    sub,
                    hir_fn,
                    use_preallocated,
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
                        place,
                        kind,
                        field_idx,
                        sub,
                        hir_fn,
                        use_preallocated,
                    );
                }
            }
        }
    }

    fn lower_payload_sub_bind(
        &mut self,
        place: &Place,
        kind: PayloadKind,
        field_idx: usize,
        sub: &HirPattern,
        hir_fn: &HirFn,
        use_preallocated: bool,
    ) {
        if !pat_has_bindings(sub) {
            return;
        }
        if let HirPattern::Binding(lid) = sub {
            let info = &hir_fn.locals[lid.0];
            let ty = lower_type(&info.ty);
            let mir_id = if use_preallocated {
                self.hir_local_map[lid].0
            } else {
                let id = self.alloc_local(info.name.clone(), ty.clone(), false, false);
                self.hir_local_map.insert(*lid, (id, false));
                id
            };
            self.emit_assign(
                Place::local(mir_id, ty),
                Rvalue::ReadPayload {
                    place: place.clone(),
                    kind,
                    field_idx,
                },
            );
            return;
        }
        let sub_ty = self.payload_type(&place.ty, kind, field_idx);
        let sub_tmp = self.alloc_temp(sub_ty.clone());
        let sub_place = Place::local(sub_tmp, sub_ty);
        self.emit_assign(
            sub_place.clone(),
            Rvalue::ReadPayload {
                place: place.clone(),
                kind,
                field_idx,
            },
        );
        self.lower_pattern_bind(&sub_place, sub, hir_fn, use_preallocated);
    }

    fn lower_method_receiver(&mut self, fid: FnId, receiver: &HirExpr, hir_fn: &HirFn) -> Operand {
        if self.fn_receiver_mut.get(&fid).copied().unwrap_or(false) {
            Operand::AddrOf(self.lower_place(receiver, hir_fn))
        } else {
            self.lower_expr_operand(receiver, hir_fn)
        }
    }

    fn lower_call_args(
        &mut self,
        fid: FnId,
        args: &[proto_sema::hir::HirCallArg],
        hir_fn: &HirFn,
    ) -> Vec<Operand> {
        let mut_flags = self.fn_param_mut.get(&fid);
        let mut out = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            let param_mut = mut_flags
                .and_then(|v| v.get(idx))
                .copied()
                .unwrap_or(arg.mutable);
            let op = if param_mut {
                Operand::AddrOf(self.lower_as_addressable_place(&arg.value, hir_fn))
            } else {
                let raw = self.lower_expr_operand(&arg.value, hir_fn);
                if args[idx + 1..].iter().any(|a| expr_may_mutate(&a.value)) {
                    self.snapshot_operand_if_mutable_place(raw)
                } else {
                    raw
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
        | HirExprKind::Field { object: inner, .. }
        | HirExprKind::OptionSome(inner)
        | HirExprKind::ResultErr(inner) => expr_may_mutate(inner),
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
        | HirExprKind::SelfRef
        | HirExprKind::ArrayZero { .. }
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
