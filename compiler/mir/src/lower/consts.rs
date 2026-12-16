//! Lowering top-level constants and compile-time constant expressions.

use std::collections::HashMap;

use denim_sema::hir::{ConstValue, HirConst, HirDistinct, HirExpr, HirExprKind, HirRule};
use denim_sema::{BinaryOp, FloatKind, IntKind, Type, UnaryOp};

use crate::ir::{MirConst, MirConstInit, MirType};

use super::lower_type;

pub(super) fn lower_const(
    c: &HirConst,
    all_consts: &[HirConst],
    distincts: &[HirDistinct],
    alias_rules: &HashMap<String, HirRule>,
) -> MirConst {
    let ty = lower_type(&c.ty, distincts);
    let elem_rule = super::contracts::elems::lower_static_hir_elem_rule(
        c.elem_rule.as_ref(),
        &c.ty,
        all_consts,
        distincts,
        alias_rules,
        None,
    );
    let init = c
        .const_val
        .as_ref()
        .and_then(|cv| MirConstInit::from_const_value(cv, &ty))
        .unwrap_or_else(|| lower_const_expr(&c.value, &ty, all_consts, distincts));

    MirConst {
        id: c.id,
        pkg: c.pkg.clone(),
        name: c.name.clone(),
        ty,
        elem_rule,
        init,
    }
}

pub(in crate::lower) fn eval_const_int_mir(
    expr: &HirExpr,
    all_consts: &[HirConst],
) -> Option<i128> {
    match &expr.kind {
        HirExprKind::IntLit(lit) => lit.as_val(),
        HirExprKind::Const(cid) => match all_consts.get(cid.0).and_then(|c| c.const_val.as_ref()) {
            Some(ConstValue::Int(v)) => Some(*v),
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
                UnaryOp::Not | UnaryOp::Deref => None,
            }
        }
        HirExprKind::Binary { op, lhs, rhs } => {
            let a = eval_const_int_mir(lhs, all_consts)?;
            let b = eval_const_int_mir(rhs, all_consts)?;
            let k = expr.ty.as_int()?;
            eval_const_int_binary(*op, a, b, k)
        }
        _ => None,
    }
}

fn eval_const_int_binary(op: BinaryOp, a: i128, b: i128, k: IntKind) -> Option<i128> {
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
        BinaryOp::Rem if b != 0 => {
            if b == -1 {
                Some(0)
            } else {
                a.checked_rem(b)
            }
        }
        BinaryOp::BitAnd => Some(a & b),
        BinaryOp::BitOr => Some(a | b),
        BinaryOp::BitXor => Some(a ^ b),
        BinaryOp::Shl => a.checked_shl(u32::try_from(b).ok()?),
        BinaryOp::Shr => Some(a >> u32::try_from(b).ok()?),
        _ => None,
    }
}

fn eval_const_bool_mir(expr: &HirExpr, all_consts: &[HirConst]) -> Option<bool> {
    match &expr.kind {
        HirExprKind::BoolLit(b) => Some(*b),
        HirExprKind::Const(cid) => match all_consts.get(cid.0).and_then(|c| c.const_val.as_ref()) {
            Some(ConstValue::Bool(b)) => Some(*b),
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
            Some(ConstValue::String(s)) => Some(s.clone()),
            _ => all_consts
                .get(cid.0)
                .and_then(|c| eval_const_str_mir(&c.value, all_consts)),
        },
        _ => None,
    }
}

fn lower_const_expr(
    expr: &HirExpr,
    ty: &MirType,
    all_consts: &[HirConst],
    distincts: &[HirDistinct],
) -> MirConstInit {
    match &expr.kind {
        HirExprKind::IntLit(lit) => MirConstInit::Int(
            lit.as_val().unwrap_or(0),
            ty.as_int().unwrap_or(IntKind::Int),
        ),
        HirExprKind::FloatLit { bits, kind } => MirConstInit::Float(*bits, *kind),
        HirExprKind::BoolLit(b) => MirConstInit::Bool(*b),
        HirExprKind::StringLit(s) => MirConstInit::String(s.clone()),
        HirExprKind::Const(cid) => {
            if let Some(c) = all_consts.get(cid.0) {
                if let Some(cv) = &c.const_val
                    && let Some(init) = MirConstInit::from_const_value(cv, ty)
                {
                    return init;
                }
                return lower_const_expr(&c.value, ty, all_consts, distincts);
            }
            MirConstInit::Int(0, IntKind::Int)
        }
        HirExprKind::DistinctCast(inner) => lower_const_expr(inner, ty, all_consts, distincts),
        HirExprKind::Widen {
            expr: inner, to, ..
        }
        | HirExprKind::Convert {
            expr: inner, to, ..
        } => {
            if let Some(v) = eval_const_int_mir(expr, all_consts) {
                MirConstInit::Int(v, *to)
            } else {
                lower_const_expr(inner, &MirType::Int(*to), all_consts, distincts)
            }
        }
        HirExprKind::FloatConv { .. } => {
            if let Some(fk) = ty.as_float()
                && let Some((bits, _)) = eval_const_float_mir(expr, all_consts)
            {
                return MirConstInit::Float(bits, fk);
            }
            if let Some(k) = ty.as_int()
                && let Some(v) = eval_const_int_mir(expr, all_consts)
            {
                return MirConstInit::Int(v, k);
            }
            MirConstInit::Int(0, IntKind::Int)
        }
        HirExprKind::Unary { .. } | HirExprKind::Binary { .. } => {
            if let Some(fk) = ty.as_float()
                && let Some((bits, _)) = eval_const_float_mir(expr, all_consts)
            {
                return MirConstInit::Float(bits, fk);
            }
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
        _ => lower_const_aggregate(expr, ty, all_consts, distincts),
    }
}

fn lower_const_aggregate(
    expr: &HirExpr,
    ty: &MirType,
    all_consts: &[HirConst],
    distincts: &[HirDistinct],
) -> MirConstInit {
    match &expr.kind {
        HirExprKind::ArrayLit(elems) => {
            let elem_ty = match ty {
                MirType::Array { elem, .. } => (**elem).clone(),
                _ => MirType::Int(IntKind::Int),
            };
            let lowered = elems
                .iter()
                .map(|e| lower_const_expr(e, &elem_ty, all_consts, distincts))
                .collect();
            MirConstInit::Array {
                elem_ty,
                elems: lowered,
            }
        }
        HirExprKind::ArrayZero { len, elem, .. } => MirConstInit::ArrayZero {
            len: *len,
            elem_ty: lower_type(elem, distincts),
        },
        HirExprKind::StructLit { struct_id, fields } => {
            let lowered = fields
                .iter()
                .map(|(idx, e)| {
                    (
                        *idx,
                        lower_const_expr(e, &lower_type(&e.ty, distincts), all_consts, distincts),
                    )
                })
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
                .map(|a| lower_const_expr(a, &lower_type(&a.ty, distincts), all_consts, distincts))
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
                _ => lower_type(&inner.ty, distincts),
            };
            MirConstInit::OptionSome(Box::new(lower_const_expr(
                inner, &inner_ty, all_consts, distincts,
            )))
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
                    .map(|e| Box::new(lower_const_expr(e, &ok_ty, all_consts, distincts))),
            )
        }
        HirExprKind::ResultErr(inner) => {
            let err_ty = match ty {
                MirType::Result { err, .. } => (**err).clone(),
                _ => lower_type(&inner.ty, distincts),
            };
            MirConstInit::ResultErr(Box::new(lower_const_expr(
                inner, &err_ty, all_consts, distincts,
            )))
        }
        _ => MirConstInit::Int(0, IntKind::Int),
    }
}

fn eval_const_float_mir(expr: &HirExpr, all_consts: &[HirConst]) -> Option<(u64, FloatKind)> {
    match &expr.kind {
        HirExprKind::FloatLit { bits, kind } => Some((*bits, *kind)),
        HirExprKind::Const(cid) => match all_consts.get(cid.0).and_then(|c| c.const_val.as_ref()) {
            Some(ConstValue::Float(bits, fk)) => Some((*bits, *fk)),
            _ => all_consts
                .get(cid.0)
                .and_then(|c| eval_const_float_mir(&c.value, all_consts)),
        },
        HirExprKind::DistinctCast(inner) => eval_const_float_mir(inner, all_consts),
        HirExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let (bits, fk) = eval_const_float_mir(inner, all_consts)?;
            Some((bits ^ fk.sign_bit(), fk))
        }
        HirExprKind::Binary { op, lhs, rhs } => {
            let (a, fk) = eval_const_float_mir(lhs, all_consts)?;
            let (b, _) = eval_const_float_mir(rhs, all_consts)?;
            let bits = match fk {
                FloatKind::F32 => {
                    let fa = f32::from_bits(a as u32);
                    let fb = f32::from_bits(b as u32);
                    let r = match op {
                        BinaryOp::Add => fa + fb,
                        BinaryOp::Sub => fa - fb,
                        BinaryOp::Mul => fa * fb,
                        BinaryOp::Div => fa / fb,
                        _ => return None,
                    };
                    u64::from(r.to_bits())
                }
                FloatKind::F64 => {
                    let fa = f64::from_bits(a);
                    let fb = f64::from_bits(b);
                    let r = match op {
                        BinaryOp::Add => fa + fb,
                        BinaryOp::Sub => fa - fb,
                        BinaryOp::Mul => fa * fb,
                        BinaryOp::Div => fa / fb,
                        _ => return None,
                    };
                    r.to_bits()
                }
            };
            Some((bits, fk))
        }
        HirExprKind::FloatConv {
            expr: inner,
            from,
            to,
        } => match (from.peel_alias(), to.peel_alias()) {
            (Type::Int(_), Type::Float(fk)) => {
                let v = eval_const_int_mir(inner, all_consts)?;
                let bits = match fk {
                    FloatKind::F32 => u64::from((v as f32).to_bits()),
                    FloatKind::F64 => (v as f64).to_bits(),
                };
                Some((bits, *fk))
            }
            (Type::Float(from_f), Type::Float(to_f)) => {
                let (b, _) = eval_const_float_mir(inner, all_consts)?;
                let bits = match (from_f, to_f) {
                    (FloatKind::F32, FloatKind::F64) => {
                        f64::from(f32::from_bits(b as u32)).to_bits()
                    }
                    (FloatKind::F64, FloatKind::F32) => {
                        u64::from((f64::from_bits(b) as f32).to_bits())
                    }
                    _ => b,
                };
                Some((bits, *to_f))
            }
            _ => None,
        },
        _ => None,
    }
}
