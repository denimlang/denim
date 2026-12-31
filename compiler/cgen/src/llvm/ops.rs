//! Operators and conversions, each with what C does around it (promotion of small integers,
//! the usual conversions of a comparison) written out.

use denim_sema::IntKind;

use crate::c_ast::{CBitOp, CCmpOp, CDivOp, CExpr, CExprKind, CFloatOp, CShiftOp, CType, CWrapOp};

use super::func::{Func, Val};
use super::ty::{IrTy, common_int, int_bits, int_signed, scalar, signed};

impl Func<'_, '_> {
    pub(super) fn convert(&mut self, value: Val, from: &CType, to: &CType) -> Val {
        let Some(to_ir) = scalar(to) else {
            return value;
        };
        let from_ir = value.ty;
        if to_ir == IrTy::I1 && from_ir != IrTy::I1 {
            let test = match from_ir {
                IrTy::Ptr => format!("icmp ne ptr {}, null", value.name),
                IrTy::Float | IrTy::Double => format!("fcmp une {}, 0.0", value.typed()),
                _ => format!("icmp ne {}, 0", value.typed()),
            };
            return self.instruction(to_ir, &test);
        }
        let op = match (from_ir, to_ir) {
            (a, b) if a == b => return value,
            (a, b) if a.is_int() && b.is_int() => {
                return self.resize(value, to_ir.bits(), signed(from));
            }
            (a, b) if a.is_int() && b.is_float() => {
                if signed(from) {
                    "sitofp"
                } else {
                    "uitofp"
                }
            }
            (a, b) if a.is_float() && b.is_int() => {
                if signed(to) {
                    "fptosi"
                } else {
                    "fptoui"
                }
            }
            (IrTy::Float, IrTy::Double) => "fpext",
            (IrTy::Double, IrTy::Float) => "fptrunc",
            (IrTy::Ptr, _) => "ptrtoint",
            _ => "inttoptr",
        };
        self.instruction(
            to_ir,
            &format!("{op} {} to {}", value.typed(), to_ir.text()),
        )
    }

    /// An integer widened by `sign` or truncated to `bits`.
    pub(super) fn resize(&mut self, value: Val, bits: u32, sign: bool) -> Val {
        let to = IrTy::int(bits);
        if value.ty == to {
            return value;
        }
        let op = if value.ty.bits() > bits {
            "trunc"
        } else if sign {
            "sext"
        } else {
            "zext"
        };
        self.instruction(to, &format!("{op} {} to {}", value.typed(), to.text()))
    }

    /// The operand `expr` of an operation in `kind`.
    fn int_operand(&mut self, expr: &CExpr, kind: IntKind) -> Result<Val, String> {
        self.value_as(expr, &CType::Int(kind))
    }

    pub(super) fn operator(&mut self, expr: &CExpr, ir: IrTy) -> Result<Val, String> {
        let tree = &self.module.file.tree;
        match &expr.kind {
            CExprKind::Cmp { op, lhs, rhs } => self.compare(*op, &tree[*lhs], &tree[*rhs]),
            CExprKind::LogicalAnd(lhs, rhs) => self.short_circuit(&tree[*lhs], &tree[*rhs], true),
            CExprKind::LogicalOr(lhs, rhs) => self.short_circuit(&tree[*lhs], &tree[*rhs], false),
            CExprKind::BoolNot(inner) => {
                let v = self.condition(&tree[*inner])?;
                Ok(self.instruction(IrTy::I1, &format!("xor i1 {}, true", v.name)))
            }
            CExprKind::BitNot { expr: inner, kind } => {
                let v = self.int_operand(&tree[*inner], *kind)?;
                Ok(self.instruction(ir, &format!("xor {}, -1", v.typed())))
            }
            CExprKind::Bitwise { op, lhs, rhs, kind } => {
                let a = self.int_operand(&tree[*lhs], *kind)?;
                let b = self.int_operand(&tree[*rhs], *kind)?;
                let op = match op {
                    CBitOp::And => "and",
                    CBitOp::Or => "or",
                    CBitOp::Xor => "xor",
                };
                Ok(self.instruction(ir, &format!("{op} {}, {}", a.typed(), b.name)))
            }
            CExprKind::WrapNeg { kind, expr: inner } => {
                let v = self.int_operand(&tree[*inner], *kind)?;
                Ok(self.instruction(ir, &format!("sub {} 0, {}", ir.text(), v.name)))
            }
            CExprKind::WrapArith { op, kind, lhs, rhs } => {
                let a = self.int_operand(&tree[*lhs], *kind)?;
                let b = self.int_operand(&tree[*rhs], *kind)?;
                let op = match op {
                    CWrapOp::Add => "add",
                    CWrapOp::Sub => "sub",
                    CWrapOp::Mul => "mul",
                };
                Ok(self.instruction(ir, &format!("{op} {}, {}", a.typed(), b.name)))
            }
            CExprKind::DivRem { op, kind, lhs, rhs } => {
                self.divide(*op, *kind, &tree[*lhs], &tree[*rhs])
            }
            CExprKind::Shift { op, kind, lhs, rhs } => {
                self.shift(*op, *kind, &tree[*lhs], &tree[*rhs])
            }
            CExprKind::FloatNeg(inner) => {
                let v = self.value(&tree[*inner])?;
                Ok(self.instruction(ir, &format!("fneg {}", v.typed())))
            }
            CExprKind::FloatArith { op, lhs, rhs } => {
                let a = self.value_as(&tree[*lhs], &expr.ty)?;
                let b = self.value_as(&tree[*rhs], &expr.ty)?;
                let op = match op {
                    CFloatOp::Add => "fadd",
                    CFloatOp::Sub => "fsub",
                    CFloatOp::Mul => "fmul",
                    CFloatOp::Div => "fdiv",
                };
                Ok(self.instruction(ir, &format!("{op} {}, {}", a.typed(), b.name)))
            }
            CExprKind::PtrArith { ptr, offset, sub } => {
                self.pointer_step(&tree[*ptr], &tree[*offset], *sub)
            }
            CExprKind::SizeMul(lhs, rhs) | CExprKind::SizeDiv(lhs, rhs) => {
                let a = self.value_as(&tree[*lhs], &CType::Size)?;
                let b = self.value_as(&tree[*rhs], &CType::Size)?;
                let op = if matches!(expr.kind, CExprKind::SizeMul(..)) {
                    "mul"
                } else {
                    "udiv"
                };
                Ok(self.instruction(ir, &format!("{op} {}, {}", a.typed(), b.name)))
            }
            other => Err(format!("the expression `{other:?}`")),
        }
    }

    fn compare(&mut self, op: CCmpOp, lhs: &CExpr, rhs: &CExpr) -> Result<Val, String> {
        let a = self.value(lhs)?;
        let b = self.value(rhs)?;
        if a.ty.is_float() || b.ty.is_float() {
            let wide = CType::Float(if a.ty == IrTy::Double || b.ty == IrTy::Double {
                denim_sema::FloatKind::F64
            } else {
                denim_sema::FloatKind::F32
            });
            let a = self.convert(a, &lhs.ty, &wide);
            let b = self.convert(b, &rhs.ty, &wide);
            // Every comparison with a NaN is false, except `!=`.
            let pred = match op {
                CCmpOp::Eq => "oeq",
                CCmpOp::NotEq => "une",
                CCmpOp::Lt => "olt",
                CCmpOp::LtEq => "ole",
                CCmpOp::Gt => "ogt",
                CCmpOp::GtEq => "oge",
            };
            let text = format!("fcmp {pred} {}, {}", a.typed(), b.name);
            return Ok(self.instruction(IrTy::I1, &text));
        }
        let (a, b, sign) = if a.ty == IrTy::Ptr || b.ty == IrTy::Ptr {
            let pointer = CType::VoidPtr;
            let a = self.convert(a, &lhs.ty, &pointer);
            let b = self.convert(b, &rhs.ty, &pointer);
            (a, b, false)
        } else {
            let (bits, sign) = common_int(&lhs.ty, &rhs.ty);
            let a = self.resize(a, bits, signed(&lhs.ty));
            let b = self.resize(b, bits, signed(&rhs.ty));
            (a, b, sign)
        };
        let pred = match (op, sign) {
            (CCmpOp::Eq, _) => "eq",
            (CCmpOp::NotEq, _) => "ne",
            (CCmpOp::Lt, true) => "slt",
            (CCmpOp::Lt, false) => "ult",
            (CCmpOp::LtEq, true) => "sle",
            (CCmpOp::LtEq, false) => "ule",
            (CCmpOp::Gt, true) => "sgt",
            (CCmpOp::Gt, false) => "ugt",
            (CCmpOp::GtEq, true) => "sge",
            (CCmpOp::GtEq, false) => "uge",
        };
        let text = format!("icmp {pred} {}, {}", a.typed(), b.name);
        Ok(self.instruction(IrTy::I1, &text))
    }

    /// `&&` and `||`: the right side runs only when the left one did not settle the answer.
    fn short_circuit(&mut self, lhs: &CExpr, rhs: &CExpr, is_and: bool) -> Result<Val, String> {
        let slot = self.alloca(&CType::Bool)?;
        let first = self.condition(lhs)?;
        self.store(&first, &slot);
        let more = self.fresh("more");
        let end = self.fresh("end");
        if is_and {
            self.branch(&first, &more, &end);
        } else {
            self.branch(&first, &end, &more);
        }
        self.label(&more);
        let second = self.condition(rhs)?;
        self.store(&second, &slot);
        self.label(&end);
        Ok(self.load(IrTy::I1, &slot))
    }

    /// Division and remainder; the checks in front rule out zero and `MIN / -1`, except for
    /// the signed remainder, which is 0 for every divisor of -1.
    fn divide(
        &mut self,
        op: CDivOp,
        kind: IntKind,
        lhs: &CExpr,
        rhs: &CExpr,
    ) -> Result<Val, String> {
        let a = self.int_operand(lhs, kind)?;
        let mut b = self.int_operand(rhs, kind)?;
        let sign = int_signed(kind);
        if op == CDivOp::Rem && sign {
            // `MIN % -1` overflows in the machine; `a % 1` has the same value, 0.
            let minus = self.instruction(IrTy::I1, &format!("icmp eq {}, -1", b.typed()));
            let ty = b.ty.text();
            let pick = format!("select i1 {}, {ty} 1, {}", minus.name, b.typed());
            b = self.instruction(b.ty, &pick);
        }
        let op = match (op, sign) {
            (CDivOp::Div, true) => "sdiv",
            (CDivOp::Div, false) => "udiv",
            (CDivOp::Rem, true) => "srem",
            (CDivOp::Rem, false) => "urem",
        };
        Ok(self.instruction(a.ty, &format!("{op} {}, {}", a.typed(), b.name)))
    }

    /// Shifts in the width C promotes to, so that a count below the promoted width is defined.
    fn shift(
        &mut self,
        op: CShiftOp,
        kind: IntKind,
        lhs: &CExpr,
        rhs: &CExpr,
    ) -> Result<Val, String> {
        let bits = int_bits(kind);
        let wide = bits.max(32);
        let a = self.int_operand(lhs, kind)?;
        let a = self.resize(a, wide, int_signed(kind));
        let count = self.value(rhs)?;
        let count = self.resize(count, wide, false);
        let op = match op {
            CShiftOp::Shl => "shl",
            CShiftOp::Shr if int_signed(kind) => "ashr",
            CShiftOp::Shr => "lshr",
        };
        let shifted = self.instruction(a.ty, &format!("{op} {}, {}", a.typed(), count.name));
        Ok(self.resize(shifted, bits, false))
    }

    fn pointer_step(&mut self, ptr: &CExpr, offset: &CExpr, sub: bool) -> Result<Val, String> {
        let base = self.value(ptr)?;
        let count = self.value(offset)?;
        let mut count = self.resize(count, 64, signed(&offset.ty));
        if sub {
            count = self.instruction(IrTy::I64, &format!("sub i64 0, {}", count.name));
        }
        let element = self
            .module
            .file
            .tree
            .pointee(&ptr.ty)
            .unwrap_or(CType::Int(IntKind::U8));
        let element = if element == CType::Void {
            CType::Int(IntKind::U8)
        } else {
            element
        };
        let at = self.element(&base.name, &count, &element)?;
        Ok(Val::new(IrTy::Ptr, at))
    }
}
