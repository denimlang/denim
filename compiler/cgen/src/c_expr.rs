//! Building C11 expressions, each with the C type of its value.

use denim_sema::{FloatKind, IntKind};

use crate::c_ast::{
    CBitOp, CCmpOp, CDivOp, CExpr, CExprKind, CFloatOp, CInit, CShiftOp, CTree, CType, CWrapOp,
    ExprId, InitId, child,
};

impl CTree {
    /// The type of `*p` or `p[i]` for a `p` of type `ty`, when `ty` points to something.
    #[must_use]
    pub fn pointee(&self, ty: &CType) -> Option<CType> {
        match ty {
            CType::Ptr(inner) | CType::ConstPtr(inner) => Some(self[*inner].clone()),
            CType::Array { elem, .. } => Some(self[*elem].clone()),
            CType::ConstCharPtr => Some(CType::Int(IntKind::CChar)),
            _ => None,
        }
    }

    fn type_of(&self, id: ExprId) -> CType {
        self[id].ty.clone()
    }

    /// The type of `*p` or `p[i]` for the pointer expression `p`.
    fn target_of(&self, p: ExprId) -> CType {
        let ty = &self[p].ty;
        self.pointee(ty)
            .unwrap_or_else(|| panic!("`{ty:?}` points to nothing"))
    }

    /// What the function `name` returns.
    fn declared_return(&self, name: &str) -> CType {
        self.return_of(name)
            .unwrap_or_else(|| panic!("function `{name}` is not declared"))
    }
}

impl CExpr {
    fn typed(kind: CExprKind, ty: CType) -> Self {
        Self { kind, ty }
    }

    #[must_use]
    pub fn ident(name: impl Into<String>, ty: CType) -> Self {
        Self::typed(CExprKind::Ident(name.into()), ty)
    }

    /// `NULL`, which converts to every pointer type.
    #[must_use]
    pub fn null() -> Self {
        Self::ident("NULL", CType::VoidPtr)
    }

    #[must_use]
    pub fn call(callee: impl Into<String>, args: Vec<Self>, ty: CType) -> Self {
        let callee = callee.into();
        Self::typed(CExprKind::Call { callee, args }, ty)
    }

    /// A call of a function that `tree` has the declaration of.
    #[must_use]
    pub fn call_in(callee: impl Into<String>, args: Vec<Self>, tree: &CTree) -> Self {
        let callee = callee.into();
        let ty = tree.declared_return(&callee);
        Self::call(callee, args, ty)
    }

    /// The function `name` as a value.
    #[must_use]
    pub fn fn_value(name: impl Into<String>, tree: &CTree) -> Self {
        let name = name.into();
        let ty = tree
            .pointer_of(&name)
            .unwrap_or_else(|| panic!("function `{name}` is not declared"));
        Self::ident(name, ty)
    }

    #[must_use]
    pub fn call_indirect(fn_expr: ExprId, args: Vec<Self>, tree: &CTree) -> Self {
        let ty = match &tree[fn_expr].ty {
            CType::FnPtr { ret, .. } => tree[*ret].clone(),
            CType::DropFnPtr => CType::Void,
            other => panic!("`{other:?}` is not a function"),
        };
        Self::typed(CExprKind::CallIndirect { fn_expr, args }, ty)
    }

    #[must_use]
    pub fn int(value: i128, kind: IntKind) -> Self {
        Self::typed(CExprKind::IntLit(value, kind), CType::Int(kind))
    }

    #[must_use]
    pub fn float(bits: u64, kind: FloatKind) -> Self {
        Self::typed(CExprKind::FloatLit { bits, kind }, CType::Float(kind))
    }

    #[must_use]
    pub fn boolean(value: bool) -> Self {
        Self::typed(CExprKind::BoolLit(value), CType::Bool)
    }

    #[must_use]
    pub fn string(value: impl Into<String>) -> Self {
        Self::typed(CExprKind::StringLit(value.into()), CType::ConstCharPtr)
    }

    #[must_use]
    pub fn cmp(op: CCmpOp, lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(CExprKind::Cmp { op, lhs, rhs }, CType::Bool)
    }

    #[must_use]
    pub fn and(lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(CExprKind::LogicalAnd(lhs, rhs), CType::Bool)
    }

    #[must_use]
    pub fn or(lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(CExprKind::LogicalOr(lhs, rhs), CType::Bool)
    }

    #[must_use]
    pub fn not(expr: ExprId) -> Self {
        Self::typed(CExprKind::BoolNot(expr), CType::Bool)
    }

    #[must_use]
    pub fn float_neg(expr: ExprId, tree: &CTree) -> Self {
        Self {
            ty: tree.type_of(expr),
            kind: CExprKind::FloatNeg(expr),
        }
    }

    #[must_use]
    pub fn float_arith(op: CFloatOp, lhs: ExprId, rhs: ExprId, tree: &CTree) -> Self {
        Self {
            ty: tree.type_of(lhs),
            kind: CExprKind::FloatArith { op, lhs, rhs },
        }
    }

    #[must_use]
    pub fn bit_not(expr: ExprId, kind: IntKind) -> Self {
        Self::typed(CExprKind::BitNot { expr, kind }, CType::Int(kind))
    }

    #[must_use]
    pub fn bitwise(op: CBitOp, lhs: ExprId, rhs: ExprId, kind: IntKind) -> Self {
        Self::typed(CExprKind::Bitwise { op, lhs, rhs, kind }, CType::Int(kind))
    }

    #[must_use]
    pub fn wrap_neg(kind: IntKind, expr: ExprId) -> Self {
        Self::typed(CExprKind::WrapNeg { kind, expr }, CType::Int(kind))
    }

    #[must_use]
    pub fn wrap_arith(op: CWrapOp, kind: IntKind, lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(
            CExprKind::WrapArith { op, kind, lhs, rhs },
            CType::Int(kind),
        )
    }

    #[must_use]
    pub fn div_rem(op: CDivOp, kind: IntKind, lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(CExprKind::DivRem { op, kind, lhs, rhs }, CType::Int(kind))
    }

    #[must_use]
    pub fn shift(op: CShiftOp, kind: IntKind, lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(CExprKind::Shift { op, kind, lhs, rhs }, CType::Int(kind))
    }

    #[must_use]
    pub fn int_cast(expr: ExprId, to: IntKind) -> Self {
        Self::typed(CExprKind::IntCast { expr, to }, CType::Int(to))
    }

    #[must_use]
    pub fn cast(ty: CType, expr: ExprId) -> Self {
        Self::typed(
            CExprKind::Cast {
                ty: ty.clone(),
                expr,
            },
            ty,
        )
    }

    #[must_use]
    pub fn size_of(of: CType) -> Self {
        Self::typed(CExprKind::SizeOf(of), CType::Size)
    }

    #[must_use]
    pub fn align_of(of: CType) -> Self {
        Self::typed(CExprKind::AlignOf(of), CType::Size)
    }

    #[must_use]
    pub fn ptr_arith(ptr: ExprId, offset: ExprId, sub: bool, tree: &CTree) -> Self {
        Self {
            ty: tree.type_of(ptr),
            kind: CExprKind::PtrArith { ptr, offset, sub },
        }
    }

    #[must_use]
    pub fn size_mul(lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(CExprKind::SizeMul(lhs, rhs), CType::Size)
    }

    #[must_use]
    pub fn size_div(lhs: ExprId, rhs: ExprId) -> Self {
        Self::typed(CExprKind::SizeDiv(lhs, rhs), CType::Size)
    }

    #[must_use]
    pub fn index(arr: ExprId, index: ExprId, tree: &CTree) -> Self {
        Self {
            ty: tree.target_of(arr),
            kind: CExprKind::Index { arr, index },
        }
    }

    /// `base.name`, or `base->name` when `via_ptr`; its type is the one the member is declared
    /// with.
    #[must_use]
    pub fn field(base: ExprId, name: impl Into<String>, via_ptr: bool, tree: &mut CTree) -> Self {
        let name = name.into();
        let ty = tree
            .member_of(base, &name, via_ptr)
            .unwrap_or_else(|| panic!("member `{name}` is not declared"));
        Self {
            kind: CExprKind::Field {
                base,
                name,
                via_ptr,
            },
            ty,
        }
    }

    #[must_use]
    pub fn addr_of(expr: ExprId, tree: &mut CTree) -> Self {
        let ty = CType::Ptr(child(tree.type_of(expr), tree));
        Self::typed(CExprKind::AddrOf(expr), ty)
    }

    #[must_use]
    pub fn deref(expr: ExprId, tree: &CTree) -> Self {
        Self {
            ty: tree.target_of(expr),
            kind: CExprKind::Deref(expr),
        }
    }

    #[must_use]
    pub fn compound(ty: CType, init: InitId) -> Self {
        Self::typed(
            CExprKind::CompoundLit {
                ty: ty.clone(),
                init,
            },
            ty,
        )
    }

    /// The compound literal `(ty){0}`.
    #[must_use]
    pub fn zeroed(ty: CType, tree: &mut CTree) -> Self {
        Self::compound(ty, child(CInit::Zero, tree))
    }

    #[must_use]
    pub fn ternary(cond: ExprId, then_expr: ExprId, else_expr: ExprId, tree: &CTree) -> Self {
        // Of `p ? p : NULL` it is the pointer that says the type.
        let ty = match &tree[then_expr].kind {
            CExprKind::Ident(name) if name == "NULL" => tree.type_of(else_expr),
            _ => tree.type_of(then_expr),
        };
        Self {
            kind: CExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            },
            ty,
        }
    }

    /// `expr` as C converts it to `to`; `expr` itself when it is already of that type.
    #[must_use]
    pub fn converted(expr: Self, to: CType, tree: &mut CTree) -> Self {
        if expr.ty == to {
            expr
        } else {
            Self::typed(CExprKind::Implicit(child(expr, tree)), to)
        }
    }

    #[must_use]
    pub fn cast_to_c_int(expr: ExprId) -> Self {
        Self::typed(CExprKind::CastToCInt(expr), CType::CInt)
    }

    #[must_use]
    pub fn cast_to_size(expr: ExprId) -> Self {
        Self::typed(CExprKind::CastToSize(expr), CType::Size)
    }
}
