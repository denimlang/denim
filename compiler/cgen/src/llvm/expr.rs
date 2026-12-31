//! Expressions: the value of a number or pointer, the address of a place, and the building of
//! a struct into memory.

use denim_sema::FloatKind;

use crate::c_ast::{CExpr, CExprKind, CType};

use super::func::{Func, Val};
use super::ty::{IrTy, int_bits, scalar};

impl Func<'_, '_> {
    /// The value of a number, `bool` or pointer.
    pub(super) fn value(&mut self, expr: &CExpr) -> Result<Val, String> {
        let Some(ir) = scalar(&expr.ty) else {
            // An array used as a value is the address of its first element.
            if matches!(expr.ty, CType::Array { .. }) {
                let address = self.place(expr)?;
                return Ok(Val::new(IrTy::Ptr, address));
            }
            return Err(format!("the value of a `{:?}`", expr.ty));
        };
        let tree = &self.module.file.tree;
        Ok(match &expr.kind {
            CExprKind::Ident(name) => self.named_value(name, &expr.ty)?,
            CExprKind::IntLit(value, kind) => {
                let bits = int_bits(*kind);
                let low = *value as u64 & (u64::MAX >> (64 - bits));
                Val::new(ir, low.to_string())
            }
            CExprKind::FloatLit { bits, kind } => Val::new(ir, float_text(*bits, *kind)),
            CExprKind::BoolLit(b) => Val::new(ir, if *b { "true" } else { "false" }),
            CExprKind::StringLit(text) => Val::new(ir, self.module.string(text)),
            CExprKind::Implicit(inner) => self.value_as(&tree[*inner], &expr.ty)?,
            CExprKind::Cast { expr: inner, .. }
            | CExprKind::IntCast { expr: inner, .. }
            | CExprKind::CastToCInt(inner)
            | CExprKind::CastToSize(inner) => self.value_as(&tree[*inner], &expr.ty)?,
            CExprKind::Field { .. } | CExprKind::Index { .. } | CExprKind::Deref(_) => {
                let address = self.place(expr)?;
                self.load(ir, &address)
            }
            CExprKind::AddrOf(inner) => Val::new(ir, self.place(&tree[*inner])?),
            CExprKind::Call { callee, args } => self
                .call(callee, args, &expr.ty, None)?
                .ok_or_else(|| format!("the value of `{callee}`"))?,
            CExprKind::CallIndirect { fn_expr, args } => self
                .call_indirect(&tree[*fn_expr], args, None)?
                .ok_or_else(|| "the value of a call of a function value".to_string())?,
            CExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let slot = self.alloca(&expr.ty)?;
                self.choose(
                    &tree[*cond],
                    &tree[*then_expr],
                    &tree[*else_expr],
                    &slot,
                    &expr.ty,
                )?;
                self.load(ir, &slot)
            }
            CExprKind::CompoundLit { init, .. } => {
                let slot = self.alloca(&expr.ty)?;
                self.initialize(&slot, &expr.ty, &tree[*init])?;
                self.load(ir, &slot)
            }
            CExprKind::SizeOf(of) => {
                let (size, _) = self.module.layouts.size_align(of)?;
                Val::new(ir, size.to_string())
            }
            CExprKind::AlignOf(of) => {
                let (_, align) = self.module.layouts.size_align(of)?;
                Val::new(ir, align.to_string())
            }
            CExprKind::Cmp { .. }
            | CExprKind::LogicalAnd(..)
            | CExprKind::LogicalOr(..)
            | CExprKind::BoolNot(_)
            | CExprKind::BitNot { .. }
            | CExprKind::Bitwise { .. }
            | CExprKind::WrapNeg { .. }
            | CExprKind::WrapArith { .. }
            | CExprKind::DivRem { .. }
            | CExprKind::Shift { .. }
            | CExprKind::FloatNeg(_)
            | CExprKind::FloatArith { .. }
            | CExprKind::PtrArith { .. }
            | CExprKind::SizeMul(..)
            | CExprKind::SizeDiv(..) => self.operator(expr, ir)?,
            CExprKind::SliceConstruct { .. } => return Err("a view used as a number".to_string()),
        })
    }

    /// The value of `expr` converted to `to`, as C converts it where one type meets another.
    pub(super) fn value_as(&mut self, expr: &CExpr, to: &CType) -> Result<Val, String> {
        let value = self.value(expr)?;
        Ok(self.convert(value, &expr.ty, to))
    }

    pub(super) fn condition(&mut self, expr: &CExpr) -> Result<Val, String> {
        self.value_as(expr, &CType::Bool)
    }

    /// A variable's value, a function's address, or a constant of C's headers.
    fn named_value(&mut self, name: &str, ty: &CType) -> Result<Val, String> {
        let ir = scalar(ty).ok_or_else(|| format!("the value of `{name}`"))?;
        if let Some(address) = self.variable(name) {
            return Ok(self.load(ir, &address));
        }
        if self.module.globals.contains_key(name) {
            let address = self.address_from_c(name);
            return Ok(self.load(ir, &address));
        }
        Ok(match name {
            "NULL" => Val::new(IrTy::Ptr, "null"),
            "SIZE_MAX" => Val::new(IrTy::I64, u64::MAX.to_string()),
            "INTPTR_MAX" => Val::new(IrTy::I64, i64::MAX.to_string()),
            "INTPTR_MIN" => Val::new(IrTy::I64, i64::MIN.to_string()),
            _ if matches!(ty, CType::DropFnPtr | CType::FnPtr { .. }) => {
                Val::new(IrTy::Ptr, self.function_address(name, ty)?)
            }
            // A variable of the runtime's own.
            _ if name.starts_with("denim_rt_") => {
                let address = self.address_from_c(name);
                self.load(ir, &address)
            }
            _ => return Err(format!("the name `{name}`")),
        })
    }

    /// The address of a variable, member, element or dereferenced pointer. Anything else is
    /// first built in a slot of the frame.
    pub(super) fn place(&mut self, expr: &CExpr) -> Result<String, String> {
        let tree = &self.module.file.tree;
        match &expr.kind {
            CExprKind::Ident(name) => {
                if let Some(address) = self.variable(name) {
                    Ok(address)
                } else if self.module.globals.contains_key(name.as_str())
                    || name.starts_with("denim_rt_")
                {
                    Ok(self.address_from_c(name))
                } else {
                    Err(format!("the address of `{name}`"))
                }
            }
            CExprKind::Field {
                base,
                name,
                via_ptr,
            } => self.member_place(&tree[*base], name, *via_ptr),
            CExprKind::Index { arr, index } => {
                let base = self.value(&tree[*arr])?;
                let index = self.value_as(&tree[*index], &CType::Size)?;
                // A signed index was checked to be in range, so it widens by its own sign.
                self.element(&base.name, &index, &expr.ty)
            }
            CExprKind::Deref(inner) => Ok(self.value(&tree[*inner])?.name),
            CExprKind::Implicit(inner) if scalar(&expr.ty).is_none() => self.place(&tree[*inner]),
            _ => {
                let slot = self.alloca(&expr.ty)?;
                self.store_into(expr, &slot, &expr.ty)?;
                Ok(slot)
            }
        }
    }

    fn member_place(&mut self, base: &CExpr, name: &str, via_ptr: bool) -> Result<String, String> {
        let (owner, address) = if via_ptr {
            let owner = self
                .module
                .file
                .tree
                .pointee(&base.ty)
                .ok_or_else(|| format!("`->{name}` of a `{:?}`", base.ty))?;
            (owner, self.value(base)?.name)
        } else {
            (base.ty.clone(), self.place(base)?)
        };
        // `io_buf.data` is only ever passed on as the buffer's address.
        if owner == CType::Named("denim_rt_io_buf".to_string()) {
            return Ok(address);
        }
        let field = self.module.layouts.field(&owner, name)?;
        Ok(self.offset(&address, &field.offset.to_string()))
    }

    /// `base + index * sizeof(element)`, for an index already 64 bits wide.
    pub(super) fn element(
        &mut self,
        base: &str,
        index: &Val,
        element: &CType,
    ) -> Result<String, String> {
        let (size, _) = self.module.layouts.size_align(element)?;
        let bytes = self.instruction(IrTy::I64, &format!("mul i64 {}, {size}", index.name));
        Ok(self.offset(base, &bytes.name))
    }

    /// Writes the value of `expr`, converted to `ty`, at `address`.
    pub(super) fn store_into(
        &mut self,
        expr: &CExpr,
        address: &str,
        ty: &CType,
    ) -> Result<(), String> {
        if scalar(ty).is_some() {
            let value = self.value_as(expr, ty)?;
            self.store(&value, address);
            return Ok(());
        }
        let tree = &self.module.file.tree;
        match &expr.kind {
            CExprKind::CompoundLit { init, .. } => self.initialize(address, ty, &tree[*init]),
            CExprKind::Call { callee, args } => {
                self.call(callee, args, ty, Some(address)).map(|_| ())
            }
            CExprKind::CallIndirect { fn_expr, args } => self
                .call_indirect(&tree[*fn_expr], args, Some(address))
                .map(|_| ()),
            CExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => self.choose(
                &tree[*cond],
                &tree[*then_expr],
                &tree[*else_expr],
                address,
                ty,
            ),
            CExprKind::SliceConstruct { .. } => self.slice(expr, address),
            CExprKind::Implicit(inner) => self.store_into(&tree[*inner], address, ty),
            _ => {
                let from = self.place(expr)?;
                self.copy(address, &from, ty)
            }
        }
    }

    /// `cond ? then_expr : else_expr`, written at `address`.
    fn choose(
        &mut self,
        cond: &CExpr,
        then_expr: &CExpr,
        else_expr: &CExpr,
        address: &str,
        ty: &CType,
    ) -> Result<(), String> {
        let cond = self.condition(cond)?;
        let then_label = self.fresh("then");
        let else_label = self.fresh("else");
        let end = self.fresh("end");
        self.branch(&cond, &then_label, &else_label);
        self.label(&then_label);
        self.store_into(then_expr, address, ty)?;
        self.jump(&end);
        self.label(&else_label);
        self.store_into(else_expr, address, ty)?;
        self.label(&end);
        Ok(())
    }

    /// An expression used as a statement.
    pub(super) fn effect(&mut self, expr: &CExpr) -> Result<(), String> {
        let tree = &self.module.file.tree;
        match &expr.kind {
            CExprKind::Call { callee, args } if scalar(&expr.ty).is_none() => {
                let unused = if expr.ty == CType::Void {
                    None
                } else {
                    Some(self.alloca(&expr.ty)?)
                };
                self.call(callee, args, &expr.ty, unused.as_deref())?;
            }
            CExprKind::CallIndirect { fn_expr, args } if expr.ty == CType::Void => {
                self.call_indirect(&tree[*fn_expr], args, None)?;
            }
            // `(void)x`, written to use a variable.
            CExprKind::Cast { ty, .. } if *ty == CType::Void => {}
            _ if scalar(&expr.ty).is_some() => {
                self.value(expr)?;
            }
            _ => {
                self.place(expr)?;
            }
        }
        Ok(())
    }

    /// A view or string over `data[start..end]`, or over the empty sentinel when there is no
    /// data.
    fn slice(&mut self, expr: &CExpr, address: &str) -> Result<(), String> {
        let CExprKind::SliceConstruct {
            view_ty,
            data_ptr,
            empty_sentinel,
            start,
            end,
            inclusive,
            is_string,
        } = &expr.kind
        else {
            return Err("a slice".to_string());
        };
        let tree = &self.module.file.tree;
        let data_ptr = &tree[*data_ptr];
        let int = CType::Int(denim_sema::IntKind::Int);
        let no_data = matches!(&data_ptr.kind, CExprKind::Ident(name) if name == "NULL");
        let data = if no_data && !is_string {
            self.address_from_c(empty_sentinel)
        } else {
            let base = self.value(data_ptr)?.name;
            let start = self.value_as(&tree[*start], &int)?;
            let element = tree.pointee(&data_ptr.ty).ok_or("a slice of no elements")?;
            let moved = self.element(&base, &start, &element)?;
            let empty = if *is_string {
                self.module.string("")
            } else {
                self.address_from_c(empty_sentinel)
            };
            let present = self.instruction(IrTy::I1, &format!("icmp ne ptr {base}, null"));
            let pick = format!("select i1 {}, ptr {moved}, ptr {empty}", present.name);
            self.instruction(IrTy::Ptr, &pick).name
        };
        let start = self.value_as(&tree[*start], &int)?;
        let end = self.value_as(&tree[*end], &int)?;
        let mut len = self.instruction(IrTy::I64, &format!("sub i64 {}, {}", end.name, start.name));
        if *inclusive {
            len = self.instruction(IrTy::I64, &format!("add i64 {}, 1", len.name));
        }
        let mut members = vec![("data", Val::new(IrTy::Ptr, data)), ("len", len)];
        if *is_string {
            members.push(("alloc", Val::new(IrTy::Ptr, "null")));
        }
        for (name, value) in members {
            let field = self.module.layouts.field(view_ty, name)?;
            let at = self.offset(address, &field.offset.to_string());
            self.store(&value, &at);
        }
        Ok(())
    }
}

/// An IR floating constant: the bits of the value as a `double`, for both widths.
fn float_text(bits: u64, kind: FloatKind) -> String {
    let wide = match kind {
        FloatKind::F64 => f64::from_bits(bits),
        FloatKind::F32 => f64::from(f32::from_bits(bits as u32)),
    };
    // The C writes every NaN as the same quiet one.
    let wide = if wide.is_nan() {
        0x7FF8_0000_0000_0000
    } else {
        wide.to_bits()
    };
    format!("0x{wide:016X}")
}
