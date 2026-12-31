//! C initializers: a zeroed object, then the members named.

use crate::c_ast::{CInit, CType};

use super::func::Func;
use super::ty::scalar;

impl Func<'_, '_> {
    pub(super) fn initialize(
        &mut self,
        address: &str,
        ty: &CType,
        init: &CInit,
    ) -> Result<(), String> {
        match init {
            CInit::Expr(expr) => self.store_into(expr, address, ty),
            CInit::Zero => self.zero(address, ty),
            CInit::StructFields(fields) => {
                self.zero(address, ty)?;
                for (name, init) in fields {
                    let field = self.module.layouts.field(ty, name)?;
                    let at = self.offset(address, &field.offset.to_string());
                    self.initialize(&at, &field.ty, init)?;
                }
                Ok(())
            }
            CInit::ArrayElems(elems) => {
                self.zero(address, ty)?;
                for (index, init) in elems.iter().enumerate() {
                    let (offset, member) = self.position(ty, index)?;
                    let at = self.offset(address, &offset.to_string());
                    self.initialize(&at, &member, init)?;
                }
                Ok(())
            }
        }
    }

    /// Where the `index`th item of `{ a, b }` goes: an array's element or a struct's member.
    fn position(&mut self, ty: &CType, index: usize) -> Result<(u64, CType), String> {
        if let CType::Array { elem, .. } = ty {
            let elem = self.module.file.tree[*elem].clone();
            let (size, _) = self.module.layouts.size_align(&elem)?;
            return Ok((size * index as u64, elem));
        }
        if scalar(ty).is_some() {
            return Err(format!("braces around a `{ty:?}`"));
        }
        let layout = self.module.layouts.layout(ty)?;
        let field = layout
            .fields
            .get(index)
            .ok_or_else(|| format!("too many items for `{ty:?}`"))?;
        Ok((field.offset, field.ty.clone()))
    }
}
