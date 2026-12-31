//! The `__atomic_` builtins on a cell, all sequentially consistent.

use crate::c_ast::CExpr;

use super::func::{Func, Val};
use super::ty::{IrTy, scalar};

impl Func<'_, '_> {
    /// `__atomic_<op>(&cell->val, ...)`, the memory orders left out of the match. A `bool` is
    /// stored, and so exchanged, as a byte.
    pub(super) fn atomic(&mut self, op: &str, args: &[CExpr]) -> Result<Option<Val>, String> {
        let unknown = || format!("the operation `__atomic_{op}`");
        let [cell, rest @ ..] = args else {
            return Err(unknown());
        };
        let ty = self
            .module
            .file
            .tree
            .pointee(&cell.ty)
            .ok_or_else(unknown)?;
        let ir = scalar(&ty).ok_or_else(unknown)?;
        let stored = if ir == IrTy::I1 { IrTy::I8 } else { ir };
        let (word, align) = (stored.text(), stored.bytes());
        let address = self.value(cell)?.name;
        match (op, rest) {
            ("load_n", [_]) => {
                let loaded = self.instruction(
                    stored,
                    &format!("load atomic {word}, ptr {address} seq_cst, align {align}"),
                );
                Ok(Some(self.out_of_byte(ir, loaded)))
            }
            ("store_n", [value, _]) => {
                let value = self.value_as(value, &ty)?;
                let value = self.as_byte(value);
                self.line(&format!(
                    "store atomic {}, ptr {address} seq_cst, align {align}",
                    value.typed()
                ));
                Ok(None)
            }
            ("fetch_add", [delta, _]) => {
                let delta = self.value_as(delta, &ty)?;
                let text = format!("atomicrmw add ptr {address}, {} seq_cst", delta.typed());
                Ok(Some(self.instruction(ir, &text)))
            }
            // Like C's, it leaves the value it found in `expected`.
            ("compare_exchange_n", [expected, new, _, _, _]) => {
                let expected = self.value(expected)?.name;
                let new = self.value_as(new, &ty)?;
                let new = self.as_byte(new);
                let current = self.load(ir, &expected);
                let current = self.as_byte(current);
                let pair_ty = format!("{{ {word}, i1 }}");
                let pair = self.instruction(
                    stored,
                    &format!(
                        "cmpxchg ptr {address}, {}, {} seq_cst seq_cst",
                        current.typed(),
                        new.typed()
                    ),
                );
                let found = format!("extractvalue {pair_ty} {}, 0", pair.name);
                let found = self.instruction(stored, &found);
                let found = self.out_of_byte(ir, found);
                self.store(&found, &expected);
                let same = format!("extractvalue {pair_ty} {}, 1", pair.name);
                let same = self.instruction(IrTy::I1, &same);
                Ok(Some(same))
            }
            _ => Err(unknown()),
        }
    }

    fn as_byte(&mut self, value: Val) -> Val {
        if value.ty != IrTy::I1 {
            return value;
        }
        self.instruction(IrTy::I8, &format!("zext i1 {} to i8", value.name))
    }

    fn out_of_byte(&mut self, ty: IrTy, value: Val) -> Val {
        if ty != IrTy::I1 {
            return value;
        }
        self.instruction(ty, &format!("trunc i8 {} to i1", value.name))
    }
}
