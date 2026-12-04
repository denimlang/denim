//! Lowering of constant initializers (`MirConstInit`) into C11 `CInit` trees.

use proto_mir::{EnumId, MirConstInit};
use proto_sema::IntKind;

use crate::c_ast::{CExpr, CInit};

use super::Emitter;

impl Emitter<'_> {
    pub(super) fn str_lit_init(&mut self, s: &str) -> CInit {
        self.ensure_str_type();
        CInit::StructFields(vec![
            ("data".to_string(), CInit::Expr(CExpr::StringLit(s.to_string()))),
            (
                "len".to_string(),
                CInit::Expr(CExpr::IntLit(
                    i128::try_from(s.len()).unwrap_or(0),
                    IntKind::Int,
                )),
            ),
        ])
    }

    pub(super) fn lower_const_init(&mut self, init: &MirConstInit) -> CInit {
        match init {
            MirConstInit::Int(v, k) => CInit::Expr(CExpr::IntLit(*v, *k)),
            MirConstInit::Bool(b) => CInit::Expr(CExpr::BoolLit(*b)),
            MirConstInit::String(s) => self.str_lit_init(s),
            MirConstInit::Array { elems, .. } => {
                if elems.is_empty() {
                    CInit::Zero
                } else {
                    let inner = elems.iter().map(|e| self.lower_const_init(e)).collect();
                    CInit::StructFields(vec![("data".to_string(), CInit::ArrayElems(inner))])
                }
            }
            MirConstInit::ArrayZero { .. } => CInit::Zero,
            MirConstInit::Struct { struct_id, fields } => {
                if fields.is_empty() {
                    CInit::Zero
                } else {
                    let sdef = &self.mir.structs[struct_id.0];
                    let inits = fields
                        .iter()
                        .map(|(idx, f_init)| {
                            let fname = format!("f_{}", sdef.fields[*idx].name);
                            (fname, self.lower_const_init(f_init))
                        })
                        .collect();
                    CInit::StructFields(inits)
                }
            }
            MirConstInit::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => self.lower_enum_variant_const_init(*enum_id, *variant_idx, args),
            MirConstInit::OptionNone => CInit::StructFields(vec![(
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
            )]),
            MirConstInit::OptionSome(inner) => CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::Int))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "some".to_string(),
                        CInit::StructFields(vec![("f_0".to_string(), self.lower_const_init(inner))]),
                    )]),
                ),
            ]),
            MirConstInit::ResultOk(opt_inner) => {
                let mut fields = vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                )];
                if let Some(inner) = opt_inner {
                    fields.push((
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "ok".to_string(),
                            CInit::StructFields(vec![(
                                "f_0".to_string(),
                                self.lower_const_init(inner),
                            )]),
                        )]),
                    ));
                }
                CInit::StructFields(fields)
            }
            MirConstInit::ResultErr(inner) => CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::Int))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "err".to_string(),
                        CInit::StructFields(vec![("f_0".to_string(), self.lower_const_init(inner))]),
                    )]),
                ),
            ]),
        }
    }

    fn lower_enum_variant_const_init(
        &mut self,
        enum_id: EnumId,
        variant_idx: usize,
        args: &[MirConstInit],
    ) -> CInit {
        let mut fields = vec![(
            "tag".to_string(),
            CInit::Expr(CExpr::IntLit(
                i128::try_from(variant_idx).unwrap_or(0),
                IntKind::Int,
            )),
        )];
        if !args.is_empty() {
            let vdef = &self.mir.enums[enum_id.0].variants[variant_idx];
            let v_fields: Vec<(String, CInit)> = args
                .iter()
                .enumerate()
                .map(|(i, a)| (format!("f_{}", vdef.fields[i].name), self.lower_const_init(a)))
                .collect();
            fields.push((
                "data".to_string(),
                CInit::StructFields(vec![(
                    format!("v_{variant_idx}"),
                    CInit::StructFields(v_fields),
                )]),
            ));
        }
        CInit::StructFields(fields)
    }
}
