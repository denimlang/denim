//! Lowering of constant initializers (`MirConstInit`) into C11 `CInit` trees.

use denim_mir::{EnumId, MirConstInit, MirType};
use denim_sema::IntKind;

use crate::c_ast::{CExpr, CInit, CType};

use super::Emitter;
use super::types::OptionLayout;

impl Emitter<'_> {
    pub(super) fn str_lit_init(&mut self, s: &str) -> CInit {
        self.ensure_str_type();
        self.needs_stddef_h = true;
        self.needs_static_str_alloc = true;
        CInit::StructFields(vec![
            (
                "data".to_string(),
                CInit::Expr(CExpr::StringLit(s.to_string())),
            ),
            (
                "len".to_string(),
                CInit::Expr(CExpr::IntLit(
                    i128::try_from(s.len()).unwrap_or(0),
                    IntKind::Int,
                )),
            ),
            (
                "alloc".to_string(),
                CInit::Expr(CExpr::Cast {
                    ty: CType::VoidPtr,
                    expr: Box::new(CExpr::AddrOf(Box::new(CExpr::Ident(
                        "denim_rt_static_str_hdr".to_string(),
                    )))),
                }),
            ),
        ])
    }

    pub(super) fn lower_const_init(&mut self, init: &MirConstInit, ty: &MirType) -> CInit {
        match init {
            MirConstInit::Int(v, k) => CInit::Expr(CExpr::IntLit(*v, *k)),
            MirConstInit::Float(bits, fk) => CInit::Expr(CExpr::FloatLit {
                bits: *bits,
                kind: *fk,
            }),
            MirConstInit::Bool(b) => CInit::Expr(CExpr::BoolLit(*b)),
            MirConstInit::String(s) => self.str_lit_init(s),
            MirConstInit::Array { elem_ty, elems } => {
                if elems.is_empty() {
                    CInit::Zero
                } else {
                    let inner = elems
                        .iter()
                        .map(|e| self.lower_const_init(e, elem_ty))
                        .collect();
                    CInit::StructFields(vec![("data".to_string(), CInit::ArrayElems(inner))])
                }
            }
            MirConstInit::ArrayZero { .. } => CInit::Zero,
            MirConstInit::Struct { struct_id, fields } => {
                if fields.is_empty() {
                    CInit::Zero
                } else {
                    let sdef_fields = self.mir.structs[struct_id.0].fields.clone();
                    let inits = fields
                        .iter()
                        .map(|(idx, f_init)| {
                            let fname = format!("f_{}", sdef_fields[*idx].name);
                            let fty = &sdef_fields[*idx].ty;
                            (fname, self.lower_const_init(f_init, fty))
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
            MirConstInit::OptionNone => self.lower_option_none_const_init(ty),
            MirConstInit::OptionSome(inner) => self.lower_option_some_const_init(inner, ty),
            MirConstInit::ResultOk(opt_inner) => {
                let mut fields = vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::U8)),
                )];
                if let Some(inner) = opt_inner {
                    let ok_ty = match ty {
                        MirType::Result { ok, .. } => ok.as_ref(),
                        _ => ty,
                    };
                    fields.push((
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "ok".to_string(),
                            CInit::StructFields(vec![(
                                "f_0".to_string(),
                                self.lower_const_init(inner, ok_ty),
                            )]),
                        )]),
                    ));
                }
                CInit::StructFields(fields)
            }
            MirConstInit::ResultErr(inner) => {
                let err_ty = match ty {
                    MirType::Result { err, .. } => err.as_ref(),
                    _ => ty,
                };
                CInit::StructFields(vec![
                    (
                        "tag".to_string(),
                        CInit::Expr(CExpr::IntLit(1, IntKind::U8)),
                    ),
                    (
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "err".to_string(),
                            CInit::StructFields(vec![(
                                "f_0".to_string(),
                                self.lower_const_init(inner, err_ty),
                            )]),
                        )]),
                    ),
                ])
            }
        }
    }

    fn lower_option_none_const_init(&mut self, ty: &MirType) -> CInit {
        if let MirType::Option(inner) = ty {
            match self.option_layout(inner) {
                OptionLayout::NullPtr => {
                    self.needs_stddef_h = true;
                    return CInit::Expr(CExpr::Ident("NULL".to_string()));
                }
                OptionLayout::NullView => {
                    self.needs_stddef_h = true;
                    return CInit::StructFields(vec![
                        (
                            "data".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                        (
                            "len".to_string(),
                            CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                        ),
                    ]);
                }
                OptionLayout::NullFn => {
                    self.needs_stddef_h = true;
                    return CInit::StructFields(vec![
                        (
                            "fn".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                        (
                            "env".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                        (
                            "drop".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                        (
                            "clone".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                    ]);
                }
                OptionLayout::EnumNiche(enum_id) => {
                    return CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::IntLit(0, self.enum_tag_kind_of(enum_id))),
                    )]);
                }
                OptionLayout::Tagged => {}
            }
        }
        CInit::StructFields(vec![(
            "tag".to_string(),
            CInit::Expr(CExpr::IntLit(0, IntKind::U8)),
        )])
    }

    fn lower_option_some_const_init(&mut self, inner: &MirConstInit, ty: &MirType) -> CInit {
        if let MirType::Option(inner_ty) = ty {
            match self.option_layout(inner_ty) {
                OptionLayout::NullPtr
                | OptionLayout::NullView
                | OptionLayout::NullFn
                | OptionLayout::EnumNiche(_) => {
                    return self.lower_const_init(inner, inner_ty);
                }
                OptionLayout::Tagged => {
                    return CInit::StructFields(vec![
                        (
                            "tag".to_string(),
                            CInit::Expr(CExpr::IntLit(1, IntKind::U8)),
                        ),
                        (
                            "data".to_string(),
                            CInit::StructFields(vec![(
                                "some".to_string(),
                                CInit::StructFields(vec![(
                                    "f_0".to_string(),
                                    self.lower_const_init(inner, inner_ty),
                                )]),
                            )]),
                        ),
                    ]);
                }
            }
        }
        CInit::StructFields(vec![
            (
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(1, IntKind::U8)),
            ),
            (
                "data".to_string(),
                CInit::StructFields(vec![(
                    "some".to_string(),
                    CInit::StructFields(vec![(
                        "f_0".to_string(),
                        self.lower_const_init(inner, ty),
                    )]),
                )]),
            ),
        ])
    }

    fn lower_enum_variant_const_init(
        &mut self,
        enum_id: EnumId,
        variant_idx: usize,
        args: &[MirConstInit],
    ) -> CInit {
        let tag_kind = self.enum_tag_kind_of(enum_id);
        let mut fields = vec![(
            "tag".to_string(),
            CInit::Expr(CExpr::IntLit(
                i128::try_from(variant_idx + 1).unwrap_or(1),
                tag_kind,
            )),
        )];
        if !args.is_empty() {
            let vfields = self.mir.enums[enum_id.0].variants[variant_idx]
                .fields
                .clone();
            let v_fields: Vec<(String, CInit)> = args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    (
                        format!("f_{}", vfields[i].name),
                        self.lower_const_init(a, &vfields[i].ty),
                    )
                })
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
