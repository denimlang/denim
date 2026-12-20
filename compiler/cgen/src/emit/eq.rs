//! On-demand structural equality and string data runtime helpers.

use denim_mir::MirType;
use denim_sema::{IntKind, StructId};

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp};

use super::types::OptionLayout;
use super::{Emitter, field_access, field_access_ptr};

struct EqVariant {
    tag: i128,
    tag_kind: IntKind,
    member: String,
    fields: Vec<(String, MirType)>,
}

impl Emitter<'_> {
    fn emit_tagged_eq(&mut self, ty: &MirType, lhs: CExpr, rhs: CExpr, negate: bool) -> CExpr {
        if let MirType::Enum(eid) = ty
            && self.mir.enums[eid.0].eq_fn.is_none()
            && self.mir.enums[eid.0]
                .variants
                .iter()
                .all(|v| v.fields.is_empty())
        {
            return CExpr::Cmp {
                op: if negate { CCmpOp::NotEq } else { CCmpOp::Eq },
                lhs: Box::new(field_access(lhs, "tag")),
                rhs: Box::new(field_access(rhs, "tag")),
            };
        }

        let helper_name = self.ensure_tagged_eq_helper(ty);
        let call = CExpr::Call {
            callee: helper_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn collect_tagged_eq_variants(&self, ty: &MirType) -> Vec<EqVariant> {
        match ty {
            MirType::Enum(eid) => {
                let tag_kind = self.enum_tag_kind_of(*eid);
                self.mir.enums[eid.0]
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(idx, v)| EqVariant {
                        tag: i128::try_from(idx + 1).unwrap_or(1),
                        tag_kind,
                        member: format!("v_{idx}"),
                        fields: v
                            .fields
                            .iter()
                            .map(|f| (format!("f_{}", f.name), f.ty.clone()))
                            .collect(),
                    })
                    .collect()
            }
            MirType::Option(inner) => {
                let mut vs = vec![EqVariant {
                    tag: 0,
                    tag_kind: IntKind::U8,
                    member: String::new(),
                    fields: Vec::new(),
                }];
                if **inner != MirType::Void {
                    vs.push(EqVariant {
                        tag: 1,
                        tag_kind: IntKind::U8,
                        member: "some".to_string(),
                        fields: vec![("f_0".to_string(), (**inner).clone())],
                    });
                }
                vs
            }
            MirType::Result { ok, err } => {
                let mut vs = Vec::new();
                if **ok != MirType::Void {
                    vs.push(EqVariant {
                        tag: 0,
                        tag_kind: IntKind::U8,
                        member: "ok".to_string(),
                        fields: vec![("f_0".to_string(), (**ok).clone())],
                    });
                } else {
                    vs.push(EqVariant {
                        tag: 0,
                        tag_kind: IntKind::U8,
                        member: String::new(),
                        fields: Vec::new(),
                    });
                }
                if **err != MirType::Void {
                    vs.push(EqVariant {
                        tag: 1,
                        tag_kind: IntKind::U8,
                        member: "err".to_string(),
                        fields: vec![("f_0".to_string(), (**err).clone())],
                    });
                } else {
                    vs.push(EqVariant {
                        tag: 1,
                        tag_kind: IntKind::U8,
                        member: String::new(),
                        fields: Vec::new(),
                    });
                }
                vs
            }
            _ => Vec::new(),
        }
    }

    fn ensure_tagged_eq_helper(&mut self, ty: &MirType) -> String {
        let mangle = self.type_mangle(ty);
        let fn_name = format!("denim_rt_eq_{mangle}");
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }

        let c_ty = self.lower_type(ty);
        let a_expr = CExpr::Ident("a".to_string());
        let b_expr = CExpr::Ident("b".to_string());

        if let MirType::Enum(eid) = ty
            && let Some(eq_fid) = self.mir.enums[eid.0].eq_fn
        {
            let body = vec![CStmt::Return(Some(
                self.emit_custom_eq_call(eq_fid, a_expr, b_expr),
            ))];
            self.push_rt_helper(CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
                ret: CType::Bool,
                locals: Vec::new(),
                unused_params: Vec::new(),
                body,
            });
            return fn_name;
        }

        let mut body = vec![CStmt::IfGoto {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(field_access(a_expr.clone(), "tag")),
                rhs: Box::new(field_access(b_expr.clone(), "tag")),
            },
            then_label: "ne".to_string(),
            else_label: "v0".to_string(),
        }];

        let variants = self.collect_tagged_eq_variants(ty);
        for (i, v) in variants.iter().enumerate() {
            let next_label = if i + 1 < variants.len() {
                format!("v{}", i + 1)
            } else {
                "ok".to_string()
            };
            self.emit_tagged_eq_variant_check(i, v, next_label, &a_expr, &b_expr, &mut body);
        }

        body.push(CStmt::Label("ok".to_string()));
        body.push(CStmt::Return(Some(CExpr::BoolLit(true))));
        body.push(CStmt::Label("ne".to_string()));
        body.push(CStmt::Return(Some(CExpr::BoolLit(false))));

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_tagged_eq_variant_check(
        &mut self,
        i: usize,
        v: &EqVariant,
        next_label: String,
        a_expr: &CExpr,
        b_expr: &CExpr,
        body: &mut Vec<CStmt>,
    ) {
        body.push(CStmt::Label(format!("v{i}")));
        if v.fields.is_empty() {
            body.push(CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(field_access(a_expr.clone(), "tag")),
                    rhs: Box::new(CExpr::IntLit(v.tag, v.tag_kind)),
                },
                then_label: "ok".to_string(),
                else_label: next_label,
            });
            return;
        }
        let body_label = format!("c{i}");
        body.push(CStmt::IfGoto {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(field_access(a_expr.clone(), "tag")),
                rhs: Box::new(CExpr::IntLit(v.tag, v.tag_kind)),
            },
            then_label: body_label.clone(),
            else_label: next_label,
        });
        body.push(CStmt::Label(body_label));
        let a_v = field_access(field_access(a_expr.clone(), "data"), &v.member);
        let b_v = field_access(field_access(b_expr.clone(), "data"), &v.member);
        for (fi, (fname, fty)) in v.fields.iter().enumerate() {
            let fa = field_access(a_v.clone(), fname);
            let fb = field_access(b_v.clone(), fname);
            let eq_expr = self.emit_value_eq(fty, fa, fb);
            let cont_label = if fi + 1 < v.fields.len() {
                format!("c{i}_f{}", fi + 1)
            } else {
                "ok".to_string()
            };
            body.push(CStmt::IfGoto {
                cond: eq_expr,
                then_label: cont_label.clone(),
                else_label: "ne".to_string(),
            });
            if fi + 1 < v.fields.len() {
                body.push(CStmt::Label(cont_label));
            }
        }
    }

    pub(super) fn ensure_str_view_helper(&mut self) -> String {
        let fn_name = "denim_rt_str_view".to_string();
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.ensure_str_type();
        self.needs_stddef_h = true;
        let str_ty = CType::Named("denim_rt_str".to_string());
        let s_expr = CExpr::Ident("s".to_string());
        let ret_expr = CExpr::CompoundLit {
            ty: str_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                (
                    "data".to_string(),
                    CInit::Expr(field_access(s_expr.clone(), "data")),
                ),
                ("len".to_string(), CInit::Expr(field_access(s_expr, "len"))),
                (
                    "alloc".to_string(),
                    CInit::Expr(CExpr::Ident("NULL".to_string())),
                ),
            ])),
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("s".to_string(), str_ty.clone())],
            ret: str_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body: vec![CStmt::Return(Some(ret_expr))],
        });
        fn_name
    }

    pub(super) fn ensure_str_data_helper(&mut self) -> String {
        let fn_name = "denim_rt_str_data".to_string();
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.ensure_str_type();
        self.needs_stddef_h = true;
        let str_ty = CType::Named("denim_rt_str".to_string());
        let s_expr = CExpr::Ident("s".to_string());
        let data_expr = field_access(s_expr, "data");
        let body = vec![CStmt::Return(Some(CExpr::Ternary {
            cond: Box::new(CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(data_expr.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            }),
            then_expr: Box::new(data_expr),
            else_expr: Box::new(CExpr::StringLit(String::new())),
        }))];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("s".to_string(), str_ty)],
            ret: CType::ConstCharPtr,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_str_eq_helper(&mut self) -> String {
        let fn_name = "denim_rt_str_eq".to_string();
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.ensure_str_type();
        self.needs_string_h = true;
        let str_ty = CType::Named("denim_rt_str".to_string());
        let a = CExpr::Ident("a".to_string());
        let b = CExpr::Ident("b".to_string());
        let a_len = field_access(a.clone(), "len");
        let b_len = field_access(b.clone(), "len");
        let memcmp = CExpr::Call {
            callee: "memcmp".to_string(),
            args: vec![
                field_access(a, "data"),
                field_access(b, "data"),
                CExpr::CastToSize(Box::new(a_len.clone())),
            ],
        };
        let body = vec![
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(a_len.clone()),
                    rhs: Box::new(b_len),
                },
                then_label: "ne".to_string(),
                else_label: "len_ok".to_string(),
            },
            CStmt::Label("len_ok".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(a_len),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_label: "ok".to_string(),
                else_label: "cmp".to_string(),
            },
            CStmt::Label("cmp".to_string()),
            CStmt::Return(Some(CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(memcmp),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            })),
            CStmt::Label("ok".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(true))),
            CStmt::Label("ne".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(false))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), str_ty.clone()), ("b".to_string(), str_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_str_cmp_helper(&mut self) -> String {
        let fn_name = "denim_rt_str_cmp".to_string();
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.ensure_str_type();
        self.needs_string_h = true;
        let str_ty = CType::Named("denim_rt_str".to_string());
        let a = CExpr::Ident("a".to_string());
        let b = CExpr::Ident("b".to_string());
        let a_len = field_access(a.clone(), "len");
        let b_len = field_access(b.clone(), "len");
        let min_len = CExpr::Ident("min_len".to_string());
        let cmp = CExpr::Ident("c".to_string());
        let memcmp = CExpr::Call {
            callee: "memcmp".to_string(),
            args: vec![
                field_access(a, "data"),
                field_access(b, "data"),
                CExpr::CastToSize(Box::new(min_len.clone())),
            ],
        };
        let body = Self::build_str_cmp_body(&a_len, &b_len, &min_len, &cmp, memcmp);
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), str_ty.clone()), ("b".to_string(), str_ty)],
            ret: CType::Int(IntKind::Int),
            locals: vec![
                ("min_len".to_string(), CType::Int(IntKind::Int)),
                ("c".to_string(), CType::Int(IntKind::I32)),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn build_str_cmp_body(
        a_len: &CExpr,
        b_len: &CExpr,
        min_len: &CExpr,
        cmp: &CExpr,
        memcmp: CExpr,
    ) -> Vec<CStmt> {
        vec![
            CStmt::Assign {
                lhs: min_len.clone(),
                rhs: a_len.clone(),
            },
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(b_len.clone()),
                    rhs: Box::new(min_len.clone()),
                },
                then_label: "use_b".to_string(),
                else_label: "len_ready".to_string(),
            },
            CStmt::Label("use_b".to_string()),
            CStmt::Assign {
                lhs: min_len.clone(),
                rhs: b_len.clone(),
            },
            CStmt::Label("len_ready".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(min_len.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_label: "do_cmp".to_string(),
                else_label: "cmp_len".to_string(),
            },
            CStmt::Label("do_cmp".to_string()),
            CStmt::Assign {
                lhs: cmp.clone(),
                rhs: memcmp,
            },
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(cmp.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                },
                then_label: "ret_lt".to_string(),
                else_label: "chk_gt".to_string(),
            },
            CStmt::Label("chk_gt".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(cmp.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                },
                then_label: "ret_gt".to_string(),
                else_label: "cmp_len".to_string(),
            },
            CStmt::Label("cmp_len".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(a_len.clone()),
                    rhs: Box::new(b_len.clone()),
                },
                then_label: "ret_lt".to_string(),
                else_label: "chk_len_gt".to_string(),
            },
            CStmt::Label("chk_len_gt".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(a_len.clone()),
                    rhs: Box::new(b_len.clone()),
                },
                then_label: "ret_gt".to_string(),
                else_label: "ret_eq".to_string(),
            },
            CStmt::Label("ret_lt".to_string()),
            CStmt::Return(Some(CExpr::IntLit(-1, IntKind::Int))),
            CStmt::Label("ret_gt".to_string()),
            CStmt::Return(Some(CExpr::IntLit(1, IntKind::Int))),
            CStmt::Label("ret_eq".to_string()),
            CStmt::Return(Some(CExpr::IntLit(0, IntKind::Int))),
        ]
    }

    pub(super) fn emit_value_eq(&mut self, ty: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        match ty {
            MirType::String => {
                let fn_name = self.ensure_str_eq_helper();
                CExpr::Call {
                    callee: fn_name,
                    args: vec![lhs, rhs],
                }
            }
            MirType::Struct(sid) => self.emit_struct_eq(*sid, lhs, rhs, false),
            MirType::Array { len, elem } => self.emit_array_eq(*len, elem, lhs, rhs, false),
            MirType::View { elem } => self.emit_view_eq(elem, lhs, rhs, false),
            MirType::List { elem } => self.emit_list_eq(elem, lhs, rhs),
            MirType::Ref { inner } => self.emit_ref_eq(inner, lhs, rhs),
            MirType::Option(inner) => self.emit_option_eq(ty, inner, lhs, rhs),
            MirType::Enum(_) | MirType::Result { .. } => self.emit_tagged_eq(ty, lhs, rhs, false),
            _ => CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
        }
    }

    fn emit_option_eq(
        &mut self,
        opt_ty: &MirType,
        inner: &MirType,
        lhs: CExpr,
        rhs: CExpr,
    ) -> CExpr {
        match self.option_layout(inner) {
            OptionLayout::NullPtr => {
                if let MirType::Ref { inner: r_inner } = inner {
                    self.emit_ref_eq(r_inner, lhs, rhs)
                } else {
                    CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    }
                }
            }
            OptionLayout::NullView => {
                let MirType::View { elem } = inner else {
                    unreachable!();
                };
                let fn_name = self.ensure_opt_view_eq_helper(elem, opt_ty, inner);
                CExpr::Call {
                    callee: fn_name,
                    args: vec![lhs, rhs],
                }
            }
            OptionLayout::EnumNiche(enum_id) => {
                if self.mir.enums[enum_id.0].eq_fn.is_none()
                    && self.mir.enums[enum_id.0]
                        .variants
                        .iter()
                        .all(|v| v.fields.is_empty())
                {
                    CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(field_access(lhs, "tag")),
                        rhs: Box::new(field_access(rhs, "tag")),
                    }
                } else {
                    let fn_name = self.ensure_opt_enum_eq_helper(enum_id, opt_ty);
                    CExpr::Call {
                        callee: fn_name,
                        args: vec![lhs, rhs],
                    }
                }
            }
            OptionLayout::NullFn | OptionLayout::Tagged => {
                self.emit_tagged_eq(opt_ty, lhs, rhs, false)
            }
        }
    }

    fn ensure_opt_view_eq_helper(
        &mut self,
        elem: &MirType,
        opt_ty: &MirType,
        view_ty: &MirType,
    ) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(opt_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let c_ty = self.lower_type(opt_ty);
        let view_eq = self.ensure_view_or_list_eq_helper(elem, view_ty);
        let a_id = CExpr::Ident("a".to_string());
        let b_id = CExpr::Ident("b".to_string());
        let a_data = field_access(a_id.clone(), "data");
        let b_data = field_access(b_id.clone(), "data");
        let body = vec![
            CStmt::If {
                cond: CExpr::LogicalAnd(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(a_data.clone()),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(b_data.clone()),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::LogicalOr(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(a_data),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(b_data),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::Call {
                callee: view_eq,
                args: vec![a_id, b_id],
            })),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_opt_enum_eq_helper(
        &mut self,
        enum_id: denim_mir::EnumId,
        opt_ty: &MirType,
    ) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(opt_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(opt_ty);
        let enum_eq = self.ensure_tagged_eq_helper(&MirType::Enum(enum_id));
        let tag_kind = self.enum_tag_kind_of(enum_id);
        let a_id = CExpr::Ident("a".to_string());
        let b_id = CExpr::Ident("b".to_string());
        let a_tag = field_access(a_id.clone(), "tag");
        let b_tag = field_access(b_id.clone(), "tag");
        let body = if self.mir.enums[enum_id.0].eq_fn.is_some() {
            vec![
                CStmt::If {
                    cond: CExpr::LogicalAnd(
                        Box::new(CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(a_tag.clone()),
                            rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                        }),
                        Box::new(CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(b_tag.clone()),
                            rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                        }),
                    ),
                    then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                    else_body: Vec::new(),
                },
                CStmt::If {
                    cond: CExpr::LogicalOr(
                        Box::new(CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(a_tag),
                            rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                        }),
                        Box::new(CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(b_tag),
                            rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                        }),
                    ),
                    then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                    else_body: Vec::new(),
                },
                CStmt::Return(Some(CExpr::Call {
                    callee: enum_eq,
                    args: vec![a_id, b_id],
                })),
            ]
        } else {
            vec![
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(a_tag.clone()),
                        rhs: Box::new(b_tag),
                    },
                    then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                    else_body: Vec::new(),
                },
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(a_tag),
                        rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                    },
                    then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                    else_body: Vec::new(),
                },
                CStmt::Return(Some(CExpr::Call {
                    callee: enum_eq,
                    args: vec![a_id, b_id],
                })),
            ]
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_ref_eq(&mut self, inner: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        let mir_ty = MirType::Ref {
            inner: Box::new(inner.clone()),
        };
        let fn_name = self.ensure_ref_eq_helper(inner, &mir_ty);
        CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        }
    }

    fn ensure_ref_eq_helper(&mut self, inner: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        let c_ty = self.lower_type(mir_ty);
        let a_id = CExpr::Ident("a".to_string());
        let b_id = CExpr::Ident("b".to_string());
        let val_eq = self.emit_value_eq(
            inner,
            field_access_ptr(a_id.clone(), "val"),
            field_access_ptr(b_id.clone(), "val"),
        );
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(a_id.clone()),
                    rhs: Box::new(b_id.clone()),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::LogicalOr(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(a_id),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(b_id),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(val_eq)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_list_eq(&mut self, elem: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        let mir_ty = MirType::List {
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_view_or_list_eq_helper(elem, &mir_ty);
        CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        }
    }

    fn emit_struct_eq(&mut self, sid: StructId, lhs: CExpr, rhs: CExpr, negate: bool) -> CExpr {
        let mir_ty = MirType::Struct(sid);
        let fn_name = self.ensure_struct_eq_helper(sid, &mir_ty);
        let call = CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn emit_custom_eq_call(&self, eq_fid: denim_sema::FnId, a: CExpr, b: CExpr) -> CExpr {
        let a_arg = if self
            .const_ptr_params
            .get(eq_fid.0)
            .and_then(|p| p.first())
            .copied()
            .unwrap_or(false)
        {
            CExpr::AddrOf(Box::new(a))
        } else {
            a
        };
        let b_arg = if self
            .const_ptr_params
            .get(eq_fid.0)
            .and_then(|p| p.get(1))
            .copied()
            .unwrap_or(false)
        {
            CExpr::AddrOf(Box::new(b))
        } else {
            b
        };
        CExpr::Call {
            callee: self.fn_c_names[eq_fid.0].clone(),
            args: vec![a_arg, b_arg],
        }
    }

    fn ensure_struct_eq_helper(&mut self, sid: StructId, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(mir_ty);
        let a_expr = CExpr::Ident("a".to_string());
        let b_expr = CExpr::Ident("b".to_string());
        if let Some(eq_fid) = self.mir.structs[sid.0].eq_fn {
            let body = vec![CStmt::Return(Some(
                self.emit_custom_eq_call(eq_fid, a_expr, b_expr),
            ))];
            self.push_rt_helper(CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
                ret: CType::Bool,
                locals: Vec::new(),
                unused_params: Vec::new(),
                body,
            });
            return fn_name;
        }
        let fields = self.mir.structs[sid.0].fields.clone();

        let (body, unused_params) = if fields.is_empty() {
            (
                vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                vec!["a".to_string(), "b".to_string()],
            )
        } else {
            let mut stmts = Vec::new();
            for (fi, fdef) in fields.iter().enumerate() {
                let fname = format!("f_{}", fdef.name);
                let fa = field_access(a_expr.clone(), &fname);
                let fb = field_access(b_expr.clone(), &fname);
                let eq_expr = self.emit_value_eq(&fdef.ty, fa, fb);
                let next_label = if fi + 1 < fields.len() {
                    format!("f{}", fi + 1)
                } else {
                    "ok".to_string()
                };
                stmts.push(CStmt::IfGoto {
                    cond: eq_expr,
                    then_label: next_label.clone(),
                    else_label: "ne".to_string(),
                });
                if fi + 1 < fields.len() {
                    stmts.push(CStmt::Label(next_label));
                }
            }
            stmts.push(CStmt::Label("ok".to_string()));
            stmts.push(CStmt::Return(Some(CExpr::BoolLit(true))));
            stmts.push(CStmt::Label("ne".to_string()));
            stmts.push(CStmt::Return(Some(CExpr::BoolLit(false))));
            (stmts, Vec::new())
        };

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params,
            body,
        });
        fn_name
    }

    fn emit_array_eq(
        &mut self,
        len: usize,
        elem: &MirType,
        lhs: CExpr,
        rhs: CExpr,
        negate: bool,
    ) -> CExpr {
        let mir_ty = MirType::Array {
            len,
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_array_eq_helper(len, elem, &mir_ty);
        let call = CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn build_indexed_eq_loop(&mut self, elem: &MirType, len_expr: CExpr) -> Vec<CStmt> {
        let i_expr = CExpr::Ident("i".to_string());
        let a_elem = CExpr::Index {
            arr: Box::new(field_access(CExpr::Ident("a".to_string()), "data")),
            index: Box::new(i_expr.clone()),
        };
        let b_elem = CExpr::Index {
            arr: Box::new(field_access(CExpr::Ident("b".to_string()), "data")),
            index: Box::new(i_expr.clone()),
        };
        let eq_expr = self.emit_value_eq(elem, a_elem, b_elem);
        vec![
            CStmt::Label("loop".to_string()),
            CStmt::IfGoto {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(i_expr.clone()),
                    rhs: Box::new(len_expr),
                },
                then_label: "body".to_string(),
                else_label: "ok".to_string(),
            },
            CStmt::Label("body".to_string()),
            CStmt::IfGoto {
                cond: eq_expr,
                then_label: "step".to_string(),
                else_label: "ne".to_string(),
            },
            CStmt::Label("step".to_string()),
            CStmt::Assign {
                lhs: i_expr.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(i_expr),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
            CStmt::Goto("loop".to_string()),
            CStmt::Label("ok".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(true))),
            CStmt::Label("ne".to_string()),
            CStmt::Return(Some(CExpr::BoolLit(false))),
        ]
    }

    fn ensure_array_eq_helper(&mut self, len: usize, elem: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(mir_ty);
        if len == 0 {
            self.push_rt_helper(CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
                ret: CType::Bool,
                locals: Vec::new(),
                unused_params: vec!["a".to_string(), "b".to_string()],
                body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
            });
            return fn_name;
        }

        let body = self.build_indexed_eq_loop(
            elem,
            CExpr::IntLit(i128::try_from(len).unwrap_or(0), IntKind::Int),
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: vec![("i".to_string(), CType::Int(IntKind::Int))],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_view_eq(&mut self, elem: &MirType, lhs: CExpr, rhs: CExpr, negate: bool) -> CExpr {
        let mir_ty = MirType::View {
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_view_or_list_eq_helper(elem, &mir_ty);
        let call = CExpr::Call {
            callee: fn_name,
            args: vec![lhs, rhs],
        };
        if negate {
            CExpr::BoolNot(Box::new(call))
        } else {
            call
        }
    }

    fn ensure_view_or_list_eq_helper(&mut self, elem: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let c_ty = self.lower_type(mir_ty);
        let a_len = field_access(CExpr::Ident("a".to_string()), "len");
        let b_len = field_access(CExpr::Ident("b".to_string()), "len");
        let mut body = vec![CStmt::IfGoto {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(a_len.clone()),
                rhs: Box::new(b_len),
            },
            then_label: "ne".to_string(),
            else_label: "loop".to_string(),
        }];
        body.extend(self.build_indexed_eq_loop(elem, a_len));
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("a".to_string(), c_ty.clone()), ("b".to_string(), c_ty)],
            ret: CType::Bool,
            locals: vec![("i".to_string(), CType::Int(IntKind::Int))],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }
}
