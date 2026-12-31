//! On-demand structural equality and string data runtime helpers.

use crate::c_ast::CTree;
use crate::c_ast::child;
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
            return CExpr::cmp(
                if negate { CCmpOp::NotEq } else { CCmpOp::Eq },
                child(field_access(lhs, "tag", &mut self.tree), &mut self.tree),
                child(field_access(rhs, "tag", &mut self.tree), &mut self.tree),
            );
        }

        let helper_name = self.ensure_tagged_eq_helper(ty);
        let call = CExpr::call_in(helper_name, vec![lhs, rhs], &self.tree);
        if negate {
            CExpr::not(child(call, &mut self.tree))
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
        self.tree.declare_return(&fn_name, CType::Bool);

        let c_ty = self.lower_type(ty);
        let a_expr = CExpr::ident("a", c_ty.clone());
        let b_expr = CExpr::ident("b", c_ty.clone());

        if let MirType::Enum(eid) = ty
            && let Some(eq_fid) = self.mir.enums[eid.0].eq_fn
        {
            let body = vec![CStmt::Return(Some(
                self.emit_custom_eq_call(eq_fid, a_expr, b_expr),
            ))];
            let helper = CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![
                    ("a".to_string(), c_ty.clone()),
                    ("b".to_string(), c_ty.clone()),
                ],
                ret: CType::Bool,
                locals: Vec::new(),
                unused_params: Vec::new(),
                body,
            };
            self.push_rt_helper(helper);
            return fn_name;
        }

        let mut body = vec![CStmt::IfGoto {
            cond: CExpr::cmp(
                CCmpOp::NotEq,
                child(
                    field_access(a_expr.clone(), "tag", &mut self.tree),
                    &mut self.tree,
                ),
                child(
                    field_access(b_expr.clone(), "tag", &mut self.tree),
                    &mut self.tree,
                ),
            ),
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
        body.push(CStmt::Return(Some(CExpr::boolean(true))));
        body.push(CStmt::Label("ne".to_string()));
        body.push(CStmt::Return(Some(CExpr::boolean(false))));

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), c_ty.clone()),
                ("b".to_string(), c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(
                        field_access(a_expr.clone(), "tag", &mut self.tree),
                        &mut self.tree,
                    ),
                    child(CExpr::int(v.tag, v.tag_kind), &mut self.tree),
                ),
                then_label: "ok".to_string(),
                else_label: next_label,
            });
            return;
        }
        let body_label = format!("c{i}");
        body.push(CStmt::IfGoto {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(
                    field_access(a_expr.clone(), "tag", &mut self.tree),
                    &mut self.tree,
                ),
                child(CExpr::int(v.tag, v.tag_kind), &mut self.tree),
            ),
            then_label: body_label.clone(),
            else_label: next_label,
        });
        body.push(CStmt::Label(body_label));
        let a_v = field_access(
            field_access(a_expr.clone(), "data", &mut self.tree),
            &v.member,
            &mut self.tree,
        );
        let b_v = field_access(
            field_access(b_expr.clone(), "data", &mut self.tree),
            &v.member,
            &mut self.tree,
        );
        for (fi, (fname, fty)) in v.fields.iter().enumerate() {
            let fa = field_access(a_v.clone(), fname, &mut self.tree);
            let fb = field_access(b_v.clone(), fname, &mut self.tree);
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
        let s_expr = CExpr::ident("s", str_ty.clone());
        let ret_expr = CExpr::compound(
            str_ty.clone(),
            child(
                CInit::StructFields(vec![
                    (
                        "data".to_string(),
                        CInit::Expr(field_access(s_expr.clone(), "data", &mut self.tree)),
                    ),
                    (
                        "len".to_string(),
                        CInit::Expr(field_access(s_expr, "len", &mut self.tree)),
                    ),
                    ("alloc".to_string(), CInit::Expr(CExpr::null())),
                ]),
                &mut self.tree,
            ),
        );
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("s".to_string(), str_ty.clone())],
            ret: str_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body: vec![CStmt::Return(Some(ret_expr))],
        };
        self.push_rt_helper(helper);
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
        let s_expr = CExpr::ident("s", str_ty.clone());
        let data_expr = field_access(s_expr, "data", &mut self.tree);
        let body = vec![CStmt::Return(Some(CExpr::ternary(
            child(
                CExpr::cmp(
                    CCmpOp::NotEq,
                    child(data_expr.clone(), &mut self.tree),
                    child(CExpr::null(), &mut self.tree),
                ),
                &mut self.tree,
            ),
            child(data_expr, &mut self.tree),
            child(CExpr::string(String::new()), &mut self.tree),
            &self.tree,
        )))];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("s".to_string(), str_ty.clone())],
            ret: CType::ConstCharPtr,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let a = CExpr::ident("a", str_ty.clone());
        let b = CExpr::ident("b", str_ty.clone());
        let a_len = field_access(a.clone(), "len", &mut self.tree);
        let b_len = field_access(b.clone(), "len", &mut self.tree);
        let memcmp = CExpr::call(
            "memcmp".to_string(),
            vec![
                field_access(a, "data", &mut self.tree),
                field_access(b, "data", &mut self.tree),
                CExpr::cast_to_size(child(a_len.clone(), &mut self.tree)),
            ],
            CType::CInt,
        );
        let body = vec![
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::NotEq,
                    child(a_len.clone(), &mut self.tree),
                    child(b_len, &mut self.tree),
                ),
                then_label: "ne".to_string(),
                else_label: "len_ok".to_string(),
            },
            CStmt::Label("len_ok".to_string()),
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(a_len, &mut self.tree),
                    child(CExpr::int(0, IntKind::Int), &mut self.tree),
                ),
                then_label: "ok".to_string(),
                else_label: "cmp".to_string(),
            },
            CStmt::Label("cmp".to_string()),
            CStmt::Return(Some(CExpr::cmp(
                CCmpOp::Eq,
                child(memcmp, &mut self.tree),
                child(
                    CExpr::converted(CExpr::int(0, IntKind::Int), CType::CInt, &mut self.tree),
                    &mut self.tree,
                ),
            ))),
            CStmt::Label("ok".to_string()),
            CStmt::Return(Some(CExpr::boolean(true))),
            CStmt::Label("ne".to_string()),
            CStmt::Return(Some(CExpr::boolean(false))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), str_ty.clone()),
                ("b".to_string(), str_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let a = CExpr::ident("a", str_ty.clone());
        let b = CExpr::ident("b", str_ty.clone());
        let a_len = field_access(a.clone(), "len", &mut self.tree);
        let b_len = field_access(b.clone(), "len", &mut self.tree);
        let min_len = CExpr::ident("min_len", CType::Int(IntKind::Int));
        let cmp = CExpr::ident("c", CType::Int(IntKind::I32));
        let memcmp = CExpr::call(
            "memcmp".to_string(),
            vec![
                field_access(a, "data", &mut self.tree),
                field_access(b, "data", &mut self.tree),
                CExpr::cast_to_size(child(min_len.clone(), &mut self.tree)),
            ],
            CType::CInt,
        );
        let body = Self::build_str_cmp_body(&a_len, &b_len, &min_len, &cmp, memcmp, &mut self.tree);
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), str_ty.clone()),
                ("b".to_string(), str_ty.clone()),
            ],
            ret: CType::Int(IntKind::Int),
            locals: vec![
                ("min_len".to_string(), CType::Int(IntKind::Int)),
                ("c".to_string(), CType::Int(IntKind::I32)),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn build_str_cmp_body(
        a_len: &CExpr,
        b_len: &CExpr,
        min_len: &CExpr,
        cmp: &CExpr,
        memcmp: CExpr,
        tree: &mut CTree,
    ) -> Vec<CStmt> {
        vec![
            CStmt::Assign {
                lhs: min_len.clone(),
                rhs: a_len.clone(),
            },
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::Lt,
                    child(b_len.clone(), tree),
                    child(min_len.clone(), tree),
                ),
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
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(min_len.clone(), tree),
                    child(CExpr::int(0, IntKind::Int), tree),
                ),
                then_label: "do_cmp".to_string(),
                else_label: "cmp_len".to_string(),
            },
            CStmt::Label("do_cmp".to_string()),
            CStmt::Assign {
                lhs: cmp.clone(),
                rhs: memcmp,
            },
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::Lt,
                    child(cmp.clone(), tree),
                    child(CExpr::int(0, IntKind::I32), tree),
                ),
                then_label: "ret_lt".to_string(),
                else_label: "chk_gt".to_string(),
            },
            CStmt::Label("chk_gt".to_string()),
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(cmp.clone(), tree),
                    child(CExpr::int(0, IntKind::I32), tree),
                ),
                then_label: "ret_gt".to_string(),
                else_label: "cmp_len".to_string(),
            },
            CStmt::Label("cmp_len".to_string()),
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::Lt,
                    child(a_len.clone(), tree),
                    child(b_len.clone(), tree),
                ),
                then_label: "ret_lt".to_string(),
                else_label: "chk_len_gt".to_string(),
            },
            CStmt::Label("chk_len_gt".to_string()),
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(a_len.clone(), tree),
                    child(b_len.clone(), tree),
                ),
                then_label: "ret_gt".to_string(),
                else_label: "ret_eq".to_string(),
            },
            CStmt::Label("ret_lt".to_string()),
            CStmt::Return(Some(CExpr::int(-1, IntKind::Int))),
            CStmt::Label("ret_gt".to_string()),
            CStmt::Return(Some(CExpr::int(1, IntKind::Int))),
            CStmt::Label("ret_eq".to_string()),
            CStmt::Return(Some(CExpr::int(0, IntKind::Int))),
        ]
    }

    pub(super) fn emit_value_eq(&mut self, ty: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        match ty {
            MirType::String => {
                let fn_name = self.ensure_str_eq_helper();
                CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree)
            }
            MirType::Struct(sid) => self.emit_struct_eq(*sid, lhs, rhs, false),
            MirType::Array { len, elem } => self.emit_array_eq(*len, elem, lhs, rhs, false),
            MirType::View { elem } => self.emit_view_eq(elem, lhs, rhs, false),
            MirType::List { elem } => self.emit_list_eq(elem, lhs, rhs),
            MirType::Ref { inner } => self.emit_ref_eq(inner, lhs, rhs),
            MirType::Option(inner) => self.emit_option_eq(ty, inner, lhs, rhs),
            MirType::Enum(_) | MirType::Result { .. } => self.emit_tagged_eq(ty, lhs, rhs, false),
            _ => CExpr::cmp(
                CCmpOp::Eq,
                child(lhs, &mut self.tree),
                child(rhs, &mut self.tree),
            ),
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
                    CExpr::cmp(
                        CCmpOp::Eq,
                        child(lhs, &mut self.tree),
                        child(rhs, &mut self.tree),
                    )
                }
            }
            OptionLayout::NullView => {
                let MirType::View { elem } = inner else {
                    unreachable!();
                };
                let fn_name = self.ensure_opt_view_eq_helper(elem, opt_ty, inner);
                CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree)
            }
            OptionLayout::EnumNiche(enum_id) => {
                if self.mir.enums[enum_id.0].eq_fn.is_none()
                    && self.mir.enums[enum_id.0]
                        .variants
                        .iter()
                        .all(|v| v.fields.is_empty())
                {
                    CExpr::cmp(
                        CCmpOp::Eq,
                        child(field_access(lhs, "tag", &mut self.tree), &mut self.tree),
                        child(field_access(rhs, "tag", &mut self.tree), &mut self.tree),
                    )
                } else {
                    let fn_name = self.ensure_opt_enum_eq_helper(enum_id, opt_ty);
                    CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree)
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
        self.tree.declare_return(&fn_name, CType::Bool);
        self.needs_stddef_h = true;
        let c_ty = self.lower_type(opt_ty);
        let view_eq = self.ensure_view_or_list_eq_helper(elem, view_ty);
        let a_id = CExpr::ident("a", c_ty.clone());
        let b_id = CExpr::ident("b", c_ty.clone());
        let a_data = field_access(a_id.clone(), "data", &mut self.tree);
        let b_data = field_access(b_id.clone(), "data", &mut self.tree);
        let body = vec![
            CStmt::If {
                cond: CExpr::and(
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(a_data.clone(), &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(b_data.clone(), &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::or(
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(a_data, &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(b_data, &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::call_in(view_eq, vec![a_id, b_id], &self.tree))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), c_ty.clone()),
                ("b".to_string(), c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        self.tree.declare_return(&fn_name, CType::Bool);
        let c_ty = self.lower_type(opt_ty);
        let enum_eq = self.ensure_tagged_eq_helper(&MirType::Enum(enum_id));
        let tag_kind = self.enum_tag_kind_of(enum_id);
        let a_id = CExpr::ident("a", c_ty.clone());
        let b_id = CExpr::ident("b", c_ty.clone());
        let a_tag = field_access(a_id.clone(), "tag", &mut self.tree);
        let b_tag = field_access(b_id.clone(), "tag", &mut self.tree);
        let body = if self.mir.enums[enum_id.0].eq_fn.is_some() {
            vec![
                CStmt::If {
                    cond: CExpr::and(
                        child(
                            CExpr::cmp(
                                CCmpOp::Eq,
                                child(a_tag.clone(), &mut self.tree),
                                child(CExpr::int(0, tag_kind), &mut self.tree),
                            ),
                            &mut self.tree,
                        ),
                        child(
                            CExpr::cmp(
                                CCmpOp::Eq,
                                child(b_tag.clone(), &mut self.tree),
                                child(CExpr::int(0, tag_kind), &mut self.tree),
                            ),
                            &mut self.tree,
                        ),
                    ),
                    then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
                    else_body: Vec::new(),
                },
                CStmt::If {
                    cond: CExpr::or(
                        child(
                            CExpr::cmp(
                                CCmpOp::Eq,
                                child(a_tag, &mut self.tree),
                                child(CExpr::int(0, tag_kind), &mut self.tree),
                            ),
                            &mut self.tree,
                        ),
                        child(
                            CExpr::cmp(
                                CCmpOp::Eq,
                                child(b_tag, &mut self.tree),
                                child(CExpr::int(0, tag_kind), &mut self.tree),
                            ),
                            &mut self.tree,
                        ),
                    ),
                    then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
                    else_body: Vec::new(),
                },
                CStmt::Return(Some(CExpr::call_in(enum_eq, vec![a_id, b_id], &self.tree))),
            ]
        } else {
            vec![
                CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::NotEq,
                        child(a_tag.clone(), &mut self.tree),
                        child(b_tag, &mut self.tree),
                    ),
                    then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
                    else_body: Vec::new(),
                },
                CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Eq,
                        child(a_tag, &mut self.tree),
                        child(CExpr::int(0, tag_kind), &mut self.tree),
                    ),
                    then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
                    else_body: Vec::new(),
                },
                CStmt::Return(Some(CExpr::call_in(enum_eq, vec![a_id, b_id], &self.tree))),
            ]
        };
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), c_ty.clone()),
                ("b".to_string(), c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn emit_ref_eq(&mut self, inner: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        let mir_ty = MirType::Ref {
            inner: Box::new(inner.clone()),
        };
        let fn_name = self.ensure_ref_eq_helper(inner, &mir_ty);
        CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree)
    }

    fn ensure_ref_eq_helper(&mut self, inner: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.tree.declare_return(&fn_name, CType::Bool);
        self.needs_stddef_h = true;
        let c_ty = self.lower_type(mir_ty);
        let a_id = CExpr::ident("a", c_ty.clone());
        let b_id = CExpr::ident("b", c_ty.clone());
        let a_val = field_access_ptr(a_id.clone(), "val", &mut self.tree);
        let b_val = field_access_ptr(b_id.clone(), "val", &mut self.tree);
        let val_eq = self.emit_value_eq(inner, a_val, b_val);
        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(a_id.clone(), &mut self.tree),
                    child(b_id.clone(), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::or(
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(a_id, &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::cmp(
                            CCmpOp::Eq,
                            child(b_id, &mut self.tree),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(val_eq)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), c_ty.clone()),
                ("b".to_string(), c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn emit_list_eq(&mut self, elem: &MirType, lhs: CExpr, rhs: CExpr) -> CExpr {
        let mir_ty = MirType::List {
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_view_or_list_eq_helper(elem, &mir_ty);
        CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree)
    }

    fn emit_struct_eq(&mut self, sid: StructId, lhs: CExpr, rhs: CExpr, negate: bool) -> CExpr {
        let mir_ty = MirType::Struct(sid);
        let fn_name = self.ensure_struct_eq_helper(sid, &mir_ty);
        let call = CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree);
        if negate {
            CExpr::not(child(call, &mut self.tree))
        } else {
            call
        }
    }

    fn emit_custom_eq_call(&mut self, eq_fid: denim_sema::FnId, a: CExpr, b: CExpr) -> CExpr {
        let a_arg = if self
            .const_ptr_params
            .get(eq_fid.0)
            .and_then(|p| p.first())
            .copied()
            .unwrap_or(false)
        {
            CExpr::addr_of(child(a, &mut self.tree), &mut self.tree)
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
            CExpr::addr_of(child(b, &mut self.tree), &mut self.tree)
        } else {
            b
        };
        CExpr::call_in(
            self.fn_c_names[eq_fid.0].clone(),
            vec![a_arg, b_arg],
            &self.tree,
        )
    }

    fn ensure_struct_eq_helper(&mut self, sid: StructId, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.tree.declare_return(&fn_name, CType::Bool);
        let c_ty = self.lower_type(mir_ty);
        let a_expr = CExpr::ident("a", c_ty.clone());
        let b_expr = CExpr::ident("b", c_ty.clone());
        if let Some(eq_fid) = self.mir.structs[sid.0].eq_fn {
            let body = vec![CStmt::Return(Some(
                self.emit_custom_eq_call(eq_fid, a_expr, b_expr),
            ))];
            let helper = CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![
                    ("a".to_string(), c_ty.clone()),
                    ("b".to_string(), c_ty.clone()),
                ],
                ret: CType::Bool,
                locals: Vec::new(),
                unused_params: Vec::new(),
                body,
            };
            self.push_rt_helper(helper);
            return fn_name;
        }
        let fields = self.mir.structs[sid.0].fields.clone();

        let (body, unused_params) = if fields.is_empty() {
            (
                vec![CStmt::Return(Some(CExpr::boolean(true)))],
                vec!["a".to_string(), "b".to_string()],
            )
        } else {
            let mut stmts = Vec::new();
            for (fi, fdef) in fields.iter().enumerate() {
                let fname = format!("f_{}", fdef.name);
                let fa = field_access(a_expr.clone(), &fname, &mut self.tree);
                let fb = field_access(b_expr.clone(), &fname, &mut self.tree);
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
            stmts.push(CStmt::Return(Some(CExpr::boolean(true))));
            stmts.push(CStmt::Label("ne".to_string()));
            stmts.push(CStmt::Return(Some(CExpr::boolean(false))));
            (stmts, Vec::new())
        };

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), c_ty.clone()),
                ("b".to_string(), c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params,
            body,
        };
        self.push_rt_helper(helper);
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
        let call = CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree);
        if negate {
            CExpr::not(child(call, &mut self.tree))
        } else {
            call
        }
    }

    fn build_indexed_eq_loop(
        &mut self,
        elem: &MirType,
        c_ty: &CType,
        len_expr: CExpr,
    ) -> Vec<CStmt> {
        let i_expr = CExpr::ident("i", CType::Int(IntKind::Int));
        let a_elem = CExpr::index(
            child(
                field_access(CExpr::ident("a", c_ty.clone()), "data", &mut self.tree),
                &mut self.tree,
            ),
            child(i_expr.clone(), &mut self.tree),
            &self.tree,
        );
        let b_elem = CExpr::index(
            child(
                field_access(CExpr::ident("b", c_ty.clone()), "data", &mut self.tree),
                &mut self.tree,
            ),
            child(i_expr.clone(), &mut self.tree),
            &self.tree,
        );
        let eq_expr = self.emit_value_eq(elem, a_elem, b_elem);
        vec![
            CStmt::Label("loop".to_string()),
            CStmt::IfGoto {
                cond: CExpr::cmp(
                    CCmpOp::Lt,
                    child(i_expr.clone(), &mut self.tree),
                    child(len_expr, &mut self.tree),
                ),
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
                rhs: CExpr::wrap_arith(
                    CWrapOp::Add,
                    IntKind::Int,
                    child(i_expr, &mut self.tree),
                    child(CExpr::int(1, IntKind::Int), &mut self.tree),
                ),
            },
            CStmt::Goto("loop".to_string()),
            CStmt::Label("ok".to_string()),
            CStmt::Return(Some(CExpr::boolean(true))),
            CStmt::Label("ne".to_string()),
            CStmt::Return(Some(CExpr::boolean(false))),
        ]
    }

    fn ensure_array_eq_helper(&mut self, len: usize, elem: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.tree.declare_return(&fn_name, CType::Bool);
        let c_ty = self.lower_type(mir_ty);
        if len == 0 {
            let helper = CFn {
                is_static: true,
                is_inline: false,
                name: fn_name.clone(),
                params: vec![
                    ("a".to_string(), c_ty.clone()),
                    ("b".to_string(), c_ty.clone()),
                ],
                ret: CType::Bool,
                locals: Vec::new(),
                unused_params: vec!["a".to_string(), "b".to_string()],
                body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
            };
            self.push_rt_helper(helper);
            return fn_name;
        }

        let body = self.build_indexed_eq_loop(
            elem,
            &c_ty,
            CExpr::int(i128::try_from(len).unwrap_or(0), IntKind::Int),
        );
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), c_ty.clone()),
                ("b".to_string(), c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: vec![("i".to_string(), CType::Int(IntKind::Int))],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn emit_view_eq(&mut self, elem: &MirType, lhs: CExpr, rhs: CExpr, negate: bool) -> CExpr {
        let mir_ty = MirType::View {
            elem: Box::new(elem.clone()),
        };
        let fn_name = self.ensure_view_or_list_eq_helper(elem, &mir_ty);
        let call = CExpr::call_in(fn_name, vec![lhs, rhs], &self.tree);
        if negate {
            CExpr::not(child(call, &mut self.tree))
        } else {
            call
        }
    }

    fn ensure_view_or_list_eq_helper(&mut self, elem: &MirType, mir_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_eq_{}", self.type_mangle(mir_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.tree.declare_return(&fn_name, CType::Bool);
        let c_ty = self.lower_type(mir_ty);
        let a_len = field_access(CExpr::ident("a", c_ty.clone()), "len", &mut self.tree);
        let b_len = field_access(CExpr::ident("b", c_ty.clone()), "len", &mut self.tree);
        let mut body = vec![CStmt::IfGoto {
            cond: CExpr::cmp(
                CCmpOp::NotEq,
                child(a_len.clone(), &mut self.tree),
                child(b_len, &mut self.tree),
            ),
            then_label: "ne".to_string(),
            else_label: "loop".to_string(),
        }];
        body.extend(self.build_indexed_eq_loop(elem, &c_ty, a_len));
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), c_ty.clone()),
                ("b".to_string(), c_ty.clone()),
            ],
            ret: CType::Bool,
            locals: vec![("i".to_string(), CType::Int(IntKind::Int))],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }
}
