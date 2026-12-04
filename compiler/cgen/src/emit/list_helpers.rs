//! On-demand runtime helpers for dynamic list (`[..]T`) operations.

use proto_mir::{EnumId, MirType};
use proto_sema::IntKind;

use crate::c_ast::{CCmpOp, CDivOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp};

use super::{Emitter, alloc_err_expr, field_access_ptr, zero_expr_for_type};

impl Emitter<'_> {
    pub(super) fn ensure_list_grow_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_grow_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_realloc_fn = true;
        self.needs_stddef_h = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let min_cap_id = CExpr::Ident("min_cap".to_string());
        let cap_f = field_access_ptr(xs_id.clone(), "cap");
        let data_f = field_access_ptr(xs_id, "data");
        let elem_ptr_ty = CType::Ptr(Box::new(elem_c.clone()));
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::LtEq,
                    lhs: Box::new(min_cap_id.clone()),
                    rhs: Box::new(cap_f.clone()),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(CExpr::CastToSize(Box::new(min_cap_id.clone()))),
                    rhs: Box::new(CExpr::SizeDiv(
                        Box::new(CExpr::Ident("SIZE_MAX".to_string())),
                        Box::new(CExpr::SizeOf(elem_c.clone())),
                    )),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                else_body: Vec::new(),
            },
            CStmt::VarDecl {
                name: "nd".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(CExpr::Call {
                    callee: "proto_rt_realloc".to_string(),
                    args: vec![
                        data_f.clone(),
                        CExpr::SizeMul(
                            Box::new(CExpr::CastToSize(Box::new(min_cap_id.clone()))),
                            Box::new(CExpr::SizeOf(elem_c)),
                        ),
                    ],
                }),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(CExpr::Ident("nd".to_string())),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![CStmt::Return(Some(CExpr::BoolLit(false)))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: data_f,
                rhs: CExpr::Cast {
                    ty: elem_ptr_ty,
                    expr: Box::new(CExpr::Ident("nd".to_string())),
                },
            },
            CStmt::Assign {
                lhs: cap_f,
                rhs: min_cap_id,
            },
            CStmt::Return(Some(CExpr::BoolLit(true))),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("min_cap".to_string(), CType::Int(IntKind::Int)),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_push_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_push_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let cap_f = field_access_ptr(xs_id.clone(), "cap");
        let data_f = field_access_ptr(xs_id.clone(), "data");
        let oom_body = vec![CStmt::Expr(CExpr::Call {
            callee: "proto_rt_trap".to_string(),
            args: vec![
                CExpr::Ident("file".to_string()),
                CExpr::Ident("line".to_string()),
                CExpr::StringLit("out of memory".to_string()),
            ],
        })];
        let grow_body = build_list_grow_on_full(grow_fn, xs_id, cap_f.clone(), oom_body);

        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(cap_f),
                },
                then_body: grow_body,
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: CExpr::Index {
                    arr: Box::new(data_f),
                    index: Box::new(len_f.clone()),
                },
                rhs: CExpr::Ident("val".to_string()),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(len_f),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
        ];

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("val".to_string(), elem_c),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_try_push_helper(
        &mut self,
        elem_ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "proto_rt_list_try_push_{}_e{}",
            self.type_mangle(elem_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(MirType::Void),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let cap_f = field_access_ptr(xs_id.clone(), "cap");
        let data_f = field_access_ptr(xs_id.clone(), "data");

        let mut oom_body = Vec::new();
        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            oom_body.push(CStmt::Expr(CExpr::Call {
                callee: elem_drop,
                args: vec![CExpr::AddrOf(Box::new(CExpr::Ident("val".to_string())))],
            }));
        }
        oom_body.push(CStmt::Return(Some(alloc_err_expr(res_c_ty.clone()))));
        let grow_body = build_list_grow_on_full(grow_fn, xs_id, cap_f.clone(), oom_body);

        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(cap_f),
                },
                then_body: grow_body,
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: CExpr::Index {
                    arr: Box::new(data_f),
                    index: Box::new(len_f.clone()),
                },
                rhs: CExpr::Ident("val".to_string()),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(len_f),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: res_c_ty.clone(),
                init: Box::new(CInit::StructFields(vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                )])),
            })),
        ];

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("val".to_string(), elem_c),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_pop_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_pop_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let elem_c = self.lower_type(elem_ty);
        let opt_mir_ty = MirType::Option(Box::new(elem_ty.clone()));
        let opt_c_ty = self.lower_type(&opt_mir_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let data_f = field_access_ptr(xs_id, "data");
        let slot = CExpr::Index {
            arr: Box::new(data_f),
            index: Box::new(len_f.clone()),
        };

        let mut body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![CStmt::Return(Some(CExpr::CompoundLit {
                    ty: opt_c_ty.clone(),
                    init: Box::new(CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                    )])),
                }))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Sub,
                    kind: IntKind::Int,
                    lhs: Box::new(len_f),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
            CStmt::VarDecl {
                name: "v".to_string(),
                ty: elem_c.clone(),
                init: CInit::Expr(slot.clone()),
            },
        ];
        if self.mir.needs_drop(elem_ty) {
            if matches!(elem_c, CType::ConstCharPtr | CType::VoidPtr | CType::Ptr(_)) {
                self.needs_stddef_h = true;
            }
            body.push(CStmt::Assign {
                lhs: slot,
                rhs: zero_expr_for_type(&elem_c),
            });
        }
        body.push(CStmt::Return(Some(CExpr::CompoundLit {
            ty: opt_c_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::IntLit(1, IntKind::I32))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "some".to_string(),
                        CInit::StructFields(vec![(
                            "f_0".to_string(),
                            CInit::Expr(CExpr::Ident("v".to_string())),
                        )]),
                    )]),
                ),
            ])),
        })));

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("xs".to_string(), CType::Ptr(Box::new(list_c_ty)))],
            ret: opt_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_clear_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_clear_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let data_f = field_access_ptr(xs_id, "data");
        let body = if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            vec![CStmt::While {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                body: vec![
                    CStmt::Assign {
                        lhs: len_f.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Sub,
                            kind: IntKind::Int,
                            lhs: Box::new(len_f.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                        },
                    },
                    CStmt::Expr(CExpr::Call {
                        callee: elem_drop,
                        args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                            arr: Box::new(data_f),
                            index: Box::new(len_f),
                        }))],
                    }),
                ],
            }]
        } else {
            vec![CStmt::Assign {
                lhs: len_f,
                rhs: CExpr::IntLit(0, IntKind::Int),
            }]
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("xs".to_string(), CType::Ptr(Box::new(list_c_ty)))],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_truncate_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_truncate_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let xs_id = CExpr::Ident("xs".to_string());
        let len_f = field_access_ptr(xs_id.clone(), "len");
        let data_f = field_access_ptr(xs_id, "data");
        let new_len_id = CExpr::Ident("new_len".to_string());

        let mut body = vec![CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Lt,
                lhs: Box::new(new_len_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: vec![CStmt::Expr(CExpr::Call {
                callee: "proto_rt_trap".to_string(),
                args: vec![
                    CExpr::Ident("file".to_string()),
                    CExpr::Ident("line".to_string()),
                    CExpr::StringLit("list truncate length cannot be negative".to_string()),
                ],
            })],
            else_body: Vec::new(),
        }];

        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            body.push(CStmt::While {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(new_len_id),
                },
                body: vec![
                    CStmt::Assign {
                        lhs: len_f.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Sub,
                            kind: IntKind::Int,
                            lhs: Box::new(len_f.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                        },
                    },
                    CStmt::Expr(CExpr::Call {
                        callee: elem_drop,
                        args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                            arr: Box::new(data_f),
                            index: Box::new(len_f),
                        }))],
                    }),
                ],
            });
        } else {
            body.push(CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(new_len_id.clone()),
                    rhs: Box::new(len_f.clone()),
                },
                then_body: vec![CStmt::Assign {
                    lhs: len_f,
                    rhs: new_len_id,
                }],
                else_body: Vec::new(),
            });
        }

        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("new_len".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_reserve_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_list_reserve_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let cap_id = CExpr::Ident("cap".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(cap_id.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("list capacity cannot be negative".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: grow_fn,
                    args: vec![CExpr::Ident("xs".to_string()), cap_id],
                })),
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("out of memory".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("cap".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_list_try_reserve_helper(
        &mut self,
        elem_ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "proto_rt_list_try_reserve_{}_e{}",
            self.type_mangle(elem_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(MirType::Void),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let grow_fn = self.ensure_list_grow_helper(elem_ty);
        let cap_id = CExpr::Ident("cap".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(cap_id.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![CStmt::Expr(CExpr::Call {
                    callee: "proto_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::StringLit("list capacity cannot be negative".to_string()),
                    ],
                })],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: grow_fn,
                    args: vec![CExpr::Ident("xs".to_string()), cap_id],
                })),
                then_body: vec![CStmt::Return(Some(alloc_err_expr(res_c_ty.clone())))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: res_c_ty.clone(),
                init: Box::new(CInit::StructFields(vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
                )])),
            })),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("cap".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }
}

fn build_list_grow_on_full(
    grow_fn: String,
    xs_id: CExpr,
    cap_f: CExpr,
    oom_body: Vec<CStmt>,
) -> Vec<CStmt> {
    let new_cap_id = CExpr::Ident("new_cap".to_string());
    vec![
        CStmt::VarDecl {
            name: "new_cap".to_string(),
            ty: CType::Int(IntKind::Int),
            init: CInit::Expr(CExpr::IntLit(4, IntKind::Int)),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Gt,
                lhs: Box::new(cap_f.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: vec![
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(cap_f.clone()),
                        rhs: Box::new(CExpr::DivRem {
                            op: CDivOp::Div,
                            kind: IntKind::Int,
                            lhs: Box::new(CExpr::Ident("INTPTR_MAX".to_string())),
                            rhs: Box::new(CExpr::IntLit(2, IntKind::Int)),
                        }),
                    },
                    then_body: oom_body.clone(),
                    else_body: Vec::new(),
                },
                CStmt::Assign {
                    lhs: new_cap_id.clone(),
                    rhs: CExpr::WrapArith {
                        op: CWrapOp::Mul,
                        kind: IntKind::Int,
                        lhs: Box::new(cap_f),
                        rhs: Box::new(CExpr::IntLit(2, IntKind::Int)),
                    },
                },
            ],
            else_body: Vec::new(),
        },
        CStmt::If {
            cond: CExpr::BoolNot(Box::new(CExpr::Call {
                callee: grow_fn,
                args: vec![xs_id, new_cap_id],
            })),
            then_body: oom_body,
            else_body: Vec::new(),
        },
    ]
}
