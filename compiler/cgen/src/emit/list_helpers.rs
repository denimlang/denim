//! On-demand runtime helpers for dynamic list (`[..]T`) operations.

use denim_mir::{EnumId, MirType};
use denim_sema::IntKind;

use crate::c_ast::{CCmpOp, CDivOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp};

use super::{Emitter, alloc_err_expr, field_access_ptr, zero_expr_for_type};

impl Emitter<'_> {
    pub(super) fn ensure_list_grow_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_list_grow_{}", self.type_mangle(elem_ty));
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
        let data_f = field_access_ptr(xs_id.clone(), "data");
        let alloc_f = field_access_ptr(xs_id, "alloc");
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
                    callee: "denim_rt_a_realloc".to_string(),
                    args: vec![
                        alloc_f,
                        data_f.clone(),
                        CExpr::SizeMul(
                            Box::new(CExpr::CastToSize(Box::new(cap_f.clone()))),
                            Box::new(CExpr::SizeOf(elem_c.clone())),
                        ),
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
        let fn_name = format!("denim_rt_list_push_{}", self.type_mangle(elem_ty));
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
            callee: "denim_rt_trap".to_string(),
            args: vec![
                CExpr::Ident("file".to_string()),
                CExpr::Ident("line".to_string()),
                CExpr::IntLit(0, IntKind::I32),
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
            "denim_rt_list_try_push_{}_e{}",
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

    pub(super) fn ensure_list_insert_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_list_insert_{}", self.type_mangle(elem_ty));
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
            callee: "denim_rt_trap".to_string(),
            args: vec![
                CExpr::Ident("file".to_string()),
                CExpr::Ident("line".to_string()),
                CExpr::IntLit(0, IntKind::I32),
                CExpr::StringLit("out of memory".to_string()),
            ],
        })];
        let grow_body = build_list_grow_on_full(grow_fn, xs_id, cap_f.clone(), oom_body);
        let mut body = vec![CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(len_f.clone()),
                rhs: Box::new(cap_f),
            },
            then_body: grow_body,
            else_body: Vec::new(),
        }];
        push_list_shift_and_store(&mut body, &data_f, &len_f);
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("idx".to_string(), CType::Int(IntKind::Int)),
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

    pub(super) fn ensure_list_try_insert_helper(
        &mut self,
        elem_ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "denim_rt_list_try_insert_{}_e{}",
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
        let mut body = vec![CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(len_f.clone()),
                rhs: Box::new(cap_f),
            },
            then_body: grow_body,
            else_body: Vec::new(),
        }];
        push_list_shift_and_store(&mut body, &data_f, &len_f);
        body.push(CStmt::Return(Some(CExpr::CompoundLit {
            ty: res_c_ty.clone(),
            init: Box::new(CInit::StructFields(vec![(
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
            )])),
        })));
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::Ptr(Box::new(list_c_ty))),
                ("idx".to_string(), CType::Int(IntKind::Int)),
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
        let fn_name = format!("denim_rt_list_pop_{}", self.type_mangle(elem_ty));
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

        let none_expr = self.emit_option_none_expr(&opt_mir_ty);
        let some_expr = self.emit_option_some_expr(&opt_mir_ty, CExpr::Ident("v".to_string()));
        let mut body = vec![
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(len_f.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                then_body: vec![CStmt::Return(Some(none_expr))],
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
        body.push(CStmt::Return(Some(some_expr)));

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
        let fn_name = format!("denim_rt_list_clear_{}", self.type_mangle(elem_ty));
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
        let fn_name = format!("denim_rt_list_truncate_{}", self.type_mangle(elem_ty));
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
                callee: "denim_rt_trap".to_string(),
                args: vec![
                    CExpr::Ident("file".to_string()),
                    CExpr::Ident("line".to_string()),
                    CExpr::IntLit(0, IntKind::I32),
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
        let fn_name = format!("denim_rt_list_reserve_{}", self.type_mangle(elem_ty));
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
                    callee: "denim_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::IntLit(0, IntKind::I32),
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
                    callee: "denim_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::IntLit(0, IntKind::I32),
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
            "denim_rt_list_try_reserve_{}_e{}",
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
                    callee: "denim_rt_trap".to_string(),
                    args: vec![
                        CExpr::Ident("file".to_string()),
                        CExpr::Ident("line".to_string()),
                        CExpr::IntLit(0, IntKind::I32),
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

    /// Emits `List<E> denim_rt_list_lit_<E>(E *items, intptr_t count, const char *file, int32_t line)`:
    /// single allocation of exact capacity `count`; traps on OOM.
    pub(super) fn ensure_list_lit_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_list_lit_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_trap = true;
        self.needs_alloc_fn = true;
        self.needs_stddef_h = true;
        self.std_helpers
            .insert(crate::c_ast::StdRuntimeHelper::CurAlloc);
        let elem_c = self.lower_type(elem_ty);
        let list_c_ty = self.lower_type(&MirType::List {
            elem: Box::new(elem_ty.clone()),
        });
        let elem_ptr_ty = CType::Ptr(Box::new(elem_c.clone()));
        let count_id = CExpr::Ident("count".to_string());
        let al_id = CExpr::Ident("al".to_string());
        let nd_id = CExpr::Ident("nd".to_string());
        let oom_trap = oom_trap_stmt();
        let mut body = vec![
            CStmt::VarDecl {
                name: "al".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(CExpr::Call {
                    callee: "denim_rt_cur_alloc".to_string(),
                    args: Vec::new(),
                }),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(CExpr::CastToSize(Box::new(count_id.clone()))),
                    rhs: Box::new(CExpr::SizeDiv(
                        Box::new(CExpr::Ident("SIZE_MAX".to_string())),
                        Box::new(CExpr::SizeOf(elem_c.clone())),
                    )),
                },
                then_body: vec![oom_trap.clone()],
                else_body: Vec::new(),
            },
            CStmt::VarDecl {
                name: "nd".to_string(),
                ty: elem_ptr_ty.clone(),
                init: CInit::Expr(CExpr::Cast {
                    ty: elem_ptr_ty.clone(),
                    expr: Box::new(CExpr::Call {
                        callee: "denim_rt_a_alloc".to_string(),
                        args: vec![
                            al_id.clone(),
                            CExpr::SizeMul(
                                Box::new(CExpr::CastToSize(Box::new(count_id.clone()))),
                                Box::new(CExpr::SizeOf(elem_c)),
                            ),
                        ],
                    }),
                }),
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(nd_id.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                then_body: vec![oom_trap],
                else_body: Vec::new(),
            },
        ];
        push_copy_items_loop(&mut body, &nd_id, &count_id);
        body.push(CStmt::Return(Some(CExpr::CompoundLit {
            ty: list_c_ty.clone(),
            init: Box::new(CInit::StructFields(vec![
                ("data".to_string(), CInit::Expr(nd_id)),
                ("len".to_string(), CInit::Expr(count_id.clone())),
                ("cap".to_string(), CInit::Expr(count_id)),
                ("alloc".to_string(), CInit::Expr(al_id)),
            ])),
        })));
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("items".to_string(), elem_ptr_ty),
                ("count".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: list_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    /// Emits `Result<List<E>, AllocError> denim_rt_try_list_lit_<E>_e<N>(E *items, intptr_t count)`:
    /// single allocation of exact capacity `count`; on OOM frees moved `items` in reverse order.
    pub(super) fn ensure_try_list_lit_helper(
        &mut self,
        elem_ty: &MirType,
        err_enum: EnumId,
    ) -> String {
        let fn_name = format!(
            "denim_rt_try_list_lit_{}_e{}",
            self.type_mangle(elem_ty),
            err_enum.0
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_alloc_fn = true;
        self.needs_stddef_h = true;
        self.std_helpers
            .insert(crate::c_ast::StdRuntimeHelper::CurAlloc);
        let elem_c = self.lower_type(elem_ty);
        let list_mir_ty = MirType::List {
            elem: Box::new(elem_ty.clone()),
        };
        let list_c_ty = self.lower_type(&list_mir_ty);
        let res_mir_ty = MirType::Result {
            ok: Box::new(list_mir_ty),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c_ty = self.lower_type(&res_mir_ty);
        let elem_ptr_ty = CType::Ptr(Box::new(elem_c.clone()));
        let count_id = CExpr::Ident("count".to_string());
        let oom_body = self.build_try_list_lit_oom_body(elem_ty, &count_id, res_c_ty.clone());
        let body = build_try_list_lit_body(
            elem_c,
            elem_ptr_ty.clone(),
            list_c_ty,
            res_c_ty.clone(),
            oom_body,
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("items".to_string(), elem_ptr_ty),
                ("count".to_string(), CType::Int(IntKind::Int)),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn build_try_list_lit_oom_body(
        &mut self,
        elem_ty: &MirType,
        count_id: &CExpr,
        res_c_ty: CType,
    ) -> Vec<CStmt> {
        let mut oom_body = Vec::new();
        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            let di = CExpr::Ident("di".to_string());
            oom_body.push(CStmt::VarDecl {
                name: "di".to_string(),
                ty: CType::Int(IntKind::Int),
                init: CInit::Expr(count_id.clone()),
            });
            oom_body.push(CStmt::While {
                cond: CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(di.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                },
                body: vec![
                    CStmt::Assign {
                        lhs: di.clone(),
                        rhs: CExpr::WrapArith {
                            op: CWrapOp::Sub,
                            kind: IntKind::Int,
                            lhs: Box::new(di.clone()),
                            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                        },
                    },
                    CStmt::Expr(CExpr::Call {
                        callee: elem_drop,
                        args: vec![CExpr::AddrOf(Box::new(CExpr::Index {
                            arr: Box::new(CExpr::Ident("items".to_string())),
                            index: Box::new(di),
                        }))],
                    }),
                ],
            });
        }
        oom_body.push(CStmt::Return(Some(alloc_err_expr(res_c_ty))));
        oom_body
    }
}

fn build_try_list_lit_body(
    elem_c: CType,
    elem_ptr_ty: CType,
    list_c_ty: CType,
    res_c_ty: CType,
    oom_body: Vec<CStmt>,
) -> Vec<CStmt> {
    let count_id = CExpr::Ident("count".to_string());
    let al_id = CExpr::Ident("al".to_string());
    let nd_id = CExpr::Ident("nd".to_string());
    let mut body = vec![
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(CExpr::Call {
                callee: "denim_rt_cur_alloc".to_string(),
                args: Vec::new(),
            }),
        },
        CStmt::VarDecl {
            name: "nd".to_string(),
            ty: elem_ptr_ty.clone(),
            init: CInit::Expr(CExpr::Ident("NULL".to_string())),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::LtEq,
                lhs: Box::new(CExpr::CastToSize(Box::new(count_id.clone()))),
                rhs: Box::new(CExpr::SizeDiv(
                    Box::new(CExpr::Ident("SIZE_MAX".to_string())),
                    Box::new(CExpr::SizeOf(elem_c.clone())),
                )),
            },
            then_body: vec![CStmt::Assign {
                lhs: nd_id.clone(),
                rhs: CExpr::Cast {
                    ty: elem_ptr_ty,
                    expr: Box::new(CExpr::Call {
                        callee: "denim_rt_a_alloc".to_string(),
                        args: vec![
                            al_id.clone(),
                            CExpr::SizeMul(
                                Box::new(CExpr::CastToSize(Box::new(count_id.clone()))),
                                Box::new(CExpr::SizeOf(elem_c)),
                            ),
                        ],
                    }),
                },
            }],
            else_body: Vec::new(),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(nd_id.clone()),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: oom_body,
            else_body: Vec::new(),
        },
    ];
    push_copy_items_loop(&mut body, &nd_id, &count_id);
    let out_list = CExpr::CompoundLit {
        ty: list_c_ty,
        init: Box::new(CInit::StructFields(vec![
            ("data".to_string(), CInit::Expr(nd_id)),
            ("len".to_string(), CInit::Expr(count_id.clone())),
            ("cap".to_string(), CInit::Expr(count_id)),
            ("alloc".to_string(), CInit::Expr(al_id)),
        ])),
    };
    body.push(CStmt::Return(Some(CExpr::CompoundLit {
        ty: res_c_ty,
        init: Box::new(CInit::StructFields(vec![
            (
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::I32)),
            ),
            (
                "data".to_string(),
                CInit::StructFields(vec![(
                    "ok".to_string(),
                    CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(out_list))]),
                )]),
            ),
        ])),
    })));
    body
}

fn push_copy_items_loop(body: &mut Vec<CStmt>, nd_id: &CExpr, count_id: &CExpr) {
    let i_id = CExpr::Ident("i".to_string());
    body.push(CStmt::VarDecl {
        name: "i".to_string(),
        ty: CType::Int(IntKind::Int),
        init: CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
    });
    body.push(CStmt::While {
        cond: CExpr::Cmp {
            op: CCmpOp::Lt,
            lhs: Box::new(i_id.clone()),
            rhs: Box::new(count_id.clone()),
        },
        body: vec![
            CStmt::Assign {
                lhs: CExpr::Index {
                    arr: Box::new(nd_id.clone()),
                    index: Box::new(i_id.clone()),
                },
                rhs: CExpr::Index {
                    arr: Box::new(CExpr::Ident("items".to_string())),
                    index: Box::new(i_id.clone()),
                },
            },
            CStmt::Assign {
                lhs: i_id.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(i_id),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
        ],
    });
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

fn push_list_shift_and_store(body: &mut Vec<CStmt>, data_f: &CExpr, len_f: &CExpr) {
    let k_id = CExpr::Ident("k".to_string());
    let idx_id = CExpr::Ident("idx".to_string());
    let k_minus_1 = CExpr::WrapArith {
        op: CWrapOp::Sub,
        kind: IntKind::Int,
        lhs: Box::new(k_id.clone()),
        rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
    };
    body.push(CStmt::VarDecl {
        name: "k".to_string(),
        ty: CType::Int(IntKind::Int),
        init: CInit::Expr(len_f.clone()),
    });
    body.push(CStmt::While {
        cond: CExpr::Cmp {
            op: CCmpOp::Gt,
            lhs: Box::new(k_id.clone()),
            rhs: Box::new(idx_id.clone()),
        },
        body: vec![
            CStmt::Assign {
                lhs: CExpr::Index {
                    arr: Box::new(data_f.clone()),
                    index: Box::new(k_id.clone()),
                },
                rhs: CExpr::Index {
                    arr: Box::new(data_f.clone()),
                    index: Box::new(k_minus_1.clone()),
                },
            },
            CStmt::Assign {
                lhs: k_id,
                rhs: k_minus_1,
            },
        ],
    });
    body.push(CStmt::Assign {
        lhs: CExpr::Index {
            arr: Box::new(data_f.clone()),
            index: Box::new(idx_id),
        },
        rhs: CExpr::Ident("val".to_string()),
    });
    body.push(CStmt::Assign {
        lhs: len_f.clone(),
        rhs: CExpr::WrapArith {
            op: CWrapOp::Add,
            kind: IntKind::Int,
            lhs: Box::new(len_f.clone()),
            rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
        },
    });
}

fn oom_trap_stmt() -> CStmt {
    CStmt::Expr(CExpr::Call {
        callee: "denim_rt_trap".to_string(),
        args: vec![
            CExpr::Ident("file".to_string()),
            CExpr::Ident("line".to_string()),
            CExpr::IntLit(0, IntKind::I32),
            CExpr::StringLit("out of memory".to_string()),
        ],
    })
}
