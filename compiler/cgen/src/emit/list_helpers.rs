//! On-demand runtime helpers for dynamic list (`[..]T`) operations.

use crate::c_ast::CTree;
use crate::c_ast::child;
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let min_cap_id = CExpr::ident("min_cap", CType::Int(IntKind::Int));
        let cap_f = field_access_ptr(xs_id.clone(), "cap", &mut self.tree);
        let data_f = field_access_ptr(xs_id.clone(), "data", &mut self.tree);
        let alloc_f = field_access_ptr(xs_id, "alloc", &mut self.tree);
        let elem_ptr_ty = CType::Ptr(child(elem_c.clone(), &mut self.tree));
        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::LtEq,
                    child(min_cap_id.clone(), &mut self.tree),
                    child(cap_f.clone(), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(true)))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(
                        CExpr::cast_to_size(child(min_cap_id.clone(), &mut self.tree)),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::size_div(
                            child(CExpr::ident("SIZE_MAX", CType::Size), &mut self.tree),
                            child(CExpr::size_of(elem_c.clone()), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
                else_body: Vec::new(),
            },
            CStmt::VarDecl {
                name: "nd".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(CExpr::call(
                    "denim_rt_a_realloc".to_string(),
                    vec![
                        alloc_f,
                        data_f.clone(),
                        CExpr::size_mul(
                            child(
                                CExpr::cast_to_size(child(cap_f.clone(), &mut self.tree)),
                                &mut self.tree,
                            ),
                            child(CExpr::size_of(elem_c.clone()), &mut self.tree),
                        ),
                        CExpr::size_mul(
                            child(
                                CExpr::cast_to_size(child(min_cap_id.clone(), &mut self.tree)),
                                &mut self.tree,
                            ),
                            child(CExpr::size_of(elem_c), &mut self.tree),
                        ),
                    ],
                    CType::VoidPtr,
                )),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(CExpr::ident("nd", CType::VoidPtr), &mut self.tree),
                    child(CExpr::null(), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: data_f,
                rhs: CExpr::cast(
                    elem_ptr_ty,
                    child(CExpr::ident("nd", CType::VoidPtr), &mut self.tree),
                ),
            },
            CStmt::Assign {
                lhs: cap_f,
                rhs: min_cap_id,
            },
            CStmt::Return(Some(CExpr::boolean(true))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("min_cap".to_string(), CType::Int(IntKind::Int)),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let len_f = field_access_ptr(xs_id.clone(), "len", &mut self.tree);
        let cap_f = field_access_ptr(xs_id.clone(), "cap", &mut self.tree);
        let data_f = field_access_ptr(xs_id.clone(), "data", &mut self.tree);
        let oom_body = vec![CStmt::Expr(CExpr::call(
            "denim_rt_trap".to_string(),
            vec![
                CExpr::ident("file", CType::ConstCharPtr),
                CExpr::ident("line", CType::Int(IntKind::I32)),
                CExpr::int(0, IntKind::I32),
                CExpr::string("out of memory".to_string()),
            ],
            CType::Void,
        ))];
        let grow_body =
            build_list_grow_on_full(grow_fn, xs_id, cap_f.clone(), oom_body, &mut self.tree);

        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(len_f.clone(), &mut self.tree),
                    child(cap_f, &mut self.tree),
                ),
                then_body: grow_body,
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: CExpr::index(
                    child(data_f, &mut self.tree),
                    child(len_f.clone(), &mut self.tree),
                    &self.tree,
                ),
                rhs: CExpr::ident("val", elem_c.clone()),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Add,
                    IntKind::Int,
                    child(len_f, &mut self.tree),
                    child(CExpr::int(1, IntKind::Int), &mut self.tree),
                ),
            },
        ];

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("val".to_string(), elem_c),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let len_f = field_access_ptr(xs_id.clone(), "len", &mut self.tree);
        let cap_f = field_access_ptr(xs_id.clone(), "cap", &mut self.tree);
        let data_f = field_access_ptr(xs_id.clone(), "data", &mut self.tree);

        let mut oom_body = Vec::new();
        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            oom_body.push(CStmt::Expr(CExpr::call_in(
                elem_drop,
                vec![CExpr::addr_of(
                    child(CExpr::ident("val", elem_c.clone()), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        oom_body.push(CStmt::Return(Some(alloc_err_expr(
            res_c_ty.clone(),
            &mut self.tree,
        ))));
        let grow_body =
            build_list_grow_on_full(grow_fn, xs_id, cap_f.clone(), oom_body, &mut self.tree);

        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(len_f.clone(), &mut self.tree),
                    child(cap_f, &mut self.tree),
                ),
                then_body: grow_body,
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: CExpr::index(
                    child(data_f, &mut self.tree),
                    child(len_f.clone(), &mut self.tree),
                    &self.tree,
                ),
                rhs: CExpr::ident("val", elem_c.clone()),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Add,
                    IntKind::Int,
                    child(len_f, &mut self.tree),
                    child(CExpr::int(1, IntKind::Int), &mut self.tree),
                ),
            },
            CStmt::Return(Some(CExpr::compound(
                res_c_ty.clone(),
                child(
                    CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::converted(
                            CExpr::int(0, IntKind::I32),
                            CType::Int(IntKind::U8),
                            &mut self.tree,
                        )),
                    )]),
                    &mut self.tree,
                ),
            ))),
        ];

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("val".to_string(), elem_c),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let len_f = field_access_ptr(xs_id.clone(), "len", &mut self.tree);
        let cap_f = field_access_ptr(xs_id.clone(), "cap", &mut self.tree);
        let data_f = field_access_ptr(xs_id.clone(), "data", &mut self.tree);
        let oom_body = vec![CStmt::Expr(CExpr::call(
            "denim_rt_trap".to_string(),
            vec![
                CExpr::ident("file", CType::ConstCharPtr),
                CExpr::ident("line", CType::Int(IntKind::I32)),
                CExpr::int(0, IntKind::I32),
                CExpr::string("out of memory".to_string()),
            ],
            CType::Void,
        ))];
        let grow_body =
            build_list_grow_on_full(grow_fn, xs_id, cap_f.clone(), oom_body, &mut self.tree);
        let mut body = vec![CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(len_f.clone(), &mut self.tree),
                child(cap_f, &mut self.tree),
            ),
            then_body: grow_body,
            else_body: Vec::new(),
        }];
        push_list_shift_and_store(&mut body, &data_f, &len_f, &mut self.tree);
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("idx".to_string(), CType::Int(IntKind::Int)),
                ("val".to_string(), elem_c),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let len_f = field_access_ptr(xs_id.clone(), "len", &mut self.tree);
        let cap_f = field_access_ptr(xs_id.clone(), "cap", &mut self.tree);
        let data_f = field_access_ptr(xs_id.clone(), "data", &mut self.tree);
        let mut oom_body = Vec::new();
        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            oom_body.push(CStmt::Expr(CExpr::call_in(
                elem_drop,
                vec![CExpr::addr_of(
                    child(CExpr::ident("val", elem_c.clone()), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        oom_body.push(CStmt::Return(Some(alloc_err_expr(
            res_c_ty.clone(),
            &mut self.tree,
        ))));
        let grow_body =
            build_list_grow_on_full(grow_fn, xs_id, cap_f.clone(), oom_body, &mut self.tree);
        let mut body = vec![CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(len_f.clone(), &mut self.tree),
                child(cap_f, &mut self.tree),
            ),
            then_body: grow_body,
            else_body: Vec::new(),
        }];
        push_list_shift_and_store(&mut body, &data_f, &len_f, &mut self.tree);
        body.push(CStmt::Return(Some(CExpr::compound(
            res_c_ty.clone(),
            child(
                CInit::StructFields(vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::converted(
                        CExpr::int(0, IntKind::I32),
                        CType::Int(IntKind::U8),
                        &mut self.tree,
                    )),
                )]),
                &mut self.tree,
            ),
        ))));
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("idx".to_string(), CType::Int(IntKind::Int)),
                ("val".to_string(), elem_c),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let len_f = field_access_ptr(xs_id.clone(), "len", &mut self.tree);
        let data_f = field_access_ptr(xs_id, "data", &mut self.tree);
        let slot = CExpr::index(
            child(data_f, &mut self.tree),
            child(len_f.clone(), &mut self.tree),
            &self.tree,
        );

        let none_expr = self.emit_option_none_expr(&opt_mir_ty);
        let some_expr = self.emit_option_some_expr(&opt_mir_ty, CExpr::ident("v", elem_c.clone()));
        let mut body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(len_f.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::Int), &mut self.tree),
                ),
                then_body: vec![CStmt::Return(Some(none_expr))],
                else_body: Vec::new(),
            },
            CStmt::Assign {
                lhs: len_f.clone(),
                rhs: CExpr::wrap_arith(
                    CWrapOp::Sub,
                    IntKind::Int,
                    child(len_f, &mut self.tree),
                    child(CExpr::int(1, IntKind::Int), &mut self.tree),
                ),
            },
            CStmt::VarDecl {
                name: "v".to_string(),
                ty: elem_c.clone(),
                init: CInit::Expr(slot.clone()),
            },
        ];
        if self.mir.needs_drop(elem_ty) {
            if elem_c.uses_null_zero_init() {
                self.needs_stddef_h = true;
            }
            body.push(CStmt::Assign {
                lhs: slot,
                rhs: zero_expr_for_type(&elem_c, &mut self.tree),
            });
        }
        body.push(CStmt::Return(Some(some_expr)));

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("xs".to_string(), xs_ty.clone())],
            ret: opt_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let len_f = field_access_ptr(xs_id.clone(), "len", &mut self.tree);
        let data_f = field_access_ptr(xs_id, "data", &mut self.tree);
        let body = if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            vec![CStmt::While {
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(len_f.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::Int), &mut self.tree),
                ),
                body: vec![
                    CStmt::Assign {
                        lhs: len_f.clone(),
                        rhs: CExpr::wrap_arith(
                            CWrapOp::Sub,
                            IntKind::Int,
                            child(len_f.clone(), &mut self.tree),
                            child(CExpr::int(1, IntKind::Int), &mut self.tree),
                        ),
                    },
                    CStmt::Expr(CExpr::call_in(
                        elem_drop,
                        vec![CExpr::addr_of(
                            child(
                                CExpr::index(
                                    child(data_f, &mut self.tree),
                                    child(len_f, &mut self.tree),
                                    &self.tree,
                                ),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        )],
                        &self.tree,
                    )),
                ],
            }]
        } else {
            vec![CStmt::Assign {
                lhs: len_f,
                rhs: CExpr::int(0, IntKind::Int),
            }]
        };
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("xs".to_string(), xs_ty.clone())],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let xs_id = CExpr::ident("xs", xs_ty.clone());
        let len_f = field_access_ptr(xs_id.clone(), "len", &mut self.tree);
        let data_f = field_access_ptr(xs_id, "data", &mut self.tree);
        let new_len_id = CExpr::ident("new_len", CType::Int(IntKind::Int));

        let mut body = vec![CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Lt,
                child(new_len_id.clone(), &mut self.tree),
                child(CExpr::int(0, IntKind::Int), &mut self.tree),
            ),
            then_body: vec![CStmt::Expr(CExpr::call(
                "denim_rt_trap".to_string(),
                vec![
                    CExpr::ident("file", CType::ConstCharPtr),
                    CExpr::ident("line", CType::Int(IntKind::I32)),
                    CExpr::int(0, IntKind::I32),
                    CExpr::string("list truncate length cannot be negative".to_string()),
                ],
                CType::Void,
            ))],
            else_body: Vec::new(),
        }];

        if self.mir.needs_drop(elem_ty) {
            let elem_drop = self.ensure_drop_helper(elem_ty);
            body.push(CStmt::While {
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(len_f.clone(), &mut self.tree),
                    child(new_len_id, &mut self.tree),
                ),
                body: vec![
                    CStmt::Assign {
                        lhs: len_f.clone(),
                        rhs: CExpr::wrap_arith(
                            CWrapOp::Sub,
                            IntKind::Int,
                            child(len_f.clone(), &mut self.tree),
                            child(CExpr::int(1, IntKind::Int), &mut self.tree),
                        ),
                    },
                    CStmt::Expr(CExpr::call_in(
                        elem_drop,
                        vec![CExpr::addr_of(
                            child(
                                CExpr::index(
                                    child(data_f, &mut self.tree),
                                    child(len_f, &mut self.tree),
                                    &self.tree,
                                ),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        )],
                        &self.tree,
                    )),
                ],
            });
        } else {
            body.push(CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Lt,
                    child(new_len_id.clone(), &mut self.tree),
                    child(len_f.clone(), &mut self.tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: len_f,
                    rhs: new_len_id,
                }],
                else_body: Vec::new(),
            });
        }

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("new_len".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let cap_id = CExpr::ident("cap", CType::Int(IntKind::Int));
        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Lt,
                    child(cap_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::Int), &mut self.tree),
                ),
                then_body: vec![CStmt::Expr(CExpr::call(
                    "denim_rt_trap".to_string(),
                    vec![
                        CExpr::ident("file", CType::ConstCharPtr),
                        CExpr::ident("line", CType::Int(IntKind::I32)),
                        CExpr::int(0, IntKind::I32),
                        CExpr::string("list capacity cannot be negative".to_string()),
                    ],
                    CType::Void,
                ))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::not(child(
                    CExpr::call_in(
                        grow_fn,
                        vec![CExpr::ident("xs", xs_ty.clone()), cap_id],
                        &self.tree,
                    ),
                    &mut self.tree,
                )),
                then_body: vec![CStmt::Expr(CExpr::call(
                    "denim_rt_trap".to_string(),
                    vec![
                        CExpr::ident("file", CType::ConstCharPtr),
                        CExpr::ident("line", CType::Int(IntKind::I32)),
                        CExpr::int(0, IntKind::I32),
                        CExpr::string("out of memory".to_string()),
                    ],
                    CType::Void,
                ))],
                else_body: Vec::new(),
            },
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("cap".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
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
        let xs_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let cap_id = CExpr::ident("cap", CType::Int(IntKind::Int));
        let body = vec![
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Lt,
                    child(cap_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::Int), &mut self.tree),
                ),
                then_body: vec![CStmt::Expr(CExpr::call(
                    "denim_rt_trap".to_string(),
                    vec![
                        CExpr::ident("file", CType::ConstCharPtr),
                        CExpr::ident("line", CType::Int(IntKind::I32)),
                        CExpr::int(0, IntKind::I32),
                        CExpr::string("list capacity cannot be negative".to_string()),
                    ],
                    CType::Void,
                ))],
                else_body: Vec::new(),
            },
            CStmt::If {
                cond: CExpr::not(child(
                    CExpr::call_in(
                        grow_fn,
                        vec![CExpr::ident("xs", xs_ty.clone()), cap_id],
                        &self.tree,
                    ),
                    &mut self.tree,
                )),
                then_body: vec![CStmt::Return(Some(alloc_err_expr(
                    res_c_ty.clone(),
                    &mut self.tree,
                )))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::compound(
                res_c_ty.clone(),
                child(
                    CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::converted(
                            CExpr::int(0, IntKind::I32),
                            CType::Int(IntKind::U8),
                            &mut self.tree,
                        )),
                    )]),
                    &mut self.tree,
                ),
            ))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), xs_ty.clone()),
                ("cap".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: res_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    /// Emits `List<E> denim_rt_list_alloc_<E>(intptr_t count, const char *file, int32_t line)`:
    /// single allocation of exact capacity `count` with `len = cap = count`; traps on OOM.
    /// Callers write elements directly into `list.data[i]` with no intermediate stack array.
    pub(super) fn ensure_list_alloc_helper(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_list_alloc_{}", self.type_mangle(elem_ty));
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
        let elem_ptr_ty = CType::Ptr(child(elem_c.clone(), &mut self.tree));
        let count_id = CExpr::ident("count", CType::Int(IntKind::Int));
        let al_id = CExpr::ident("al", CType::VoidPtr);
        let nd_id = CExpr::ident("nd", elem_ptr_ty.clone());
        let oom_trap = oom_trap_stmt();
        let body = vec![
            CStmt::VarDecl {
                name: "al".to_string(),
                ty: CType::VoidPtr,
                init: CInit::Expr(CExpr::call(
                    "denim_rt_cur_alloc".to_string(),
                    Vec::new(),
                    CType::VoidPtr,
                )),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Gt,
                    child(
                        CExpr::cast_to_size(child(count_id.clone(), &mut self.tree)),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::size_div(
                            child(CExpr::ident("SIZE_MAX", CType::Size), &mut self.tree),
                            child(CExpr::size_of(elem_c.clone()), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: vec![oom_trap.clone()],
                else_body: Vec::new(),
            },
            CStmt::VarDecl {
                name: "nd".to_string(),
                ty: elem_ptr_ty.clone(),
                init: CInit::Expr(CExpr::cast(
                    elem_ptr_ty,
                    child(
                        CExpr::call(
                            "denim_rt_a_alloc".to_string(),
                            vec![
                                al_id.clone(),
                                CExpr::size_mul(
                                    child(
                                        CExpr::cast_to_size(child(
                                            count_id.clone(),
                                            &mut self.tree,
                                        )),
                                        &mut self.tree,
                                    ),
                                    child(CExpr::size_of(elem_c), &mut self.tree),
                                ),
                            ],
                            CType::VoidPtr,
                        ),
                        &mut self.tree,
                    ),
                )),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(nd_id.clone(), &mut self.tree),
                    child(CExpr::null(), &mut self.tree),
                ),
                then_body: vec![oom_trap],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::compound(
                list_c_ty.clone(),
                child(
                    CInit::StructFields(vec![
                        ("data".to_string(), CInit::Expr(nd_id)),
                        ("len".to_string(), CInit::Expr(count_id.clone())),
                        ("cap".to_string(), CInit::Expr(count_id)),
                        ("alloc".to_string(), CInit::Expr(al_id)),
                    ]),
                    &mut self.tree,
                ),
            ))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("count".to_string(), CType::Int(IntKind::Int)),
                ("file".to_string(), CType::ConstCharPtr),
                ("line".to_string(), CType::Int(IntKind::I32)),
            ],
            ret: list_c_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }
}

fn build_list_grow_on_full(
    grow_fn: String,
    xs_id: CExpr,
    cap_f: CExpr,
    oom_body: Vec<CStmt>,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let new_cap_id = CExpr::ident("new_cap", CType::Int(IntKind::Int));
    vec![
        CStmt::VarDecl {
            name: "new_cap".to_string(),
            ty: CType::Int(IntKind::Int),
            init: CInit::Expr(CExpr::int(4, IntKind::Int)),
        },
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Gt,
                child(cap_f.clone(), tree),
                child(CExpr::int(0, IntKind::Int), tree),
            ),
            then_body: vec![
                CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Gt,
                        child(cap_f.clone(), tree),
                        child(
                            CExpr::div_rem(
                                CDivOp::Div,
                                IntKind::Int,
                                child(CExpr::ident("INTPTR_MAX", CType::Int(IntKind::Int)), tree),
                                child(CExpr::int(2, IntKind::Int), tree),
                            ),
                            tree,
                        ),
                    ),
                    then_body: oom_body.clone(),
                    else_body: Vec::new(),
                },
                CStmt::Assign {
                    lhs: new_cap_id.clone(),
                    rhs: CExpr::wrap_arith(
                        CWrapOp::Mul,
                        IntKind::Int,
                        child(cap_f, tree),
                        child(CExpr::int(2, IntKind::Int), tree),
                    ),
                },
            ],
            else_body: Vec::new(),
        },
        CStmt::If {
            cond: CExpr::not(child(
                CExpr::call_in(grow_fn, vec![xs_id, new_cap_id], tree),
                tree,
            )),
            then_body: oom_body,
            else_body: Vec::new(),
        },
    ]
}

fn push_list_shift_and_store(
    body: &mut Vec<CStmt>,
    data_f: &CExpr,
    len_f: &CExpr,
    tree: &mut CTree,
) {
    let k_id = CExpr::ident("k", CType::Int(IntKind::Int));
    let idx_id = CExpr::ident("idx", CType::Int(IntKind::Int));
    let k_minus_1 = CExpr::wrap_arith(
        CWrapOp::Sub,
        IntKind::Int,
        child(k_id.clone(), tree),
        child(CExpr::int(1, IntKind::Int), tree),
    );
    body.push(CStmt::VarDecl {
        name: "k".to_string(),
        ty: CType::Int(IntKind::Int),
        init: CInit::Expr(len_f.clone()),
    });
    body.push(CStmt::While {
        cond: CExpr::cmp(
            CCmpOp::Gt,
            child(k_id.clone(), tree),
            child(idx_id.clone(), tree),
        ),
        body: vec![
            CStmt::Assign {
                lhs: CExpr::index(child(data_f.clone(), tree), child(k_id.clone(), tree), tree),
                rhs: CExpr::index(
                    child(data_f.clone(), tree),
                    child(k_minus_1.clone(), tree),
                    tree,
                ),
            },
            CStmt::Assign {
                lhs: k_id,
                rhs: k_minus_1,
            },
        ],
    });
    body.push(CStmt::Assign {
        lhs: CExpr::index(child(data_f.clone(), tree), child(idx_id, tree), tree),
        rhs: CExpr::ident(
            "val",
            tree.pointee(&data_f.ty)
                .unwrap_or_else(|| panic!("`data` is not a pointer")),
        ),
    });
    body.push(CStmt::Assign {
        lhs: len_f.clone(),
        rhs: CExpr::wrap_arith(
            CWrapOp::Add,
            IntKind::Int,
            child(len_f.clone(), tree),
            child(CExpr::int(1, IntKind::Int), tree),
        ),
    });
}

fn oom_trap_stmt() -> CStmt {
    CStmt::Expr(CExpr::call(
        "denim_rt_trap".to_string(),
        vec![
            CExpr::ident("file", CType::ConstCharPtr),
            CExpr::ident("line", CType::Int(IntKind::I32)),
            CExpr::int(0, IntKind::I32),
            CExpr::string("out of memory".to_string()),
        ],
        CType::Void,
    ))
}
