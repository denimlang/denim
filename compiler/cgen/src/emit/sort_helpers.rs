//! On-demand typed comparator trampolines and sequence sort/search wrappers.

use denim_mir::{EnumId, IndexContainer, MirFnParamType, MirType};
use denim_sema::{IntKind, ParamMode};

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, StdRuntimeHelper};

use super::{Emitter, alloc_err_expr, field_access_ptr};

impl Emitter<'_> {
    fn sort_container_mir_type(container: IndexContainer, elem_ty: &MirType) -> MirType {
        match container {
            IndexContainer::List => MirType::List {
                elem: Box::new(elem_ty.clone()),
            },
            IndexContainer::View => MirType::View {
                elem: Box::new(elem_ty.clone()),
            },
            IndexContainer::FixedArray(len) => MirType::Array {
                len,
                elem: Box::new(elem_ty.clone()),
            },
            IndexContainer::String => MirType::String,
        }
    }

    fn sort_container_tag(container: IndexContainer) -> String {
        match container {
            IndexContainer::List => "l".to_string(),
            IndexContainer::View => "v".to_string(),
            IndexContainer::FixedArray(n) => format!("a{n}"),
            IndexContainer::String => "s".to_string(),
        }
    }

    fn sort_less_fn_mir_type(elem_ty: &MirType) -> MirType {
        MirType::Fn {
            is_mut: false,
            params: vec![
                MirFnParamType {
                    mode: ParamMode::Read,
                    ty: elem_ty.clone(),
                },
                MirFnParamType {
                    mode: ParamMode::Read,
                    ty: elem_ty.clone(),
                },
            ],
            ret: Box::new(MirType::Bool),
        }
    }

    fn ensure_ord_lt_trampoline(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_ord_lt_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_string_h = true;
        let elem_c = self.lower_type(elem_ty);
        let va = CExpr::Ident("va".to_string());
        let vb = CExpr::Ident("vb".to_string());
        let cmp_expr = match elem_ty {
            MirType::Int(_) => CExpr::Cmp {
                op: CCmpOp::Lt,
                lhs: Box::new(va.clone()),
                rhs: Box::new(vb.clone()),
            },
            MirType::String => {
                let str_cmp = self.ensure_str_cmp_helper();
                CExpr::Cmp {
                    op: CCmpOp::Lt,
                    lhs: Box::new(CExpr::Call {
                        callee: str_cmp,
                        args: vec![va.clone(), vb.clone()],
                    }),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                }
            }
            other => unreachable!("non-Ordered type in default comparator: {other:?}"),
        };
        let body = vec![
            CStmt::Expr(CExpr::Call {
                callee: "memcpy".to_string(),
                args: vec![
                    CExpr::AddrOf(Box::new(va)),
                    CExpr::Ident("a".to_string()),
                    CExpr::SizeOf(elem_c.clone()),
                ],
            }),
            CStmt::Expr(CExpr::Call {
                callee: "memcpy".to_string(),
                args: vec![
                    CExpr::AddrOf(Box::new(vb)),
                    CExpr::Ident("b".to_string()),
                    CExpr::SizeOf(elem_c.clone()),
                ],
            }),
            CStmt::Return(Some(cmp_expr)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("ctx".to_string(), CType::VoidPtr),
                ("a".to_string(), CType::ConstPtr(Box::new(CType::Void))),
                ("b".to_string(), CType::ConstPtr(Box::new(CType::Void))),
            ],
            ret: CType::Bool,
            locals: vec![
                ("va".to_string(), elem_c.clone()),
                ("vb".to_string(), elem_c),
            ],
            unused_params: vec!["ctx".to_string()],
            body,
        });
        fn_name
    }

    fn ensure_fn_lt_trampoline(&mut self, elem_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_fn_lt_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_string_h = true;
        let elem_c = self.lower_type(elem_ty);
        let fn_mir = Self::sort_less_fn_mir_type(elem_ty);
        let fn_c = self.lower_type(&fn_mir);
        let va = CExpr::Ident("va".to_string());
        let vb = CExpr::Ident("vb".to_string());
        let f_ptr = CExpr::Ident("f".to_string());
        let body = vec![
            CStmt::VarDecl {
                name: "f".to_string(),
                ty: CType::ConstPtr(Box::new(fn_c.clone())),
                init: CInit::Expr(CExpr::Cast {
                    ty: CType::ConstPtr(Box::new(fn_c)),
                    expr: Box::new(CExpr::Ident("ctx".to_string())),
                }),
            },
            CStmt::Expr(CExpr::Call {
                callee: "memcpy".to_string(),
                args: vec![
                    CExpr::AddrOf(Box::new(va.clone())),
                    CExpr::Ident("a".to_string()),
                    CExpr::SizeOf(elem_c.clone()),
                ],
            }),
            CStmt::Expr(CExpr::Call {
                callee: "memcpy".to_string(),
                args: vec![
                    CExpr::AddrOf(Box::new(vb.clone())),
                    CExpr::Ident("b".to_string()),
                    CExpr::SizeOf(elem_c.clone()),
                ],
            }),
            CStmt::Return(Some(CExpr::CallIndirect {
                fn_expr: Box::new(field_access_ptr(f_ptr.clone(), "fn")),
                args: vec![field_access_ptr(f_ptr, "env"), va, vb],
            })),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("ctx".to_string(), CType::VoidPtr),
                ("a".to_string(), CType::ConstPtr(Box::new(CType::Void))),
                ("b".to_string(), CType::ConstPtr(Box::new(CType::Void))),
            ],
            ret: CType::Bool,
            locals: vec![
                ("va".to_string(), elem_c.clone()),
                ("vb".to_string(), elem_c),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_sort_helper(
        &mut self,
        elem_ty: &MirType,
        container: IndexContainer,
        stable: bool,
        has_less: bool,
    ) -> String {
        let kind_tag = match (stable, has_less) {
            (true, false) => "sort",
            (true, true) => "sort_by",
            (false, false) => "sort_u",
            (false, true) => "sort_u_by",
        };
        let ctag = Self::sort_container_tag(container);
        let fn_name = format!("denim_rt_{kind_tag}_{ctag}_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        self.needs_string_h = true;
        if stable {
            self.needs_alloc_fn = true;
            self.needs_free_fn = true;
            self.needs_trap = true;
            self.std_helpers.insert(StdRuntimeHelper::CurAlloc);
            self.std_helpers.insert(StdRuntimeHelper::SortStable);
        } else {
            self.std_helpers.insert(StdRuntimeHelper::SortUnstable);
        }
        let cont_mir = Self::sort_container_mir_type(container, elem_ty);
        let cont_c = self.lower_type(&cont_mir);
        let elem_c = self.lower_type(elem_ty);
        let (trampoline, ctx_expr) = if has_less {
            (
                self.ensure_fn_lt_trampoline(elem_ty),
                CExpr::AddrOf(Box::new(CExpr::Ident("less".to_string()))),
            )
        } else {
            (
                self.ensure_ord_lt_trampoline(elem_ty),
                CExpr::Ident("NULL".to_string()),
            )
        };
        let mut params = vec![("xs".to_string(), CType::Ptr(Box::new(cont_c)))];
        if has_less {
            let fn_c = self.lower_type(&Self::sort_less_fn_mir_type(elem_ty));
            params.push(("less".to_string(), fn_c));
        }
        if stable {
            params.push(("file".to_string(), CType::ConstCharPtr));
            params.push(("line".to_string(), CType::Int(IntKind::I32)));
        }
        let xs_id = CExpr::Ident("xs".to_string());
        let data_expr = field_access_ptr(xs_id.clone(), "data");
        let len_expr = field_access_ptr(xs_id, "len");
        let call_args = vec![
            data_expr,
            len_expr,
            CExpr::SizeOf(elem_c),
            CExpr::Ident(trampoline),
            ctx_expr,
        ];
        let body = if stable {
            vec![CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: "denim_rt_sort_stable".to_string(),
                    args: call_args,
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
            }]
        } else {
            vec![CStmt::Expr(CExpr::Call {
                callee: "denim_rt_sort_unstable".to_string(),
                args: call_args,
            })]
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: CType::Void,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_try_sort_helper(
        &mut self,
        elem_ty: &MirType,
        container: IndexContainer,
        has_less: bool,
        err_enum: EnumId,
    ) -> String {
        let kind_tag = if has_less { "try_sort_by" } else { "try_sort" };
        let ctag = Self::sort_container_tag(container);
        let fn_name = format!("denim_rt_{kind_tag}_{ctag}_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        self.needs_string_h = true;
        self.needs_alloc_fn = true;
        self.needs_free_fn = true;
        self.std_helpers.insert(StdRuntimeHelper::CurAlloc);
        self.std_helpers.insert(StdRuntimeHelper::SortStable);
        let cont_mir = Self::sort_container_mir_type(container, elem_ty);
        let cont_c = self.lower_type(&cont_mir);
        let elem_c = self.lower_type(elem_ty);
        let res_mir = MirType::Result {
            ok: Box::new(MirType::Void),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let res_c = self.lower_type(&res_mir);
        let (trampoline, ctx_expr) = if has_less {
            (
                self.ensure_fn_lt_trampoline(elem_ty),
                CExpr::AddrOf(Box::new(CExpr::Ident("less".to_string()))),
            )
        } else {
            (
                self.ensure_ord_lt_trampoline(elem_ty),
                CExpr::Ident("NULL".to_string()),
            )
        };
        let mut params = vec![("xs".to_string(), CType::Ptr(Box::new(cont_c)))];
        if has_less {
            let fn_c = self.lower_type(&Self::sort_less_fn_mir_type(elem_ty));
            params.push(("less".to_string(), fn_c));
        }
        let xs_id = CExpr::Ident("xs".to_string());
        let ok_expr = CExpr::CompoundLit {
            ty: res_c.clone(),
            init: Box::new(CInit::StructFields(vec![(
                "tag".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::U8)),
            )])),
        };
        let body = vec![
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: "denim_rt_sort_stable".to_string(),
                    args: vec![
                        field_access_ptr(xs_id.clone(), "data"),
                        field_access_ptr(xs_id, "len"),
                        CExpr::SizeOf(elem_c),
                        CExpr::Ident(trampoline),
                        ctx_expr,
                    ],
                })),
                then_body: vec![CStmt::Return(Some(alloc_err_expr(res_c.clone())))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(ok_expr)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params,
            ret: res_c,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    pub(super) fn ensure_lower_bound_helper(
        &mut self,
        elem_ty: &MirType,
        container: IndexContainer,
    ) -> String {
        let ctag = Self::sort_container_tag(container);
        let fn_name = format!("denim_rt_lb_{ctag}_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        self.needs_string_h = true;
        self.std_helpers.insert(StdRuntimeHelper::SeqSearch);
        let cont_mir = Self::sort_container_mir_type(container, elem_ty);
        let cont_c = self.lower_type(&cont_mir);
        let elem_c = self.lower_type(elem_ty);
        let (unused_params, body) = if matches!(container, IndexContainer::FixedArray(0)) {
            (
                vec!["xs".to_string(), "target".to_string()],
                vec![CStmt::Return(Some(CExpr::IntLit(0, IntKind::Int)))],
            )
        } else {
            let trampoline = self.ensure_ord_lt_trampoline(elem_ty);
            let xs_id = CExpr::Ident("xs".to_string());
            let (data_expr, len_expr) = match container {
                IndexContainer::FixedArray(n) => (
                    field_access_ptr(xs_id, "data"),
                    CExpr::IntLit(i128::try_from(n).unwrap_or(0), IntKind::Int),
                ),
                IndexContainer::List | IndexContainer::View | IndexContainer::String => (
                    field_access_ptr(xs_id.clone(), "data"),
                    field_access_ptr(xs_id, "len"),
                ),
            };
            (
                Vec::new(),
                vec![CStmt::Return(Some(CExpr::Call {
                    callee: "denim_rt_lower_bound".to_string(),
                    args: vec![
                        data_expr,
                        len_expr,
                        CExpr::SizeOf(elem_c.clone()),
                        CExpr::AddrOf(Box::new(CExpr::Ident("target".to_string()))),
                        CExpr::Ident(trampoline),
                        CExpr::Ident("NULL".to_string()),
                    ],
                }))],
            )
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::ConstPtr(Box::new(cont_c))),
                ("target".to_string(), elem_c),
            ],
            ret: CType::Int(IntKind::Int),
            locals: Vec::new(),
            unused_params,
            body,
        });
        fn_name
    }

    pub(super) fn ensure_binary_search_helper(
        &mut self,
        elem_ty: &MirType,
        container: IndexContainer,
    ) -> String {
        let ctag = Self::sort_container_tag(container);
        let fn_name = format!("denim_rt_bsearch_{ctag}_{}", self.type_mangle(elem_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.needs_stddef_h = true;
        self.needs_string_h = true;
        self.std_helpers.insert(StdRuntimeHelper::SeqSearch);
        let cont_mir = Self::sort_container_mir_type(container, elem_ty);
        let cont_c = self.lower_type(&cont_mir);
        let elem_c = self.lower_type(elem_ty);
        let opt_mir = MirType::Option(Box::new(MirType::Int(IntKind::Int)));
        let opt_c = self.lower_type(&opt_mir);
        let none_expr = self.emit_option_none_expr(&opt_mir);
        let (locals, unused_params, body) = if matches!(container, IndexContainer::FixedArray(0)) {
            (
                Vec::new(),
                vec!["xs".to_string(), "target".to_string()],
                vec![CStmt::Return(Some(none_expr))],
            )
        } else {
            let trampoline = self.ensure_ord_lt_trampoline(elem_ty);
            let xs_id = CExpr::Ident("xs".to_string());
            let (data_expr, len_expr) = match container {
                IndexContainer::FixedArray(n) => (
                    field_access_ptr(xs_id, "data"),
                    CExpr::IntLit(i128::try_from(n).unwrap_or(0), IntKind::Int),
                ),
                IndexContainer::List | IndexContainer::View | IndexContainer::String => (
                    field_access_ptr(xs_id.clone(), "data"),
                    field_access_ptr(xs_id, "len"),
                ),
            };
            let idx_id = CExpr::Ident("idx".to_string());
            let some_expr = self.emit_option_some_expr(&opt_mir, idx_id.clone());
            (
                vec![("idx".to_string(), CType::Int(IntKind::Int))],
                Vec::new(),
                vec![
                    CStmt::If {
                        cond: CExpr::Call {
                            callee: "denim_rt_binary_search".to_string(),
                            args: vec![
                                data_expr,
                                len_expr,
                                CExpr::SizeOf(elem_c.clone()),
                                CExpr::AddrOf(Box::new(CExpr::Ident("target".to_string()))),
                                CExpr::Ident(trampoline),
                                CExpr::Ident("NULL".to_string()),
                                CExpr::AddrOf(Box::new(idx_id)),
                            ],
                        },
                        then_body: vec![CStmt::Return(Some(some_expr))],
                        else_body: Vec::new(),
                    },
                    CStmt::Return(Some(none_expr)),
                ],
            )
        };
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("xs".to_string(), CType::ConstPtr(Box::new(cont_c))),
                ("target".to_string(), elem_c),
            ],
            ret: opt_c,
            locals,
            unused_params,
            body,
        });
        fn_name
    }
}
