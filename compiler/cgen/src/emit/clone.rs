//! On-demand deep-clone and fallible try-clone runtime helpers.

use crate::c_ast::CTree;
use crate::c_ast::child;
use denim_mir::MirType;
use denim_sema::{IntKind, StructId};

use crate::c_ast::{CCmpOp, CExpr, CFn, CInit, CStmt, CType, CWrapOp};

use super::types::OptionLayout;
use super::{Emitter, field_access, field_access_ptr, zero_expr_for_type};

impl Emitter<'_> {
    pub(super) fn ensure_try_clone_val_helper(&mut self, ty: &MirType) -> String {
        let fn_name = format!("denim_rt_try_clone_val_{}", self.type_mangle(ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.tree.declare_return(&fn_name, CType::Bool);
        let c_ty = self.lower_type(ty);
        let out_ty = CType::Ptr(child(c_ty.clone(), &mut self.tree));
        let src_id = CExpr::ident("src", c_ty.clone());
        let out_id = CExpr::ident("out", out_ty.clone());
        let mut body = Vec::new();
        let custom = self.custom_clone_fns_of(ty);

        if custom.0.is_some() || custom.1.is_some() {
            self.build_try_clone_custom_body(custom.0, custom.1, src_id, out_id, &mut body);
        } else if (self.mir.is_copy_type(ty) && !self.mir.has_custom_clone(ty))
            || matches!(ty, MirType::Atomic { .. })
        {
            body.push(CStmt::Assign {
                lhs: CExpr::deref(child(out_id, &mut self.tree), &self.tree),
                rhs: src_id,
            });
            body.push(CStmt::Return(Some(CExpr::boolean(true))));
        } else {
            self.build_try_clone_non_copy_body(ty, &c_ty, src_id, out_id, &mut body);
        }

        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("src".to_string(), c_ty.clone()),
                ("alloc".to_string(), CType::VoidPtr),
                ("out".to_string(), out_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: vec!["alloc".to_string()],
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    /// Emits `bool denim_rt_try_clone_view_to_list_<E>(View<E> src, void *alloc, List<E> *out)`
    /// (`view.clone()`, `try_clone()`, `clone_in(alloc)` return `[..]T`).
    pub(super) fn ensure_try_clone_view_to_list_helper(&mut self, elem: &MirType) -> String {
        let fn_name = format!("denim_rt_try_clone_view_to_list_{}", self.type_mangle(elem));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.tree.declare_return(&fn_name, CType::Bool);
        let view_ty = MirType::View {
            elem: Box::new(elem.clone()),
        };
        let list_ty = MirType::List {
            elem: Box::new(elem.clone()),
        };
        let view_c_ty = self.lower_type(&view_ty);
        let list_c_ty = self.lower_type(&list_ty);
        let out_ty = CType::Ptr(child(list_c_ty.clone(), &mut self.tree));
        let src_id = CExpr::ident("src", view_c_ty.clone());
        let out_id = CExpr::ident("out", out_ty.clone());
        let mut body = Vec::new();
        self.build_try_clone_list_body(elem, &list_c_ty, src_id, out_id, &mut body);
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![
                ("src".to_string(), view_c_ty.clone()),
                ("alloc".to_string(), CType::VoidPtr),
                ("out".to_string(), out_ty.clone()),
            ],
            ret: CType::Bool,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn build_try_clone_non_copy_body(
        &mut self,
        ty: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        match ty {
            MirType::String => {
                self.needs_alloc_fn = true;
                self.needs_stddef_h = true;
                self.ensure_str_type();
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::StrClone);
                body.push(CStmt::Return(Some(CExpr::call(
                    "denim_rt_str_try_clone_in".to_string(),
                    vec![src_id, CExpr::ident("alloc", CType::VoidPtr), out_id],
                    CType::Bool,
                ))));
            }
            MirType::Ref { inner } => {
                self.build_try_clone_ref_body(inner, src_id, out_id, body);
            }
            MirType::Weak { inner } => {
                let w_clone = self.ensure_weak_inc_helper(inner);
                body.push(CStmt::Assign {
                    lhs: CExpr::deref(child(out_id, &mut self.tree), &self.tree),
                    rhs: CExpr::call_in(w_clone, vec![src_id], &self.tree),
                });
                body.push(CStmt::Return(Some(CExpr::boolean(true))));
            }
            MirType::List { elem } => {
                self.build_try_clone_list_body(elem, c_ty, src_id, out_id, body);
            }
            MirType::Fn { .. } => self.build_try_clone_fn_body(&src_id, &out_id, body),
            MirType::Lock { inner } => {
                let inner_clone = self.ensure_try_clone_val_helper(inner);
                body.push(CStmt::Return(Some(CExpr::call_in(
                    inner_clone,
                    vec![
                        field_access(src_id, "val", &mut self.tree),
                        CExpr::ident("alloc", CType::VoidPtr),
                        CExpr::addr_of(
                            child(
                                field_access_ptr(out_id, "val", &mut self.tree),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                    ],
                    &self.tree,
                ))));
            }
            MirType::Struct(sid) => {
                self.build_try_clone_struct_body(*sid, c_ty, src_id, out_id, body);
            }
            MirType::Option(inner) => {
                self.build_try_clone_option_body(inner, c_ty, src_id, out_id, body);
            }
            MirType::Result { ok, err } => {
                self.build_try_clone_result_body(ok, err, c_ty, src_id, out_id, body);
            }
            MirType::Enum(eid) => {
                self.build_try_clone_enum_body(*eid, c_ty, src_id, out_id, body);
            }
            MirType::Array { len, elem } => {
                self.build_try_clone_array_body(*len, elem, c_ty, src_id, out_id, body);
            }
            _ => {
                body.push(CStmt::Assign {
                    lhs: CExpr::deref(child(out_id, &mut self.tree), &self.tree),
                    rhs: src_id,
                });
                body.push(CStmt::Return(Some(CExpr::boolean(true))));
            }
        }
    }

    fn build_try_clone_ref_body(
        &mut self,
        inner: &MirType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        self.needs_alloc_fn = true;
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let rc_clone = self.ensure_ref_clone_helper(inner);
        let rc_name = self.ensure_rc_block(inner);
        let rc_ty = CType::Named(rc_name);
        let rc_ptr_ty = CType::Ptr(child(rc_ty.clone(), &mut self.tree));
        let alloc_id = CExpr::ident("alloc", CType::VoidPtr);
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(alloc_id.clone(), &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body: vec![
                CStmt::Assign {
                    lhs: CExpr::deref(child(out_id.clone(), &mut self.tree), &self.tree),
                    rhs: CExpr::call_in(rc_clone, vec![src_id.clone()], &self.tree),
                },
                CStmt::Return(Some(CExpr::boolean(true))),
            ],
            else_body: Vec::new(),
        });
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(src_id.clone(), &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body: vec![
                CStmt::Assign {
                    lhs: CExpr::deref(child(out_id.clone(), &mut self.tree), &self.tree),
                    rhs: CExpr::null(),
                },
                CStmt::Return(Some(CExpr::boolean(true))),
            ],
            else_body: Vec::new(),
        });
        let rc_id = CExpr::ident("rc", rc_ptr_ty.clone());
        body.push(CStmt::VarDecl {
            name: "rc".to_string(),
            ty: rc_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(
                rc_ptr_ty.clone(),
                child(
                    CExpr::call(
                        "denim_rt_a_alloc".to_string(),
                        vec![alloc_id.clone(), CExpr::size_of(rc_ty.clone())],
                        CType::VoidPtr,
                    ),
                    &mut self.tree,
                ),
            )),
        });
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(rc_id.clone(), &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
            else_body: Vec::new(),
        });
        let inner_clone = self.ensure_try_clone_val_helper(inner);
        body.push(CStmt::If {
            cond: CExpr::not(child(
                CExpr::call_in(
                    inner_clone,
                    vec![
                        field_access_ptr(src_id, "val", &mut self.tree),
                        alloc_id.clone(),
                        CExpr::addr_of(
                            child(
                                field_access_ptr(rc_id.clone(), "val", &mut self.tree),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                    ],
                    &self.tree,
                ),
                &mut self.tree,
            )),
            then_body: vec![
                CStmt::Expr(CExpr::call(
                    "denim_rt_a_free".to_string(),
                    vec![alloc_id.clone(), rc_id.clone(), CExpr::size_of(rc_ty)],
                    CType::Void,
                )),
                CStmt::Return(Some(CExpr::boolean(false))),
            ],
            else_body: Vec::new(),
        });
        body.push(CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "strong", &mut self.tree),
            rhs: CExpr::int(1, IntKind::I64),
        });
        body.push(CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "weak", &mut self.tree),
            rhs: CExpr::int(1, IntKind::I64),
        });
        body.push(CStmt::Assign {
            lhs: field_access_ptr(rc_id.clone(), "alloc", &mut self.tree),
            rhs: alloc_id,
        });
        body.push(CStmt::Assign {
            lhs: CExpr::deref(child(out_id, &mut self.tree), &self.tree),
            rhs: rc_id,
        });
        body.push(CStmt::Return(Some(CExpr::boolean(true))));
    }

    fn build_try_clone_list_body(
        &mut self,
        elem: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        self.needs_alloc_fn = true;
        if !self.mir.is_copy_type(elem) || self.mir.has_custom_clone(elem) {
            self.needs_free_fn = true;
        }
        self.needs_stddef_h = true;
        let elem_c = self.lower_type(elem);
        let src_len = field_access(src_id.clone(), "len", &mut self.tree);
        let src_data = field_access(src_id, "data", &mut self.tree);
        body.push(build_resolve_alloc_decl(&mut self.tree));
        let al_id = CExpr::ident("al", CType::VoidPtr);
        // if (src.len == 0) { *out = {NULL, 0, 0, al}; return true; }
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(src_len.clone(), &mut self.tree),
                child(CExpr::int(0, IntKind::Int), &mut self.tree),
            ),
            then_body: vec![
                CStmt::Assign {
                    lhs: CExpr::deref(child(out_id.clone(), &mut self.tree), &self.tree),
                    rhs: zero_expr_for_type(c_ty, &mut self.tree),
                },
                CStmt::Assign {
                    lhs: field_access_ptr(out_id.clone(), "alloc", &mut self.tree),
                    rhs: al_id.clone(),
                },
                CStmt::Return(Some(CExpr::boolean(true))),
            ],
            else_body: Vec::new(),
        });
        // Overflow check: if ((size_t)src.len > SIZE_MAX / sizeof(E)) return false;
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Gt,
                child(
                    CExpr::cast_to_size(child(src_len.clone(), &mut self.tree)),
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
        });
        let elem_ptr_ty = CType::Ptr(child(elem_c.clone(), &mut self.tree));
        let alloc_bytes = CExpr::size_mul(
            child(
                CExpr::cast_to_size(child(src_len.clone(), &mut self.tree)),
                &mut self.tree,
            ),
            child(CExpr::size_of(elem_c), &mut self.tree),
        );
        body.push(CStmt::VarDecl {
            name: "nd".to_string(),
            ty: elem_ptr_ty.clone(),
            init: CInit::Expr(CExpr::cast(
                elem_ptr_ty.clone(),
                child(
                    CExpr::call(
                        "denim_rt_a_alloc".to_string(),
                        vec![al_id.clone(), alloc_bytes.clone()],
                        CType::VoidPtr,
                    ),
                    &mut self.tree,
                ),
            )),
        });
        let nd_id = CExpr::ident("nd", elem_ptr_ty.clone());
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(nd_id.clone(), &mut self.tree),
                child(CExpr::null(), &mut self.tree),
            ),
            then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
            else_body: Vec::new(),
        });
        body.push(CStmt::VarDecl {
            name: "i".to_string(),
            ty: CType::Int(IntKind::Int),
            init: CInit::Expr(CExpr::int(0, IntKind::Int)),
        });
        let i_id = CExpr::ident("i", CType::Int(IntKind::Int));
        let loop_body = self.build_try_clone_list_loop_body(
            elem,
            src_data,
            &nd_id,
            &i_id,
            &al_id,
            &alloc_bytes,
        );
        body.push(CStmt::While {
            cond: CExpr::cmp(
                CCmpOp::Lt,
                child(i_id, &mut self.tree),
                child(src_len.clone(), &mut self.tree),
            ),
            body: loop_body,
        });
        push_cloned_list_writeback(body, out_id, nd_id, src_len, al_id, &mut self.tree);
    }

    fn build_try_clone_list_loop_body(
        &mut self,
        elem: &MirType,
        src_data: CExpr,
        nd_id: &CExpr,
        i_id: &CExpr,
        al_id: &CExpr,
        alloc_bytes: &CExpr,
    ) -> Vec<CStmt> {
        let mut loop_body = Vec::new();
        if self.mir.is_copy_type(elem) && !self.mir.has_custom_clone(elem) {
            loop_body.push(CStmt::Assign {
                lhs: CExpr::index(
                    child(nd_id.clone(), &mut self.tree),
                    child(i_id.clone(), &mut self.tree),
                    &self.tree,
                ),
                rhs: CExpr::index(
                    child(src_data, &mut self.tree),
                    child(i_id.clone(), &mut self.tree),
                    &self.tree,
                ),
            });
        } else {
            let elem_try_clone = self.ensure_try_clone_val_helper(elem);
            let mut fail_body = Vec::new();
            if self.mir.needs_drop(elem) {
                let elem_drop = self.ensure_drop_helper(elem);
                fail_body.push(CStmt::While {
                    cond: CExpr::cmp(
                        CCmpOp::Gt,
                        child(i_id.clone(), &mut self.tree),
                        child(CExpr::int(0, IntKind::Int), &mut self.tree),
                    ),
                    body: vec![
                        CStmt::Assign {
                            lhs: i_id.clone(),
                            rhs: CExpr::wrap_arith(
                                CWrapOp::Sub,
                                IntKind::Int,
                                child(i_id.clone(), &mut self.tree),
                                child(CExpr::int(1, IntKind::Int), &mut self.tree),
                            ),
                        },
                        CStmt::Expr(CExpr::call_in(
                            elem_drop,
                            vec![CExpr::addr_of(
                                child(
                                    CExpr::index(
                                        child(nd_id.clone(), &mut self.tree),
                                        child(i_id.clone(), &mut self.tree),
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
            }
            fail_body.push(CStmt::Expr(CExpr::call(
                "denim_rt_a_free".to_string(),
                vec![al_id.clone(), nd_id.clone(), alloc_bytes.clone()],
                CType::Void,
            )));
            fail_body.push(CStmt::Return(Some(CExpr::boolean(false))));
            loop_body.push(CStmt::If {
                cond: CExpr::not(child(
                    CExpr::call_in(
                        elem_try_clone,
                        vec![
                            CExpr::index(
                                child(src_data, &mut self.tree),
                                child(i_id.clone(), &mut self.tree),
                                &self.tree,
                            ),
                            CExpr::ident("alloc", CType::VoidPtr),
                            CExpr::addr_of(
                                child(
                                    CExpr::index(
                                        child(nd_id.clone(), &mut self.tree),
                                        child(i_id.clone(), &mut self.tree),
                                        &self.tree,
                                    ),
                                    &mut self.tree,
                                ),
                                &mut self.tree,
                            ),
                        ],
                        &self.tree,
                    ),
                    &mut self.tree,
                )),
                then_body: fail_body,
                else_body: Vec::new(),
            });
        }
        loop_body.push(CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::wrap_arith(
                CWrapOp::Add,
                IntKind::Int,
                child(i_id.clone(), &mut self.tree),
                child(CExpr::int(1, IntKind::Int), &mut self.tree),
            ),
        });
        loop_body
    }

    fn build_try_clone_struct_body(
        &mut self,
        sid: StructId,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        let fields: Vec<(String, MirType)> = self.mir.structs[sid.0]
            .fields
            .iter()
            .map(|f| (format!("f_{}", f.name), f.ty.clone()))
            .collect();
        body.push(CStmt::Assign {
            lhs: CExpr::deref(child(out_id.clone(), &mut self.tree), &self.tree),
            rhs: zero_expr_for_type(c_ty, &mut self.tree),
        });
        for (idx, (fname, fty)) in fields.iter().enumerate() {
            if self.mir.is_copy_type(fty) && !self.mir.has_custom_clone(fty) {
                body.push(CStmt::Assign {
                    lhs: field_access_ptr(out_id.clone(), fname, &mut self.tree),
                    rhs: field_access(src_id.clone(), fname, &mut self.tree),
                });
            } else {
                let fclone = self.ensure_try_clone_val_helper(fty);
                let mut fail_body = Vec::new();
                for (prev_name, prev_ty) in fields[..idx].iter().rev() {
                    if self.mir.needs_drop(prev_ty) {
                        let fdrop = self.ensure_drop_helper(prev_ty);
                        fail_body.push(CStmt::Expr(CExpr::call_in(
                            fdrop,
                            vec![CExpr::addr_of(
                                child(
                                    field_access_ptr(out_id.clone(), prev_name, &mut self.tree),
                                    &mut self.tree,
                                ),
                                &mut self.tree,
                            )],
                            &self.tree,
                        )));
                    }
                }
                fail_body.push(CStmt::Return(Some(CExpr::boolean(false))));
                body.push(CStmt::If {
                    cond: CExpr::not(child(
                        CExpr::call_in(
                            fclone,
                            vec![
                                field_access(src_id.clone(), fname, &mut self.tree),
                                CExpr::ident("alloc", CType::VoidPtr),
                                CExpr::addr_of(
                                    child(
                                        field_access_ptr(out_id.clone(), fname, &mut self.tree),
                                        &mut self.tree,
                                    ),
                                    &mut self.tree,
                                ),
                            ],
                            &self.tree,
                        ),
                        &mut self.tree,
                    )),
                    then_body: fail_body,
                    else_body: Vec::new(),
                });
            }
        }
        body.push(CStmt::Return(Some(CExpr::boolean(true))));
    }

    fn build_try_clone_option_body(
        &mut self,
        inner: &MirType,
        c_ty: &CType,
        src_id: CExpr,
        out_id: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        let opt_ty = MirType::Option(Box::new(inner.clone()));
        match self.option_layout(inner) {
            OptionLayout::NullPtr => {
                self.needs_stddef_h = true;
                let inner_clone = self.ensure_try_clone_val_helper(inner);
                body.push(CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Eq,
                        child(src_id.clone(), &mut self.tree),
                        child(CExpr::null(), &mut self.tree),
                    ),
                    then_body: vec![
                        CStmt::Assign {
                            lhs: CExpr::deref(child(out_id.clone(), &mut self.tree), &self.tree),
                            rhs: CExpr::null(),
                        },
                        CStmt::Return(Some(CExpr::boolean(true))),
                    ],
                    else_body: Vec::new(),
                });
                body.push(CStmt::Return(Some(CExpr::call_in(
                    inner_clone,
                    vec![src_id, CExpr::ident("alloc", CType::VoidPtr), out_id],
                    &self.tree,
                ))));
            }
            OptionLayout::EnumNiche(enum_id) => {
                let tag_kind = self.enum_tag_kind_of(enum_id);
                let none_expr = self.emit_option_none_expr(&opt_ty);
                let inner_clone = self.ensure_try_clone_val_helper(inner);
                body.push(CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Eq,
                        child(
                            field_access(src_id.clone(), "tag", &mut self.tree),
                            &mut self.tree,
                        ),
                        child(CExpr::int(0, tag_kind), &mut self.tree),
                    ),
                    then_body: vec![
                        CStmt::Assign {
                            lhs: CExpr::deref(child(out_id.clone(), &mut self.tree), &self.tree),
                            rhs: none_expr,
                        },
                        CStmt::Return(Some(CExpr::boolean(true))),
                    ],
                    else_body: Vec::new(),
                });
                body.push(CStmt::Return(Some(CExpr::call_in(
                    inner_clone,
                    vec![src_id, CExpr::ident("alloc", CType::VoidPtr), out_id],
                    &self.tree,
                ))));
            }
            OptionLayout::NullView | OptionLayout::NullFn => {
                body.push(CStmt::Assign {
                    lhs: CExpr::deref(child(out_id, &mut self.tree), &self.tree),
                    rhs: src_id,
                });
                body.push(CStmt::Return(Some(CExpr::boolean(true))));
            }
            OptionLayout::Tagged => {
                body.push(CStmt::Assign {
                    lhs: CExpr::deref(child(out_id.clone(), &mut self.tree), &self.tree),
                    rhs: zero_expr_for_type(c_ty, &mut self.tree),
                });
                if *inner != MirType::Void {
                    let inner_clone = self.ensure_try_clone_val_helper(inner);
                    let src_tag = field_access(src_id.clone(), "tag", &mut self.tree);
                    let src_val = field_access(
                        field_access(
                            field_access(src_id, "data", &mut self.tree),
                            "some",
                            &mut self.tree,
                        ),
                        "f_0",
                        &mut self.tree,
                    );
                    let out_val = field_access(
                        field_access(
                            field_access_ptr(out_id.clone(), "data", &mut self.tree),
                            "some",
                            &mut self.tree,
                        ),
                        "f_0",
                        &mut self.tree,
                    );
                    body.push(CStmt::If {
                        cond: CExpr::cmp(
                            CCmpOp::Eq,
                            child(src_tag, &mut self.tree),
                            child(CExpr::int(1, IntKind::U8), &mut self.tree),
                        ),
                        then_body: vec![
                            CStmt::If {
                                cond: CExpr::not(child(
                                    CExpr::call_in(
                                        inner_clone,
                                        vec![
                                            src_val,
                                            CExpr::ident("alloc", CType::VoidPtr),
                                            CExpr::addr_of(
                                                child(out_val, &mut self.tree),
                                                &mut self.tree,
                                            ),
                                        ],
                                        &self.tree,
                                    ),
                                    &mut self.tree,
                                )),
                                then_body: vec![CStmt::Return(Some(CExpr::boolean(false)))],
                                else_body: Vec::new(),
                            },
                            CStmt::Assign {
                                lhs: field_access_ptr(out_id, "tag", &mut self.tree),
                                rhs: CExpr::int(1, IntKind::U8),
                            },
                        ],
                        else_body: Vec::new(),
                    });
                }
                body.push(CStmt::Return(Some(CExpr::boolean(true))));
            }
        }
    }
}

fn push_cloned_list_writeback(
    body: &mut Vec<CStmt>,
    out_id: CExpr,
    nd_id: CExpr,
    src_len: CExpr,
    al_id: CExpr,
    tree: &mut CTree,
) {
    body.push(CStmt::Assign {
        lhs: field_access_ptr(out_id.clone(), "data", tree),
        rhs: nd_id,
    });
    body.push(CStmt::Assign {
        lhs: field_access_ptr(out_id.clone(), "len", tree),
        rhs: src_len.clone(),
    });
    body.push(CStmt::Assign {
        lhs: field_access_ptr(out_id.clone(), "cap", tree),
        rhs: src_len,
    });
    body.push(CStmt::Assign {
        lhs: field_access_ptr(out_id, "alloc", tree),
        rhs: al_id,
    });
    body.push(CStmt::Return(Some(CExpr::boolean(true))));
}

fn build_resolve_alloc_decl(tree: &mut CTree) -> CStmt {
    CStmt::VarDecl {
        name: "al".to_string(),
        ty: CType::VoidPtr,
        init: CInit::Expr(CExpr::ternary(
            child(
                CExpr::cmp(
                    CCmpOp::NotEq,
                    child(CExpr::ident("alloc", CType::VoidPtr), tree),
                    child(CExpr::null(), tree),
                ),
                tree,
            ),
            child(CExpr::ident("alloc", CType::VoidPtr), tree),
            child(
                CExpr::call("denim_rt_cur_alloc".to_string(), Vec::new(), CType::VoidPtr),
                tree,
            ),
            tree,
        )),
    }
}
