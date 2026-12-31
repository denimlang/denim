//! Container/sequence debug layout (`Option`, `Result`, arrays/views/lists, 80-col packing)
//! and shared C11 AST writer helpers for `fmt_debug.rs`.

use crate::c_ast::CTree;
use crate::c_ast::child;
use denim_mir::MirType;
use denim_sema::IntKind;

use crate::c_ast::{CCmpOp, CExpr, CInit, CStmt, CType, CWrapOp, StdRuntimeHelper};

use super::types::OptionLayout;
use super::{Emitter, field_access, field_access_ptr};

impl Emitter<'_> {
    pub(super) fn build_dbg_option_body(
        &mut self,
        v: &CExpr,
        inner: &MirType,
        self_fn: &str,
        body: &mut Vec<CStmt>,
    ) {
        let w = dbg_w(&mut self.tree);
        let v = v.clone();
        let inner_fn = self.ensure_dbg_helper(inner);
        let value = v.clone();
        let (is_some_cond, inner_val) = match self.option_layout(inner) {
            OptionLayout::NullPtr => (
                CExpr::cmp(
                    CCmpOp::NotEq,
                    child(v.clone(), &mut self.tree),
                    child(CExpr::null(), &mut self.tree),
                ),
                v,
            ),
            OptionLayout::NullView => (
                CExpr::cmp(
                    CCmpOp::NotEq,
                    child(
                        field_access(v.clone(), "data", &mut self.tree),
                        &mut self.tree,
                    ),
                    child(CExpr::null(), &mut self.tree),
                ),
                v,
            ),
            OptionLayout::NullFn => (
                CExpr::cmp(
                    CCmpOp::NotEq,
                    child(
                        field_access(v.clone(), "fn", &mut self.tree),
                        &mut self.tree,
                    ),
                    child(CExpr::null(), &mut self.tree),
                ),
                v,
            ),
            OptionLayout::EnumNiche(eid) => {
                let tag_kind = self.enum_tag_kind_of(eid);
                (
                    CExpr::cmp(
                        CCmpOp::NotEq,
                        child(
                            field_access(v.clone(), "tag", &mut self.tree),
                            &mut self.tree,
                        ),
                        child(CExpr::int(0, tag_kind), &mut self.tree),
                    ),
                    v,
                )
            }
            OptionLayout::Tagged => (
                CExpr::cmp(
                    CCmpOp::Eq,
                    child(
                        field_access(v.clone(), "tag", &mut self.tree),
                        &mut self.tree,
                    ),
                    child(CExpr::int(1, IntKind::U8), &mut self.tree),
                ),
                field_access(
                    field_access(
                        field_access(v, "data", &mut self.tree),
                        "some",
                        &mut self.tree,
                    ),
                    "f_0",
                    &mut self.tree,
                ),
            ),
        };
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
        self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
        let mut some_body = vec![build_80col_guard(self_fn, &value, &mut self.tree)];
        emit_wrapped_value_body(
            &w,
            "Some(",
            &inner_fn,
            inner_val,
            &mut some_body,
            &mut self.tree,
        );
        body.push(CStmt::If {
            cond: is_some_cond,
            then_body: some_body,
            else_body: vec![call_fmt_cstr(&w, "None")],
        });
    }

    pub(super) fn build_dbg_result_body(
        &mut self,
        v: &CExpr,
        ok: &MirType,
        err: &MirType,
        self_fn: &str,
        body: &mut Vec<CStmt>,
    ) {
        let w = dbg_w(&mut self.tree);
        let v = v.clone();
        let tag = field_access(v.clone(), "tag", &mut self.tree);
        let data = field_access(v.clone(), "data", &mut self.tree);

        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let mut ok_body = Vec::new();
        if *ok == MirType::Void {
            ok_body.push(call_fmt_cstr(&w, "Ok()"));
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            let ok_fn = self.ensure_dbg_helper(ok);
            let ok_val = field_access(
                field_access(data.clone(), "ok", &mut self.tree),
                "f_0",
                &mut self.tree,
            );
            ok_body.push(build_80col_guard(self_fn, &v, &mut self.tree));
            emit_wrapped_value_body(&w, "Ok(", &ok_fn, ok_val, &mut ok_body, &mut self.tree);
        }

        let mut err_body = Vec::new();
        if *err == MirType::Void {
            err_body.push(call_fmt_cstr(&w, "Err()"));
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            let err_fn = self.ensure_dbg_helper(err);
            let err_val = field_access(
                field_access(data, "err", &mut self.tree),
                "f_0",
                &mut self.tree,
            );
            err_body.push(build_80col_guard(self_fn, &v, &mut self.tree));
            emit_wrapped_value_body(&w, "Err(", &err_fn, err_val, &mut err_body, &mut self.tree);
        }

        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(tag, &mut self.tree),
                child(CExpr::int(0, IntKind::U8), &mut self.tree),
            ),
            then_body: ok_body,
            else_body: err_body,
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_dbg_seq_body(
        &mut self,
        v: &CExpr,
        fixed_len: Option<usize>,
        elem: &MirType,
        self_fn: &str,
        locals: &mut Vec<(String, CType)>,
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = dbg_w(&mut self.tree);
        let v = v.clone();
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        if fixed_len == Some(0) {
            unused_params.extend(["v".into(), "indent".into(), "one_line".into()]);
            body.push(call_fmt_cstr(&w, "[]"));
            return;
        }
        self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
        self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
        self.std_helpers.insert(StdRuntimeHelper::FmtI64);
        let elem_fn = self.ensure_dbg_helper(elem);
        let len_expr = match fixed_len {
            Some(n) => CExpr::int(i128::try_from(n).unwrap_or(0), IntKind::Int),
            None => field_access(v.clone(), "len", &mut self.tree),
        };
        locals.push(("n".to_string(), CType::Int(IntKind::Int)));
        locals.push(("show".to_string(), CType::Int(IntKind::Int)));
        locals.push(("i".to_string(), CType::Int(IntKind::Int)));
        let n_id = CExpr::ident("n", CType::Int(IntKind::Int));
        let show_id = CExpr::ident("show", CType::Int(IntKind::Int));
        let i_id = CExpr::ident("i", CType::Int(IntKind::Int));

        body.push(CStmt::Assign {
            lhs: n_id.clone(),
            rhs: len_expr,
        });
        body.push(CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::LtEq,
                child(n_id.clone(), &mut self.tree),
                child(CExpr::int(0, IntKind::Int), &mut self.tree),
            ),
            then_body: vec![call_fmt_cstr(&w, "[]"), CStmt::Return(None)],
            else_body: Vec::new(),
        });
        body.push(build_80col_guard(self_fn, &v, &mut self.tree));
        body.push(CStmt::Assign {
            lhs: show_id.clone(),
            rhs: CExpr::ternary(
                child(
                    CExpr::cmp(
                        CCmpOp::Gt,
                        child(n_id.clone(), &mut self.tree),
                        child(CExpr::int(20, IntKind::Int), &mut self.tree),
                    ),
                    &mut self.tree,
                ),
                child(CExpr::int(20, IntKind::Int), &mut self.tree),
                child(n_id.clone(), &mut self.tree),
                &self.tree,
            ),
        });

        let is_scalar = self.is_packable_scalar_type(elem);
        if is_scalar {
            locals.push(("first_on_line".to_string(), CType::Bool));
        }
        let elem_expr = CExpr::index(
            child(field_access(v, "data", &mut self.tree), &mut self.tree),
            child(i_id.clone(), &mut self.tree),
            &self.tree,
        );
        body.push(call_fmt_cstr(&w, "["));
        if is_scalar {
            body.push(CStmt::If {
                cond: CExpr::not(child(dbg_one_line(), &mut self.tree)),
                then_body: vec![
                    call_nl_indent(&w, indent_plus_4(&mut self.tree)),
                    CStmt::Assign {
                        lhs: CExpr::ident("first_on_line", CType::Bool),
                        rhs: CExpr::boolean(true),
                    },
                ],
                else_body: Vec::new(),
            });
        }
        body.push(CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::int(0, IntKind::Int),
        });
        let loop_body = if is_scalar {
            build_dbg_packed_seq_loop_body(&w, &elem_fn, &elem_expr, &i_id, &mut self.tree)
        } else {
            build_dbg_seq_loop_body(&w, &elem_fn, &elem_expr, &i_id, &mut self.tree)
        };
        body.push(CStmt::While {
            cond: CExpr::cmp(
                CCmpOp::Lt,
                child(i_id, &mut self.tree),
                child(show_id.clone(), &mut self.tree),
            ),
            body: loop_body,
        });
        emit_dbg_seq_tail(&w, &n_id, &show_id, body, &mut self.tree);
    }

    fn is_packable_scalar_type(&self, ty: &MirType) -> bool {
        match ty {
            MirType::Int(_) | MirType::Bool => true,
            MirType::Enum(eid) => self.mir.enums[eid.0]
                .variants
                .iter()
                .all(|v| v.fields.is_empty()),
            _ => false,
        }
    }

    pub(super) fn format_mir_type_name(&self, ty: &MirType) -> String {
        match ty {
            MirType::Int(k) => k.name().to_string(),
            MirType::Float(k) => k.name().to_string(),
            MirType::Bool => "bool".to_string(),
            MirType::String => "string".to_string(),
            MirType::Void => "void".to_string(),
            MirType::Cap(k) => k.name().to_string(),
            MirType::Array { len, elem } => format!("[{len}]{}", self.format_mir_type_name(elem)),
            MirType::View { elem } => format!("[]{}", self.format_mir_type_name(elem)),
            MirType::List { elem } => format!("[..]{}", self.format_mir_type_name(elem)),
            MirType::Ref { inner } => format!("ref {}", self.format_mir_type_name(inner)),
            MirType::ViewPtr { inner, mutable } => format!(
                "{}[{}]",
                if *mutable { "MutPtr" } else { "Ptr" },
                self.format_mir_type_name(inner)
            ),
            MirType::Weak { inner } => format!("weak {}", self.format_mir_type_name(inner)),
            MirType::Atomic { inner } => format!("Atomic[{}]", self.format_mir_type_name(inner)),
            MirType::Lock { inner } => format!("Lock[{}]", self.format_mir_type_name(inner)),
            MirType::Option(inner) => format!("Option[{}]", self.format_mir_type_name(inner)),
            MirType::Result { ok, err } => format!(
                "Result[{}, {}]",
                self.format_mir_type_name(ok),
                self.format_mir_type_name(err)
            ),
            MirType::Struct(sid) => {
                let s = &self.mir.structs[sid.0];
                qualify_type_name(s.pkg.as_deref(), &s.name)
            }
            MirType::Enum(eid) => {
                let e = &self.mir.enums[eid.0];
                qualify_type_name(e.pkg.as_deref(), &e.name)
            }
            MirType::Ptr(inner) => self.format_mir_type_name(inner),
            MirType::Fn {
                is_mut,
                params,
                ret,
            } => {
                let prefix = if *is_mut { "mut fn(" } else { "fn(" };
                let p_strs: Vec<String> = params
                    .iter()
                    .map(|p| {
                        let m = match p.mode {
                            denim_sema::ParamMode::Read => "",
                            denim_sema::ParamMode::Mut => "mut ",
                            denim_sema::ParamMode::Own => "own ",
                        };
                        format!("{m}{}", self.format_mir_type_name(&p.ty))
                    })
                    .collect();
                if **ret == MirType::Void {
                    format!("{prefix}{})", p_strs.join(", "))
                } else {
                    format!(
                        "{prefix}{}) -> {}",
                        p_strs.join(", "),
                        self.format_mir_type_name(ret)
                    )
                }
            }
            MirType::RawPtr(inner) => format!("RawPtr[{}]", self.format_mir_type_name(inner)),
            MirType::RawMutPtr(inner) => format!("RawMutPtr[{}]", self.format_mir_type_name(inner)),
            MirType::TypeParam { id, .. } => format!("T{}", id.0),
        }
    }
}

pub(super) fn qualify_type_name(pkg: Option<&str>, name: &str) -> String {
    match pkg {
        Some(p) => {
            let short = p.strip_prefix("std_").unwrap_or(p);
            format!("{short}.{name}")
        }
        None => name.to_string(),
    }
}

/// The writer parameter `w` of a debug or formatting helper.
pub(super) fn dbg_w(tree: &mut CTree) -> CExpr {
    let writer = CType::Named("denim_rt_fmt_writer".to_string());
    CExpr::ident("w", CType::Ptr(child(writer, tree)))
}

pub(super) fn dbg_indent() -> CExpr {
    CExpr::ident("indent", CType::CInt)
}

pub(super) fn dbg_one_line() -> CExpr {
    CExpr::ident("one_line", CType::Bool)
}

pub(super) fn call_fmt_cstr(w_ptr: &CExpr, s: &str) -> CStmt {
    CStmt::Expr(CExpr::call(
        "denim_rt_fmt_cstr".to_string(),
        vec![w_ptr.clone(), CExpr::string(s.to_string())],
        CType::Void,
    ))
}

pub(super) fn call_fmt_int(w_ptr: &CExpr, val_c: CExpr, kind: IntKind, tree: &mut CTree) -> CStmt {
    let val_c = CExpr::read_int(val_c, kind, tree);
    if kind.is_signed() {
        CStmt::Expr(CExpr::call(
            "denim_rt_fmt_i64".to_string(),
            vec![
                w_ptr.clone(),
                CExpr::int_cast(child(val_c, tree), IntKind::I64),
            ],
            CType::Void,
        ))
    } else {
        CStmt::Expr(CExpr::call(
            "denim_rt_fmt_u64".to_string(),
            vec![
                w_ptr.clone(),
                CExpr::int_cast(child(val_c, tree), IntKind::U64),
            ],
            CType::Void,
        ))
    }
}

pub(super) fn call_nl_indent(w_ptr: &CExpr, indent: CExpr) -> CStmt {
    CStmt::Expr(CExpr::call(
        "denim_rt_fmt_nl_indent".to_string(),
        vec![w_ptr.clone(), indent],
        CType::Void,
    ))
}

pub(super) fn indent_plus_4(tree: &mut CTree) -> CExpr {
    CExpr::wrap_arith(
        CWrapOp::Add,
        IntKind::I32,
        child(dbg_indent(), tree),
        child(CExpr::int(4, IntKind::I32), tree),
    )
}

/// Emits the automatic 80-column check: when `!one_line`, measures single-line width
/// and delegates to `one_line = true` if it fits in 80 columns.
pub(super) fn build_80col_guard(self_fn: &str, v: &CExpr, tree: &mut CTree) -> CStmt {
    let m_id = CExpr::ident("m", CType::Named("denim_rt_fmt_writer".to_string()));
    CStmt::If {
        cond: CExpr::not(child(dbg_one_line(), tree)),
        then_body: vec![
            CStmt::VarDecl {
                name: "m".to_string(),
                ty: CType::Named("denim_rt_fmt_writer".to_string()),
                init: CInit::Expr(CExpr::call(
                    "denim_rt_fmt_writer_measure".to_string(),
                    vec![field_access_ptr(dbg_w(tree), "col", tree)],
                    CType::Named("denim_rt_fmt_writer".to_string()),
                )),
            },
            CStmt::Expr(CExpr::call_in(
                self_fn.to_string(),
                vec![
                    CExpr::addr_of(child(m_id.clone(), tree), tree),
                    v.clone(),
                    dbg_indent(),
                    CExpr::boolean(true),
                ],
                tree,
            )),
            CStmt::If {
                cond: CExpr::not(child(field_access(m_id, "overflow", tree), tree)),
                then_body: vec![
                    CStmt::Expr(CExpr::call_in(
                        self_fn.to_string(),
                        vec![dbg_w(tree), v.clone(), dbg_indent(), CExpr::boolean(true)],
                        tree,
                    )),
                    CStmt::Return(None),
                ],
                else_body: Vec::new(),
            },
        ],
        else_body: Vec::new(),
    }
}

fn emit_wrapped_value_body(
    w: &CExpr,
    prefix: &str,
    inner_fn: &str,
    inner_val: CExpr,
    out: &mut Vec<CStmt>,
    tree: &mut CTree,
) {
    let child_ind = indent_plus_4(tree);
    let single = vec![
        call_fmt_cstr(w, prefix),
        CStmt::Expr(CExpr::call_in(
            inner_fn.to_string(),
            vec![
                w.clone(),
                inner_val.clone(),
                dbg_indent(),
                CExpr::boolean(true),
            ],
            tree,
        )),
        call_fmt_cstr(w, ")"),
    ];
    let multi = vec![
        call_fmt_cstr(w, prefix),
        call_nl_indent(w, child_ind.clone()),
        CStmt::Expr(CExpr::call_in(
            inner_fn.to_string(),
            vec![w.clone(), inner_val, child_ind, CExpr::boolean(false)],
            tree,
        )),
        call_nl_indent(w, dbg_indent()),
        call_fmt_cstr(w, ")"),
    ];
    out.push(CStmt::If {
        cond: dbg_one_line(),
        then_body: single,
        else_body: multi,
    });
}

fn build_dbg_seq_loop_body(
    w: &CExpr,
    elem_fn: &str,
    elem_expr: &CExpr,
    i_id: &CExpr,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let child_ind = indent_plus_4(tree);
    vec![
        CStmt::If {
            cond: dbg_one_line(),
            then_body: vec![
                CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Gt,
                        child(i_id.clone(), tree),
                        child(CExpr::int(0, IntKind::Int), tree),
                    ),
                    then_body: vec![call_fmt_cstr(w, ", ")],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::call_in(
                    elem_fn.to_string(),
                    vec![
                        w.clone(),
                        elem_expr.clone(),
                        dbg_indent(),
                        CExpr::boolean(true),
                    ],
                    tree,
                )),
            ],
            else_body: vec![
                call_nl_indent(w, child_ind.clone()),
                CStmt::Expr(CExpr::call_in(
                    elem_fn.to_string(),
                    vec![
                        w.clone(),
                        elem_expr.clone(),
                        child_ind,
                        CExpr::boolean(false),
                    ],
                    tree,
                )),
                call_fmt_cstr(w, ","),
            ],
        },
        CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::wrap_arith(
                CWrapOp::Add,
                IntKind::Int,
                child(i_id.clone(), tree),
                child(CExpr::int(1, IntKind::Int), tree),
            ),
        },
    ]
}

fn build_dbg_packed_seq_loop_body(
    w: &CExpr,
    elem_fn: &str,
    elem_expr: &CExpr,
    i_id: &CExpr,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let child_ind = indent_plus_4(tree);
    let im_id = CExpr::ident("im", CType::Named("denim_rt_fmt_writer".to_string()));
    let first_id = CExpr::ident("first_on_line", CType::Bool);
    let projected_col = CExpr::wrap_arith(
        CWrapOp::Add,
        IntKind::I32,
        child(
            CExpr::wrap_arith(
                CWrapOp::Add,
                IntKind::I32,
                child(field_access_ptr(w.clone(), "col", tree), tree),
                child(field_access(im_id.clone(), "col", tree), tree),
            ),
            tree,
        ),
        child(CExpr::int(2, IntKind::I32), tree),
    );
    vec![
        CStmt::If {
            cond: dbg_one_line(),
            then_body: vec![
                CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Gt,
                        child(i_id.clone(), tree),
                        child(CExpr::int(0, IntKind::Int), tree),
                    ),
                    then_body: vec![call_fmt_cstr(w, ", ")],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::call_in(
                    elem_fn.to_string(),
                    vec![
                        w.clone(),
                        elem_expr.clone(),
                        dbg_indent(),
                        CExpr::boolean(true),
                    ],
                    tree,
                )),
            ],
            else_body: vec![
                CStmt::VarDecl {
                    name: "im".to_string(),
                    ty: CType::Named("denim_rt_fmt_writer".to_string()),
                    init: CInit::Expr(CExpr::call(
                        "denim_rt_fmt_writer_measure".to_string(),
                        vec![CExpr::int(0, IntKind::I32)],
                        CType::Named("denim_rt_fmt_writer".to_string()),
                    )),
                },
                CStmt::Expr(CExpr::call_in(
                    elem_fn.to_string(),
                    vec![
                        CExpr::addr_of(child(im_id, tree), tree),
                        elem_expr.clone(),
                        child_ind.clone(),
                        CExpr::boolean(true),
                    ],
                    tree,
                )),
                CStmt::If {
                    cond: CExpr::not(child(first_id.clone(), tree)),
                    then_body: vec![CStmt::If {
                        cond: CExpr::cmp(
                            CCmpOp::Gt,
                            child(projected_col, tree),
                            child(CExpr::int(80, IntKind::I32), tree),
                        ),
                        then_body: vec![call_nl_indent(w, child_ind.clone())],
                        else_body: vec![call_fmt_cstr(w, " ")],
                    }],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::call_in(
                    elem_fn.to_string(),
                    vec![
                        w.clone(),
                        elem_expr.clone(),
                        child_ind,
                        CExpr::boolean(true),
                    ],
                    tree,
                )),
                call_fmt_cstr(w, ","),
                CStmt::Assign {
                    lhs: first_id,
                    rhs: CExpr::boolean(false),
                },
            ],
        },
        CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::wrap_arith(
                CWrapOp::Add,
                IntKind::Int,
                child(i_id.clone(), tree),
                child(CExpr::int(1, IntKind::Int), tree),
            ),
        },
    ]
}

fn emit_dbg_seq_tail(
    w: &CExpr,
    n_id: &CExpr,
    show_id: &CExpr,
    body: &mut Vec<CStmt>,
    tree: &mut CTree,
) {
    let more_expr = CExpr::wrap_arith(
        CWrapOp::Sub,
        IntKind::Int,
        child(n_id.clone(), tree),
        child(show_id.clone(), tree),
    );
    body.push(CStmt::If {
        cond: CExpr::cmp(
            CCmpOp::Gt,
            child(n_id.clone(), tree),
            child(show_id.clone(), tree),
        ),
        then_body: vec![
            CStmt::If {
                cond: dbg_one_line(),
                then_body: vec![call_fmt_cstr(w, ", ... ")],
                else_body: vec![
                    call_nl_indent(w, indent_plus_4(tree)),
                    call_fmt_cstr(w, "... "),
                ],
            },
            call_fmt_int(w, more_expr, IntKind::Int, tree),
            call_fmt_cstr(w, " more"),
        ],
        else_body: Vec::new(),
    });
    body.push(CStmt::If {
        cond: CExpr::not(child(dbg_one_line(), tree)),
        then_body: vec![call_nl_indent(w, dbg_indent())],
        else_body: Vec::new(),
    });
    body.push(call_fmt_cstr(w, "]"));
}
