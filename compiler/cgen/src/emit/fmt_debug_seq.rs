//! Container/sequence debug layout (`Option`, `Result`, arrays/views/lists, 80-col packing)
//! and shared C11 AST writer helpers for `fmt_debug.rs`.

use denim_mir::MirType;
use denim_sema::IntKind;

use crate::c_ast::{CCmpOp, CExpr, CInit, CStmt, CType, CWrapOp, StdRuntimeHelper};

use super::types::OptionLayout;
use super::{Emitter, field_access, field_access_ptr};

impl Emitter<'_> {
    pub(super) fn build_dbg_option_body(
        &mut self,
        inner: &MirType,
        self_fn: &str,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        let inner_fn = self.ensure_dbg_helper(inner);
        let (is_some_cond, inner_val) = match self.option_layout(inner) {
            OptionLayout::NullPtr => (
                CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(v.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                v,
            ),
            OptionLayout::NullView => (
                CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(field_access(v.clone(), "data")),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                v,
            ),
            OptionLayout::NullFn => (
                CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(field_access(v.clone(), "fn")),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                },
                v,
            ),
            OptionLayout::EnumNiche(eid) => {
                let tag_kind = self.enum_tag_kind_of(eid);
                (
                    CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(field_access(v.clone(), "tag")),
                        rhs: Box::new(CExpr::IntLit(0, tag_kind)),
                    },
                    v,
                )
            }
            OptionLayout::Tagged => (
                CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(field_access(v.clone(), "tag")),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::U8)),
                },
                field_access(field_access(field_access(v, "data"), "some"), "f_0"),
            ),
        };
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
        self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
        let mut some_body = vec![build_80col_guard(self_fn)];
        emit_wrapped_value_body(&w, "Some(", &inner_fn, inner_val, &mut some_body);
        body.push(CStmt::If {
            cond: is_some_cond,
            then_body: some_body,
            else_body: vec![call_fmt_cstr(&w, "None")],
        });
    }

    pub(super) fn build_dbg_result_body(
        &mut self,
        ok: &MirType,
        err: &MirType,
        self_fn: &str,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
        let tag = field_access(v.clone(), "tag");
        let data = field_access(v, "data");

        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let mut ok_body = Vec::new();
        if *ok == MirType::Void {
            ok_body.push(call_fmt_cstr(&w, "Ok()"));
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            let ok_fn = self.ensure_dbg_helper(ok);
            let ok_val = field_access(field_access(data.clone(), "ok"), "f_0");
            ok_body.push(build_80col_guard(self_fn));
            emit_wrapped_value_body(&w, "Ok(", &ok_fn, ok_val, &mut ok_body);
        }

        let mut err_body = Vec::new();
        if *err == MirType::Void {
            err_body.push(call_fmt_cstr(&w, "Err()"));
        } else {
            self.std_helpers.insert(StdRuntimeHelper::FmtMeasure);
            self.std_helpers.insert(StdRuntimeHelper::FmtNlIndent);
            let err_fn = self.ensure_dbg_helper(err);
            let err_val = field_access(field_access(data, "err"), "f_0");
            err_body.push(build_80col_guard(self_fn));
            emit_wrapped_value_body(&w, "Err(", &err_fn, err_val, &mut err_body);
        }

        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(tag),
                rhs: Box::new(CExpr::IntLit(0, IntKind::U8)),
            },
            then_body: ok_body,
            else_body: err_body,
        });
    }

    pub(super) fn build_dbg_seq_body(
        &mut self,
        fixed_len: Option<usize>,
        elem: &MirType,
        self_fn: &str,
        locals: &mut Vec<(String, CType)>,
        unused_params: &mut Vec<String>,
        body: &mut Vec<CStmt>,
    ) {
        let w = CExpr::Ident("w".to_string());
        let v = CExpr::Ident("v".to_string());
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
            Some(n) => CExpr::IntLit(i128::try_from(n).unwrap_or(0), IntKind::Int),
            None => field_access(v.clone(), "len"),
        };
        locals.push(("n".to_string(), CType::Int(IntKind::Int)));
        locals.push(("show".to_string(), CType::Int(IntKind::Int)));
        locals.push(("i".to_string(), CType::Int(IntKind::Int)));
        let n_id = CExpr::Ident("n".to_string());
        let show_id = CExpr::Ident("show".to_string());
        let i_id = CExpr::Ident("i".to_string());

        body.push(CStmt::Assign {
            lhs: n_id.clone(),
            rhs: len_expr,
        });
        body.push(CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::LtEq,
                lhs: Box::new(n_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: vec![call_fmt_cstr(&w, "[]"), CStmt::Return(None)],
            else_body: Vec::new(),
        });
        body.push(build_80col_guard(self_fn));
        body.push(CStmt::Assign {
            lhs: show_id.clone(),
            rhs: CExpr::Ternary {
                cond: Box::new(CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(n_id.clone()),
                    rhs: Box::new(CExpr::IntLit(20, IntKind::Int)),
                }),
                then_expr: Box::new(CExpr::IntLit(20, IntKind::Int)),
                else_expr: Box::new(n_id.clone()),
            },
        });

        let is_scalar = self.is_packable_scalar_type(elem);
        if is_scalar {
            locals.push(("first_on_line".to_string(), CType::Bool));
        }
        let elem_expr = CExpr::Index {
            arr: Box::new(field_access(v, "data")),
            index: Box::new(i_id.clone()),
        };
        body.push(call_fmt_cstr(&w, "["));
        if is_scalar {
            body.push(CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Ident("one_line".to_string()))),
                then_body: vec![
                    call_nl_indent(&w, indent_plus_4()),
                    CStmt::Assign {
                        lhs: CExpr::Ident("first_on_line".to_string()),
                        rhs: CExpr::BoolLit(true),
                    },
                ],
                else_body: Vec::new(),
            });
        }
        body.push(CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::IntLit(0, IntKind::Int),
        });
        let loop_body = if is_scalar {
            build_dbg_packed_seq_loop_body(&w, &elem_fn, &elem_expr, &i_id)
        } else {
            build_dbg_seq_loop_body(&w, &elem_fn, &elem_expr, &i_id)
        };
        body.push(CStmt::While {
            cond: CExpr::Cmp {
                op: CCmpOp::Lt,
                lhs: Box::new(i_id),
                rhs: Box::new(show_id.clone()),
            },
            body: loop_body,
        });
        emit_dbg_seq_tail(&w, &n_id, &show_id, body);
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

pub(super) fn call_fmt_cstr(w_ptr: &CExpr, s: &str) -> CStmt {
    CStmt::Expr(CExpr::Call {
        callee: "denim_rt_fmt_cstr".to_string(),
        args: vec![w_ptr.clone(), CExpr::StringLit(s.to_string())],
    })
}

pub(super) fn call_fmt_int(w_ptr: &CExpr, val_c: CExpr, kind: IntKind) -> CStmt {
    let val_c = CExpr::read_int(val_c, kind);
    if kind.is_signed() {
        CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_i64".to_string(),
            args: vec![
                w_ptr.clone(),
                CExpr::IntCast {
                    expr: Box::new(val_c),
                    to: IntKind::I64,
                },
            ],
        })
    } else {
        CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_u64".to_string(),
            args: vec![
                w_ptr.clone(),
                CExpr::IntCast {
                    expr: Box::new(val_c),
                    to: IntKind::U64,
                },
            ],
        })
    }
}

pub(super) fn call_nl_indent(w_ptr: &CExpr, indent: CExpr) -> CStmt {
    CStmt::Expr(CExpr::Call {
        callee: "denim_rt_fmt_nl_indent".to_string(),
        args: vec![w_ptr.clone(), indent],
    })
}

pub(super) fn indent_plus_4() -> CExpr {
    CExpr::WrapArith {
        op: CWrapOp::Add,
        kind: IntKind::I32,
        lhs: Box::new(CExpr::Ident("indent".to_string())),
        rhs: Box::new(CExpr::IntLit(4, IntKind::I32)),
    }
}

/// Emits the automatic 80-column check: when `!one_line`, measures single-line width
/// and delegates to `one_line = true` if it fits in 80 columns.
pub(super) fn build_80col_guard(self_fn: &str) -> CStmt {
    let m_id = CExpr::Ident("m".to_string());
    CStmt::If {
        cond: CExpr::BoolNot(Box::new(CExpr::Ident("one_line".to_string()))),
        then_body: vec![
            CStmt::VarDecl {
                name: "m".to_string(),
                ty: CType::Named("denim_rt_fmt_writer".to_string()),
                init: CInit::Expr(CExpr::Call {
                    callee: "denim_rt_fmt_writer_measure".to_string(),
                    args: vec![field_access_ptr(CExpr::Ident("w".to_string()), "col")],
                }),
            },
            CStmt::Expr(CExpr::Call {
                callee: self_fn.to_string(),
                args: vec![
                    CExpr::AddrOf(Box::new(m_id.clone())),
                    CExpr::Ident("v".to_string()),
                    CExpr::Ident("indent".to_string()),
                    CExpr::BoolLit(true),
                ],
            }),
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(field_access(m_id, "overflow"))),
                then_body: vec![
                    CStmt::Expr(CExpr::Call {
                        callee: self_fn.to_string(),
                        args: vec![
                            CExpr::Ident("w".to_string()),
                            CExpr::Ident("v".to_string()),
                            CExpr::Ident("indent".to_string()),
                            CExpr::BoolLit(true),
                        ],
                    }),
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
) {
    let child_ind = indent_plus_4();
    let single = vec![
        call_fmt_cstr(w, prefix),
        CStmt::Expr(CExpr::Call {
            callee: inner_fn.to_string(),
            args: vec![
                w.clone(),
                inner_val.clone(),
                CExpr::Ident("indent".to_string()),
                CExpr::BoolLit(true),
            ],
        }),
        call_fmt_cstr(w, ")"),
    ];
    let multi = vec![
        call_fmt_cstr(w, prefix),
        call_nl_indent(w, child_ind.clone()),
        CStmt::Expr(CExpr::Call {
            callee: inner_fn.to_string(),
            args: vec![w.clone(), inner_val, child_ind, CExpr::BoolLit(false)],
        }),
        call_nl_indent(w, CExpr::Ident("indent".to_string())),
        call_fmt_cstr(w, ")"),
    ];
    out.push(CStmt::If {
        cond: CExpr::Ident("one_line".to_string()),
        then_body: single,
        else_body: multi,
    });
}

fn build_dbg_seq_loop_body(
    w: &CExpr,
    elem_fn: &str,
    elem_expr: &CExpr,
    i_id: &CExpr,
) -> Vec<CStmt> {
    let child_ind = indent_plus_4();
    vec![
        CStmt::If {
            cond: CExpr::Ident("one_line".to_string()),
            then_body: vec![
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(i_id.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    },
                    then_body: vec![call_fmt_cstr(w, ", ")],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        w.clone(),
                        elem_expr.clone(),
                        CExpr::Ident("indent".to_string()),
                        CExpr::BoolLit(true),
                    ],
                }),
            ],
            else_body: vec![
                call_nl_indent(w, child_ind.clone()),
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        w.clone(),
                        elem_expr.clone(),
                        child_ind,
                        CExpr::BoolLit(false),
                    ],
                }),
                call_fmt_cstr(w, ","),
            ],
        },
        CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::WrapArith {
                op: CWrapOp::Add,
                kind: IntKind::Int,
                lhs: Box::new(i_id.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
            },
        },
    ]
}

fn build_dbg_packed_seq_loop_body(
    w: &CExpr,
    elem_fn: &str,
    elem_expr: &CExpr,
    i_id: &CExpr,
) -> Vec<CStmt> {
    let child_ind = indent_plus_4();
    let im_id = CExpr::Ident("im".to_string());
    let first_id = CExpr::Ident("first_on_line".to_string());
    let projected_col = CExpr::WrapArith {
        op: CWrapOp::Add,
        kind: IntKind::I32,
        lhs: Box::new(CExpr::WrapArith {
            op: CWrapOp::Add,
            kind: IntKind::I32,
            lhs: Box::new(field_access_ptr(w.clone(), "col")),
            rhs: Box::new(field_access(im_id.clone(), "col")),
        }),
        rhs: Box::new(CExpr::IntLit(2, IntKind::I32)),
    };
    vec![
        CStmt::If {
            cond: CExpr::Ident("one_line".to_string()),
            then_body: vec![
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(i_id.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    },
                    then_body: vec![call_fmt_cstr(w, ", ")],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        w.clone(),
                        elem_expr.clone(),
                        CExpr::Ident("indent".to_string()),
                        CExpr::BoolLit(true),
                    ],
                }),
            ],
            else_body: vec![
                CStmt::VarDecl {
                    name: "im".to_string(),
                    ty: CType::Named("denim_rt_fmt_writer".to_string()),
                    init: CInit::Expr(CExpr::Call {
                        callee: "denim_rt_fmt_writer_measure".to_string(),
                        args: vec![CExpr::IntLit(0, IntKind::I32)],
                    }),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        CExpr::AddrOf(Box::new(im_id)),
                        elem_expr.clone(),
                        child_ind.clone(),
                        CExpr::BoolLit(true),
                    ],
                }),
                CStmt::If {
                    cond: CExpr::BoolNot(Box::new(first_id.clone())),
                    then_body: vec![CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Gt,
                            lhs: Box::new(projected_col),
                            rhs: Box::new(CExpr::IntLit(80, IntKind::I32)),
                        },
                        then_body: vec![call_nl_indent(w, child_ind.clone())],
                        else_body: vec![call_fmt_cstr(w, " ")],
                    }],
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::Call {
                    callee: elem_fn.to_string(),
                    args: vec![
                        w.clone(),
                        elem_expr.clone(),
                        child_ind,
                        CExpr::BoolLit(true),
                    ],
                }),
                call_fmt_cstr(w, ","),
                CStmt::Assign {
                    lhs: first_id,
                    rhs: CExpr::BoolLit(false),
                },
            ],
        },
        CStmt::Assign {
            lhs: i_id.clone(),
            rhs: CExpr::WrapArith {
                op: CWrapOp::Add,
                kind: IntKind::Int,
                lhs: Box::new(i_id.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
            },
        },
    ]
}

fn emit_dbg_seq_tail(w: &CExpr, n_id: &CExpr, show_id: &CExpr, body: &mut Vec<CStmt>) {
    let more_expr = CExpr::WrapArith {
        op: CWrapOp::Sub,
        kind: IntKind::Int,
        lhs: Box::new(n_id.clone()),
        rhs: Box::new(show_id.clone()),
    };
    body.push(CStmt::If {
        cond: CExpr::Cmp {
            op: CCmpOp::Gt,
            lhs: Box::new(n_id.clone()),
            rhs: Box::new(show_id.clone()),
        },
        then_body: vec![
            CStmt::If {
                cond: CExpr::Ident("one_line".to_string()),
                then_body: vec![call_fmt_cstr(w, ", ... ")],
                else_body: vec![call_nl_indent(w, indent_plus_4()), call_fmt_cstr(w, "... ")],
            },
            call_fmt_int(w, more_expr, IntKind::Int),
            call_fmt_cstr(w, " more"),
        ],
        else_body: Vec::new(),
    });
    body.push(CStmt::If {
        cond: CExpr::BoolNot(Box::new(CExpr::Ident("one_line".to_string()))),
        then_body: vec![call_nl_indent(w, CExpr::Ident("indent".to_string()))],
        else_body: Vec::new(),
    });
    body.push(call_fmt_cstr(w, "]"));
}
