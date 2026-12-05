//! C11 AST emission for M4a `std` intrinsics and `main() -> Result[void, E]` error output.

use proto_mir::{MirFn, MirType, Operand, StdIntrinsic};
use proto_sema::IntKind;

use crate::c_ast::{CCmpOp, CExpr, CFmtPart, CFn, CInit, CStmt, CType, StdRuntimeHelper};

use super::{Emitter, field_access, field_access_ptr};

impl Emitter<'_> {
    /// Marks the C runtime headers needed when the capability context is emitted.
    pub(super) fn mark_cap_context_needed(&mut self) {
        self.needs_cap_context = true;
        self.needs_errno_h = true;
        self.needs_stdio_h = true;
        self.needs_stdlib_h = true;
        self.needs_stddef_h = true;
        self.needs_string_h = true;
        self.ensure_str_type();
    }

    pub(super) fn emit_std_intrinsic_rvalue(
        &mut self,
        f: &MirFn,
        kind: StdIntrinsic,
        args: &[Operand],
        ret_ty: &MirType,
    ) -> CExpr {
        let c_args: Vec<CExpr> = args.iter().map(|a| self.emit_operand(f, a)).collect();
        match kind {
            StdIntrinsic::IoStdout => self.emit_io_std_stream(ret_ty, 1),
            StdIntrinsic::IoStderr => self.emit_io_std_stream(ret_ty, 2),
            StdIntrinsic::IoStdin => self.emit_io_std_stream(ret_ty, 0),
            StdIntrinsic::StreamWrite => {
                self.mark_std_io_needed();
                self.std_helpers.insert(StdRuntimeHelper::StreamWrite);
                let helper = self.ensure_stream_write_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::StreamRead => {
                self.mark_std_io_needed();
                self.std_helpers.insert(StdRuntimeHelper::StreamRead);
                let helper = self.ensure_stream_read_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::StreamClose => {
                self.mark_std_io_needed();
                self.std_helpers.insert(StdRuntimeHelper::StreamClose);
                let helper = self.ensure_stream_close_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::OsArgs => {
                self.mark_std_os_needed();
                self.needs_argv = true;
                let helper = self.ensure_os_args_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: Vec::new(),
                }
            }
            StdIntrinsic::OsVar => {
                self.mark_std_os_needed();
                self.mark_cap_context_needed();
                self.std_helpers.insert(StdRuntimeHelper::OsVar);
                let helper = self.ensure_os_var_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::FsRead => {
                self.mark_cap_context_needed();
                self.std_helpers.insert(StdRuntimeHelper::FsRead);
                let helper = self.ensure_fs_read_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::FsWrite => {
                self.mark_cap_context_needed();
                self.std_helpers.insert(StdRuntimeHelper::FsWrite);
                let helper = self.ensure_fs_write_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::FakeDiskAdd => {
                self.mark_cap_context_needed();
                self.std_helpers.insert(StdRuntimeHelper::FakeDiskAdd);
                CExpr::Call {
                    callee: "proto_rt_fake_disk_add".to_string(),
                    args: c_args,
                }
            }
            StdIntrinsic::FakeDiskFs => {
                self.mark_cap_context_needed();
                self.std_helpers.insert(StdRuntimeHelper::FakeDiskFs);
                CExpr::Call {
                    callee: "proto_rt_fake_disk_fs".to_string(),
                    args: c_args,
                }
            }
            StdIntrinsic::MemHeap
            | StdIntrinsic::AllocNone
            | StdIntrinsic::MemArenaNew
            | StdIntrinsic::MemArenaAlloc
            | StdIntrinsic::MemArenaReset
            | StdIntrinsic::MemFixedNew
            | StdIntrinsic::MemFixedAlloc
            | StdIntrinsic::MemFixedReset
            | StdIntrinsic::MemLimitNew
            | StdIntrinsic::MemLimitAlloc
            | StdIntrinsic::MemLimitUsed => self.emit_mem_intrinsic_rvalue(kind, c_args),
        }
    }

    fn emit_mem_intrinsic_rvalue(&mut self, kind: StdIntrinsic, c_args: Vec<CExpr>) -> CExpr {
        self.mark_cap_context_needed();
        let (helper, callee) = match kind {
            StdIntrinsic::MemHeap => (StdRuntimeHelper::MemHeap, "proto_rt_mem_heap"),
            StdIntrinsic::AllocNone => (StdRuntimeHelper::AllocNone, "proto_rt_alloc_none"),
            StdIntrinsic::MemArenaNew => (StdRuntimeHelper::MemArena, "proto_rt_mem_arena_new"),
            StdIntrinsic::MemArenaAlloc => {
                self.std_helpers.insert(StdRuntimeHelper::MemArena);
                (StdRuntimeHelper::MemArenaAlloc, "proto_rt_mem_arena_alloc")
            }
            StdIntrinsic::MemArenaReset => {
                self.std_helpers.insert(StdRuntimeHelper::MemArena);
                (StdRuntimeHelper::MemArenaReset, "proto_rt_mem_arena_reset")
            }
            StdIntrinsic::MemFixedNew => (StdRuntimeHelper::MemFixed, "proto_rt_mem_fixed_new"),
            StdIntrinsic::MemFixedAlloc => {
                self.std_helpers.insert(StdRuntimeHelper::MemFixed);
                (StdRuntimeHelper::MemFixedAlloc, "proto_rt_mem_fixed_alloc")
            }
            StdIntrinsic::MemFixedReset => {
                self.std_helpers.insert(StdRuntimeHelper::MemFixed);
                (StdRuntimeHelper::MemFixedReset, "proto_rt_mem_fixed_reset")
            }
            StdIntrinsic::MemLimitNew => (StdRuntimeHelper::MemLimit, "proto_rt_mem_limit_new"),
            StdIntrinsic::MemLimitAlloc => {
                self.std_helpers.insert(StdRuntimeHelper::MemLimit);
                (StdRuntimeHelper::MemLimitAlloc, "proto_rt_mem_limit_alloc")
            }
            StdIntrinsic::MemLimitUsed => {
                self.std_helpers.insert(StdRuntimeHelper::MemLimit);
                (StdRuntimeHelper::MemLimitUsed, "proto_rt_mem_limit_used")
            }
            _ => unreachable!("non-mem intrinsic"),
        };
        self.std_helpers.insert(helper);
        CExpr::Call {
            callee: callee.to_string(),
            args: c_args,
        }
    }

    pub(super) fn mark_std_io_needed(&mut self) {
        self.needs_stdio_h = true;
        self.needs_stddef_h = true;
        self.ensure_str_type();
    }

    fn mark_std_os_needed(&mut self) {
        self.needs_stdlib_h = true;
        self.needs_stddef_h = true;
        self.needs_string_h = true;
        self.ensure_str_type();
    }

    fn emit_io_std_stream(&mut self, ret_ty: &MirType, fd: i128) -> CExpr {
        self.mark_std_io_needed();
        let c_ty = self.lower_type(ret_ty);
        CExpr::CompoundLit {
            ty: c_ty,
            init: Box::new(CInit::StructFields(vec![
                ("f_fd".to_string(), CInit::Expr(CExpr::IntLit(fd, IntKind::Int))),
                ("f_owned".to_string(), CInit::Expr(CExpr::BoolLit(false))),
            ])),
        }
    }

    fn ensure_stream_write_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_wrap_swrite_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let body = build_int_result_wrapper_body(
            &res_ty,
            "proto_rt_stream_write_raw",
            vec![
                CExpr::Ident("fd".to_string()),
                CExpr::Ident("data".to_string()),
                CExpr::AddrOf(Box::new(CExpr::Ident("out_n".to_string()))),
            ],
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("fd".to_string(), CType::Int(IntKind::Int)),
                ("data".to_string(), str_ty),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("out_n".to_string(), CType::Int(IntKind::Int)),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_stream_read_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_wrap_sread_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let view_u8 = self.lower_type(&MirType::View {
            elem: Box::new(MirType::Int(IntKind::U8)),
        });
        let buf_id = CExpr::Ident("buf".to_string());
        let body = build_int_result_wrapper_body(
            &res_ty,
            "proto_rt_stream_read_raw",
            vec![
                CExpr::Ident("fd".to_string()),
                field_access_ptr(buf_id.clone(), "data"),
                field_access_ptr(buf_id, "len"),
                CExpr::AddrOf(Box::new(CExpr::Ident("out_n".to_string()))),
            ],
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("fd".to_string(), CType::Int(IntKind::Int)),
                ("buf".to_string(), CType::Ptr(Box::new(view_u8))),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("out_n".to_string(), CType::Int(IntKind::Int)),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_stream_close_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_wrap_sclose_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let stream_sid = self
            .mir
            .structs
            .iter()
            .find(|s| s.pkg.as_deref() == Some("std_io") && s.name == "Stream")
            .map_or(proto_sema::StructId(0), |s| s.id);
        let stream_ty = self.lower_type(&MirType::Struct(stream_sid));
        let s_id = CExpr::Ident("s".to_string());
        let body = build_void_result_wrapper_body(
            "proto_rt_stream_close_raw",
            vec![
                field_access(s_id.clone(), "f_fd"),
                field_access(s_id, "f_owned"),
            ],
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("s".to_string(), stream_ty)],
            ret: res_ty.clone(),
            locals: vec![
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_os_args_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_wrap_os_args_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let view_ty = self.lower_type(ret_ty);
        let sentinel = self.ensure_empty_view_sentinel(&MirType::String);
        let body = vec![
            CStmt::If {
                cond: CExpr::LogicalAnd(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(CExpr::Ident("proto_rt_argv_len".to_string())),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(CExpr::Ident("proto_rt_argv_buf".to_string())),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::CompoundLit {
                    ty: view_ty.clone(),
                    init: Box::new(CInit::StructFields(vec![
                        ("data".to_string(), CInit::Expr(CExpr::Ident("proto_rt_argv_buf".to_string()))),
                        ("len".to_string(), CInit::Expr(CExpr::Ident("proto_rt_argv_len".to_string()))),
                    ])),
                }))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: view_ty.clone(),
                init: Box::new(CInit::StructFields(vec![
                    ("data".to_string(), CInit::Expr(CExpr::AddrOf(Box::new(CExpr::Ident(sentinel))))),
                    ("len".to_string(), CInit::Expr(CExpr::IntLit(0, IntKind::Int))),
                ])),
            })),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: Vec::new(),
            ret: view_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_os_var_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_wrap_os_var_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let opt_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Call {
                    callee: "proto_rt_os_var_raw".to_string(),
                    args: vec![
                        CExpr::Ident("name".to_string()),
                        CExpr::AddrOf(Box::new(CExpr::Ident("val".to_string()))),
                    ],
                },
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag"),
                        rhs: CExpr::IntLit(1, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(field_access(res_id.clone(), "data"), "some"),
                            "f_0",
                        ),
                        rhs: CExpr::Ident("val".to_string()),
                    },
                ],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("name".to_string(), str_ty.clone())],
            ret: opt_ty.clone(),
            locals: vec![("val".to_string(), str_ty), ("res".to_string(), opt_ty)],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_read_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_wrap_fs_read_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "proto_rt_fs_read_raw".to_string(),
                    args: vec![
                        CExpr::Ident("path".to_string()),
                        CExpr::AddrOf(Box::new(CExpr::Ident("val".to_string()))),
                    ],
                },
            },
            CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(rc_id.clone()),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
                },
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag"),
                        rhs: CExpr::IntLit(0, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(field_access(res_id.clone(), "data"), "ok"),
                            "f_0",
                        ),
                        rhs: CExpr::Ident("val".to_string()),
                    },
                ],
                else_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag"),
                        rhs: CExpr::IntLit(1, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(
                                field_access(field_access(res_id.clone(), "data"), "err"),
                                "f_0",
                            ),
                            "tag",
                        ),
                        rhs: CExpr::IntCast {
                            to: IntKind::U8,
                            expr: Box::new(rc_id),
                        },
                    },
                ],
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("path".to_string(), str_ty.clone())],
            ret: res_ty.clone(),
            locals: vec![
                ("val".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_write_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("proto_rt_wrap_fs_write_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let body = build_void_result_wrapper_body(
            "proto_rt_fs_write_raw",
            vec![
                CExpr::Ident("path".to_string()),
                CExpr::Ident("data".to_string()),
            ],
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("data".to_string(), str_ty),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    /// Emits stderr printing for an `Err(e)` returned by `fn main() -> Result[void, E]` (`CAP-07`).
    pub(super) fn emit_main_err_print(
        &mut self,
        err_ty: &MirType,
        res_ident: &str,
        out: &mut Vec<CStmt>,
    ) {
        let err_val = field_access(
            field_access(
                field_access(CExpr::Ident(res_ident.to_string()), "data"),
                "err",
            ),
            "f_0",
        );
        self.emit_main_err_val_print(err_ty, err_val, out);
    }

    fn emit_main_err_set_print(
        &mut self,
        eid: proto_mir::EnumId,
        edef: &proto_mir::MirEnum,
        err_val: CExpr,
        out: &mut Vec<CStmt>,
    ) {
        let tag_expr = field_access(err_val.clone(), "tag");
        let tag_k = self.enum_tag_kind_of(eid);
        let mut chain: Vec<CStmt> = Vec::new();
        for (v_idx, variant) in edef.variants.iter().enumerate().rev() {
            let mut then_body = Vec::new();
            if let Some(f0) = variant.fields.first() {
                let inner_val = field_access(
                    field_access(
                        field_access(err_val.clone(), "data"),
                        &format!("v_{v_idx}"),
                    ),
                    &format!("f_{}", f0.name),
                );
                self.emit_main_err_val_print(&f0.ty, inner_val, &mut then_body);
            }
            chain = vec![CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(tag_expr.clone()),
                    rhs: Box::new(CExpr::IntLit(
                        i128::try_from(v_idx + 1).unwrap_or(1),
                        tag_k,
                    )),
                },
                then_body,
                else_body: chain,
            }];
        }
        out.extend(chain);
    }

    fn emit_main_err_val_print(
        &mut self,
        err_ty: &MirType,
        err_val: CExpr,
        out: &mut Vec<CStmt>,
    ) {
        self.needs_stdio_h = true;
        match err_ty {
            MirType::Enum(eid) => {
                let edef = self.mir.enums[eid.0].clone();
                if edef.is_error_set {
                    self.emit_main_err_set_print(*eid, &edef, err_val, out);
                    return;
                }
                let display_enum = match &edef.pkg {
                    Some(pkg) => format!("{}.{}", pkg.strip_prefix("std_").unwrap_or(pkg), edef.name),
                    None => edef.name.clone(),
                };
                let tag_expr = field_access(err_val, "tag");
                let tag_k = self.enum_tag_kind_of(*eid);
                let mut chain: Vec<CStmt> = vec![CStmt::FprintfStderr {
                    fmt_parts: vec![CFmtPart::Literal(format!("error: {display_enum}\n"))],
                    args: Vec::new(),
                }];
                for (v_idx, variant) in edef.variants.iter().enumerate().rev() {
                    let msg = format!("error: {display_enum}.{}\n", variant.name);
                    let then_body = vec![CStmt::FprintfStderr {
                        fmt_parts: vec![CFmtPart::Literal(msg)],
                        args: Vec::new(),
                    }];
                    chain = vec![CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(tag_expr.clone()),
                            rhs: Box::new(CExpr::IntLit(i128::try_from(v_idx + 1).unwrap_or(1), tag_k)),
                        },
                        then_body,
                        else_body: chain,
                    }];
                }
                out.extend(chain);
            }
            MirType::Struct(sid) => {
                let sdef = &self.mir.structs[sid.0];
                let display = match &sdef.pkg {
                    Some(pkg) => format!("{}.{}", pkg.strip_prefix("std_").unwrap_or(pkg), sdef.name),
                    None => sdef.name.clone(),
                };
                out.push(CStmt::FprintfStderr {
                    fmt_parts: vec![CFmtPart::Literal(format!("error: {display}\n"))],
                    args: Vec::new(),
                });
            }
            MirType::String => {
                out.push(CStmt::FprintfStderr {
                    fmt_parts: vec![CFmtPart::Literal("error: %.*s\n".to_string())],
                    args: vec![
                        CExpr::CastToCInt(Box::new(field_access(err_val.clone(), "len"))),
                        field_access(err_val, "data"),
                    ],
                });
            }
            MirType::Int(k) => {
                self.needs_inttypes_h = true;
                out.push(CStmt::FprintfStderr {
                    fmt_parts: vec![
                        CFmtPart::Literal("error: %".to_string()),
                        CFmtPart::Macro(int_fmt_macro(*k)),
                        CFmtPart::Literal("\n".to_string()),
                    ],
                    args: vec![err_val],
                });
            }
            MirType::Bool => {
                out.push(CStmt::FprintfStderr {
                    fmt_parts: vec![CFmtPart::Literal("error: %s\n".to_string())],
                    args: vec![CExpr::Ternary {
                        cond: Box::new(err_val),
                        then_expr: Box::new(CExpr::StringLit("true".to_string())),
                        else_expr: Box::new(CExpr::StringLit("false".to_string())),
                    }],
                });
            }
            _ => {
                out.push(CStmt::FprintfStderr {
                    fmt_parts: vec![CFmtPart::Literal("error\n".to_string())],
                    args: Vec::new(),
                });
            }
        }
    }
}

fn int_fmt_macro(k: IntKind) -> &'static str {
    match k {
        IntKind::Int => "PRIdPTR",
        IntKind::I8 => "PRId8",
        IntKind::I16 => "PRId16",
        IntKind::I32 => "PRId32",
        IntKind::I64 => "PRId64",
        IntKind::U8 | IntKind::W8 => "PRIu8",
        IntKind::U16 | IntKind::W16 => "PRIu16",
        IntKind::U32 | IntKind::W32 => "PRIu32",
        IntKind::U64 | IntKind::W64 => "PRIu64",
    }
}

fn build_int_result_wrapper_body(_res_ty: &CType, callee: &str, args: Vec<CExpr>) -> Vec<CStmt> {
    let res_id = CExpr::Ident("res".to_string());
    let rc_id = CExpr::Ident("rc".to_string());
    vec![
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::Call {
                callee: callee.to_string(),
                args,
            },
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
            },
            then_body: vec![
                CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag"),
                    rhs: CExpr::IntLit(0, IntKind::U8),
                },
                CStmt::Assign {
                    lhs: field_access(
                        field_access(field_access(res_id.clone(), "data"), "ok"),
                        "f_0",
                    ),
                    rhs: CExpr::Ident("out_n".to_string()),
                },
            ],
            else_body: vec![
                CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag"),
                    rhs: CExpr::IntLit(1, IntKind::U8),
                },
                CStmt::Assign {
                    lhs: field_access(
                        field_access(
                            field_access(field_access(res_id.clone(), "data"), "err"),
                            "f_0",
                        ),
                        "tag",
                    ),
                    rhs: CExpr::IntCast {
                        to: IntKind::U8,
                        expr: Box::new(rc_id),
                    },
                },
            ],
        },
        CStmt::Return(Some(res_id)),
    ]
}

fn build_void_result_wrapper_body(callee: &str, args: Vec<CExpr>) -> Vec<CStmt> {
    let res_id = CExpr::Ident("res".to_string());
    let rc_id = CExpr::Ident("rc".to_string());
    vec![
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::Call {
                callee: callee.to_string(),
                args,
            },
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
            },
            then_body: vec![CStmt::Assign {
                lhs: field_access(res_id.clone(), "tag"),
                rhs: CExpr::IntLit(0, IntKind::U8),
            }],
            else_body: vec![
                CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag"),
                    rhs: CExpr::IntLit(1, IntKind::U8),
                },
                CStmt::Assign {
                    lhs: field_access(
                        field_access(
                            field_access(field_access(res_id.clone(), "data"), "err"),
                            "f_0",
                        ),
                        "tag",
                    ),
                    rhs: CExpr::IntCast {
                        to: IntKind::U8,
                        expr: Box::new(rc_id),
                    },
                },
            ],
        },
        CStmt::Return(Some(res_id)),
    ]
}
