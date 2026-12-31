//! C11 AST emission for M4a `std` intrinsics and `main() -> Result[void, E]` error output.

use crate::c_ast::CTree;
use crate::c_ast::child;
use denim_mir::{MirFn, MirType, Operand, StdIntrinsic};
use denim_sema::{FloatKind, IntKind};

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
        use StdIntrinsic as I;
        use StdRuntimeHelper as H;

        let mut c_args: Vec<CExpr> = args.iter().map(|a| self.emit_operand(f, a)).collect();
        // The type a float intrinsic works on: of what it is given, or of what it returns.
        let arg_fk = match args.first() {
            Some(Operand::Copy(p) | Operand::Move(p)) => p.ty.as_float().unwrap_or(FloatKind::F64),
            _ => FloatKind::F64,
        };
        let ret_fk = ret_ty.as_float().unwrap_or(FloatKind::F64);
        match kind {
            I::StreamWrite => {
                self.mark_std_io_needed();
                self.std_helpers.insert(H::StreamWrite);
                CExpr::call_in(self.ensure_stream_write_wrapper(ret_ty), c_args, &self.tree)
            }
            I::StreamRead => {
                self.mark_std_io_needed();
                self.std_helpers.insert(H::StreamRead);
                CExpr::call_in(self.ensure_stream_read_wrapper(ret_ty), c_args, &self.tree)
            }
            I::StreamClose => {
                self.mark_std_io_needed();
                self.std_helpers.insert(H::StreamClose);
                CExpr::call_in(self.ensure_stream_close_wrapper(ret_ty), c_args, &self.tree)
            }
            I::OsArgs => {
                self.mark_std_os_needed();
                self.needs_argv = true;
                CExpr::call_in(self.ensure_os_args_wrapper(ret_ty), Vec::new(), &self.tree)
            }
            I::OsExit => {
                self.needs_stdlib_h = true;
                self.std_helpers.insert(H::OsExit);
                CExpr::call_in("denim_rt_os_exit", c_args, &self.tree)
            }
            I::TargetOs => unreachable!("`denim-lower` folds `target.os`"),
            I::FsExists => {
                self.mark_fs_needed(H::FsExists);
                CExpr::call_in("denim_rt_fs_exists_raw", c_args, &self.tree)
            }
            I::FsIsDir => {
                self.mark_fs_needed(H::FsIsDir);
                CExpr::call_in("denim_rt_fs_is_dir_raw", c_args, &self.tree)
            }
            I::FsStat => {
                self.mark_fs_needed_with_str(H::FsStat);
                CExpr::call_in(self.ensure_fs_stat_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsRead => {
                self.mark_fs_needed_with_str(H::FsRead);
                CExpr::call_in(self.ensure_fs_read_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsWrite => {
                self.mark_fs_needed_with_str(H::FsWrite);
                CExpr::call_in(self.ensure_fs_write_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsOpen => {
                self.mark_cap_context_needed();
                self.mark_std_io_needed();
                self.mark_fs_needed_with_str(H::FsOpen);
                CExpr::call_in(self.ensure_fs_open_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsDir => {
                self.mark_fs_needed_with_str(H::FsDir);
                CExpr::call_in(self.ensure_fs_dir_open_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsDirNext => {
                self.mark_fs_needed(H::FsDir);
                CExpr::call_in(self.ensure_fs_dir_next_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsLink => {
                self.mark_fs_needed_with_str(H::FsLink);
                CExpr::call_in(self.ensure_fs_link_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsReadLink => {
                self.mark_fs_needed_with_str(H::FsReadLink);
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                let helper = self.ensure_fs_str_result_wrapper(
                    ret_ty,
                    "read_link",
                    "denim_rt_fs_read_link_raw",
                );
                CExpr::call_in(helper, c_args, &self.tree)
            }
            I::FsSetMode => {
                self.mark_fs_needed_with_str(H::FsSetMode);
                CExpr::call_in(self.ensure_fs_set_mode_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FsSetLen => {
                self.mark_fs_needed_with_str(H::FsSetLen);
                CExpr::call_in(self.ensure_fs_set_len_wrapper(ret_ty), c_args, &self.tree)
            }
            // The temporary folder of a simulated disk has no error to copy a path into.
            I::FsTempDir => {
                self.mark_fs_needed(H::FsTempDir);
                CExpr::call_in("denim_rt_fs_temp_dir_raw", c_args, &self.tree)
            }
            I::SimDiskNew => {
                self.mark_fs_needed(H::SimDiskNew);
                CExpr::call_in("denim_rt_sim_disk_new", Vec::new(), &self.tree)
            }
            I::SimDiskAdd => {
                self.mark_fs_needed(H::SimDiskAdd);
                CExpr::call_in("denim_rt_sim_disk_add", c_args, &self.tree)
            }
            I::SimDiskFs => {
                self.mark_fs_needed(H::SimDiskFs);
                CExpr::call_in("denim_rt_sim_disk_fs", c_args, &self.tree)
            }
            I::BytesToStr => self.emit_bytes_to_str_rvalue(&c_args[0]),
            I::BytesIntoStr => {
                CExpr::call_in(self.ensure_bytes_into_str_helper(), c_args, &self.tree)
            }
            I::ListCap => field_access_ptr(c_args[0].clone(), "cap", &mut self.tree),
            I::FmtWriterWriteStr => {
                let w = self.fmt_writer_ptr(&c_args[0]);
                self.ensure_str_type();
                self.std_helpers.insert(H::FmtStr);
                CExpr::call_in("denim_rt_fmt_str", vec![w, c_args.remove(1)], &self.tree)
            }
            I::FmtWriterWriteBytes => self.fmt_writer_write_bytes(&c_args[0], c_args[1].clone()),
            I::FmtWriterWriteByte => {
                let w = self.fmt_writer_ptr(&c_args[0]);
                self.std_helpers.insert(H::FmtWriteByte);
                CExpr::call_in(
                    "denim_rt_fmt_write_byte",
                    vec![w, c_args.remove(1)],
                    &self.tree,
                )
            }
            I::MemHeap => {
                self.mark_mem_needed(H::MemHeap);
                CExpr::call_in("denim_rt_mem_heap", c_args, &self.tree)
            }
            I::AllocNone => {
                self.mark_mem_needed(H::AllocNone);
                CExpr::call_in("denim_rt_alloc_none", c_args, &self.tree)
            }
            I::AllocCurrent => {
                self.mark_mem_needed(H::AllocCurrent);
                self.std_helpers.insert(H::CurAlloc);
                CExpr::call_in("denim_rt_alloc_current", c_args, &self.tree)
            }
            I::AllocFrom => {
                self.mark_alloc_from_needed();
                CExpr::call_in("denim_rt_alloc_from", c_args, &self.tree)
            }
            I::AllocThrough => {
                self.mark_mem_needed(H::AllocThrough);
                self.needs_trap = true;
                CExpr::call_in("denim_rt_alloc_through", c_args, &self.tree)
            }
            I::IntToFloat => CExpr::cast(
                CType::Float(ret_fk),
                child(c_args.remove(0), &mut self.tree),
            ),
            I::FloatToFloat if (arg_fk, ret_fk) == (FloatKind::F64, FloatKind::F32) => {
                self.float_call(FloatKind::F64, "to_f32", c_args)
            }
            I::FloatToFloat => CExpr::cast(
                CType::Float(ret_fk),
                child(c_args.remove(0), &mut self.tree),
            ),
            I::FloatInIntRange => self.float_call(arg_fk, "in_int_range", c_args),
            I::FloatToInt => CExpr::cast(
                CType::Int(ret_ty.as_int().unwrap_or(IntKind::Int)),
                child(self.float_call(arg_fk, "trunc", c_args), &mut self.tree),
            ),
            I::FloatCheckedInt => {
                self.std_helpers.insert(H::FloatOps);
                CExpr::call_in(
                    self.ensure_float_checked_int_helper(arg_fk, ret_ty),
                    c_args,
                    &self.tree,
                )
            }
            I::ParseF64 => {
                self.ensure_str_type();
                self.std_helpers.insert(H::FloatParseF64);
                CExpr::call_in(self.ensure_parse_f64_wrapper(ret_ty), c_args, &self.tree)
            }
            I::FloatSqrt => self.float_call(ret_fk, "sqrt", c_args),
            I::FloatAbs => self.float_call(ret_fk, "abs", c_args),
            I::FloatFloor => self.float_call(ret_fk, "floor", c_args),
            I::FloatCeil => self.float_call(ret_fk, "ceil", c_args),
            I::FloatTrunc => self.float_call(ret_fk, "trunc", c_args),
            I::FloatRound => self.float_call(ret_fk, "round", c_args),
            I::FloatIsNan => self.float_call(arg_fk, "is_nan", c_args),
            I::FloatIsFinite => self.float_call(arg_fk, "is_finite", c_args),
            I::FloatTotalLt => self.float_call(arg_fk, "total_lt", c_args),
            I::FloatFromBits => self.float_call(ret_fk, "from_bits", c_args),
            I::FloatToBits => {
                let fk = match ret_ty.as_int() {
                    Some(IntKind::U32) => FloatKind::F32,
                    _ => FloatKind::F64,
                };
                self.float_call(fk, "to_bits", c_args)
            }
        }
    }

    fn mark_fs_needed(&mut self, helper: StdRuntimeHelper) {
        self.mark_cap_context_needed();
        self.std_helpers.insert(helper);
    }

    /// For a file call whose error copies the path.
    fn mark_fs_needed_with_str(&mut self, helper: StdRuntimeHelper) {
        self.mark_fs_needed(helper);
        self.std_helpers.insert(StdRuntimeHelper::StrClone);
    }

    fn mark_mem_needed(&mut self, helper: StdRuntimeHelper) {
        self.mark_cap_context_needed();
        self.std_helpers.insert(helper);
    }

    /// `mem.from` also needs the C name of the program's own allocator header.
    fn mark_alloc_from_needed(&mut self) {
        self.mark_mem_needed(StdRuntimeHelper::AllocFrom);
        self.std_helpers.insert(StdRuntimeHelper::AllocNone);
        self.needs_stddef_h = true;
        self.needs_trap = true;
        if self.alloc_hdr_c_name.is_none()
            && let Some(s) = self
                .mir
                .structs
                .iter()
                .find(|s| s.pkg.as_deref() == Some("std_mem") && s.name == "AllocHeader")
        {
            self.alloc_hdr_c_name = Some(self.struct_c_name(s.id));
        }
    }

    fn fmt_writer_write_bytes(&mut self, writer: &CExpr, bytes: CExpr) -> CExpr {
        let w = self.fmt_writer_ptr(writer);
        let data = CExpr::cast(
            CType::ConstCharPtr,
            child(
                field_access(bytes.clone(), "data", &mut self.tree),
                &mut self.tree,
            ),
        );
        let len = field_access(bytes, "len", &mut self.tree);
        let len = CExpr::cast_to_size(child(len, &mut self.tree));
        CExpr::call_in("denim_rt_fmt_write_bytes", vec![w, data, len], &self.tree)
    }

    fn fmt_writer_ptr(&mut self, writer: &CExpr) -> CExpr {
        self.mark_fmt_writer_needed();
        CExpr::cast(
            CType::Ptr(child(
                CType::Named("denim_rt_fmt_writer".to_string()),
                &mut self.tree,
            )),
            child(writer.clone(), &mut self.tree),
        )
    }

    fn float_call(&mut self, fk: FloatKind, name: &str, args: Vec<CExpr>) -> CExpr {
        self.std_helpers.insert(StdRuntimeHelper::FloatOps);
        let prefix = match fk {
            FloatKind::F64 => "denim_rt_f64",
            FloatKind::F32 => "denim_rt_f32",
        };
        let ty = match name {
            "is_nan" | "is_finite" | "total_lt" | "in_int_range" => CType::Bool,
            "to_bits" => CType::Int(match fk {
                FloatKind::F64 => IntKind::U64,
                FloatKind::F32 => IntKind::U32,
            }),
            _ => CType::Float(fk),
        };
        CExpr::call(format!("{prefix}_{name}"), args, ty)
    }

    fn ensure_float_checked_int_helper(&mut self, fk: FloatKind, ret_ty: &MirType) -> String {
        let prefix = match fk {
            FloatKind::F64 => "f64",
            FloatKind::F32 => "f32",
        };
        let fn_name = format!("denim_rt_{prefix}_checked_int_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let opt_ty = self.lower_type(ret_ty);
        let x_id = CExpr::ident("x", CType::Float(fk));
        let res_id = CExpr::ident("res", opt_ty.clone());
        let body = vec![
            CStmt::If {
                cond: CExpr::call(
                    format!("denim_rt_{prefix}_in_int_range"),
                    vec![x_id.clone(), CExpr::int(0, IntKind::U8)],
                    CType::Bool,
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(1, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(
                                field_access(res_id.clone(), "data", &mut self.tree),
                                "some",
                                &mut self.tree,
                            ),
                            "f_0",
                            &mut self.tree,
                        ),
                        rhs: CExpr::cast(
                            CType::Int(IntKind::Int),
                            child(
                                CExpr::call(
                                    format!("denim_rt_{prefix}_trunc"),
                                    vec![x_id],
                                    CType::Float(fk),
                                ),
                                &mut self.tree,
                            ),
                        ),
                    },
                ],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("x".to_string(), CType::Float(fk))],
            ret: opt_ty.clone(),
            locals: vec![("res".to_string(), opt_ty.clone())],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_parse_f64_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_parse_f64_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let s_id = CExpr::ident("s", CType::Named("denim_rt_str".to_string()));
        let res_id = CExpr::ident("res", res_ty.clone());
        let val_id = CExpr::ident("val", CType::Float(FloatKind::F64));
        let off_id = CExpr::ident("off", CType::Int(IntKind::Int));
        let rc_id = CExpr::ident("rc", CType::CInt);
        let err_obj = field_access(
            field_access(
                field_access(res_id.clone(), "data", &mut self.tree),
                "err",
                &mut self.tree,
            ),
            "f_0",
            &mut self.tree,
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_parse_f64_raw".to_string(),
                    vec![
                        field_access(s_id.clone(), "data", &mut self.tree),
                        CExpr::cast_to_size(child(
                            field_access(s_id, "len", &mut self.tree),
                            &mut self.tree,
                        )),
                        CExpr::addr_of(child(val_id.clone(), &mut self.tree), &mut self.tree),
                        CExpr::addr_of(child(off_id.clone(), &mut self.tree), &mut self.tree),
                    ],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(0, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(
                                field_access(res_id.clone(), "data", &mut self.tree),
                                "ok",
                                &mut self.tree,
                            ),
                            "f_0",
                            &mut self.tree,
                        ),
                        rhs: val_id,
                    },
                ],
                else_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(1, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(err_obj.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int_cast(child(rc_id.clone(), &mut self.tree), IntKind::U8),
                    },
                    CStmt::If {
                        cond: CExpr::cmp(
                            CCmpOp::Eq,
                            child(rc_id, &mut self.tree),
                            child(CExpr::int(2, IntKind::I32), &mut self.tree),
                        ),
                        then_body: vec![CStmt::Assign {
                            lhs: field_access(
                                field_access(
                                    field_access(err_obj, "data", &mut self.tree),
                                    "v_1",
                                    &mut self.tree,
                                ),
                                "f_offset",
                                &mut self.tree,
                            ),
                            rhs: off_id,
                        }],
                        else_body: Vec::new(),
                    },
                ],
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("s".to_string(), CType::Named("denim_rt_str".to_string()))],
            ret: res_ty.clone(),
            locals: vec![
                ("res".to_string(), res_ty.clone()),
                ("val".to_string(), CType::Float(FloatKind::F64)),
                ("off".to_string(), CType::Int(IntKind::Int)),
                ("rc".to_string(), CType::CInt),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn emit_bytes_to_str_rvalue(&mut self, bytes_arg: &CExpr) -> CExpr {
        self.ensure_str_type();
        self.needs_stddef_h = true;
        let data_f = field_access(bytes_arg.clone(), "data", &mut self.tree);
        CExpr::compound(
            CType::Named("denim_rt_str".to_string()),
            child(
                CInit::StructFields(vec![
                    (
                        "data".to_string(),
                        CInit::Expr(CExpr::ternary(
                            child(
                                CExpr::cmp(
                                    CCmpOp::NotEq,
                                    child(data_f.clone(), &mut self.tree),
                                    child(CExpr::null(), &mut self.tree),
                                ),
                                &mut self.tree,
                            ),
                            child(
                                CExpr::cast(CType::ConstCharPtr, child(data_f, &mut self.tree)),
                                &mut self.tree,
                            ),
                            child(CExpr::string(String::new()), &mut self.tree),
                            &self.tree,
                        )),
                    ),
                    (
                        "len".to_string(),
                        CInit::Expr(field_access(bytes_arg.clone(), "len", &mut self.tree)),
                    ),
                    ("alloc".to_string(), CInit::Expr(CExpr::null())),
                ]),
                &mut self.tree,
            ),
        )
    }

    fn ensure_bytes_into_str_helper(&mut self) -> String {
        let fn_name = "denim_rt_bytes_into_str".to_string();
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        self.ensure_str_type();
        self.needs_static_str_alloc = true;
        self.needs_free_fn = true;
        self.needs_stddef_h = true;
        let list_ty = self.lower_type(&MirType::List {
            elem: Box::new(MirType::Int(IntKind::U8)),
        });
        let body = build_bytes_into_str_body(&list_ty, &mut self.tree);
        let helper = CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("b".to_string(), CType::Ptr(child(list_ty, &mut self.tree)))],
            ret: CType::Named("denim_rt_str".to_string()),
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    pub(super) fn mark_std_io_needed(&mut self) {
        self.needs_unistd_h = true;
        self.needs_errno_h = true;
        self.needs_stddef_h = true;
    }

    fn mark_std_os_needed(&mut self) {
        self.needs_stdlib_h = true;
        self.needs_stddef_h = true;
        self.needs_string_h = true;
        self.ensure_str_type();
    }

    fn ensure_stream_write_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_swrite_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let view_u8 = self.lower_type(&MirType::View {
            elem: Box::new(MirType::Int(IntKind::U8)),
        });
        let data_id = CExpr::ident("data", view_u8.clone());
        let body = build_int_result_wrapper_body(
            &res_ty,
            "denim_rt_stream_write_raw",
            vec![
                CExpr::ident("fd", CType::Int(IntKind::Int)),
                CExpr::ident("sim", CType::Int(IntKind::Int)),
                field_access(data_id.clone(), "data", &mut self.tree),
                field_access(data_id, "len", &mut self.tree),
                CExpr::addr_of(
                    child(
                        CExpr::ident("out_n", CType::Int(IntKind::Int)),
                        &mut self.tree,
                    ),
                    &mut self.tree,
                ),
            ],
            &mut self.tree,
        );
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("fd".to_string(), CType::Int(IntKind::Int)),
                ("sim".to_string(), CType::Int(IntKind::Int)),
                ("data".to_string(), view_u8.clone()),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("out_n".to_string(), CType::Int(IntKind::Int)),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_stream_read_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_sread_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let view_u8 = self.lower_type(&MirType::View {
            elem: Box::new(MirType::Int(IntKind::U8)),
        });
        let buf_ty = CType::Ptr(child(view_u8.clone(), &mut self.tree));
        let buf_id = CExpr::ident("buf", buf_ty.clone());
        let body = build_int_result_wrapper_body(
            &res_ty,
            "denim_rt_stream_read_raw",
            vec![
                CExpr::ident("fd", CType::Int(IntKind::Int)),
                CExpr::ident("sim", CType::Int(IntKind::Int)),
                field_access_ptr(buf_id.clone(), "data", &mut self.tree),
                field_access_ptr(buf_id, "len", &mut self.tree),
                CExpr::addr_of(
                    child(
                        CExpr::ident("out_n", CType::Int(IntKind::Int)),
                        &mut self.tree,
                    ),
                    &mut self.tree,
                ),
            ],
            &mut self.tree,
        );
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("fd".to_string(), CType::Int(IntKind::Int)),
                ("sim".to_string(), CType::Int(IntKind::Int)),
                ("buf".to_string(), buf_ty.clone()),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("out_n".to_string(), CType::Int(IntKind::Int)),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_stream_close_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_sclose_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let stream_sid = self
            .mir
            .structs
            .iter()
            .find(|s| s.pkg.as_deref() == Some("std_io") && s.name == "Stream")
            .map_or(denim_sema::StructId(0), |s| s.id);
        let stream_ty = self.lower_type(&MirType::Struct(stream_sid));
        let s_id = CExpr::ident("s", stream_ty.clone());
        let body = build_void_result_wrapper_body(
            &res_ty,
            "denim_rt_stream_close_raw",
            vec![
                field_access(s_id.clone(), "f_fd", &mut self.tree),
                field_access(s_id.clone(), "f_owned", &mut self.tree),
                field_access(s_id, "f_sim", &mut self.tree),
            ],
            &mut self.tree,
        );
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("s".to_string(), stream_ty.clone())],
            ret: res_ty.clone(),
            locals: vec![
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_os_args_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_os_args_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let view_ty = self.lower_type(ret_ty);
        let sentinel = self.ensure_empty_view_sentinel(&MirType::String);
        let body = vec![
            CStmt::If {
                cond: CExpr::and(
                    child(
                        CExpr::cmp(
                            CCmpOp::Gt,
                            child(
                                CExpr::ident("denim_rt_argv_len", CType::Int(IntKind::Int)),
                                &mut self.tree,
                            ),
                            child(CExpr::int(0, IntKind::Int), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                    child(
                        CExpr::cmp(
                            CCmpOp::NotEq,
                            child(
                                CExpr::ident(
                                    "denim_rt_argv_buf",
                                    CType::Ptr(child(
                                        CType::Named("denim_rt_str".to_string()),
                                        &mut self.tree,
                                    )),
                                ),
                                &mut self.tree,
                            ),
                            child(CExpr::null(), &mut self.tree),
                        ),
                        &mut self.tree,
                    ),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::compound(
                    view_ty.clone(),
                    child(
                        CInit::StructFields(vec![
                            (
                                "data".to_string(),
                                CInit::Expr(CExpr::ident(
                                    "denim_rt_argv_buf",
                                    CType::Ptr(child(
                                        CType::Named("denim_rt_str".to_string()),
                                        &mut self.tree,
                                    )),
                                )),
                            ),
                            (
                                "len".to_string(),
                                CInit::Expr(CExpr::ident(
                                    "denim_rt_argv_len",
                                    CType::Int(IntKind::Int),
                                )),
                            ),
                        ]),
                        &mut self.tree,
                    ),
                )))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::compound(
                view_ty.clone(),
                child(
                    CInit::StructFields(vec![
                        (
                            "data".to_string(),
                            CInit::Expr(CExpr::addr_of(
                                child(
                                    CExpr::ident(
                                        sentinel,
                                        CType::Named("denim_rt_str".to_string()),
                                    ),
                                    &mut self.tree,
                                ),
                                &mut self.tree,
                            )),
                        ),
                        ("len".to_string(), CInit::Expr(CExpr::int(0, IntKind::Int))),
                    ]),
                    &mut self.tree,
                ),
            ))),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: Vec::new(),
            ret: view_ty,
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_stat_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_stat_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let path_id = CExpr::ident("path", str_ty.clone());
        let ok_info = field_access(
            field_access(
                field_access(res_id.clone(), "data", &mut self.tree),
                "ok",
                &mut self.tree,
            ),
            "f_0",
            &mut self.tree,
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_stat_raw".to_string(),
                    vec![
                        path_id.clone(),
                        CExpr::addr_of(
                            child(
                                CExpr::ident("kind_tag", CType::Int(IntKind::U8)),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                        CExpr::addr_of(
                            child(CExpr::ident("sz", CType::Int(IntKind::I64)), &mut self.tree),
                            &mut self.tree,
                        ),
                        CExpr::addr_of(
                            child(
                                CExpr::ident("mode", CType::Int(IntKind::U32)),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                        CExpr::addr_of(
                            child(
                                CExpr::ident("mtime_ns", CType::Int(IntKind::I64)),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                    ],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(0, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(ok_info.clone(), "f_kind", &mut self.tree),
                            "tag",
                            &mut self.tree,
                        ),
                        rhs: CExpr::ident("kind_tag", CType::Int(IntKind::U8)),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_info.clone(), "f_size", &mut self.tree),
                        rhs: CExpr::ident("sz", CType::Int(IntKind::I64)),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_info.clone(), "f_mode", &mut self.tree),
                        rhs: CExpr::ident("mode", CType::Int(IntKind::U32)),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_info, "f_modified_ns", &mut self.tree),
                        rhs: CExpr::ident("mtime_ns", CType::Int(IntKind::I64)),
                    },
                ],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("path".to_string(), str_ty.clone())],
            ret: res_ty.clone(),
            locals: vec![
                ("kind_tag".to_string(), CType::Int(IntKind::U8)),
                ("sz".to_string(), CType::Int(IntKind::I64)),
                ("mode".to_string(), CType::Int(IntKind::U32)),
                ("mtime_ns".to_string(), CType::Int(IntKind::I64)),
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_read_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_read_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_read_raw".to_string(),
                    vec![
                        CExpr::ident("path", str_ty.clone()),
                        CExpr::addr_of(
                            child(CExpr::ident("val", str_ty.clone()), &mut self.tree),
                            &mut self.tree,
                        ),
                    ],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(0, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(
                                field_access(res_id.clone(), "data", &mut self.tree),
                                "ok",
                                &mut self.tree,
                            ),
                            "f_0",
                            &mut self.tree,
                        ),
                        rhs: CExpr::ident("val", str_ty.clone()),
                    },
                ],
                else_body: build_fs_err_stmts(
                    &res_id,
                    &rc_id,
                    &CExpr::ident("path", str_ty.clone()),
                    &mut self.tree,
                ),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("path".to_string(), str_ty.clone())],
            ret: res_ty.clone(),
            locals: vec![
                ("val".to_string(), str_ty.clone()),
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_write_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_write_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let path_id = CExpr::ident("path", str_ty.clone());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_write_raw".to_string(),
                    vec![path_id.clone(), CExpr::ident("data", str_ty.clone())],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                    rhs: CExpr::int(0, IntKind::U8),
                }],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("data".to_string(), str_ty.clone()),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_open_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_open_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let path_id = CExpr::ident("path", str_ty.clone());
        let ok_stream = field_access(
            field_access(
                field_access(
                    field_access(res_id.clone(), "data", &mut self.tree),
                    "ok",
                    &mut self.tree,
                ),
                "f_0",
                &mut self.tree,
            ),
            "f_stream",
            &mut self.tree,
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_open_raw".to_string(),
                    vec![
                        path_id.clone(),
                        CExpr::cast(
                            CType::CInt,
                            child(
                                CExpr::ident("how", CType::Int(IntKind::Int)),
                                &mut self.tree,
                            ),
                        ),
                        CExpr::ident("fd_in", CType::Int(IntKind::Int)),
                        CExpr::addr_of(
                            child(CExpr::ident("fd", CType::Int(IntKind::Int)), &mut self.tree),
                            &mut self.tree,
                        ),
                        CExpr::addr_of(
                            child(
                                CExpr::ident("sim", CType::Int(IntKind::Int)),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                    ],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(0, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_stream.clone(), "f_fd", &mut self.tree),
                        rhs: CExpr::ident("fd", CType::Int(IntKind::Int)),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_stream.clone(), "f_owned", &mut self.tree),
                        rhs: CExpr::boolean(true),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_stream, "f_sim", &mut self.tree),
                        rhs: CExpr::ident("sim", CType::Int(IntKind::Int)),
                    },
                ],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("how".to_string(), CType::Int(IntKind::Int)),
                ("fd_in".to_string(), CType::Int(IntKind::Int)),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("fd".to_string(), CType::Int(IntKind::Int)),
                ("sim".to_string(), CType::Int(IntKind::Int)),
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_dir_open_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_dir_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let path_id = CExpr::ident("path", str_ty.clone());
        let ok_dir = field_access(
            field_access(
                field_access(res_id.clone(), "data", &mut self.tree),
                "ok",
                &mut self.tree,
            ),
            "f_0",
            &mut self.tree,
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_dir_open_raw".to_string(),
                    vec![
                        path_id.clone(),
                        CExpr::addr_of(
                            child(CExpr::ident("h", CType::Int(IntKind::Int)), &mut self.tree),
                            &mut self.tree,
                        ),
                    ],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(0, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_dir, "f_handle", &mut self.tree),
                        rhs: CExpr::ident("h", CType::Int(IntKind::Int)),
                    },
                ],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("path".to_string(), str_ty.clone())],
            ret: res_ty.clone(),
            locals: vec![
                ("h".to_string(), CType::Int(IntKind::Int)),
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_dir_next_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_dnext_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let opt_ty = self.lower_type(ret_ty);
        let res_id = CExpr::ident("res", opt_ty.clone());
        let ent_id = CExpr::ident("ent", CType::Named("denim_rt_dir_entry".to_string()));
        let some_val = field_access(
            field_access(
                field_access(res_id.clone(), "data", &mut self.tree),
                "some",
                &mut self.tree,
            ),
            "f_0",
            &mut self.tree,
        );
        let body = vec![
            CStmt::If {
                cond: CExpr::call(
                    "denim_rt_fs_dir_next_raw".to_string(),
                    vec![
                        CExpr::ident("handle", CType::Int(IntKind::Int)),
                        CExpr::addr_of(child(ent_id.clone(), &mut self.tree), &mut self.tree),
                    ],
                    CType::Bool,
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(1, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(some_val.clone(), "f_name", &mut self.tree),
                        rhs: field_access(ent_id.clone(), "name", &mut self.tree),
                    },
                    CStmt::Assign {
                        lhs: field_access(some_val, "f_is_dir", &mut self.tree),
                        rhs: field_access(ent_id, "is_dir", &mut self.tree),
                    },
                ],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("handle".to_string(), CType::Int(IntKind::Int))],
            ret: opt_ty.clone(),
            locals: vec![
                (
                    "ent".to_string(),
                    CType::Named("denim_rt_dir_entry".to_string()),
                ),
                ("res".to_string(), opt_ty),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_link_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_link_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let target_id = CExpr::ident("target", str_ty.clone());
        let at_id = CExpr::ident("at", str_ty.clone());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_link_raw".to_string(),
                    vec![target_id, at_id.clone()],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                    rhs: CExpr::int(0, IntKind::U8),
                }],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &at_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("target".to_string(), str_ty.clone()),
                ("at".to_string(), str_ty.clone()),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_str_result_wrapper(&mut self, ret_ty: &MirType, op: &str, raw_fn: &str) -> String {
        let fn_name = format!("denim_rt_wrap_fs_{op}_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let path_id = CExpr::ident("path", str_ty.clone());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call_in(
                    raw_fn.to_string(),
                    vec![
                        path_id.clone(),
                        CExpr::addr_of(
                            child(CExpr::ident("val", str_ty.clone()), &mut self.tree),
                            &mut self.tree,
                        ),
                    ],
                    &self.tree,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                        rhs: CExpr::int(0, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(
                            field_access(
                                field_access(res_id.clone(), "data", &mut self.tree),
                                "ok",
                                &mut self.tree,
                            ),
                            "f_0",
                            &mut self.tree,
                        ),
                        rhs: CExpr::ident("val", str_ty.clone()),
                    },
                ],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("path".to_string(), str_ty.clone())],
            ret: res_ty.clone(),
            locals: vec![
                ("val".to_string(), str_ty.clone()),
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_set_mode_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_set_mode_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let path_id = CExpr::ident("path", str_ty.clone());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_set_mode_raw".to_string(),
                    vec![
                        path_id.clone(),
                        CExpr::ident("mode", CType::Int(IntKind::U32)),
                    ],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                    rhs: CExpr::int(0, IntKind::U8),
                }],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("mode".to_string(), CType::Int(IntKind::U32)),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    fn ensure_fs_set_len_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_set_len_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::ident("res", res_ty.clone());
        let rc_id = CExpr::ident("rc", CType::CInt);
        let path_id = CExpr::ident("path", str_ty.clone());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::call(
                    "denim_rt_fs_set_len_raw".to_string(),
                    vec![
                        path_id.clone(),
                        CExpr::ident("len", CType::Int(IntKind::I64)),
                    ],
                    CType::CInt,
                ),
            },
            CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), &mut self.tree),
                    child(CExpr::int(0, IntKind::I32), &mut self.tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag", &mut self.tree),
                    rhs: CExpr::int(0, IntKind::U8),
                }],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id, &mut self.tree),
            },
            CStmt::Return(Some(res_id)),
        ];
        let helper = CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("len".to_string(), CType::Int(IntKind::I64)),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty.clone()),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty.clone()),
            ],
            unused_params: Vec::new(),
            body,
        };
        self.push_rt_helper(helper);
        fn_name
    }

    /// Emits stderr printing for an `Err(e)` returned by `fn main() -> Result[void, E]`.
    pub(super) fn emit_main_err_print(
        &mut self,
        err_ty: &MirType,
        res_ident: &str,
        res_ty: &CType,
        out: &mut Vec<CStmt>,
    ) {
        let err_val = field_access(
            field_access(
                field_access(
                    CExpr::ident(res_ident, res_ty.clone()),
                    "data",
                    &mut self.tree,
                ),
                "err",
                &mut self.tree,
            ),
            "f_0",
            &mut self.tree,
        );
        self.emit_main_err_val_print(err_ty, err_val, out);
    }

    fn emit_main_err_set_print(
        &mut self,
        eid: denim_mir::EnumId,
        edef: &denim_mir::MirEnum,
        err_val: CExpr,
        out: &mut Vec<CStmt>,
    ) {
        let tag_expr = field_access(err_val.clone(), "tag", &mut self.tree);
        let tag_k = self.enum_tag_kind_of(eid);
        let mut chain: Vec<CStmt> = Vec::new();
        for (v_idx, variant) in edef.variants.iter().enumerate().rev() {
            let mut then_body = Vec::new();
            if let Some(f0) = variant.fields.first() {
                let inner_val = field_access(
                    field_access(
                        field_access(err_val.clone(), "data", &mut self.tree),
                        &format!("v_{v_idx}"),
                        &mut self.tree,
                    ),
                    &format!("f_{}", f0.name),
                    &mut self.tree,
                );
                self.emit_main_err_val_print(&f0.ty, inner_val, &mut then_body);
            }
            chain = vec![CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(tag_expr.clone(), &mut self.tree),
                    child(
                        CExpr::int(i128::try_from(v_idx + 1).unwrap_or(1), tag_k),
                        &mut self.tree,
                    ),
                ),
                then_body,
                else_body: chain,
            }];
        }
        out.extend(chain);
    }

    fn emit_main_err_val_print(&mut self, err_ty: &MirType, err_val: CExpr, out: &mut Vec<CStmt>) {
        self.needs_stdio_h = true;
        self.needs_stdlib_h = true;
        self.needs_eprintf = true;
        match err_ty {
            MirType::Enum(eid) => {
                let edef = self.mir.enums[eid.0].clone();
                if edef.is_error_set {
                    self.emit_main_err_set_print(*eid, &edef, err_val, out);
                    return;
                }
                if edef.variants.iter().any(|v| !v.fields.is_empty()) {
                    self.emit_main_err_fmt_print(err_ty, err_val, out);
                    return;
                }
                let display_enum = match &edef.pkg {
                    Some(pkg) => {
                        format!("{}.{}", pkg.strip_prefix("std_").unwrap_or(pkg), edef.name)
                    }
                    None => edef.name.clone(),
                };
                let tag_expr = field_access(err_val, "tag", &mut self.tree);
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
                        cond: CExpr::cmp(
                            CCmpOp::Eq,
                            child(tag_expr.clone(), &mut self.tree),
                            child(
                                CExpr::int(i128::try_from(v_idx + 1).unwrap_or(1), tag_k),
                                &mut self.tree,
                            ),
                        ),
                        then_body,
                        else_body: chain,
                    }];
                }
                out.extend(chain);
            }
            MirType::Struct(sid) => {
                let sdef = &self.mir.structs[sid.0];
                let display = match &sdef.pkg {
                    Some(pkg) => {
                        format!("{}.{}", pkg.strip_prefix("std_").unwrap_or(pkg), sdef.name)
                    }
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
                        CExpr::cast_to_c_int(child(
                            field_access(err_val.clone(), "len", &mut self.tree),
                            &mut self.tree,
                        )),
                        field_access(err_val, "data", &mut self.tree),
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
                    args: vec![CExpr::read_int(err_val, *k, &mut self.tree)],
                });
            }
            MirType::Bool => {
                out.push(CStmt::FprintfStderr {
                    fmt_parts: vec![CFmtPart::Literal("error: %s\n".to_string())],
                    args: vec![CExpr::ternary(
                        child(err_val, &mut self.tree),
                        child(CExpr::string("true".to_string()), &mut self.tree),
                        child(CExpr::string("false".to_string()), &mut self.tree),
                        &self.tree,
                    )],
                });
            }
            MirType::Float(_) => {
                self.emit_main_err_fmt_print(err_ty, err_val, out);
            }
            _ => {
                out.push(CStmt::FprintfStderr {
                    fmt_parts: vec![CFmtPart::Literal("error\n".to_string())],
                    args: Vec::new(),
                });
            }
        }
    }

    fn emit_main_err_fmt_print(&mut self, err_ty: &MirType, err_val: CExpr, out: &mut Vec<CStmt>) {
        self.mark_fmt_writer_needed();
        self.std_helpers.insert(StdRuntimeHelper::FmtStderr);
        self.needs_unistd_h = true;
        self.needs_errno_h = true;
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let dbg_fn = self.ensure_dbg_helper(err_ty);
        let buf_id = CExpr::ident("denim_err_buf", CType::Named("denim_rt_io_buf".to_string()));
        let w_id = CExpr::ident(
            "denim_err_w",
            CType::Named("denim_rt_fmt_writer".to_string()),
        );
        let w_ptr = CExpr::addr_of(child(w_id, &mut self.tree), &mut self.tree);
        out.push(CStmt::VarDecl {
            name: "denim_err_buf".to_string(),
            ty: CType::Named("denim_rt_io_buf".to_string()),
            init: CInit::Zero,
        });
        out.push(CStmt::VarDecl {
            name: "denim_err_w".to_string(),
            ty: CType::Named("denim_rt_fmt_writer".to_string()),
            init: CInit::Expr(CExpr::call(
                "denim_rt_fmt_writer_stderr".to_string(),
                vec![
                    field_access(buf_id, "data", &mut self.tree),
                    CExpr::converted(CExpr::int(1024, IntKind::U64), CType::Size, &mut self.tree),
                ],
                CType::Named("denim_rt_fmt_writer".to_string()),
            )),
        });
        out.push(CStmt::Expr(CExpr::call(
            "denim_rt_fmt_cstr".to_string(),
            vec![w_ptr.clone(), CExpr::string("error: ".to_string())],
            CType::Void,
        )));
        out.push(CStmt::Expr(CExpr::call_in(
            dbg_fn,
            vec![
                w_ptr.clone(),
                err_val,
                CExpr::int(0, IntKind::I32),
                CExpr::boolean(true),
            ],
            &self.tree,
        )));
        out.push(CStmt::Expr(CExpr::call(
            "denim_rt_fmt_write_bytes".to_string(),
            vec![
                w_ptr.clone(),
                CExpr::string("\n".to_string()),
                CExpr::converted(CExpr::int(1, IntKind::U64), CType::Size, &mut self.tree),
            ],
            CType::Void,
        )));
        out.push(CStmt::Expr(CExpr::call(
            "denim_rt_fmt_flush".to_string(),
            vec![w_ptr],
            CType::Void,
        )));
    }
}

fn int_fmt_macro(k: IntKind) -> &'static str {
    match k {
        IntKind::Int => "PRIdPTR",
        IntKind::I8 => "PRId8",
        IntKind::I16 => "PRId16",
        IntKind::I32 => "PRId32",
        IntKind::I64 => "PRId64",
        IntKind::U8 | IntKind::W8 | IntKind::CChar => "PRIu8",
        IntKind::U16 | IntKind::W16 => "PRIu16",
        IntKind::U32 | IntKind::W32 => "PRIu32",
        IntKind::U64 | IntKind::W64 | IntKind::CULong | IntKind::CSize => "PRIu64",
        IntKind::CLong | IntKind::CSSize => "PRId64",
    }
}

fn build_int_result_wrapper_body(
    res_ty: &CType,
    callee: &str,
    args: Vec<CExpr>,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let res_id = CExpr::ident("res", res_ty.clone());
    let rc_id = CExpr::ident("rc", CType::CInt);
    vec![
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::call_in(callee.to_string(), args, tree),
        },
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(rc_id.clone(), tree),
                child(CExpr::int(0, IntKind::I32), tree),
            ),
            then_body: vec![
                CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag", tree),
                    rhs: CExpr::int(0, IntKind::U8),
                },
                CStmt::Assign {
                    lhs: field_access(
                        field_access(field_access(res_id.clone(), "data", tree), "ok", tree),
                        "f_0",
                        tree,
                    ),
                    rhs: CExpr::ident("out_n", CType::Int(IntKind::Int)),
                },
            ],
            else_body: vec![
                CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag", tree),
                    rhs: CExpr::int(1, IntKind::U8),
                },
                CStmt::Assign {
                    lhs: field_access(
                        field_access(
                            field_access(field_access(res_id.clone(), "data", tree), "err", tree),
                            "f_0",
                            tree,
                        ),
                        "tag",
                        tree,
                    ),
                    rhs: CExpr::int_cast(child(rc_id, tree), IntKind::U8),
                },
            ],
        },
        CStmt::Return(Some(res_id)),
    ]
}

fn build_fs_err_stmts(
    res_id: &CExpr,
    rc_id: &CExpr,
    path_id: &CExpr,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let err_path = CExpr::ident("err_path", CType::Named("denim_rt_str".to_string()));
    let mut out = vec![CStmt::Expr(CExpr::call(
        "denim_rt_str_try_clone_in".to_string(),
        vec![
            path_id.clone(),
            CExpr::null(),
            CExpr::addr_of(child(err_path.clone(), tree), tree),
        ],
        CType::Bool,
    ))];
    out.extend(build_fs_err_stmts_owned(res_id, rc_id, &err_path, tree));
    out
}

fn build_fs_err_stmts_owned(
    res_id: &CExpr,
    rc_id: &CExpr,
    err_path: &CExpr,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let err_val = field_access(
        field_access(field_access(res_id.clone(), "data", tree), "err", tree),
        "f_0",
        tree,
    );
    let err_data = field_access(err_val.clone(), "data", tree);
    vec![
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "tag", tree),
            rhs: CExpr::int(1, IntKind::U8),
        },
        CStmt::Assign {
            lhs: field_access(err_val, "tag", tree),
            rhs: CExpr::int_cast(child(rc_id.clone(), tree), IntKind::U8),
        },
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(rc_id.clone(), tree),
                child(CExpr::int(1, IntKind::I32), tree),
            ),
            then_body: vec![CStmt::Assign {
                lhs: field_access(field_access(err_data.clone(), "v_0", tree), "f_path", tree),
                rhs: err_path.clone(),
            }],
            else_body: vec![CStmt::If {
                cond: CExpr::cmp(
                    CCmpOp::Eq,
                    child(rc_id.clone(), tree),
                    child(CExpr::int(2, IntKind::I32), tree),
                ),
                then_body: vec![CStmt::Assign {
                    lhs: field_access(field_access(err_data.clone(), "v_1", tree), "f_path", tree),
                    rhs: err_path.clone(),
                }],
                else_body: vec![CStmt::If {
                    cond: CExpr::cmp(
                        CCmpOp::Eq,
                        child(rc_id.clone(), tree),
                        child(CExpr::int(4, IntKind::I32), tree),
                    ),
                    then_body: vec![CStmt::Assign {
                        lhs: field_access(
                            field_access(err_data.clone(), "v_3", tree),
                            "f_path",
                            tree,
                        ),
                        rhs: err_path.clone(),
                    }],
                    else_body: vec![CStmt::Assign {
                        lhs: field_access(field_access(err_data, "v_2", tree), "f_path", tree),
                        rhs: err_path.clone(),
                    }],
                }],
            }],
        },
    ]
}

fn build_void_result_wrapper_body(
    res_ty: &CType,
    callee: &str,
    args: Vec<CExpr>,
    tree: &mut CTree,
) -> Vec<CStmt> {
    let res_id = CExpr::ident("res", res_ty.clone());
    let rc_id = CExpr::ident("rc", CType::CInt);
    vec![
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::call_in(callee.to_string(), args, tree),
        },
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::Eq,
                child(rc_id.clone(), tree),
                child(CExpr::int(0, IntKind::I32), tree),
            ),
            then_body: vec![CStmt::Assign {
                lhs: field_access(res_id.clone(), "tag", tree),
                rhs: CExpr::int(0, IntKind::U8),
            }],
            else_body: vec![
                CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag", tree),
                    rhs: CExpr::int(1, IntKind::U8),
                },
                CStmt::Assign {
                    lhs: field_access(
                        field_access(
                            field_access(field_access(res_id.clone(), "data", tree), "err", tree),
                            "f_0",
                            tree,
                        ),
                        "tag",
                        tree,
                    ),
                    rhs: CExpr::int_cast(child(rc_id, tree), IntKind::U8),
                },
            ],
        },
        CStmt::Return(Some(res_id)),
    ]
}

fn zero_bytes_list_stmts(b_id: &CExpr, tree: &mut CTree) -> Vec<CStmt> {
    vec![
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "data", tree),
            rhs: CExpr::null(),
        },
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "len", tree),
            rhs: CExpr::int(0, IntKind::Int),
        },
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "cap", tree),
            rhs: CExpr::int(0, IntKind::Int),
        },
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "alloc", tree),
            rhs: CExpr::null(),
        },
    ]
}

fn empty_bytes_into_str_body(b_id: &CExpr, tree: &mut CTree) -> Vec<CStmt> {
    let data_f = field_access_ptr(b_id.clone(), "data", tree);
    let cap_f = field_access_ptr(b_id.clone(), "cap", tree);
    let alloc_f = field_access_ptr(b_id.clone(), "alloc", tree);
    let mut out = vec![CStmt::If {
        cond: CExpr::cmp(
            CCmpOp::NotEq,
            child(data_f.clone(), tree),
            child(CExpr::null(), tree),
        ),
        then_body: vec![CStmt::Expr(CExpr::call(
            "denim_rt_a_free".to_string(),
            vec![
                alloc_f,
                CExpr::cast(CType::VoidPtr, child(data_f, tree)),
                CExpr::cast_to_size(child(cap_f, tree)),
            ],
            CType::Void,
        ))],
        else_body: Vec::new(),
    }];
    out.extend(zero_bytes_list_stmts(b_id, tree));
    out.push(CStmt::Return(Some(CExpr::compound(
        CType::Named("denim_rt_str".to_string()),
        child(
            CInit::StructFields(vec![
                (
                    "data".to_string(),
                    CInit::Expr(CExpr::string(String::new())),
                ),
                ("len".to_string(), CInit::Expr(CExpr::int(0, IntKind::Int))),
                (
                    "alloc".to_string(),
                    CInit::Expr(CExpr::addr_of(
                        child(
                            CExpr::ident("denim_rt_static_str_hdr", CType::Int(IntKind::CChar)),
                            tree,
                        ),
                        tree,
                    )),
                ),
            ]),
            tree,
        ),
    ))));
    out
}

fn build_bytes_into_str_body(list_ty: &CType, tree: &mut CTree) -> Vec<CStmt> {
    let b_ty = CType::Ptr(child(list_ty.clone(), tree));
    let b_id = CExpr::ident("b", b_ty);
    let data_f = field_access_ptr(b_id.clone(), "data", tree);
    let len_f = field_access_ptr(b_id.clone(), "len", tree);
    let alloc_f = field_access_ptr(b_id.clone(), "alloc", tree);
    let mut body = vec![
        CStmt::If {
            cond: CExpr::cmp(
                CCmpOp::LtEq,
                child(len_f.clone(), tree),
                child(CExpr::int(0, IntKind::Int), tree),
            ),
            then_body: empty_bytes_into_str_body(&b_id, tree),
            else_body: Vec::new(),
        },
        CStmt::Assign {
            lhs: CExpr::index(
                child(data_f.clone(), tree),
                child(len_f.clone(), tree),
                tree,
            ),
            rhs: CExpr::int(0, IntKind::U8),
        },
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(CExpr::ternary(
                child(
                    CExpr::cmp(
                        CCmpOp::NotEq,
                        child(alloc_f.clone(), tree),
                        child(CExpr::null(), tree),
                    ),
                    tree,
                ),
                child(alloc_f, tree),
                child(
                    CExpr::cast(
                        CType::VoidPtr,
                        child(
                            CExpr::addr_of(
                                child(
                                    CExpr::ident(
                                        "denim_rt_heap_hdr",
                                        CType::Named("denim_rt_alloc_hdr".to_string()),
                                    ),
                                    tree,
                                ),
                                tree,
                            ),
                            tree,
                        ),
                    ),
                    tree,
                ),
                tree,
            )),
        },
        CStmt::VarDecl {
            name: "out".to_string(),
            ty: CType::Named("denim_rt_str".to_string()),
            init: CInit::Expr(CExpr::compound(
                CType::Named("denim_rt_str".to_string()),
                child(
                    CInit::StructFields(vec![
                        (
                            "data".to_string(),
                            CInit::Expr(CExpr::cast(CType::ConstCharPtr, child(data_f, tree))),
                        ),
                        ("len".to_string(), CInit::Expr(len_f)),
                        (
                            "alloc".to_string(),
                            CInit::Expr(CExpr::ident("al", CType::VoidPtr)),
                        ),
                    ]),
                    tree,
                ),
            )),
        },
    ];
    body.extend(zero_bytes_list_stmts(&b_id, tree));
    body.push(CStmt::Return(Some(CExpr::ident(
        "out",
        CType::Named("denim_rt_str".to_string()),
    ))));
    body
}
