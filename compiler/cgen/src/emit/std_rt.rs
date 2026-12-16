//! C11 AST emission for M4a `std` intrinsics and `main() -> Result[void, E]` error output.

use denim_mir::{MirFn, MirType, Operand, StdIntrinsic};
use denim_sema::{FloatKind, IntKind};

use crate::c_ast::{CCmpOp, CExpr, CFmtPart, CFn, CInit, CStmt, CType, CWrapOp, StdRuntimeHelper};

use super::{Emitter, field_access, field_access_ptr};
use crate::print::{int_max_expr, signed_min_expr};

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

    fn emit_fmt_writer_intrinsic_rvalue(
        &mut self,
        kind: StdIntrinsic,
        c_args: Vec<CExpr>,
    ) -> CExpr {
        self.mark_fmt_writer_needed();
        let w_ptr = CExpr::Cast {
            expr: Box::new(c_args[0].clone()),
            ty: CType::Ptr(Box::new(CType::Named("denim_rt_fmt_writer".to_string()))),
        };
        match kind {
            StdIntrinsic::FmtWriterWriteStr => {
                self.ensure_str_type();
                self.std_helpers.insert(StdRuntimeHelper::FmtStr);
                CExpr::Call {
                    callee: "denim_rt_fmt_str".to_string(),
                    args: vec![w_ptr, c_args[1].clone()],
                }
            }
            StdIntrinsic::FmtWriterWriteBytes => CExpr::Call {
                callee: "denim_rt_fmt_write_bytes".to_string(),
                args: vec![
                    w_ptr,
                    CExpr::Cast {
                        expr: Box::new(field_access(c_args[1].clone(), "data")),
                        ty: CType::ConstCharPtr,
                    },
                    CExpr::CastToSize(Box::new(field_access(c_args[1].clone(), "len"))),
                ],
            },
            StdIntrinsic::FmtWriterWriteByte => {
                self.std_helpers.insert(StdRuntimeHelper::FmtWriteByte);
                CExpr::Call {
                    callee: "denim_rt_fmt_write_byte".to_string(),
                    args: vec![w_ptr, c_args[1].clone()],
                }
            }
            _ => unreachable!("unexpected fmt writer intrinsic: {kind:?}"),
        }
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
            StdIntrinsic::StreamWrite
            | StdIntrinsic::StreamRead
            | StdIntrinsic::StreamClose
            | StdIntrinsic::StreamIsTty => self.emit_stream_intrinsic_rvalue(kind, c_args, ret_ty),
            StdIntrinsic::OsArgs
            | StdIntrinsic::OsCwd
            | StdIntrinsic::OsVar
            | StdIntrinsic::OsVars
            | StdIntrinsic::OsEuid
            | StdIntrinsic::OsExit
            | StdIntrinsic::TargetOs => self.emit_os_intrinsic_rvalue(kind, c_args, ret_ty),
            StdIntrinsic::FsExists
            | StdIntrinsic::FsIsDir
            | StdIntrinsic::FsStat
            | StdIntrinsic::FsRead
            | StdIntrinsic::FsWrite
            | StdIntrinsic::FsList
            | StdIntrinsic::FsOpen
            | StdIntrinsic::FsCreate
            | StdIntrinsic::FsOpenAppend
            | StdIntrinsic::FsDir
            | StdIntrinsic::FsDirNext
            | StdIntrinsic::FsDirClose
            | StdIntrinsic::FsMkdir
            | StdIntrinsic::FsMkdirAll
            | StdIntrinsic::FsRemove
            | StdIntrinsic::FsRemoveAll
            | StdIntrinsic::FsRename
            | StdIntrinsic::FsCopy
            | StdIntrinsic::FsCopyAll
            | StdIntrinsic::FsLink
            | StdIntrinsic::FsReadLink
            | StdIntrinsic::FsSetMode
            | StdIntrinsic::FsSetLen
            | StdIntrinsic::FsRealPath
            | StdIntrinsic::FsTempDir
            | StdIntrinsic::FsMakeTempDir
            | StdIntrinsic::ProcRun
            | StdIntrinsic::ProcStatus => {
                self.emit_fs_or_proc_intrinsic(f, kind, args, c_args, ret_ty)
            }
            StdIntrinsic::SimDiskNew | StdIntrinsic::SimDiskAdd | StdIntrinsic::SimDiskFs => {
                self.emit_sim_disk_intrinsic(kind, c_args)
            }
            StdIntrinsic::BytesToStr => self.emit_bytes_to_str_rvalue(&c_args[0]),
            StdIntrinsic::ListCap => field_access_ptr(c_args[0].clone(), "cap"),
            StdIntrinsic::FmtWriterWriteStr
            | StdIntrinsic::FmtWriterWriteBytes
            | StdIntrinsic::FmtWriterWriteByte => {
                self.emit_fmt_writer_intrinsic_rvalue(kind, c_args)
            }
            StdIntrinsic::BytesIntoStr => {
                let helper = self.ensure_bytes_into_str_helper();
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::IntSatAdd
            | StdIntrinsic::IntSatSub
            | StdIntrinsic::IntSatMul
            | StdIntrinsic::IntCheckedAdd
            | StdIntrinsic::IntCheckedSub
            | StdIntrinsic::IntCheckedMul => self.emit_int_op_intrinsic(kind, c_args, ret_ty),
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
            StdIntrinsic::FloatSqrt
            | StdIntrinsic::FloatAbs
            | StdIntrinsic::FloatFloor
            | StdIntrinsic::FloatCeil
            | StdIntrinsic::FloatTrunc
            | StdIntrinsic::FloatRound
            | StdIntrinsic::FloatIsNan
            | StdIntrinsic::FloatIsFinite
            | StdIntrinsic::FloatToBits
            | StdIntrinsic::FloatFromBits
            | StdIntrinsic::FloatCheckedInt
            | StdIntrinsic::FloatTotalLt
            | StdIntrinsic::IntToFloat
            | StdIntrinsic::FloatToFloat
            | StdIntrinsic::FloatInIntRange
            | StdIntrinsic::FloatToInt
            | StdIntrinsic::ParseF64 => {
                self.emit_float_intrinsic_rvalue(kind, args, c_args, ret_ty)
            }
        }
    }

    fn emit_sim_disk_intrinsic(&mut self, kind: StdIntrinsic, c_args: Vec<CExpr>) -> CExpr {
        self.mark_cap_context_needed();
        match kind {
            StdIntrinsic::SimDiskNew => {
                self.std_helpers.insert(StdRuntimeHelper::SimDiskNew);
                CExpr::Call {
                    callee: "denim_rt_sim_disk_new".to_string(),
                    args: Vec::new(),
                }
            }
            StdIntrinsic::SimDiskAdd => {
                self.std_helpers.insert(StdRuntimeHelper::SimDiskAdd);
                CExpr::Call {
                    callee: "denim_rt_sim_disk_add".to_string(),
                    args: c_args,
                }
            }
            StdIntrinsic::SimDiskFs => {
                self.std_helpers.insert(StdRuntimeHelper::SimDiskFs);
                CExpr::Call {
                    callee: "denim_rt_sim_disk_fs".to_string(),
                    args: c_args,
                }
            }
            _ => unreachable!("unexpected sim disk intrinsic: {kind:?}"),
        }
    }

    fn emit_stream_intrinsic_rvalue(
        &mut self,
        kind: StdIntrinsic,
        c_args: Vec<CExpr>,
        ret_ty: &MirType,
    ) -> CExpr {
        self.mark_std_io_needed();
        let helper = match kind {
            StdIntrinsic::StreamWrite => {
                self.std_helpers.insert(StdRuntimeHelper::StreamWrite);
                self.ensure_stream_write_wrapper(ret_ty)
            }
            StdIntrinsic::StreamRead => {
                self.std_helpers.insert(StdRuntimeHelper::StreamRead);
                self.ensure_stream_read_wrapper(ret_ty)
            }
            StdIntrinsic::StreamClose => {
                self.std_helpers.insert(StdRuntimeHelper::StreamClose);
                self.ensure_stream_close_wrapper(ret_ty)
            }
            StdIntrinsic::StreamIsTty => {
                self.std_helpers.insert(StdRuntimeHelper::StreamIsTty);
                "denim_rt_stream_is_tty_raw".to_string()
            }
            _ => unreachable!("unexpected stream intrinsic: {kind:?}"),
        };
        CExpr::Call {
            callee: helper,
            args: c_args,
        }
    }

    fn emit_os_intrinsic_rvalue(
        &mut self,
        kind: StdIntrinsic,
        c_args: Vec<CExpr>,
        ret_ty: &MirType,
    ) -> CExpr {
        match kind {
            StdIntrinsic::OsArgs => {
                self.mark_std_os_needed();
                self.needs_argv = true;
                let helper = self.ensure_os_args_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: Vec::new(),
                }
            }
            StdIntrinsic::OsCwd => {
                self.mark_std_os_needed();
                self.mark_cap_context_needed();
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.needs_trap = true;
                self.std_helpers.insert(StdRuntimeHelper::OsCwd);
                CExpr::Call {
                    callee: "denim_rt_os_cwd".to_string(),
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
            StdIntrinsic::OsVars => {
                self.mark_std_os_needed();
                self.mark_cap_context_needed();
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.needs_trap = true;
                self.std_helpers.insert(StdRuntimeHelper::OsVars);
                let helper = self.ensure_os_vars_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: Vec::new(),
                }
            }
            StdIntrinsic::OsEuid => {
                self.mark_std_os_needed();
                self.std_helpers.insert(StdRuntimeHelper::OsEuid);
                let helper = self.ensure_os_euid_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: Vec::new(),
                }
            }
            StdIntrinsic::OsExit => {
                self.needs_stdlib_h = true;
                self.std_helpers.insert(StdRuntimeHelper::OsExit);
                CExpr::Call {
                    callee: "denim_rt_os_exit".to_string(),
                    args: c_args,
                }
            }
            StdIntrinsic::TargetOs => {
                let target_name = if cfg!(target_os = "windows") {
                    "Windows"
                } else if cfg!(target_os = "macos") {
                    "MacOs"
                } else {
                    "Linux"
                };
                let tag = match ret_ty {
                    MirType::Enum(eid) => self
                        .mir
                        .enums
                        .get(eid.0)
                        .and_then(|e| e.variants.iter().position(|v| v.name == target_name))
                        .map_or(1, |idx| i128::try_from(idx + 1).unwrap_or(1)),
                    _ => 1,
                };
                let c_ty = self.lower_type(ret_ty);
                CExpr::CompoundLit {
                    ty: c_ty,
                    init: Box::new(CInit::StructFields(vec![(
                        "tag".to_string(),
                        CInit::Expr(CExpr::IntLit(tag, IntKind::U8)),
                    )])),
                }
            }
            _ => unreachable!("unexpected os intrinsic: {kind:?}"),
        }
    }

    fn emit_fs_or_proc_intrinsic(
        &mut self,
        f: &MirFn,
        kind: StdIntrinsic,
        args: &[Operand],
        c_args: Vec<CExpr>,
        ret_ty: &MirType,
    ) -> CExpr {
        self.mark_cap_context_needed();
        let callee = match kind {
            StdIntrinsic::FsExists => {
                self.std_helpers.insert(StdRuntimeHelper::FsExists);
                "denim_rt_fs_exists_raw".to_string()
            }
            StdIntrinsic::FsIsDir => {
                self.std_helpers.insert(StdRuntimeHelper::FsIsDir);
                "denim_rt_fs_is_dir_raw".to_string()
            }
            StdIntrinsic::FsStat => {
                self.std_helpers.insert(StdRuntimeHelper::FsStat);
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                self.ensure_fs_stat_wrapper(ret_ty)
            }
            StdIntrinsic::FsRead => {
                self.std_helpers.insert(StdRuntimeHelper::FsRead);
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                self.ensure_fs_read_wrapper(ret_ty)
            }
            StdIntrinsic::FsWrite => {
                self.std_helpers.insert(StdRuntimeHelper::FsWrite);
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                self.ensure_fs_write_wrapper(ret_ty)
            }
            StdIntrinsic::FsList => {
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.std_helpers.insert(StdRuntimeHelper::FsList);
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                self.ensure_fs_list_wrapper(ret_ty)
            }
            StdIntrinsic::FsOpen | StdIntrinsic::FsCreate | StdIntrinsic::FsOpenAppend => {
                self.mark_std_io_needed();
                self.std_helpers.insert(StdRuntimeHelper::FsOpen);
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                let mode = match kind {
                    StdIntrinsic::FsOpen => 0,
                    StdIntrinsic::FsCreate => 1,
                    _ => 2,
                };
                self.ensure_fs_open_wrapper(ret_ty, mode)
            }
            StdIntrinsic::FsDir => {
                self.std_helpers.insert(StdRuntimeHelper::FsDir);
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                self.ensure_fs_dir_open_wrapper(ret_ty)
            }
            StdIntrinsic::FsDirNext => {
                self.std_helpers.insert(StdRuntimeHelper::FsDir);
                self.ensure_fs_dir_next_wrapper(ret_ty)
            }
            StdIntrinsic::FsDirClose => {
                self.std_helpers.insert(StdRuntimeHelper::FsDir);
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                self.ensure_fs_dir_close_wrapper(ret_ty)
            }
            StdIntrinsic::FsMkdir
            | StdIntrinsic::FsMkdirAll
            | StdIntrinsic::FsRemove
            | StdIntrinsic::FsRemoveAll
            | StdIntrinsic::FsRename
            | StdIntrinsic::FsCopy
            | StdIntrinsic::FsCopyAll
            | StdIntrinsic::FsLink
            | StdIntrinsic::FsReadLink
            | StdIntrinsic::FsSetMode
            | StdIntrinsic::FsSetLen
            | StdIntrinsic::FsRealPath
            | StdIntrinsic::FsTempDir
            | StdIntrinsic::FsMakeTempDir => self.emit_fs_mut_intrinsic_callee(kind, ret_ty),
            StdIntrinsic::ProcRun | StdIntrinsic::ProcStatus => {
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.std_helpers.insert(StdRuntimeHelper::StrClone);
                let cmd_ty = match &args[0] {
                    Operand::Copy(p) | Operand::Move(p) => match p.base {
                        denim_mir::PlaceBase::Local(id) => f.locals[id.0].ty.clone(),
                        _ => unreachable!("__rt_proc_* arg is always a local Cmd"),
                    },
                    _ => unreachable!("__rt_proc_* arg is always a local Cmd"),
                };
                if kind == StdIntrinsic::ProcRun {
                    self.std_helpers.insert(StdRuntimeHelper::ProcRun);
                    self.ensure_proc_run_wrapper(&cmd_ty, ret_ty)
                } else {
                    self.std_helpers.insert(StdRuntimeHelper::ProcStatus);
                    self.ensure_proc_status_wrapper(&cmd_ty, ret_ty)
                }
            }
            _ => unreachable!("unexpected fs/proc intrinsic: {kind:?}"),
        };
        CExpr::Call {
            callee,
            args: c_args,
        }
    }

    fn emit_fs_mut_intrinsic_callee(&mut self, kind: StdIntrinsic, ret_ty: &MirType) -> String {
        self.std_helpers.insert(StdRuntimeHelper::StrClone);
        match kind {
            StdIntrinsic::FsMkdir => {
                self.std_helpers.insert(StdRuntimeHelper::FsMkdir);
                self.ensure_fs_path1_wrapper(ret_ty, "mkdir", "denim_rt_fs_mkdir_raw")
            }
            StdIntrinsic::FsMkdirAll => {
                self.std_helpers.insert(StdRuntimeHelper::FsMkdirAll);
                self.ensure_fs_path1_wrapper(ret_ty, "mkdir_all", "denim_rt_fs_mkdir_all_raw")
            }
            StdIntrinsic::FsRemove => {
                self.std_helpers.insert(StdRuntimeHelper::FsRemove);
                self.ensure_fs_path1_wrapper(ret_ty, "remove", "denim_rt_fs_remove_raw")
            }
            StdIntrinsic::FsRemoveAll => {
                self.std_helpers.insert(StdRuntimeHelper::FsRemoveAll);
                self.ensure_fs_path1_wrapper(ret_ty, "remove_all", "denim_rt_fs_remove_all_raw")
            }
            StdIntrinsic::FsRename => {
                self.std_helpers.insert(StdRuntimeHelper::FsRename);
                self.ensure_fs_path2_wrapper(ret_ty, "rename", "denim_rt_fs_rename_raw")
            }
            StdIntrinsic::FsCopy => {
                self.std_helpers.insert(StdRuntimeHelper::FsCopy);
                self.ensure_fs_path2_wrapper(ret_ty, "copy", "denim_rt_fs_copy_raw")
            }
            StdIntrinsic::FsCopyAll => {
                self.std_helpers.insert(StdRuntimeHelper::FsCopyAll);
                self.ensure_fs_path2_wrapper(ret_ty, "copy_all", "denim_rt_fs_copy_all_raw")
            }
            StdIntrinsic::FsLink => {
                self.std_helpers.insert(StdRuntimeHelper::FsLink);
                self.ensure_fs_link_wrapper(ret_ty)
            }
            StdIntrinsic::FsReadLink => {
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.std_helpers.insert(StdRuntimeHelper::FsReadLink);
                self.ensure_fs_str_result_wrapper(ret_ty, "read_link", "denim_rt_fs_read_link_raw")
            }
            StdIntrinsic::FsSetMode => {
                self.std_helpers.insert(StdRuntimeHelper::FsSetMode);
                self.ensure_fs_set_mode_wrapper(ret_ty)
            }
            StdIntrinsic::FsSetLen => {
                self.std_helpers.insert(StdRuntimeHelper::FsSetLen);
                self.ensure_fs_set_len_wrapper(ret_ty)
            }
            StdIntrinsic::FsRealPath => {
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.std_helpers.insert(StdRuntimeHelper::FsRealPath);
                self.ensure_fs_str_result_wrapper(ret_ty, "real_path", "denim_rt_fs_real_path_raw")
            }
            StdIntrinsic::FsTempDir => {
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.needs_trap = true;
                self.std_helpers.insert(StdRuntimeHelper::FsTempDir);
                "denim_rt_fs_temp_dir_raw".to_string()
            }
            StdIntrinsic::FsMakeTempDir => {
                self.needs_alloc_fn = true;
                self.needs_free_fn = true;
                self.std_helpers.insert(StdRuntimeHelper::FsMakeTempDir);
                self.ensure_fs_str_result_wrapper(
                    ret_ty,
                    "make_temp_dir",
                    "denim_rt_fs_make_temp_dir_raw",
                )
            }
            _ => unreachable!("unexpected fs mut intrinsic: {kind:?}"),
        }
    }

    fn emit_float_intrinsic_rvalue(
        &mut self,
        kind: StdIntrinsic,
        args: &[Operand],
        mut c_args: Vec<CExpr>,
        ret_ty: &MirType,
    ) -> CExpr {
        let arg0_fk = || match args.first() {
            Some(Operand::Copy(p) | Operand::Move(p)) => p.ty.as_float().unwrap_or(FloatKind::F64),
            _ => FloatKind::F64,
        };
        match kind {
            StdIntrinsic::IntToFloat => {
                let fk = ret_ty.as_float().unwrap_or(FloatKind::F64);
                CExpr::Cast {
                    ty: CType::Float(fk),
                    expr: Box::new(c_args.remove(0)),
                }
            }
            StdIntrinsic::FloatToFloat => {
                let to_fk = ret_ty.as_float().unwrap_or(FloatKind::F64);
                let from_fk = arg0_fk();
                match (from_fk, to_fk) {
                    (FloatKind::F64, FloatKind::F32) => {
                        self.std_helpers.insert(StdRuntimeHelper::FloatOps);
                        CExpr::Call {
                            callee: "denim_rt_f64_to_f32".to_string(),
                            args: c_args,
                        }
                    }
                    _ => CExpr::Cast {
                        ty: CType::Float(to_fk),
                        expr: Box::new(c_args.remove(0)),
                    },
                }
            }
            StdIntrinsic::FloatInIntRange => {
                self.std_helpers.insert(StdRuntimeHelper::FloatOps);
                let callee = match arg0_fk() {
                    FloatKind::F64 => "denim_rt_f64_in_int_range",
                    FloatKind::F32 => "denim_rt_f32_in_int_range",
                };
                CExpr::Call {
                    callee: callee.to_string(),
                    args: c_args,
                }
            }
            StdIntrinsic::FloatToInt => {
                self.std_helpers.insert(StdRuntimeHelper::FloatOps);
                let ik = ret_ty.as_int().unwrap_or(IntKind::Int);
                let trunc_fn = match arg0_fk() {
                    FloatKind::F64 => "denim_rt_f64_trunc",
                    FloatKind::F32 => "denim_rt_f32_trunc",
                };
                CExpr::Cast {
                    ty: CType::Int(ik),
                    expr: Box::new(CExpr::Call {
                        callee: trunc_fn.to_string(),
                        args: c_args,
                    }),
                }
            }
            StdIntrinsic::FloatCheckedInt => {
                self.std_helpers.insert(StdRuntimeHelper::FloatOps);
                let helper = self.ensure_float_checked_int_helper(arg0_fk(), ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            StdIntrinsic::ParseF64 => {
                self.ensure_str_type();
                self.std_helpers.insert(StdRuntimeHelper::FloatParseF64);
                let helper = self.ensure_parse_f64_wrapper(ret_ty);
                CExpr::Call {
                    callee: helper,
                    args: c_args,
                }
            }
            _ => self.emit_float_method_intrinsic(kind, arg0_fk(), c_args, ret_ty),
        }
    }

    fn emit_float_method_intrinsic(
        &mut self,
        kind: StdIntrinsic,
        arg0_fk: FloatKind,
        c_args: Vec<CExpr>,
        ret_ty: &MirType,
    ) -> CExpr {
        self.std_helpers.insert(StdRuntimeHelper::FloatOps);
        let fk = match kind {
            StdIntrinsic::FloatIsNan | StdIntrinsic::FloatIsFinite | StdIntrinsic::FloatTotalLt => {
                arg0_fk
            }
            StdIntrinsic::FloatToBits => match ret_ty.as_int() {
                Some(IntKind::U32) => FloatKind::F32,
                _ => FloatKind::F64,
            },
            _ => ret_ty.as_float().unwrap_or(FloatKind::F64),
        };
        let suffix = match kind {
            StdIntrinsic::FloatSqrt => "sqrt",
            StdIntrinsic::FloatAbs => "abs",
            StdIntrinsic::FloatFloor => "floor",
            StdIntrinsic::FloatCeil => "ceil",
            StdIntrinsic::FloatTrunc => "trunc",
            StdIntrinsic::FloatRound => "round",
            StdIntrinsic::FloatIsNan => "is_nan",
            StdIntrinsic::FloatIsFinite => "is_finite",
            StdIntrinsic::FloatToBits => "to_bits",
            StdIntrinsic::FloatFromBits => "from_bits",
            StdIntrinsic::FloatTotalLt => "total_lt",
            _ => unreachable!("unexpected float intrinsic: {kind:?}"),
        };
        let prefix = match fk {
            FloatKind::F64 => "denim_rt_f64",
            FloatKind::F32 => "denim_rt_f32",
        };
        CExpr::Call {
            callee: format!("{prefix}_{suffix}"),
            args: c_args,
        }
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
        let x_id = CExpr::Ident("x".to_string());
        let res_id = CExpr::Ident("res".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Call {
                    callee: format!("denim_rt_{prefix}_in_int_range"),
                    args: vec![x_id.clone(), CExpr::IntLit(0, IntKind::U8)],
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
                        rhs: CExpr::Cast {
                            ty: CType::Int(IntKind::Int),
                            expr: Box::new(CExpr::Call {
                                callee: format!("denim_rt_{prefix}_trunc"),
                                args: vec![x_id],
                            }),
                        },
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
            params: vec![("x".to_string(), CType::Float(fk))],
            ret: opt_ty.clone(),
            locals: vec![("res".to_string(), opt_ty)],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_parse_f64_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_parse_f64_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let s_id = CExpr::Ident("s".to_string());
        let res_id = CExpr::Ident("res".to_string());
        let val_id = CExpr::Ident("val".to_string());
        let off_id = CExpr::Ident("off".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let err_obj = field_access(
            field_access(field_access(res_id.clone(), "data"), "err"),
            "f_0",
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_parse_f64_raw".to_string(),
                    args: vec![
                        field_access(s_id.clone(), "data"),
                        CExpr::CastToSize(Box::new(field_access(s_id, "len"))),
                        CExpr::AddrOf(Box::new(val_id.clone())),
                        CExpr::AddrOf(Box::new(off_id.clone())),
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
                        rhs: val_id,
                    },
                ],
                else_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag"),
                        rhs: CExpr::IntLit(1, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(err_obj.clone(), "tag"),
                        rhs: CExpr::IntCast {
                            to: IntKind::U8,
                            expr: Box::new(rc_id.clone()),
                        },
                    },
                    CStmt::If {
                        cond: CExpr::Cmp {
                            op: CCmpOp::Eq,
                            lhs: Box::new(rc_id),
                            rhs: Box::new(CExpr::IntLit(2, IntKind::I32)),
                        },
                        then_body: vec![CStmt::Assign {
                            lhs: field_access(
                                field_access(field_access(err_obj, "data"), "v_1"),
                                "f_offset",
                            ),
                            rhs: off_id,
                        }],
                        else_body: Vec::new(),
                    },
                ],
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("s".to_string(), CType::Named("denim_rt_str".to_string()))],
            ret: res_ty.clone(),
            locals: vec![
                ("res".to_string(), res_ty),
                ("val".to_string(), CType::Float(FloatKind::F64)),
                ("off".to_string(), CType::Int(IntKind::Int)),
                ("rc".to_string(), CType::CInt),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_int_op_intrinsic(
        &mut self,
        kind: StdIntrinsic,
        c_args: Vec<CExpr>,
        ret_ty: &MirType,
    ) -> CExpr {
        // `sat_*` returns `T` and `checked_*` returns `Option[T]`; either way the
        // operand kind is the integer inside the result type.
        let operand_kind = match ret_ty {
            MirType::Int(k) => *k,
            MirType::Option(inner) => match inner.as_ref() {
                MirType::Int(k) => *k,
                other => unreachable!("checked int op on non-integer {other:?}"),
            },
            other => unreachable!("int op intrinsic returning {other:?}"),
        };
        let callee = match kind {
            StdIntrinsic::IntSatAdd => self.ensure_int_sat_helper("add", operand_kind),
            StdIntrinsic::IntSatSub => self.ensure_int_sat_helper("sub", operand_kind),
            StdIntrinsic::IntSatMul => self.ensure_int_sat_helper("mul", operand_kind),
            StdIntrinsic::IntCheckedAdd => {
                self.ensure_int_checked_helper("add", operand_kind, ret_ty)
            }
            StdIntrinsic::IntCheckedSub => {
                self.ensure_int_checked_helper("sub", operand_kind, ret_ty)
            }
            StdIntrinsic::IntCheckedMul => {
                self.ensure_int_checked_helper("mul", operand_kind, ret_ty)
            }
            _ => unreachable!("unexpected int op intrinsic: {kind:?}"),
        };
        CExpr::Call {
            callee,
            args: c_args,
        }
    }

    /// `math.sat_add/sub/mul` for one integer kind. `__builtin_*_overflow` computes the
    /// exact result and reports whether it fits, so no C operation here can overflow.
    fn ensure_int_sat_helper(&mut self, op_name: &str, kind: IntKind) -> String {
        let fn_name = format!("denim_rt_int_sat_{op_name}_{}", kind.name());
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let int_ty = self.lower_type(&MirType::Int(kind));
        let a_id = CExpr::Ident("a".to_string());
        let b_id = CExpr::Ident("b".to_string());
        let out_id = CExpr::Ident("out".to_string());
        let max_e = CExpr::Ident(int_max_expr(kind).to_string());
        // Unsigned results only leave the range upward for add and mul, and downward for
        // sub, so the clamp is a constant; comparing an unsigned value with 0 would trip
        // `-Wtype-limits`.
        let clamp = match signed_min_expr(kind) {
            None if op_name == "sub" => CExpr::IntLit(0, kind),
            None => max_e,
            Some(min_name) => {
                let zero = CExpr::IntLit(0, kind);
                let pos_cond = match op_name {
                    "add" => CExpr::Cmp {
                        op: CCmpOp::GtEq,
                        lhs: Box::new(b_id.clone()),
                        rhs: Box::new(zero),
                    },
                    "sub" => CExpr::Cmp {
                        op: CCmpOp::Lt,
                        lhs: Box::new(b_id.clone()),
                        rhs: Box::new(zero),
                    },
                    _ => CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(CExpr::Cmp {
                            op: CCmpOp::Lt,
                            lhs: Box::new(a_id.clone()),
                            rhs: Box::new(zero.clone()),
                        }),
                        rhs: Box::new(CExpr::Cmp {
                            op: CCmpOp::Lt,
                            lhs: Box::new(b_id.clone()),
                            rhs: Box::new(zero),
                        }),
                    },
                };
                CExpr::Ternary {
                    cond: Box::new(pos_cond),
                    then_expr: Box::new(max_e),
                    else_expr: Box::new(CExpr::Ident(min_name.to_string())),
                }
            }
        };
        let body = vec![
            CStmt::If {
                cond: CExpr::Call {
                    callee: format!("__builtin_{op_name}_overflow"),
                    args: vec![a_id, b_id, CExpr::AddrOf(Box::new(out_id.clone()))],
                },
                then_body: vec![CStmt::Return(Some(clamp))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(out_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("a".to_string(), int_ty.clone()),
                ("b".to_string(), int_ty.clone()),
            ],
            ret: int_ty.clone(),
            locals: vec![("out".to_string(), int_ty)],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    /// `math.checked_add/sub/mul` for one integer kind: `None` when the exact result
    /// does not fit.
    fn ensure_int_checked_helper(
        &mut self,
        op_name: &str,
        kind: IntKind,
        ret_ty: &MirType,
    ) -> String {
        let fn_name = format!(
            "denim_rt_int_checked_{op_name}_{}",
            self.type_mangle(ret_ty)
        );
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let int_ty = self.lower_type(&MirType::Int(kind));
        let opt_ty = self.lower_type(ret_ty);
        let res_id = CExpr::Ident("res".to_string());
        let out_id = CExpr::Ident("out".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::BoolNot(Box::new(CExpr::Call {
                    callee: format!("__builtin_{op_name}_overflow"),
                    args: vec![
                        CExpr::Ident("a".to_string()),
                        CExpr::Ident("b".to_string()),
                        CExpr::AddrOf(Box::new(out_id.clone())),
                    ],
                })),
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
                        rhs: out_id,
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
            params: vec![
                ("a".to_string(), int_ty.clone()),
                ("b".to_string(), int_ty.clone()),
            ],
            ret: opt_ty.clone(),
            locals: vec![("out".to_string(), int_ty), ("res".to_string(), opt_ty)],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_bytes_to_str_rvalue(&mut self, bytes_arg: &CExpr) -> CExpr {
        self.ensure_str_type();
        self.needs_stddef_h = true;
        let data_f = field_access(bytes_arg.clone(), "data");
        CExpr::CompoundLit {
            ty: CType::Named("denim_rt_str".to_string()),
            init: Box::new(CInit::StructFields(vec![
                (
                    "data".to_string(),
                    CInit::Expr(CExpr::Ternary {
                        cond: Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(data_f.clone()),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        }),
                        then_expr: Box::new(CExpr::Cast {
                            ty: CType::ConstCharPtr,
                            expr: Box::new(data_f),
                        }),
                        else_expr: Box::new(CExpr::StringLit(String::new())),
                    }),
                ),
                (
                    "len".to_string(),
                    CInit::Expr(field_access(bytes_arg.clone(), "len")),
                ),
                (
                    "alloc".to_string(),
                    CInit::Expr(CExpr::Ident("NULL".to_string())),
                ),
            ])),
        }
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
        let body = build_bytes_into_str_body();
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: false,
            name: fn_name.clone(),
            params: vec![("b".to_string(), CType::Ptr(Box::new(list_ty)))],
            ret: CType::Named("denim_rt_str".to_string()),
            locals: Vec::new(),
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn emit_mem_intrinsic_rvalue(&mut self, kind: StdIntrinsic, c_args: Vec<CExpr>) -> CExpr {
        self.mark_cap_context_needed();
        let (helper, callee) = match kind {
            StdIntrinsic::MemHeap => (StdRuntimeHelper::MemHeap, "denim_rt_mem_heap"),
            StdIntrinsic::AllocNone => (StdRuntimeHelper::AllocNone, "denim_rt_alloc_none"),
            StdIntrinsic::MemArenaNew => (StdRuntimeHelper::MemArena, "denim_rt_mem_arena_new"),
            StdIntrinsic::MemArenaAlloc => {
                self.std_helpers.insert(StdRuntimeHelper::MemArena);
                (StdRuntimeHelper::MemArenaAlloc, "denim_rt_mem_arena_alloc")
            }
            StdIntrinsic::MemArenaReset => {
                self.std_helpers.insert(StdRuntimeHelper::MemArena);
                (StdRuntimeHelper::MemArenaReset, "denim_rt_mem_arena_reset")
            }
            StdIntrinsic::MemFixedNew => (StdRuntimeHelper::MemFixed, "denim_rt_mem_fixed_new"),
            StdIntrinsic::MemFixedAlloc => {
                self.std_helpers.insert(StdRuntimeHelper::MemFixed);
                (StdRuntimeHelper::MemFixedAlloc, "denim_rt_mem_fixed_alloc")
            }
            StdIntrinsic::MemFixedReset => {
                self.std_helpers.insert(StdRuntimeHelper::MemFixed);
                (StdRuntimeHelper::MemFixedReset, "denim_rt_mem_fixed_reset")
            }
            StdIntrinsic::MemLimitNew => (StdRuntimeHelper::MemLimit, "denim_rt_mem_limit_new"),
            StdIntrinsic::MemLimitAlloc => {
                self.std_helpers.insert(StdRuntimeHelper::MemLimit);
                (StdRuntimeHelper::MemLimitAlloc, "denim_rt_mem_limit_alloc")
            }
            StdIntrinsic::MemLimitUsed => {
                self.std_helpers.insert(StdRuntimeHelper::MemLimit);
                (StdRuntimeHelper::MemLimitUsed, "denim_rt_mem_limit_used")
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

    fn emit_io_std_stream(&mut self, ret_ty: &MirType, fd: i128) -> CExpr {
        self.mark_std_io_needed();
        let c_ty = self.lower_type(ret_ty);
        CExpr::CompoundLit {
            ty: c_ty,
            init: Box::new(CInit::StructFields(vec![
                (
                    "f_fd".to_string(),
                    CInit::Expr(CExpr::IntLit(fd, IntKind::Int)),
                ),
                ("f_owned".to_string(), CInit::Expr(CExpr::BoolLit(false))),
                (
                    "f_sim".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                ),
            ])),
        }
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
        let data_id = CExpr::Ident("data".to_string());
        let body = build_int_result_wrapper_body(
            &res_ty,
            "denim_rt_stream_write_raw",
            vec![
                CExpr::Ident("fd".to_string()),
                CExpr::Ident("sim".to_string()),
                field_access(data_id.clone(), "data"),
                field_access(data_id, "len"),
                CExpr::AddrOf(Box::new(CExpr::Ident("out_n".to_string()))),
            ],
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("fd".to_string(), CType::Int(IntKind::Int)),
                ("sim".to_string(), CType::Int(IntKind::Int)),
                ("data".to_string(), view_u8),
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
        let fn_name = format!("denim_rt_wrap_sread_{}", self.type_mangle(ret_ty));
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
            "denim_rt_stream_read_raw",
            vec![
                CExpr::Ident("fd".to_string()),
                CExpr::Ident("sim".to_string()),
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
                ("sim".to_string(), CType::Int(IntKind::Int)),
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
        let s_id = CExpr::Ident("s".to_string());
        let body = build_void_result_wrapper_body(
            "denim_rt_stream_close_raw",
            vec![
                field_access(s_id.clone(), "f_fd"),
                field_access(s_id.clone(), "f_owned"),
                field_access(s_id, "f_sim"),
            ],
        );
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("s".to_string(), stream_ty)],
            ret: res_ty.clone(),
            locals: vec![("rc".to_string(), CType::CInt), ("res".to_string(), res_ty)],
            unused_params: Vec::new(),
            body,
        });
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
                cond: CExpr::LogicalAnd(
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(CExpr::Ident("denim_rt_argv_len".to_string())),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    }),
                    Box::new(CExpr::Cmp {
                        op: CCmpOp::NotEq,
                        lhs: Box::new(CExpr::Ident("denim_rt_argv_buf".to_string())),
                        rhs: Box::new(CExpr::Ident("NULL".to_string())),
                    }),
                ),
                then_body: vec![CStmt::Return(Some(CExpr::CompoundLit {
                    ty: view_ty.clone(),
                    init: Box::new(CInit::StructFields(vec![
                        (
                            "data".to_string(),
                            CInit::Expr(CExpr::Ident("denim_rt_argv_buf".to_string())),
                        ),
                        (
                            "len".to_string(),
                            CInit::Expr(CExpr::Ident("denim_rt_argv_len".to_string())),
                        ),
                    ])),
                }))],
                else_body: Vec::new(),
            },
            CStmt::Return(Some(CExpr::CompoundLit {
                ty: view_ty.clone(),
                init: Box::new(CInit::StructFields(vec![
                    (
                        "data".to_string(),
                        CInit::Expr(CExpr::AddrOf(Box::new(CExpr::Ident(sentinel)))),
                    ),
                    (
                        "len".to_string(),
                        CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                    ),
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
        let fn_name = format!("denim_rt_wrap_os_var_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let opt_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Call {
                    callee: "denim_rt_os_var_raw".to_string(),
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

    fn ensure_os_euid_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_os_euid_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let opt_ty = self.lower_type(ret_ty);
        let res_id = CExpr::Ident("res".to_string());
        let body = vec![
            CStmt::If {
                cond: CExpr::Call {
                    callee: "denim_rt_os_euid_raw".to_string(),
                    args: vec![CExpr::AddrOf(Box::new(CExpr::Ident("val".to_string())))],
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
            params: Vec::new(),
            ret: opt_ty.clone(),
            locals: vec![
                ("val".to_string(), CType::Int(IntKind::U32)),
                ("res".to_string(), opt_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_os_vars_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_os_vars_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let MirType::List { elem } = ret_ty else {
            unreachable!("__rt_os_vars returns [..]Var");
        };
        let list_ty = self.lower_type(ret_ty);
        let elem_ty = self.lower_type(elem);
        let body = build_os_vars_wrapper_body(&elem_ty);
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: Vec::new(),
            ret: list_ty.clone(),
            locals: vec![
                (
                    "items".to_string(),
                    CType::Ptr(Box::new(CType::Named("denim_rt_env_var".to_string()))),
                ),
                ("n".to_string(), CType::Int(IntKind::Int)),
                ("al".to_string(), CType::VoidPtr),
                ("rc".to_string(), CType::CInt),
                ("data".to_string(), CType::Ptr(Box::new(elem_ty))),
                ("i".to_string(), CType::Int(IntKind::Int)),
                ("res".to_string(), list_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_stat_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_stat_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let ok_info = field_access(
            field_access(field_access(res_id.clone(), "data"), "ok"),
            "f_0",
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_stat_raw".to_string(),
                    args: vec![
                        path_id.clone(),
                        CExpr::AddrOf(Box::new(CExpr::Ident("kind_tag".to_string()))),
                        CExpr::AddrOf(Box::new(CExpr::Ident("sz".to_string()))),
                        CExpr::AddrOf(Box::new(CExpr::Ident("mode".to_string()))),
                        CExpr::AddrOf(Box::new(CExpr::Ident("mtime_ns".to_string()))),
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
                        lhs: field_access(field_access(ok_info.clone(), "f_kind"), "tag"),
                        rhs: CExpr::Ident("kind_tag".to_string()),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_info.clone(), "f_size"),
                        rhs: CExpr::Ident("sz".to_string()),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_info.clone(), "f_mode"),
                        rhs: CExpr::Ident("mode".to_string()),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_info, "f_modified_ns"),
                        rhs: CExpr::Ident("mtime_ns".to_string()),
                    },
                ],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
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
                ("kind_tag".to_string(), CType::Int(IntKind::U8)),
                ("sz".to_string(), CType::Int(IntKind::I64)),
                ("mode".to_string(), CType::Int(IntKind::U32)),
                ("mtime_ns".to_string(), CType::Int(IntKind::I64)),
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_read_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_read_{}", self.type_mangle(ret_ty));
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
                    callee: "denim_rt_fs_read_raw".to_string(),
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &CExpr::Ident("path".to_string())),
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
                ("val".to_string(), str_ty.clone()),
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_write_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_write_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_write_raw".to_string(),
                    args: vec![path_id.clone(), CExpr::Ident("data".to_string())],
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("data".to_string(), str_ty.clone()),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_list_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_list_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let MirType::Result { ok, .. } = ret_ty else {
            unreachable!("__rt_fs_list returns Result[[..]DirEntry, Error]");
        };
        let MirType::List { elem } = ok.as_ref() else {
            unreachable!("__rt_fs_list Ok payload is [..]DirEntry");
        };
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let elem_ty = self.lower_type(elem);
        let body = build_fs_list_wrapper_body(&elem_ty);
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("path".to_string(), str_ty.clone())],
            ret: res_ty.clone(),
            locals: vec![
                (
                    "items".to_string(),
                    CType::Ptr(Box::new(CType::Named("denim_rt_dir_entry".to_string()))),
                ),
                ("n".to_string(), CType::Int(IntKind::Int)),
                ("al".to_string(), CType::VoidPtr),
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("data".to_string(), CType::Ptr(Box::new(elem_ty))),
                ("i".to_string(), CType::Int(IntKind::Int)),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_open_wrapper(&mut self, ret_ty: &MirType, mode: i128) -> String {
        let fn_name = format!("denim_rt_wrap_fs_open_{mode}_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let ok_stream = field_access(
            field_access(field_access(res_id.clone(), "data"), "ok"),
            "f_0",
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_open_raw".to_string(),
                    args: vec![
                        path_id.clone(),
                        CExpr::IntLit(mode, IntKind::I32),
                        CExpr::AddrOf(Box::new(CExpr::Ident("fd".to_string()))),
                        CExpr::AddrOf(Box::new(CExpr::Ident("sim".to_string()))),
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
                        lhs: field_access(ok_stream.clone(), "f_fd"),
                        rhs: CExpr::Ident("fd".to_string()),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_stream.clone(), "f_owned"),
                        rhs: CExpr::BoolLit(true),
                    },
                    CStmt::Assign {
                        lhs: field_access(ok_stream, "f_sim"),
                        rhs: CExpr::Ident("sim".to_string()),
                    },
                ],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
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
                ("fd".to_string(), CType::Int(IntKind::Int)),
                ("sim".to_string(), CType::Int(IntKind::Int)),
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_dir_open_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_dir_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let ok_dir = field_access(
            field_access(field_access(res_id.clone(), "data"), "ok"),
            "f_0",
        );
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_dir_open_raw".to_string(),
                    args: vec![
                        path_id.clone(),
                        CExpr::AddrOf(Box::new(CExpr::Ident("h".to_string()))),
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
                        lhs: field_access(ok_dir, "f_handle"),
                        rhs: CExpr::Ident("h".to_string()),
                    },
                ],
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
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
                ("h".to_string(), CType::Int(IntKind::Int)),
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_dir_next_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_dnext_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let opt_ty = self.lower_type(ret_ty);
        let res_id = CExpr::Ident("res".to_string());
        let ent_id = CExpr::Ident("ent".to_string());
        let some_val = field_access(
            field_access(field_access(res_id.clone(), "data"), "some"),
            "f_0",
        );
        let body = vec![
            CStmt::If {
                cond: CExpr::Call {
                    callee: "denim_rt_fs_dir_next_raw".to_string(),
                    args: vec![
                        CExpr::Ident("handle".to_string()),
                        CExpr::AddrOf(Box::new(ent_id.clone())),
                    ],
                },
                then_body: vec![
                    CStmt::Assign {
                        lhs: field_access(res_id.clone(), "tag"),
                        rhs: CExpr::IntLit(1, IntKind::U8),
                    },
                    CStmt::Assign {
                        lhs: field_access(some_val.clone(), "f_name"),
                        rhs: field_access(ent_id.clone(), "name"),
                    },
                    CStmt::Assign {
                        lhs: field_access(some_val, "f_is_dir"),
                        rhs: field_access(ent_id, "is_dir"),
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
        });
        fn_name
    }

    fn ensure_fs_dir_close_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_dclose_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let dir_sid = self
            .mir
            .structs
            .iter()
            .find(|s| s.pkg.as_deref() == Some("std_fs") && s.name == "Dir")
            .map_or(denim_sema::StructId(0), |s| s.id);
        let dir_ty = self.lower_type(&MirType::Struct(dir_sid));
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("err_path".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_dir_close_raw".to_string(),
                    args: vec![
                        field_access(CExpr::Ident("d".to_string()), "f_handle"),
                        CExpr::AddrOf(Box::new(path_id.clone())),
                    ],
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
                else_body: build_fs_err_stmts_owned(&res_id, &rc_id, &path_id),
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("d".to_string(), dir_ty)],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_path1_wrapper(&mut self, ret_ty: &MirType, op: &str, raw_callee: &str) -> String {
        let fn_name = format!("denim_rt_wrap_fs_{op}_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: raw_callee.to_string(),
                    args: vec![path_id.clone()],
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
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
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_path2_wrapper(&mut self, ret_ty: &MirType, op: &str, raw_callee: &str) -> String {
        let fn_name = format!("denim_rt_wrap_fs_{op}_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let from_id = CExpr::Ident("from".to_string());
        let to_id = CExpr::Ident("to".to_string());
        let which_id = CExpr::Ident("which".to_string());
        let fail_path = CExpr::Ternary {
            cond: Box::new(CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(which_id.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::I32)),
            }),
            then_expr: Box::new(to_id.clone()),
            else_expr: Box::new(from_id.clone()),
        };
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: raw_callee.to_string(),
                    args: vec![from_id, to_id, CExpr::AddrOf(Box::new(which_id))],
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &fail_path),
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("from".to_string(), str_ty.clone()),
                ("to".to_string(), str_ty.clone()),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("which".to_string(), CType::CInt),
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_link_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_link_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let target_id = CExpr::Ident("target".to_string());
        let at_id = CExpr::Ident("at".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_link_raw".to_string(),
                    args: vec![target_id, at_id.clone()],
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &at_id),
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("target".to_string(), str_ty.clone()),
                ("at".to_string(), str_ty.clone()),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_str_result_wrapper(&mut self, ret_ty: &MirType, op: &str, raw_fn: &str) -> String {
        let fn_name = format!("denim_rt_wrap_fs_{op}_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: raw_fn.to_string(),
                    args: vec![
                        path_id.clone(),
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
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
                ("val".to_string(), str_ty.clone()),
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_set_mode_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_set_mode_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_set_mode_raw".to_string(),
                    args: vec![path_id.clone(), CExpr::Ident("mode".to_string())],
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("mode".to_string(), CType::Int(IntKind::U32)),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_fs_set_len_wrapper(&mut self, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_fs_set_len_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let res_id = CExpr::Ident("res".to_string());
        let rc_id = CExpr::Ident("rc".to_string());
        let path_id = CExpr::Ident("path".to_string());
        let body = vec![
            CStmt::Assign {
                lhs: rc_id.clone(),
                rhs: CExpr::Call {
                    callee: "denim_rt_fs_set_len_raw".to_string(),
                    args: vec![path_id.clone(), CExpr::Ident("len".to_string())],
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
                else_body: build_fs_err_stmts(&res_id, &rc_id, &path_id),
            },
            CStmt::Return(Some(res_id)),
        ];
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![
                ("path".to_string(), str_ty.clone()),
                ("len".to_string(), CType::Int(IntKind::I64)),
            ],
            ret: res_ty.clone(),
            locals: vec![
                ("err_path".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_proc_run_wrapper(&mut self, cmd_ty: &MirType, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_proc_run_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let cmd_c_ty = self.lower_type(cmd_ty);
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let body = build_proc_run_wrapper_body();
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("cmd".to_string(), cmd_c_ty)],
            ret: res_ty.clone(),
            locals: vec![
                ("has_dir".to_string(), CType::Bool),
                ("dir_val".to_string(), str_ty.clone()),
                ("has_env".to_string(), CType::Bool),
                (
                    "env_items".to_string(),
                    CType::Ptr(Box::new(CType::Named("denim_rt_env_var".to_string()))),
                ),
                ("env_len".to_string(), CType::Int(IntKind::Int)),
                ("ei".to_string(), CType::Int(IntKind::Int)),
                ("exit_tag".to_string(), CType::Int(IntKind::U8)),
                ("exit_val".to_string(), CType::Int(IntKind::Int)),
                ("out_s".to_string(), str_ty.clone()),
                ("err_s".to_string(), str_ty.clone()),
                ("err_str".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    fn ensure_proc_status_wrapper(&mut self, cmd_ty: &MirType, ret_ty: &MirType) -> String {
        let fn_name = format!("denim_rt_wrap_proc_status_{}", self.type_mangle(ret_ty));
        if !self.declared_rt_helpers.insert(fn_name.clone()) {
            return fn_name;
        }
        let cmd_c_ty = self.lower_type(cmd_ty);
        let res_ty = self.lower_type(ret_ty);
        let str_ty = self.lower_type(&MirType::String);
        let body = build_proc_status_wrapper_body();
        self.push_rt_helper(CFn {
            is_static: true,
            is_inline: true,
            name: fn_name.clone(),
            params: vec![("cmd".to_string(), cmd_c_ty)],
            ret: res_ty.clone(),
            locals: vec![
                ("has_dir".to_string(), CType::Bool),
                ("dir_val".to_string(), str_ty.clone()),
                ("has_env".to_string(), CType::Bool),
                (
                    "env_items".to_string(),
                    CType::Ptr(Box::new(CType::Named("denim_rt_env_var".to_string()))),
                ),
                ("env_len".to_string(), CType::Int(IntKind::Int)),
                ("ei".to_string(), CType::Int(IntKind::Int)),
                ("exit_tag".to_string(), CType::Int(IntKind::U8)),
                ("exit_val".to_string(), CType::Int(IntKind::Int)),
                ("err_str".to_string(), str_ty),
                ("rc".to_string(), CType::CInt),
                ("res".to_string(), res_ty),
            ],
            unused_params: Vec::new(),
            body,
        });
        fn_name
    }

    /// Emits stderr printing for an `Err(e)` returned by `fn main() -> Result[void, E]`.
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
        eid: denim_mir::EnumId,
        edef: &denim_mir::MirEnum,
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
                    field_access(field_access(err_val.clone(), "data"), &format!("v_{v_idx}")),
                    &format!("f_{}", f0.name),
                );
                self.emit_main_err_val_print(&f0.ty, inner_val, &mut then_body);
            }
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

    fn emit_main_err_val_print(&mut self, err_ty: &MirType, err_val: CExpr, out: &mut Vec<CStmt>) {
        self.needs_stdio_h = true;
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
        self.needs_fmt_stream = true;
        self.needs_unistd_h = true;
        self.needs_errno_h = true;
        self.std_helpers.insert(StdRuntimeHelper::FmtCstr);
        let dbg_fn = self.ensure_dbg_helper(err_ty);
        let buf_id = CExpr::Ident("denim_err_buf".to_string());
        let w_id = CExpr::Ident("denim_err_w".to_string());
        let w_ptr = CExpr::AddrOf(Box::new(w_id));
        out.push(CStmt::VarDecl {
            name: "denim_err_buf".to_string(),
            ty: CType::Named("denim_rt_io_buf".to_string()),
            init: CInit::Zero,
        });
        out.push(CStmt::VarDecl {
            name: "denim_err_w".to_string(),
            ty: CType::Named("denim_rt_fmt_writer".to_string()),
            init: CInit::Expr(CExpr::Call {
                callee: "denim_rt_fmt_writer_stream".to_string(),
                args: vec![
                    CExpr::IntLit(2, IntKind::Int),
                    CExpr::IntLit(0, IntKind::Int),
                    field_access(buf_id, "data"),
                    CExpr::IntLit(1024, IntKind::U64),
                ],
            }),
        });
        out.push(CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_cstr".to_string(),
            args: vec![w_ptr.clone(), CExpr::StringLit("error: ".to_string())],
        }));
        out.push(CStmt::Expr(CExpr::Call {
            callee: dbg_fn,
            args: vec![
                w_ptr.clone(),
                err_val,
                CExpr::IntLit(0, IntKind::I32),
                CExpr::BoolLit(true),
            ],
        }));
        out.push(CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_write_bytes".to_string(),
            args: vec![
                w_ptr.clone(),
                CExpr::StringLit("\n".to_string()),
                CExpr::IntLit(1, IntKind::U64),
            ],
        }));
        out.push(CStmt::Expr(CExpr::Call {
            callee: "denim_rt_fmt_flush".to_string(),
            args: vec![w_ptr],
        }));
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

fn build_os_vars_copy_stmts(elem_ty: &CType, oom_trap: CStmt) -> Vec<CStmt> {
    let items_id = CExpr::Ident("items".to_string());
    let n_id = CExpr::Ident("n".to_string());
    let al_id = CExpr::Ident("al".to_string());
    let data_id = CExpr::Ident("data".to_string());
    let i_id = CExpr::Ident("i".to_string());
    let item_i = CExpr::Index {
        arr: Box::new(items_id.clone()),
        index: Box::new(i_id.clone()),
    };
    let data_i = CExpr::Index {
        arr: Box::new(data_id.clone()),
        index: Box::new(i_id.clone()),
    };
    vec![
        CStmt::Assign {
            lhs: data_id.clone(),
            rhs: CExpr::Cast {
                ty: CType::Ptr(Box::new(elem_ty.clone())),
                expr: Box::new(CExpr::Call {
                    callee: "denim_rt_a_alloc".to_string(),
                    args: vec![
                        al_id.clone(),
                        CExpr::SizeMul(
                            Box::new(CExpr::CastToSize(Box::new(n_id.clone()))),
                            Box::new(CExpr::SizeOf(elem_ty.clone())),
                        ),
                    ],
                }),
            },
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(data_id),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: vec![
                CStmt::Expr(CExpr::Call {
                    callee: "denim_rt_env_vars_free".to_string(),
                    args: vec![items_id, CExpr::CastToSize(Box::new(n_id.clone())), al_id],
                }),
                oom_trap,
            ],
            else_body: Vec::new(),
        },
        CStmt::While {
            cond: CExpr::Cmp {
                op: CCmpOp::Lt,
                lhs: Box::new(i_id.clone()),
                rhs: Box::new(n_id),
            },
            body: vec![
                CStmt::Assign {
                    lhs: field_access(data_i.clone(), "f_name"),
                    rhs: field_access(item_i.clone(), "name"),
                },
                CStmt::Assign {
                    lhs: field_access(data_i, "f_value"),
                    rhs: field_access(item_i, "value"),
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
        },
    ]
}

fn build_os_vars_wrapper_body(elem_ty: &CType) -> Vec<CStmt> {
    let res_id = CExpr::Ident("res".to_string());
    let rc_id = CExpr::Ident("rc".to_string());
    let items_id = CExpr::Ident("items".to_string());
    let n_id = CExpr::Ident("n".to_string());
    let al_id = CExpr::Ident("al".to_string());
    let data_id = CExpr::Ident("data".to_string());
    let oom_trap = CStmt::Trap {
        file: "std/os/os.den".to_string(),
        line: 1,
        use_call_loc: false,
        check_id: 0,
        message: "out of memory".to_string(),
    };
    let copy_stmts = build_os_vars_copy_stmts(elem_ty, oom_trap.clone());
    vec![
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::Call {
                callee: "denim_rt_os_vars_raw".to_string(),
                args: vec![
                    CExpr::AddrOf(Box::new(items_id.clone())),
                    CExpr::AddrOf(Box::new(n_id.clone())),
                    CExpr::AddrOf(Box::new(al_id.clone())),
                ],
            },
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(rc_id),
                rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
            },
            then_body: vec![oom_trap],
            else_body: Vec::new(),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Gt,
                lhs: Box::new(n_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: copy_stmts,
            else_body: Vec::new(),
        },
        CStmt::Expr(CExpr::Call {
            callee: "free".to_string(),
            args: vec![items_id],
        }),
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "data"),
            rhs: data_id,
        },
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "len"),
            rhs: n_id.clone(),
        },
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "cap"),
            rhs: n_id.clone(),
        },
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "alloc"),
            rhs: CExpr::Ternary {
                cond: Box::new(CExpr::Cmp {
                    op: CCmpOp::Gt,
                    lhs: Box::new(n_id),
                    rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                }),
                then_expr: Box::new(al_id),
                else_expr: Box::new(CExpr::Ident("NULL".to_string())),
            },
        },
        CStmt::Return(Some(res_id)),
    ]
}

fn build_fs_err_stmts(res_id: &CExpr, rc_id: &CExpr, path_id: &CExpr) -> Vec<CStmt> {
    let err_path = CExpr::Ident("err_path".to_string());
    let mut out = vec![CStmt::Expr(CExpr::Call {
        callee: "denim_rt_str_try_clone_in".to_string(),
        args: vec![
            path_id.clone(),
            CExpr::Ident("NULL".to_string()),
            CExpr::AddrOf(Box::new(err_path.clone())),
        ],
    })];
    out.extend(build_fs_err_stmts_owned(res_id, rc_id, &err_path));
    out
}

fn build_fs_err_stmts_owned(res_id: &CExpr, rc_id: &CExpr, err_path: &CExpr) -> Vec<CStmt> {
    let err_val = field_access(
        field_access(field_access(res_id.clone(), "data"), "err"),
        "f_0",
    );
    let err_data = field_access(err_val.clone(), "data");
    vec![
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "tag"),
            rhs: CExpr::IntLit(1, IntKind::U8),
        },
        CStmt::Assign {
            lhs: field_access(err_val, "tag"),
            rhs: CExpr::IntCast {
                to: IntKind::U8,
                expr: Box::new(rc_id.clone()),
            },
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::I32)),
            },
            then_body: vec![CStmt::Assign {
                lhs: field_access(field_access(err_data.clone(), "v_0"), "f_path"),
                rhs: err_path.clone(),
            }],
            else_body: vec![CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(rc_id.clone()),
                    rhs: Box::new(CExpr::IntLit(2, IntKind::I32)),
                },
                then_body: vec![CStmt::Assign {
                    lhs: field_access(field_access(err_data.clone(), "v_1"), "f_path"),
                    rhs: err_path.clone(),
                }],
                else_body: vec![CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(rc_id.clone()),
                        rhs: Box::new(CExpr::IntLit(4, IntKind::I32)),
                    },
                    then_body: vec![CStmt::Assign {
                        lhs: field_access(field_access(err_data.clone(), "v_3"), "f_path"),
                        rhs: err_path.clone(),
                    }],
                    else_body: vec![CStmt::Assign {
                        lhs: field_access(field_access(err_data, "v_2"), "f_path"),
                        rhs: err_path.clone(),
                    }],
                }],
            }],
        },
    ]
}

fn build_fs_list_copy_body(elem_ty: &CType) -> Vec<CStmt> {
    let res_id = CExpr::Ident("res".to_string());
    let items_id = CExpr::Ident("items".to_string());
    let n_id = CExpr::Ident("n".to_string());
    let al_id = CExpr::Ident("al".to_string());
    let data_id = CExpr::Ident("data".to_string());
    let i_id = CExpr::Ident("i".to_string());
    let item_i = CExpr::Index {
        arr: Box::new(items_id.clone()),
        index: Box::new(i_id.clone()),
    };
    let data_i = CExpr::Index {
        arr: Box::new(data_id.clone()),
        index: Box::new(i_id.clone()),
    };
    let mut oom_body = vec![CStmt::Expr(CExpr::Call {
        callee: "denim_rt_dir_entries_free".to_string(),
        args: vec![items_id, CExpr::CastToSize(Box::new(n_id.clone())), al_id],
    })];
    oom_body.extend(build_fs_err_stmts(
        &res_id,
        &CExpr::IntLit(3, IntKind::I32),
        &CExpr::Ident("path".to_string()),
    ));
    oom_body.push(CStmt::Return(Some(res_id)));
    vec![
        CStmt::Assign {
            lhs: data_id.clone(),
            rhs: CExpr::Cast {
                ty: CType::Ptr(Box::new(elem_ty.clone())),
                expr: Box::new(CExpr::Call {
                    callee: "denim_rt_a_alloc".to_string(),
                    args: vec![
                        CExpr::Ident("al".to_string()),
                        CExpr::SizeMul(
                            Box::new(CExpr::CastToSize(Box::new(n_id.clone()))),
                            Box::new(CExpr::SizeOf(elem_ty.clone())),
                        ),
                    ],
                }),
            },
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(data_id),
                rhs: Box::new(CExpr::Ident("NULL".to_string())),
            },
            then_body: oom_body,
            else_body: Vec::new(),
        },
        CStmt::While {
            cond: CExpr::Cmp {
                op: CCmpOp::Lt,
                lhs: Box::new(i_id.clone()),
                rhs: Box::new(n_id),
            },
            body: vec![
                CStmt::Assign {
                    lhs: field_access(data_i.clone(), "f_name"),
                    rhs: field_access(item_i.clone(), "name"),
                },
                CStmt::Assign {
                    lhs: field_access(data_i, "f_is_dir"),
                    rhs: field_access(item_i, "is_dir"),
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
        },
    ]
}

fn build_fs_list_wrapper_body(elem_ty: &CType) -> Vec<CStmt> {
    let res_id = CExpr::Ident("res".to_string());
    let rc_id = CExpr::Ident("rc".to_string());
    let items_id = CExpr::Ident("items".to_string());
    let n_id = CExpr::Ident("n".to_string());
    let al_id = CExpr::Ident("al".to_string());
    let data_id = CExpr::Ident("data".to_string());
    let ok_list = field_access(
        field_access(field_access(res_id.clone(), "data"), "ok"),
        "f_0",
    );
    let copy_body = build_fs_list_copy_body(elem_ty);
    vec![
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::Call {
                callee: "denim_rt_fs_list_raw".to_string(),
                args: vec![
                    CExpr::Ident("path".to_string()),
                    CExpr::AddrOf(Box::new(items_id.clone())),
                    CExpr::AddrOf(Box::new(n_id.clone())),
                    CExpr::AddrOf(Box::new(al_id.clone())),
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
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(n_id.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    },
                    then_body: copy_body,
                    else_body: Vec::new(),
                },
                CStmt::Expr(CExpr::Call {
                    callee: "free".to_string(),
                    args: vec![items_id],
                }),
                CStmt::Assign {
                    lhs: field_access(res_id.clone(), "tag"),
                    rhs: CExpr::IntLit(0, IntKind::U8),
                },
                CStmt::Assign {
                    lhs: field_access(ok_list.clone(), "data"),
                    rhs: data_id,
                },
                CStmt::Assign {
                    lhs: field_access(ok_list.clone(), "len"),
                    rhs: n_id.clone(),
                },
                CStmt::Assign {
                    lhs: field_access(ok_list.clone(), "cap"),
                    rhs: n_id.clone(),
                },
                CStmt::Assign {
                    lhs: field_access(ok_list, "alloc"),
                    rhs: CExpr::Ternary {
                        cond: Box::new(CExpr::Cmp {
                            op: CCmpOp::Gt,
                            lhs: Box::new(n_id),
                            rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                        }),
                        then_expr: Box::new(al_id),
                        else_expr: Box::new(CExpr::Ident("NULL".to_string())),
                    },
                },
            ],
            else_body: build_fs_err_stmts(&res_id, &rc_id, &CExpr::Ident("path".to_string())),
        },
        CStmt::Return(Some(res_id)),
    ]
}

fn build_proc_env_copy_loop(env_list: &CExpr) -> CStmt {
    let env_items_id = CExpr::Ident("env_items".to_string());
    let env_len_id = CExpr::Ident("env_len".to_string());
    let ei_id = CExpr::Ident("ei".to_string());
    let src_i = CExpr::Index {
        arr: Box::new(field_access(env_list.clone(), "data")),
        index: Box::new(ei_id.clone()),
    };
    let dst_i = CExpr::Index {
        arr: Box::new(env_items_id),
        index: Box::new(ei_id.clone()),
    };
    CStmt::While {
        cond: CExpr::Cmp {
            op: CCmpOp::Lt,
            lhs: Box::new(ei_id.clone()),
            rhs: Box::new(env_len_id),
        },
        body: vec![
            CStmt::Assign {
                lhs: field_access(dst_i.clone(), "name"),
                rhs: field_access(src_i.clone(), "f_name"),
            },
            CStmt::Assign {
                lhs: field_access(dst_i, "value"),
                rhs: field_access(src_i, "f_value"),
            },
            CStmt::Assign {
                lhs: ei_id.clone(),
                rhs: CExpr::WrapArith {
                    op: CWrapOp::Add,
                    kind: IntKind::Int,
                    lhs: Box::new(ei_id),
                    rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
                },
            },
        ],
    }
}

fn build_proc_env_pack_stmts(cmd_id: &CExpr, res_id: &CExpr, err_tag: &CExpr) -> Vec<CStmt> {
    let has_env_id = CExpr::Ident("has_env".to_string());
    let env_items_id = CExpr::Ident("env_items".to_string());
    let env_len_id = CExpr::Ident("env_len".to_string());
    let env_list = field_access(
        field_access(
            field_access(field_access(cmd_id.clone(), "f_env"), "data"),
            "some",
        ),
        "f_0",
    );
    let env_var_ty = CType::Named("denim_rt_env_var".to_string());
    let copy_loop = build_proc_env_copy_loop(&env_list);
    vec![
        CStmt::Assign {
            lhs: has_env_id.clone(),
            rhs: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(field_access(field_access(cmd_id.clone(), "f_env"), "tag")),
                rhs: Box::new(CExpr::IntLit(0, IntKind::U8)),
            },
        },
        CStmt::If {
            cond: has_env_id,
            then_body: vec![
                CStmt::Assign {
                    lhs: env_len_id.clone(),
                    rhs: field_access(env_list, "len"),
                },
                CStmt::If {
                    cond: CExpr::Cmp {
                        op: CCmpOp::Gt,
                        lhs: Box::new(env_len_id.clone()),
                        rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
                    },
                    then_body: vec![
                        CStmt::Assign {
                            lhs: env_items_id.clone(),
                            rhs: CExpr::Cast {
                                ty: CType::Ptr(Box::new(env_var_ty.clone())),
                                expr: Box::new(CExpr::Call {
                                    callee: "malloc".to_string(),
                                    args: vec![CExpr::SizeMul(
                                        Box::new(CExpr::CastToSize(Box::new(env_len_id))),
                                        Box::new(CExpr::SizeOf(env_var_ty)),
                                    )],
                                }),
                            },
                        },
                        CStmt::If {
                            cond: CExpr::Cmp {
                                op: CCmpOp::Eq,
                                lhs: Box::new(env_items_id),
                                rhs: Box::new(CExpr::Ident("NULL".to_string())),
                            },
                            then_body: vec![
                                CStmt::Assign {
                                    lhs: field_access(res_id.clone(), "tag"),
                                    rhs: CExpr::IntLit(1, IntKind::U8),
                                },
                                CStmt::Assign {
                                    lhs: err_tag.clone(),
                                    rhs: CExpr::IntLit(5, IntKind::U8),
                                },
                                CStmt::Return(Some(res_id.clone())),
                            ],
                            else_body: Vec::new(),
                        },
                        copy_loop,
                    ],
                    else_body: Vec::new(),
                },
            ],
            else_body: Vec::new(),
        },
    ]
}

fn build_proc_run_ok_stmts(res_id: &CExpr) -> Vec<CStmt> {
    let exit_tag_id = CExpr::Ident("exit_tag".to_string());
    let exit_val_id = CExpr::Ident("exit_val".to_string());
    let ok_val = field_access(
        field_access(field_access(res_id.clone(), "data"), "ok"),
        "f_0",
    );
    let ok_exit = field_access(ok_val.clone(), "f_exit");
    vec![
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "tag"),
            rhs: CExpr::IntLit(0, IntKind::U8),
        },
        CStmt::Assign {
            lhs: field_access(ok_exit.clone(), "tag"),
            rhs: exit_tag_id.clone(),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(exit_tag_id),
                rhs: Box::new(CExpr::IntLit(1, IntKind::U8)),
            },
            then_body: vec![CStmt::Assign {
                lhs: field_access(
                    field_access(field_access(ok_exit.clone(), "data"), "v_0"),
                    "f_code",
                ),
                rhs: exit_val_id.clone(),
            }],
            else_body: vec![CStmt::Assign {
                lhs: field_access(
                    field_access(field_access(ok_exit, "data"), "v_1"),
                    "f_signal",
                ),
                rhs: exit_val_id,
            }],
        },
        CStmt::Assign {
            lhs: field_access(ok_val.clone(), "f_stdout"),
            rhs: CExpr::Ident("out_s".to_string()),
        },
        CStmt::Assign {
            lhs: field_access(ok_val, "f_stderr"),
            rhs: CExpr::Ident("err_s".to_string()),
        },
    ]
}

fn build_proc_err_stmts(
    res_id: &CExpr,
    rc_id: &CExpr,
    cmd_id: &CExpr,
    dir_val_id: &CExpr,
) -> Vec<CStmt> {
    let err_str = CExpr::Ident("err_str".to_string());
    let err_val = field_access(
        field_access(field_access(res_id.clone(), "data"), "err"),
        "f_0",
    );
    let err_tag = field_access(err_val.clone(), "tag");
    let err_data = field_access(err_val, "data");
    let clone_into = |src: CExpr, tag_val: i128, variant: &str, field: &str| CStmt::If {
        cond: CExpr::Call {
            callee: "denim_rt_str_try_clone_in".to_string(),
            args: vec![
                src,
                CExpr::Ident("NULL".to_string()),
                CExpr::AddrOf(Box::new(err_str.clone())),
            ],
        },
        then_body: vec![
            CStmt::Assign {
                lhs: err_tag.clone(),
                rhs: CExpr::IntLit(tag_val, IntKind::U8),
            },
            CStmt::Assign {
                lhs: field_access(field_access(err_data.clone(), variant), field),
                rhs: err_str.clone(),
            },
        ],
        else_body: vec![CStmt::Assign {
            lhs: err_tag.clone(),
            rhs: CExpr::IntLit(5, IntKind::U8),
        }],
    };
    vec![
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "tag"),
            rhs: CExpr::IntLit(1, IntKind::U8),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::IntLit(1, IntKind::I32)),
            },
            then_body: vec![clone_into(
                field_access(cmd_id.clone(), "f_bin"),
                1,
                "v_0",
                "f_bin",
            )],
            else_body: vec![CStmt::If {
                cond: CExpr::Cmp {
                    op: CCmpOp::Eq,
                    lhs: Box::new(rc_id.clone()),
                    rhs: Box::new(CExpr::IntLit(2, IntKind::I32)),
                },
                then_body: vec![clone_into(dir_val_id.clone(), 2, "v_1", "f_dir")],
                else_body: vec![CStmt::Assign {
                    lhs: err_tag,
                    rhs: CExpr::IntCast {
                        to: IntKind::U8,
                        expr: Box::new(rc_id.clone()),
                    },
                }],
            }],
        },
    ]
}

fn build_proc_run_wrapper_body() -> Vec<CStmt> {
    let cmd_id = CExpr::Ident("cmd".to_string());
    let has_dir_id = CExpr::Ident("has_dir".to_string());
    let dir_val_id = CExpr::Ident("dir_val".to_string());
    let env_items_id = CExpr::Ident("env_items".to_string());
    let rc_id = CExpr::Ident("rc".to_string());
    let res_id = CExpr::Ident("res".to_string());
    let err_tag = field_access(
        field_access(
            field_access(field_access(res_id.clone(), "data"), "err"),
            "f_0",
        ),
        "tag",
    );
    let mut body = vec![
        CStmt::Assign {
            lhs: has_dir_id.clone(),
            rhs: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(field_access(field_access(cmd_id.clone(), "f_dir"), "tag")),
                rhs: Box::new(CExpr::IntLit(0, IntKind::U8)),
            },
        },
        CStmt::If {
            cond: has_dir_id.clone(),
            then_body: vec![CStmt::Assign {
                lhs: dir_val_id.clone(),
                rhs: field_access(
                    field_access(
                        field_access(field_access(cmd_id.clone(), "f_dir"), "data"),
                        "some",
                    ),
                    "f_0",
                ),
            }],
            else_body: Vec::new(),
        },
    ];
    body.extend(build_proc_env_pack_stmts(&cmd_id, &res_id, &err_tag));
    body.extend([
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::Call {
                callee: "denim_rt_proc_run_raw".to_string(),
                args: vec![
                    field_access(cmd_id.clone(), "f_bin"),
                    field_access(field_access(cmd_id.clone(), "f_args"), "data"),
                    field_access(field_access(cmd_id.clone(), "f_args"), "len"),
                    has_dir_id,
                    dir_val_id.clone(),
                    CExpr::Ident("has_env".to_string()),
                    env_items_id.clone(),
                    CExpr::Ident("env_len".to_string()),
                    field_access(cmd_id.clone(), "f_input"),
                    CExpr::AddrOf(Box::new(CExpr::Ident("exit_tag".to_string()))),
                    CExpr::AddrOf(Box::new(CExpr::Ident("exit_val".to_string()))),
                    CExpr::AddrOf(Box::new(CExpr::Ident("out_s".to_string()))),
                    CExpr::AddrOf(Box::new(CExpr::Ident("err_s".to_string()))),
                ],
            },
        },
        CStmt::Expr(CExpr::Call {
            callee: "free".to_string(),
            args: vec![env_items_id],
        }),
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
            },
            then_body: build_proc_run_ok_stmts(&res_id),
            else_body: build_proc_err_stmts(&res_id, &rc_id, &cmd_id, &dir_val_id),
        },
        CStmt::Return(Some(res_id)),
    ]);
    body
}

fn build_proc_status_ok_stmts(res_id: &CExpr) -> Vec<CStmt> {
    let exit_tag_id = CExpr::Ident("exit_tag".to_string());
    let exit_val_id = CExpr::Ident("exit_val".to_string());
    let ok_exit = field_access(
        field_access(field_access(res_id.clone(), "data"), "ok"),
        "f_0",
    );
    vec![
        CStmt::Assign {
            lhs: field_access(res_id.clone(), "tag"),
            rhs: CExpr::IntLit(0, IntKind::U8),
        },
        CStmt::Assign {
            lhs: field_access(ok_exit.clone(), "tag"),
            rhs: exit_tag_id.clone(),
        },
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(exit_tag_id),
                rhs: Box::new(CExpr::IntLit(1, IntKind::U8)),
            },
            then_body: vec![CStmt::Assign {
                lhs: field_access(
                    field_access(field_access(ok_exit.clone(), "data"), "v_0"),
                    "f_code",
                ),
                rhs: exit_val_id.clone(),
            }],
            else_body: vec![CStmt::Assign {
                lhs: field_access(
                    field_access(field_access(ok_exit, "data"), "v_1"),
                    "f_signal",
                ),
                rhs: exit_val_id,
            }],
        },
    ]
}

fn build_proc_status_wrapper_body() -> Vec<CStmt> {
    let cmd_id = CExpr::Ident("cmd".to_string());
    let has_dir_id = CExpr::Ident("has_dir".to_string());
    let dir_val_id = CExpr::Ident("dir_val".to_string());
    let env_items_id = CExpr::Ident("env_items".to_string());
    let rc_id = CExpr::Ident("rc".to_string());
    let res_id = CExpr::Ident("res".to_string());
    let err_tag = field_access(
        field_access(
            field_access(field_access(res_id.clone(), "data"), "err"),
            "f_0",
        ),
        "tag",
    );
    let mut body = vec![
        CStmt::Assign {
            lhs: has_dir_id.clone(),
            rhs: CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs: Box::new(field_access(field_access(cmd_id.clone(), "f_dir"), "tag")),
                rhs: Box::new(CExpr::IntLit(0, IntKind::U8)),
            },
        },
        CStmt::If {
            cond: has_dir_id.clone(),
            then_body: vec![CStmt::Assign {
                lhs: dir_val_id.clone(),
                rhs: field_access(
                    field_access(
                        field_access(field_access(cmd_id.clone(), "f_dir"), "data"),
                        "some",
                    ),
                    "f_0",
                ),
            }],
            else_body: Vec::new(),
        },
    ];
    body.extend(build_proc_env_pack_stmts(&cmd_id, &res_id, &err_tag));
    body.extend([
        CStmt::Assign {
            lhs: rc_id.clone(),
            rhs: CExpr::Call {
                callee: "denim_rt_proc_status_raw".to_string(),
                args: vec![
                    field_access(cmd_id.clone(), "f_bin"),
                    field_access(field_access(cmd_id.clone(), "f_args"), "data"),
                    field_access(field_access(cmd_id.clone(), "f_args"), "len"),
                    has_dir_id,
                    dir_val_id.clone(),
                    CExpr::Ident("has_env".to_string()),
                    env_items_id.clone(),
                    CExpr::Ident("env_len".to_string()),
                    field_access(cmd_id.clone(), "f_input"),
                    CExpr::AddrOf(Box::new(CExpr::Ident("exit_tag".to_string()))),
                    CExpr::AddrOf(Box::new(CExpr::Ident("exit_val".to_string()))),
                ],
            },
        },
        CStmt::Expr(CExpr::Call {
            callee: "free".to_string(),
            args: vec![env_items_id],
        }),
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs: Box::new(rc_id.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::I32)),
            },
            then_body: build_proc_status_ok_stmts(&res_id),
            else_body: build_proc_err_stmts(&res_id, &rc_id, &cmd_id, &dir_val_id),
        },
        CStmt::Return(Some(res_id)),
    ]);
    body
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

fn zero_bytes_list_stmts(b_id: &CExpr) -> Vec<CStmt> {
    vec![
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "data"),
            rhs: CExpr::Ident("NULL".to_string()),
        },
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "len"),
            rhs: CExpr::IntLit(0, IntKind::Int),
        },
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "cap"),
            rhs: CExpr::IntLit(0, IntKind::Int),
        },
        CStmt::Assign {
            lhs: field_access_ptr(b_id.clone(), "alloc"),
            rhs: CExpr::Ident("NULL".to_string()),
        },
    ]
}

fn empty_bytes_into_str_body(b_id: &CExpr) -> Vec<CStmt> {
    let data_f = field_access_ptr(b_id.clone(), "data");
    let cap_f = field_access_ptr(b_id.clone(), "cap");
    let alloc_f = field_access_ptr(b_id.clone(), "alloc");
    let mut out = vec![CStmt::If {
        cond: CExpr::Cmp {
            op: CCmpOp::NotEq,
            lhs: Box::new(data_f.clone()),
            rhs: Box::new(CExpr::Ident("NULL".to_string())),
        },
        then_body: vec![CStmt::Expr(CExpr::Call {
            callee: "denim_rt_a_free".to_string(),
            args: vec![
                alloc_f,
                CExpr::Cast {
                    ty: CType::VoidPtr,
                    expr: Box::new(data_f),
                },
                CExpr::CastToSize(Box::new(cap_f)),
            ],
        })],
        else_body: Vec::new(),
    }];
    out.extend(zero_bytes_list_stmts(b_id));
    out.push(CStmt::Return(Some(CExpr::CompoundLit {
        ty: CType::Named("denim_rt_str".to_string()),
        init: Box::new(CInit::StructFields(vec![
            (
                "data".to_string(),
                CInit::Expr(CExpr::StringLit(String::new())),
            ),
            (
                "len".to_string(),
                CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
            ),
            (
                "alloc".to_string(),
                CInit::Expr(CExpr::AddrOf(Box::new(CExpr::Ident(
                    "denim_rt_static_str_hdr".to_string(),
                )))),
            ),
        ])),
    })));
    out
}

fn build_bytes_into_str_body() -> Vec<CStmt> {
    let b_id = CExpr::Ident("b".to_string());
    let data_f = field_access_ptr(b_id.clone(), "data");
    let len_f = field_access_ptr(b_id.clone(), "len");
    let alloc_f = field_access_ptr(b_id.clone(), "alloc");
    let mut body = vec![
        CStmt::If {
            cond: CExpr::Cmp {
                op: CCmpOp::LtEq,
                lhs: Box::new(len_f.clone()),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            },
            then_body: empty_bytes_into_str_body(&b_id),
            else_body: Vec::new(),
        },
        CStmt::Assign {
            lhs: CExpr::Index {
                arr: Box::new(data_f.clone()),
                index: Box::new(len_f.clone()),
            },
            rhs: CExpr::IntLit(0, IntKind::U8),
        },
        CStmt::VarDecl {
            name: "al".to_string(),
            ty: CType::VoidPtr,
            init: CInit::Expr(CExpr::Ternary {
                cond: Box::new(CExpr::Cmp {
                    op: CCmpOp::NotEq,
                    lhs: Box::new(alloc_f.clone()),
                    rhs: Box::new(CExpr::Ident("NULL".to_string())),
                }),
                then_expr: Box::new(alloc_f),
                else_expr: Box::new(CExpr::Cast {
                    ty: CType::VoidPtr,
                    expr: Box::new(CExpr::AddrOf(Box::new(CExpr::Ident(
                        "denim_rt_heap_hdr".to_string(),
                    )))),
                }),
            }),
        },
        CStmt::VarDecl {
            name: "out".to_string(),
            ty: CType::Named("denim_rt_str".to_string()),
            init: CInit::Expr(CExpr::CompoundLit {
                ty: CType::Named("denim_rt_str".to_string()),
                init: Box::new(CInit::StructFields(vec![
                    (
                        "data".to_string(),
                        CInit::Expr(CExpr::Cast {
                            ty: CType::ConstCharPtr,
                            expr: Box::new(data_f),
                        }),
                    ),
                    ("len".to_string(), CInit::Expr(len_f)),
                    (
                        "alloc".to_string(),
                        CInit::Expr(CExpr::Ident("al".to_string())),
                    ),
                ])),
            }),
        },
    ];
    body.extend(zero_bytes_list_stmts(&b_id));
    body.push(CStmt::Return(Some(CExpr::Ident("out".to_string()))));
    body
}
