//! Lowers `MirModule` into the safe C11 AST (`CFile`).

mod clone;
mod clone_wrappers;
mod closure;
mod const_init;
mod drops;
mod eq;
mod fmt_debug;
mod fmt_debug_seq;
mod list_helpers;
mod liveness;
mod names;
mod opt;
mod rc_sync;
mod runtime_members;
mod rvalue;
mod shims;
mod std_rt;
mod stmt;
mod types;

use crate::c_ast::{CTree, child};
use std::collections::{BTreeSet, HashMap, HashSet};

use denim_mir::{BlockId, EnumId, MirFn, MirLocalId, MirModule, MirType, Operand, Terminator};
use denim_sema::{ConstId, FnId, IntKind, StructId};

use crate::c_ast::{
    CCmpOp, CExpr, CExprKind, CFile, CFn, CFnProto, CGlobal, CInit, CStmt, CType, CTypedef,
    RuntimeHelper, StdRuntimeHelper,
};

use self::liveness::{collect_live_locals, collect_reachable_fns};

pub use names::{fn_c_names, is_fn_symbol, without_fn_prefix};
pub use shims::{SHIM_RESULT_DROPPED, SHIM_VOID_POINTER, SHIM_WRONG_RESULT, ShimFile, ShimHeaders};

/// The shim files for the `extern fn`s that the C file of `mir` calls.
#[must_use]
pub fn build_shim_files(mir: &MirModule, packages: &[ShimHeaders]) -> Vec<ShimFile> {
    let reachable = if mir.test_harness {
        let roots: Vec<FnId> = mir.tests.iter().map(|t| t.fn_id).collect();
        Some(liveness::collect_reachable_fns(mir, &roots))
    } else {
        mir.entry_fn
            .map(|entry| liveness::collect_reachable_fns(mir, &[entry]))
    };
    let used = |id: FnId| reachable.as_ref().is_none_or(|r| r.contains(&id));
    let mut all = packages.to_vec();
    all.extend(denim_sema::StdCLib::ALL.iter().map(|lib| ShimHeaders {
        pkg: lib.name.to_string(),
        headers: lib.headers.iter().map(ToString::to_string).collect(),
        facts_file: lib.file_name.to_string(),
        prelude: lib.prelude,
    }));
    shims::emit_shim_files(mir, &used, &all)
}

/// Builds a safe C11 AST (`CFile`) from a `MirModule`.
#[must_use]
pub fn build_c_file(mir: &MirModule) -> CFile {
    Emitter::new(mir).emit_module()
}

pub(super) struct Emitter<'a> {
    pub(super) mir: &'a MirModule,
    /// The nodes of every tree the emitter builds; it becomes the C file's.
    pub(super) tree: CTree,
    pub(super) helpers: BTreeSet<RuntimeHelper>,
    pub(super) needs_trap: bool,
    pub(super) needs_alloc_fn: bool,
    pub(super) needs_realloc_fn: bool,
    pub(super) needs_free_fn: bool,
    pub(super) needs_errno_h: bool,
    pub(super) needs_stdlib_h: bool,
    pub(super) needs_stddef_h: bool,
    pub(super) needs_stdio_h: bool,
    pub(super) needs_unistd_h: bool,
    pub(super) needs_eprintf: bool,
    pub(super) needs_test_idx: bool,
    pub(super) needs_inttypes_h: bool,
    pub(super) needs_string_h: bool,
    pub(super) needs_cap_context: bool,
    pub(super) needs_argv: bool,
    pub(super) needs_fmt_writer: bool,
    pub(super) needs_fmt_str: bool,
    pub(super) needs_fmt_cb: bool,
    pub(super) needs_static_str_alloc: bool,
    pub(super) alloc_hdr_c_name: Option<String>,
    pub(super) std_helpers: BTreeSet<StdRuntimeHelper>,
    pub(super) forward_decls: Vec<String>,
    pub(super) declared_forward_decls: HashSet<String>,
    pub(super) typedefs: Vec<CTypedef>,
    pub(super) rc_typedefs: Vec<CTypedef>,
    pub(super) declared_types: HashSet<String>,
    pub(super) declared_rc_types: HashSet<String>,
    pub(super) rt_prototypes: Vec<CFnProto>,
    pub(super) eq_helpers: Vec<CFn>,
    pub(super) declared_rt_helpers: HashSet<String>,
    pub(super) fn_c_names: Vec<String>,
    /// The functions that a shim file defines.
    shim_names: HashMap<FnId, String>,
    pub(super) const_ptr_params: Vec<Vec<bool>>,
    pub(super) const_c_names: Vec<String>,
    pub(super) global_c_names: Vec<String>,
    /// The globals the C file declares: all but those of std that nothing reaches.
    live_globals: HashSet<denim_mir::GlobalId>,
    pub(super) referenced_consts: HashSet<ConstId>,
    pub(super) empty_sentinels: Vec<(String, CType)>,
    pub(super) declared_empty_sentinels: HashSet<String>,
    /// Active source file for the current function / statement (`MirModule::resolve_loc`).
    pub(super) cur_file: String,
    fn_starts: HashMap<String, (String, u32)>,
    /// Active closure context while emitting a closure function body.
    pub(super) cur_is_own_closure: bool,
    pub(super) cur_is_test_fn: bool,
    pub(super) cur_captures: HashMap<MirLocalId, usize>,
    pub(super) cur_const_ptr_params: HashSet<MirLocalId>,
    pub(super) cur_const_aliases: HashMap<MirLocalId, ConstId>,
    pub(super) cur_local_views: HashMap<MirLocalId, String>,
    pub(super) cur_local_fields: HashMap<(MirLocalId, usize), String>,
    pub(super) cur_used_local_containers: HashSet<String>,
    /// Stack-allocated capture structs and argument temporaries in the current function.
    pub(super) cur_extra_locals: Vec<(String, CType)>,
    /// The parameters and declared locals of the function being emitted.
    pub(super) cur_locals: HashMap<String, CType>,
    /// The C file's mutable globals and the runtime's, by name.
    pub(super) global_tys: HashMap<String, CType>,
}

impl<'a> Emitter<'a> {
    fn new(mir: &'a MirModule) -> Self {
        let shim_names = shims::shim_names(mir);
        let fn_c_names = fn_c_names(mir);
        let const_c_names = mir
            .consts
            .iter()
            .map(|c| match &c.pkg {
                Some(p) => format!("denim_c_{p}_{}", c.name),
                None => format!("denim_c_{}", c.name),
            })
            .collect();
        let global_c_names = mir
            .globals
            .iter()
            .map(|g| match &g.pkg {
                Some(p) => format!("denim_g_{p}_{}", g.name),
                None => format!("denim_g_{}", g.name),
            })
            .collect();
        let const_ptr_params = opt::compute_const_ptr_params(mir);
        Self {
            mir,
            tree: {
                let mut tree = CTree::default();
                runtime_members::declare_runtime(&mut tree);
                tree
            },
            helpers: BTreeSet::new(),
            needs_trap: false,
            needs_alloc_fn: false,
            needs_realloc_fn: false,
            needs_free_fn: false,
            needs_errno_h: false,
            needs_stdlib_h: false,
            needs_stddef_h: false,
            needs_stdio_h: false,
            needs_unistd_h: false,
            needs_eprintf: false,
            needs_test_idx: false,
            needs_inttypes_h: false,
            needs_string_h: false,
            needs_cap_context: false,
            needs_argv: false,
            needs_fmt_writer: false,
            needs_fmt_str: false,
            needs_fmt_cb: false,
            needs_static_str_alloc: false,
            alloc_hdr_c_name: None,
            std_helpers: BTreeSet::new(),
            forward_decls: Vec::new(),
            declared_forward_decls: HashSet::new(),
            typedefs: Vec::new(),
            rc_typedefs: Vec::new(),
            declared_types: HashSet::new(),
            declared_rc_types: HashSet::new(),
            rt_prototypes: Vec::new(),
            eq_helpers: Vec::new(),
            declared_rt_helpers: HashSet::new(),
            fn_c_names,
            shim_names,
            const_ptr_params,
            const_c_names,
            global_c_names,
            live_globals: HashSet::new(),
            referenced_consts: HashSet::new(),
            empty_sentinels: Vec::new(),
            declared_empty_sentinels: HashSet::new(),
            cur_file: mir.file_name.clone(),
            fn_starts: HashMap::new(),
            cur_is_own_closure: false,
            cur_is_test_fn: false,
            cur_captures: HashMap::new(),
            cur_const_ptr_params: HashSet::new(),
            cur_const_aliases: HashMap::new(),
            cur_local_views: HashMap::new(),
            cur_local_fields: HashMap::new(),
            cur_used_local_containers: HashSet::new(),
            cur_extra_locals: Vec::new(),
            cur_locals: HashMap::new(),
            global_tys: HashMap::from([(
                "denim_rt_ctx".to_string(),
                CType::Named("denim_rt_context".to_string()),
            )]),
        }
    }

    /// The variable `name` of the function being emitted, or a global.
    pub(super) fn var(&self, name: impl Into<String>) -> CExpr {
        let name = name.into();
        let ty = self
            .cur_locals
            .get(&name)
            .or_else(|| {
                let extra = self.cur_extra_locals.iter().find(|(n, _)| *n == name);
                extra.map(|(_, ty)| ty)
            })
            .or_else(|| self.global_tys.get(&name))
            .unwrap_or_else(|| panic!("`{name}` is not declared here"))
            .clone();
        CExpr::ident(name, ty)
    }

    /// The `static const` of the top-level constant `cid`.
    pub(super) fn const_value(&mut self, cid: ConstId) -> CExpr {
        self.referenced_consts.insert(cid);
        let mir_ty = self.mir.consts[cid.0].ty.clone();
        let ty = self.type_without_declaring(&mir_ty);
        CExpr::ident(self.const_c_names[cid.0].clone(), ty)
    }

    fn emit_module(mut self) -> CFile {
        // Ensure all structs and enums are declared in dependency order (with forward decls
        // so recursive types via `ref`, `weak`, `[..]T`, `[]T`, or `fn` compile cleanly in C11).
        for idx in 0..self.mir.structs.len() {
            if self.mir.structs[idx].is_generic_template {
                continue;
            }
            self.ensure_struct_declared(StructId(idx));
        }
        for idx in 0..self.mir.enums.len() {
            if self.mir.enums[idx].is_generic_template {
                continue;
            }
            self.ensure_enum_declared(EnumId(idx));
        }

        // When an entry point (or test harness) exists, emit only reachable functions so unused
        // functions never trigger `-Wunused-function`.
        let reachable_fns = if self.mir.test_harness {
            let roots: Vec<FnId> = self.mir.tests.iter().map(|t| t.fn_id).collect();
            Some(collect_reachable_fns(self.mir, &roots))
        } else {
            self.mir
                .entry_fn
                .map(|entry| collect_reachable_fns(self.mir, &[entry]))
        };

        self.live_globals = self
            .mir
            .globals
            .iter()
            .filter(|g| {
                reachable_fns
                    .as_ref()
                    .is_none_or(|r| r.contains(&g.init_fn))
            })
            .map(|g| g.id)
            .collect();
        let mut_globals = self.collect_mut_globals();

        let prototypes = self.collect_fn_prototypes(reachable_fns.as_ref());

        // Emit reachable user functions.
        let mut functions = Vec::with_capacity(prototypes.len() + 1);
        let line_ends: Vec<usize> = self
            .mir
            .source
            .match_indices('\n')
            .map(|(i, _)| i)
            .collect();
        for f in &self.mir.functions {
            if f.is_generic_template || self.shim_names.contains_key(&f.id) {
                continue;
            }
            if let Some(ref reachable) = reachable_fns
                && !reachable.contains(&f.id)
            {
                continue;
            }
            assert!(
                !f.blocks.is_empty(),
                "internal error: `{}` is used but its body was cleared as unused",
                f.name
            );
            functions.push(self.emit_fn(f));
            self.record_fn_start(f, &line_ends);
        }

        // Emit C entry-point `int main(...)` for either `denim test` or normal `fn main`.
        if self.mir.test_harness {
            functions.push(self.emit_c_test_main_wrapper());
        } else if let Some(entry_id) = self.mir.entry_fn {
            functions.push(self.emit_c_main_wrapper(entry_id));
        }

        let globals = self.emit_used_consts(reachable_fns.is_some());

        if self.helpers.iter().any(helper_needs_trap) {
            self.needs_trap = true;
        }
        if self.needs_trap {
            self.needs_stdio_h = true;
            self.needs_stdlib_h = true;
        }
        if self.needs_alloc_fn || self.needs_realloc_fn || self.needs_free_fn {
            self.needs_stdlib_h = true;
            self.needs_stddef_h = true;
        }

        let pin_64_bit = self.mir.pin_64_bit
            || self
                .mir
                .functions
                .iter()
                .any(|f| f.int_width == denim_sema::IntWidth::Pin64);

        CFile {
            tree: self.tree,
            pin_64_bit,
            needs_errno_h: self.needs_errno_h,
            needs_stddef_h: self.needs_stddef_h,
            needs_string_h: self.needs_string_h,
            needs_inttypes_h: self.needs_inttypes_h,
            needs_stdio_h: self.needs_stdio_h,
            needs_stdlib_h: self.needs_stdlib_h,
            needs_unistd_h: self.needs_unistd_h,
            needs_eprintf: self.needs_eprintf,
            needs_test_idx: self.needs_test_idx,
            needs_trap: self.needs_trap,
            needs_alloc_fn: self.needs_alloc_fn,
            needs_realloc_fn: self.needs_realloc_fn,
            needs_free_fn: self.needs_free_fn,
            needs_cap_context: self.needs_cap_context,
            needs_argv: self.needs_argv,
            needs_fmt_writer: self.needs_fmt_writer,
            needs_fmt_str: self.needs_fmt_str,
            needs_fmt_cb: self.needs_fmt_cb,
            needs_static_str_alloc: self.needs_static_str_alloc,
            alloc_hdr_c_name: self.alloc_hdr_c_name,
            std_helpers: self.std_helpers,
            helpers: self.helpers,
            forward_decls: self.forward_decls,
            typedefs: self.typedefs,
            rc_typedefs: self.rc_typedefs,
            globals,
            mut_globals,
            empty_sentinels: self.empty_sentinels,
            rt_prototypes: self.rt_prototypes,
            eq_helpers: self.eq_helpers,
            prototypes,
            functions,
            fn_starts: self.fn_starts,
        }
    }

    fn record_fn_start(&mut self, f: &MirFn, line_ends: &[usize]) {
        if f.span.end == 0 {
            return;
        }
        let line_before = line_ends.partition_point(|&end| end < f.span.start);
        let combined_line = u32::try_from(line_before + 1).unwrap_or(0);
        let (file, line) = self.mir.resolve_loc(f.span, combined_line, f.span);
        if line > 0 {
            let name = self.fn_c_names[f.id.0].clone();
            self.fn_starts.insert(name, (file.to_string(), line));
        }
    }

    fn collect_mut_globals(&mut self) -> Vec<(String, CType)> {
        let mut mut_globals = Vec::with_capacity(self.mir.globals.len() + 1);
        if self.mir.test_harness && !self.mir.tests.is_empty() {
            mut_globals.push((
                "denim_rt_test_err_offset".to_string(),
                CType::Int(IntKind::U64),
            ));
        }
        for g in &self.mir.globals {
            if !self.live_globals.contains(&g.id) {
                continue;
            }
            let ty = self.lower_type(&g.ty);
            if ty.uses_null_zero_init() {
                self.needs_stddef_h = true;
            }
            mut_globals.push((self.global_c_names[g.id.0].clone(), ty));
        }
        self.global_tys.extend(mut_globals.iter().cloned());
        mut_globals
    }

    fn collect_fn_prototypes(&mut self, reachable_fns: Option<&HashSet<FnId>>) -> Vec<CFnProto> {
        let mut prototypes = Vec::with_capacity(self.mir.functions.len());
        for f in &self.mir.functions {
            if f.is_generic_template {
                continue;
            }
            if let Some(reachable) = reachable_fns
                && !reachable.contains(&f.id)
            {
                continue;
            }
            let mut params = Vec::with_capacity(f.params.len() + usize::from(f.is_closure));
            if f.is_closure {
                params.push(("denim_env".to_string(), CType::VoidPtr));
            }
            for (idx, &pid) in f.params.iter().enumerate() {
                let loc = &f.locals[pid.0];
                let base_ty = self.lower_type(&loc.ty);
                let param_ty = if self.const_ptr_params[f.id.0][idx] {
                    self.read_ptr(&loc.ty, base_ty)
                } else {
                    base_ty
                };
                params.push((local_c_name(loc), param_ty));
            }
            if f.is_rule_check_fn() {
                params.push(("denim_call_file".to_string(), CType::ConstCharPtr));
                params.push(("denim_call_line".to_string(), CType::Int(IntKind::I32)));
            }
            let ret = self.lower_type(&f.return_type);
            self.tree
                .declare_fn(&self.fn_c_names[f.id.0], &params, ret.clone());
            prototypes.push(CFnProto {
                // A C function is defined in a shim file and only declared here.
                is_static: !self.shim_names.contains_key(&f.id),
                is_inline: f.is_rule_check_fn(),
                name: self.fn_c_names[f.id.0].clone(),
                params,
                ret,
            });
        }
        prototypes
    }

    fn emit_used_consts(&mut self, has_entry: bool) -> Vec<CGlobal> {
        let mut globals = Vec::with_capacity(self.mir.consts.len());
        for c in &self.mir.consts {
            if has_entry && !self.referenced_consts.contains(&c.id) {
                continue;
            }
            let ty = self.lower_type(&c.ty);
            let init = self.lower_const_init(&c.init, &c.ty);
            globals.push(CGlobal {
                name: self.const_c_names[c.id.0].clone(),
                ty,
                init,
            });
        }
        globals
    }

    pub(super) fn ensure_forward_decl(&mut self, name: &str) {
        if self.declared_forward_decls.insert(name.to_string()) {
            self.forward_decls.push(name.to_string());
        }
    }

    pub(super) fn push_rt_helper(&mut self, func: CFn) {
        self.tree
            .declare_fn(&func.name, &func.params, func.ret.clone());
        self.rt_prototypes.push(CFnProto {
            is_static: func.is_static,
            is_inline: func.is_inline,
            name: func.name.clone(),
            params: func.params.clone(),
            ret: func.ret.clone(),
        });
        self.eq_helpers.push(func);
    }

    fn emit_c_test_main_wrapper(&mut self) -> CFn {
        if self.mir.tests.is_empty() {
            return main_c_fn(
                vec![CStmt::Return(Some(CExpr::converted(
                    CExpr::int(0, IntKind::Int),
                    CType::CInt,
                    &mut self.tree,
                )))],
                false,
            );
        }
        self.needs_stdlib_h = true;
        self.needs_stdio_h = true;
        self.needs_inttypes_h = true;
        self.needs_test_idx = true;

        let mut body = Vec::new();
        self.emit_main_prologue(&mut body);
        // `argv` as a pointer to pointers, so that `argv[1]` has a type.
        let chars = CType::Ptr(child(CType::Int(IntKind::CChar), &mut self.tree));
        let argv = CType::Ptr(child(chars, &mut self.tree));
        body.push(CStmt::VarDecl {
            name: "denim_test_idx".to_string(),
            ty: CType::CInt,
            init: CInit::Expr(CExpr::ternary(
                child(
                    CExpr::cmp(
                        crate::c_ast::CCmpOp::Gt,
                        child(CExpr::ident("argc", CType::CInt), &mut self.tree),
                        child(CExpr::int(1, IntKind::I32), &mut self.tree),
                    ),
                    &mut self.tree,
                ),
                child(
                    CExpr::call(
                        "denim_rt_parse_test_idx".to_string(),
                        vec![CExpr::index(
                            child(CExpr::ident("argv", argv), &mut self.tree),
                            child(CExpr::int(1, IntKind::I32), &mut self.tree),
                            &self.tree,
                        )],
                        CType::CInt,
                    ),
                    &mut self.tree,
                ),
                child(CExpr::int(-1, IntKind::I32), &mut self.tree),
                &self.tree,
            )),
        });
        body.push(CStmt::VarDecl {
            name: "denim_exit".to_string(),
            ty: CType::CInt,
            init: CInit::Expr(CExpr::int(0, IntKind::I32)),
        });

        let tests: Vec<(usize, FnId)> = self
            .mir
            .tests
            .iter()
            .enumerate()
            .map(|(i, t)| (i, t.fn_id))
            .collect();
        for (idx, fid) in tests {
            let ret_ty = self.mir.functions[fid.0].return_type.clone();
            let call = CExpr::call_in(self.fn_c_names[fid.0].clone(), Vec::new(), &self.tree);
            let arm_body = self.emit_one_test_dispatch_arm(&ret_ty, call);
            body.push(CStmt::If {
                cond: CExpr::cmp(
                    crate::c_ast::CCmpOp::Eq,
                    child(CExpr::ident("denim_test_idx", CType::CInt), &mut self.tree),
                    child(
                        CExpr::int(i128::try_from(idx).unwrap_or(0), IntKind::I32),
                        &mut self.tree,
                    ),
                ),
                then_body: arm_body,
                else_body: Vec::new(),
            });
        }

        self.emit_main_epilogue(&mut body);
        if self.needs_sigpipe_ignore() {
            body.insert(
                0,
                CStmt::Expr(CExpr::call(
                    "denim_rt_ignore_sigpipe".to_string(),
                    Vec::new(),
                    CType::Void,
                )),
            );
        }
        body.push(CStmt::Return(Some(CExpr::ident("denim_exit", CType::CInt))));
        main_c_fn(body, true)
    }

    fn needs_sigpipe_ignore(&self) -> bool {
        self.std_helpers.contains(&StdRuntimeHelper::StreamWrite)
            || self.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
            || self.std_helpers.contains(&StdRuntimeHelper::FmtStderr)
    }

    fn emit_main_prologue(&mut self, body: &mut Vec<CStmt>) {
        // First, since the initializer of a global may recurse.
        if self.std_helpers.contains(&StdRuntimeHelper::StackCheck) {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_stack_init",
                Vec::new(),
                CType::Void,
            )));
        }
        if self.needs_cap_context {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_ctx_init".to_string(),
                Vec::new(),
                CType::Void,
            )));
        }
        if self.needs_argv {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_argv_init".to_string(),
                vec![
                    CExpr::ident("argc", CType::CInt),
                    CExpr::ident("argv", CType::CharPtrPtr),
                ],
                CType::Void,
            )));
        }
        for g in &self.mir.globals {
            if !self.live_globals.contains(&g.id) {
                continue;
            }
            let gname = self.global_c_names[g.id.0].clone();
            let init_fn_name = self.fn_c_names[g.init_fn.0].clone();
            body.push(CStmt::Assign {
                lhs: self.var(gname),
                rhs: CExpr::call_in(init_fn_name, Vec::new(), &self.tree),
            });
        }
    }

    fn emit_main_epilogue(&mut self, body: &mut Vec<CStmt>) {
        let global_drops: Vec<(String, MirType)> = self
            .mir
            .globals
            .iter()
            .rev()
            .filter(|g| self.mir.needs_drop(&g.ty))
            .map(|g| (self.global_c_names[g.id.0].clone(), g.ty.clone()))
            .collect();
        for (gname, gty) in global_drops {
            let drop_fn = self.ensure_drop_helper(&gty);
            body.push(CStmt::Expr(CExpr::call_in(
                drop_fn,
                vec![CExpr::addr_of(
                    child(self.var(gname), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        if self.needs_cap_context {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_ctx_cleanup".to_string(),
                Vec::new(),
                CType::Void,
            )));
        }
        if self.needs_argv {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_argv_cleanup".to_string(),
                Vec::new(),
                CType::Void,
            )));
        }
        if self.needs_alloc_fn
            || self.needs_realloc_fn
            || self.needs_free_fn
            || self.needs_cap_context
        {
            body.push(CStmt::LeakCheckExit);
        }
    }

    fn emit_one_test_dispatch_arm(&mut self, ret_ty: &MirType, call: CExpr) -> Vec<CStmt> {
        let mut arm = Vec::new();
        let res_c_ty = self.lower_type(ret_ty);
        arm.push(CStmt::VarDecl {
            name: "denim_res".to_string(),
            ty: res_c_ty.clone(),
            init: CInit::Expr(call),
        });
        let err_ty = match ret_ty {
            MirType::Result { err, .. } => (**err).clone(),
            _ => MirType::Void,
        };
        self.needs_eprintf = true;
        self.needs_stdlib_h = true;
        let mut err_body = vec![CStmt::FprintfStderr {
            fmt_parts: vec![
                crate::c_ast::CFmtPart::Literal("denim-test-err-offset:%".to_string()),
                crate::c_ast::CFmtPart::Macro("PRIu64"),
                crate::c_ast::CFmtPart::Literal("\n".to_string()),
            ],
            args: vec![self.var("denim_rt_test_err_offset")],
        }];
        self.emit_main_err_print(&err_ty, "denim_res", &res_c_ty, &mut err_body);
        err_body.push(CStmt::Assign {
            lhs: CExpr::ident("denim_exit", CType::CInt),
            rhs: CExpr::int(1, IntKind::I32),
        });
        arm.push(CStmt::If {
            cond: CExpr::cmp(
                crate::c_ast::CCmpOp::NotEq,
                child(
                    field_access(
                        CExpr::ident("denim_res", res_c_ty.clone()),
                        "tag",
                        &mut self.tree,
                    ),
                    &mut self.tree,
                ),
                child(CExpr::int(0, IntKind::U8), &mut self.tree),
            ),
            then_body: err_body,
            else_body: Vec::new(),
        });
        if self.mir.needs_drop(ret_ty) {
            let drop_fn = self.ensure_drop_helper(ret_ty);
            arm.push(CStmt::Expr(CExpr::call_in(
                drop_fn,
                vec![CExpr::addr_of(
                    child(CExpr::ident("denim_res", res_c_ty.clone()), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        arm
    }

    fn emit_c_main_wrapper(&mut self, entry_id: FnId) -> CFn {
        let entry_ret = self.mir.functions[entry_id.0].return_type.clone();
        let entry_name = self.fn_c_names[entry_id.0].clone();
        let mut body = Vec::new();

        // 0-1. Initialize per-package capability context, argv view, and synchronized globals.
        self.emit_main_prologue(&mut body);

        // 2. Call user `main` (void, int, or Result[void, E]).
        let call = CExpr::call_in(entry_name, Vec::new(), &self.tree);
        let global_drops: Vec<(String, MirType)> = self
            .mir
            .globals
            .iter()
            .rev()
            .filter(|g| self.mir.needs_drop(&g.ty))
            .map(|g| (self.global_c_names[g.id.0].clone(), g.ty.clone()))
            .collect();
        let any_alloc = self.needs_alloc_fn || self.needs_realloc_fn || self.needs_free_fn;
        let has_post_work =
            !global_drops.is_empty() || any_alloc || self.needs_cap_context || self.needs_argv;

        let mut exit_var: Option<String> = None;
        match &entry_ret {
            MirType::Void => {
                body.push(CStmt::Expr(call));
            }
            MirType::Result { ok, err } => {
                self.emit_main_result_call(&entry_ret, ok, err, call, &mut body);
                exit_var = Some("denim_exit".to_string());
            }
            _ => {
                if has_post_work {
                    body.push(CStmt::VarDecl {
                        name: "denim_exit".to_string(),
                        ty: CType::CInt,
                        init: CInit::Expr(CExpr::cast_to_c_int(child(call, &mut self.tree))),
                    });
                    exit_var = Some("denim_exit".to_string());
                } else {
                    if self.needs_sigpipe_ignore() {
                        body.insert(
                            0,
                            CStmt::Expr(CExpr::call(
                                "denim_rt_ignore_sigpipe".to_string(),
                                Vec::new(),
                                CType::Void,
                            )),
                        );
                    }
                    body.push(CStmt::Return(Some(CExpr::cast_to_c_int(child(
                        call,
                        &mut self.tree,
                    )))));
                    return main_c_fn(body, self.needs_argv);
                }
            }
        }

        // 3. Drop top-level globals & clean up runtime context/argv BEFORE leak check.
        for (gname, gty) in global_drops {
            let drop_fn = self.ensure_drop_helper(&gty);
            body.push(CStmt::Expr(CExpr::call_in(
                drop_fn,
                vec![CExpr::addr_of(
                    child(self.var(gname), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
        if self.needs_cap_context {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_ctx_cleanup".to_string(),
                Vec::new(),
                CType::Void,
            )));
        }
        if self.needs_argv {
            body.push(CStmt::Expr(CExpr::call(
                "denim_rt_argv_cleanup".to_string(),
                Vec::new(),
                CType::Void,
            )));
        }

        // 4. Emit `#ifdef DENIM_CHECK_LEAKS` exit check when runtime heap allocs exist.
        if self.needs_alloc_fn
            || self.needs_realloc_fn
            || self.needs_free_fn
            || self.needs_cap_context
        {
            body.push(CStmt::LeakCheckExit);
        }

        if self.needs_sigpipe_ignore() {
            body.insert(
                0,
                CStmt::Expr(CExpr::call(
                    "denim_rt_ignore_sigpipe".to_string(),
                    Vec::new(),
                    CType::Void,
                )),
            );
        }
        if let Some(ev) = exit_var {
            body.push(CStmt::Return(Some(CExpr::ident(ev, CType::CInt))));
        } else {
            body.push(CStmt::Return(Some(CExpr::converted(
                CExpr::int(0, IntKind::Int),
                CType::CInt,
                &mut self.tree,
            ))));
        }

        main_c_fn(body, self.needs_argv)
    }

    fn emit_main_result_call(
        &mut self,
        entry_ret: &MirType,
        ok: &MirType,
        err: &MirType,
        call: CExpr,
        body: &mut Vec<CStmt>,
    ) {
        let res_c_ty = self.lower_type(entry_ret);
        body.push(CStmt::VarDecl {
            name: "denim_res".to_string(),
            ty: res_c_ty.clone(),
            init: CInit::Expr(call),
        });
        body.push(CStmt::VarDecl {
            name: "denim_exit".to_string(),
            ty: CType::CInt,
            init: CInit::Expr(CExpr::int(0, IntKind::I32)),
        });
        let mut err_body = Vec::new();
        self.emit_main_err_print(err, "denim_res", &res_c_ty, &mut err_body);
        err_body.push(CStmt::Assign {
            lhs: CExpr::ident("denim_exit", CType::CInt),
            rhs: CExpr::int(1, IntKind::I32),
        });
        let ok_body = if *ok != MirType::Void {
            let ok_val = field_access(
                field_access(
                    field_access(
                        CExpr::ident("denim_res", res_c_ty.clone()),
                        "data",
                        &mut self.tree,
                    ),
                    "ok",
                    &mut self.tree,
                ),
                "f_0",
                &mut self.tree,
            );
            vec![CStmt::Assign {
                lhs: CExpr::ident("denim_exit", CType::CInt),
                rhs: CExpr::cast_to_c_int(child(ok_val, &mut self.tree)),
            }]
        } else {
            Vec::new()
        };
        body.push(CStmt::If {
            cond: CExpr::cmp(
                crate::c_ast::CCmpOp::NotEq,
                child(
                    field_access(
                        CExpr::ident("denim_res", res_c_ty.clone()),
                        "tag",
                        &mut self.tree,
                    ),
                    &mut self.tree,
                ),
                child(CExpr::int(0, IntKind::U8), &mut self.tree),
            ),
            then_body: err_body,
            else_body: ok_body,
        });
        if self.mir.needs_drop(entry_ret) {
            let drop_fn = self.ensure_drop_helper(entry_ret);
            body.push(CStmt::Expr(CExpr::call_in(
                drop_fn,
                vec![CExpr::addr_of(
                    child(CExpr::ident("denim_res", res_c_ty.clone()), &mut self.tree),
                    &mut self.tree,
                )],
                &self.tree,
            )));
        }
    }

    fn emit_fn(&mut self, f: &MirFn) -> CFn {
        let mut params = Vec::with_capacity(f.params.len() + usize::from(f.is_closure));
        if f.is_closure {
            params.push(("denim_env".to_string(), CType::VoidPtr));
        }
        let mut const_ptr_set = HashSet::new();
        for (idx, &pid) in f.params.iter().enumerate() {
            let loc = &f.locals[pid.0];
            let base_ty = self.lower_type(&loc.ty);
            let param_ty = if self.const_ptr_params[f.id.0][idx] {
                const_ptr_set.insert(pid);
                self.read_ptr(&loc.ty, base_ty)
            } else {
                base_ty
            };
            params.push((local_c_name(loc), param_ty));
        }
        if f.is_rule_check_fn() {
            params.push(("denim_call_file".to_string(), CType::ConstCharPtr));
            params.push(("denim_call_line".to_string(), CType::Int(IntKind::I32)));
        }
        let ret = self.lower_type(&f.return_type);

        let referenced_blocks = collect_referenced_blocks(f);
        let live_locals = collect_live_locals(f);
        let const_aliases = opt::compute_const_ref_aliases(f);

        let mut capture_map = HashMap::new();
        for (idx, cap) in f.closure_captures.iter().enumerate() {
            capture_map.insert(cap.local, idx);
        }
        let uses_env = f.is_closure
            && f.closure_captures
                .iter()
                .any(|c| live_locals.contains(&c.local));

        let mut locals = Vec::new();
        let mut unused_params = Vec::new();
        if f.is_closure && !uses_env {
            unused_params.push("denim_env".to_string());
        }
        if f.is_rule_check_fn() {
            unused_params.push("denim_call_file".to_string());
            unused_params.push("denim_call_line".to_string());
        }
        for loc in &f.locals {
            if capture_map.contains_key(&loc.id) {
                continue;
            }
            if loc.is_param {
                if !live_locals.contains(&loc.id) {
                    unused_params.push(local_c_name(loc));
                }
            } else if live_locals.contains(&loc.id)
                && loc.ty != MirType::Void
                && !const_aliases.contains_key(&loc.id)
            {
                let c_ty = self.lower_type(&loc.ty);
                if c_ty.uses_null_zero_init() {
                    self.needs_stddef_h = true;
                }
                locals.push((local_c_name(loc), c_ty));
            }
        }

        self.cur_file = self.mir.resolve_loc(f.span, 1, f.span).0.to_string();
        self.cur_is_own_closure = f.is_own_closure;
        self.cur_is_test_fn =
            self.mir.test_harness && self.mir.tests.iter().any(|t| t.fn_id == f.id);
        self.cur_captures = capture_map;
        self.cur_const_ptr_params = const_ptr_set;
        self.cur_const_aliases = const_aliases;
        self.cur_local_views.clear();
        self.cur_local_fields.clear();
        self.cur_used_local_containers.clear();
        self.cur_extra_locals.clear();
        self.cur_locals = params.iter().chain(&locals).cloned().collect();

        let container_copies =
            opt::compute_local_container_copies(self.mir, f, &live_locals, &self.cur_captures);

        let mut prologue = Vec::new();
        if uses_env {
            let env_ty_name = self.ensure_closure_env_type(f.id);
            let env_ptr_ty = CType::Ptr(child(CType::Named(env_ty_name), &mut self.tree));
            self.cur_locals
                .insert("denim_e".to_string(), env_ptr_ty.clone());
            prologue.push(CStmt::VarDecl {
                name: "denim_e".to_string(),
                ty: env_ptr_ty.clone(),
                init: CInit::Expr(CExpr::cast(
                    env_ptr_ty,
                    child(CExpr::ident("denim_env", CType::VoidPtr), &mut self.tree),
                )),
            });
        }
        let mut pending_copies: Vec<(String, CStmt)> = Vec::new();
        for pid in container_copies.view_params {
            if let MirType::Ptr(inner) = &f.locals[pid.0].ty {
                let c_ty = self.lower_type(inner);
                let pname = local_c_name(&f.locals[pid.0]);
                let local_name = format!("_denim_v_{pname}");
                self.cur_locals.insert(local_name.clone(), c_ty.clone());
                let param = self.var(pname);
                pending_copies.push((
                    local_name.clone(),
                    CStmt::VarDecl {
                        name: local_name.clone(),
                        ty: c_ty,
                        init: CInit::Expr(CExpr::deref(child(param, &mut self.tree), &self.tree)),
                    },
                ));
                self.cur_local_views.insert(pid, local_name);
            }
        }
        for (pid, fidx) in container_copies.field_containers {
            if let MirType::Ptr(inner) = &f.locals[pid.0].ty
                && let MirType::Struct(sid) = inner.as_ref()
            {
                let fld = &self.mir.structs[sid.0].fields[fidx];
                let c_ty = self.lower_type(&fld.ty);
                let pname = local_c_name(&f.locals[pid.0]);
                let fname = format!("f_{}", fld.name);
                let local_name = format!("_denim_f_{pname}_{fname}");
                self.cur_locals.insert(local_name.clone(), c_ty.clone());
                let param = self.var(pname);
                pending_copies.push((
                    local_name.clone(),
                    CStmt::VarDecl {
                        name: local_name.clone(),
                        ty: c_ty,
                        init: CInit::Expr(field_access_ptr(param, &fname, &mut self.tree)),
                    },
                ));
                self.cur_local_fields.insert((pid, fidx), local_name);
            }
        }
        let mut fn_body = Vec::new();
        self.emit_fn_blocks(f, &referenced_blocks, &live_locals, &mut fn_body);
        for (name, decl) in pending_copies {
            if self.cur_used_local_containers.contains(&name) {
                prologue.push(decl);
            }
        }
        self.emit_entry_assumes(f, &live_locals, &mut prologue);
        prologue.append(&mut fn_body);
        let body = prologue;
        locals.append(&mut self.cur_extra_locals);

        self.cur_is_own_closure = false;
        self.cur_captures.clear();
        self.cur_const_ptr_params.clear();
        self.cur_const_aliases.clear();
        self.cur_local_views.clear();
        self.cur_local_fields.clear();
        self.cur_used_local_containers.clear();

        CFn {
            is_static: true,
            is_inline: f.is_rule_check_fn(),
            name: self.fn_c_names[f.id.0].clone(),
            params,
            ret,
            locals,
            unused_params,
            body,
        }
    }

    fn emit_entry_assumes(
        &mut self,
        f: &MirFn,
        live_locals: &HashSet<MirLocalId>,
        out: &mut Vec<CStmt>,
    ) {
        if f.is_rule_check_fn() || f.is_test {
            return;
        }
        let zero = CExpr::int(0, IntKind::Int);
        for &pid in &f.params {
            if !live_locals.contains(&pid) || self.cur_captures.contains_key(&pid) {
                continue;
            }
            let pname = local_c_name(&f.locals[pid.0]);
            let ty = &f.locals[pid.0].ty;
            match ty {
                MirType::View { .. } | MirType::List { .. } | MirType::String => {
                    let base = if self.cur_const_ptr_params.contains(&pid) {
                        field_access_ptr(self.var(pname), "len", &mut self.tree)
                    } else {
                        field_access(self.var(pname), "len", &mut self.tree)
                    };
                    out.push(CStmt::Assume(CExpr::cmp(
                        CCmpOp::GtEq,
                        child(base, &mut self.tree),
                        child(zero.clone(), &mut self.tree),
                    )));
                }
                MirType::Ptr(inner) => match inner.as_ref() {
                    MirType::View { .. } | MirType::List { .. } | MirType::String => {
                        let len_expr = if let Some(vname) = self.cur_local_views.get(&pid)
                            && self.cur_used_local_containers.contains(vname)
                        {
                            field_access(self.var(vname.clone()), "len", &mut self.tree)
                        } else {
                            field_access_ptr(self.var(pname), "len", &mut self.tree)
                        };
                        out.push(CStmt::Assume(CExpr::cmp(
                            CCmpOp::GtEq,
                            child(len_expr, &mut self.tree),
                            child(zero.clone(), &mut self.tree),
                        )));
                    }
                    MirType::Struct(sid) => {
                        for (fidx, fld) in self.mir.structs[sid.0].fields.iter().enumerate() {
                            if matches!(
                                fld.ty,
                                MirType::View { .. } | MirType::List { .. } | MirType::String
                            ) {
                                let len_expr = if let Some(fname) =
                                    self.cur_local_fields.get(&(pid, fidx))
                                    && self.cur_used_local_containers.contains(fname)
                                {
                                    field_access(self.var(fname.clone()), "len", &mut self.tree)
                                } else {
                                    field_access(
                                        field_access_ptr(
                                            self.var(pname.clone()),
                                            &format!("f_{}", fld.name),
                                            &mut self.tree,
                                        ),
                                        "len",
                                        &mut self.tree,
                                    )
                                };
                                out.push(CStmt::Assume(CExpr::cmp(
                                    CCmpOp::GtEq,
                                    child(len_expr, &mut self.tree),
                                    child(zero.clone(), &mut self.tree),
                                )));
                            }
                        }
                    }
                    _ => {}
                },
                MirType::Struct(sid) => {
                    let via_ptr = self.cur_const_ptr_params.contains(&pid);
                    for fld in &self.mir.structs[sid.0].fields {
                        if matches!(
                            fld.ty,
                            MirType::View { .. } | MirType::List { .. } | MirType::String
                        ) {
                            let fexpr = if via_ptr {
                                field_access_ptr(
                                    self.var(pname.clone()),
                                    &format!("f_{}", fld.name),
                                    &mut self.tree,
                                )
                            } else {
                                field_access(
                                    self.var(pname.clone()),
                                    &format!("f_{}", fld.name),
                                    &mut self.tree,
                                )
                            };
                            out.push(CStmt::Assume(CExpr::cmp(
                                CCmpOp::GtEq,
                                child(field_access(fexpr, "len", &mut self.tree), &mut self.tree),
                                child(zero.clone(), &mut self.tree),
                            )));
                        }
                    }
                }
                _ => {}
            }
        }
        for fact in &f.entry_facts {
            if let (Some(lhs), Some(rhs)) = (
                self.emit_fact_atom(f, &fact.lhs, live_locals),
                self.emit_fact_atom(f, &fact.rhs, live_locals),
            ) {
                let op = match fact.op {
                    denim_sema::BinaryOp::Lt => CCmpOp::Lt,
                    denim_sema::BinaryOp::LtEq => CCmpOp::LtEq,
                    denim_sema::BinaryOp::Gt => CCmpOp::Gt,
                    denim_sema::BinaryOp::GtEq => CCmpOp::GtEq,
                    denim_sema::BinaryOp::Eq => CCmpOp::Eq,
                    denim_sema::BinaryOp::NotEq => CCmpOp::NotEq,
                    _ => continue,
                };
                out.push(CStmt::Assume(CExpr::cmp(
                    op,
                    child(lhs, &mut self.tree),
                    child(rhs, &mut self.tree),
                )));
            }
        }
    }

    fn emit_fact_atom(
        &mut self,
        f: &MirFn,
        atom: &denim_mir::MirFactAtom,
        live_locals: &HashSet<MirLocalId>,
    ) -> Option<CExpr> {
        match atom {
            denim_mir::MirFactAtom::Int(v, k) => Some(CExpr::int(*v, *k)),
            denim_mir::MirFactAtom::Place(p) => {
                if !self.fact_place_is_live(p, live_locals) {
                    return None;
                }
                Some(self.emit_place(f, p))
            }
            denim_mir::MirFactAtom::Len(p) => {
                if !self.fact_place_is_live(p, live_locals) {
                    return None;
                }
                Some(field_access(self.emit_place(f, p), "len", &mut self.tree))
            }
            denim_mir::MirFactAtom::Shl(lhs, rhs, k) => {
                let l = self.emit_fact_atom(f, lhs, live_locals)?;
                let r = self.emit_fact_atom(f, rhs, live_locals)?;
                Some(CExpr::shift(
                    crate::c_ast::CShiftOp::Shl,
                    *k,
                    child(l, &mut self.tree),
                    child(r, &mut self.tree),
                ))
            }
        }
    }

    fn fact_place_is_live(&self, p: &denim_mir::Place, live_locals: &HashSet<MirLocalId>) -> bool {
        match p.base {
            denim_mir::PlaceBase::Local(id) | denim_mir::PlaceBase::Deref(id) => {
                if !live_locals.contains(&id) || self.cur_captures.contains_key(&id) {
                    return false;
                }
                if let denim_mir::PlaceBase::Deref(did) = p.base {
                    if let Some(vname) = self.cur_local_views.get(&did)
                        && !self.cur_used_local_containers.contains(vname)
                    {
                        return false;
                    }
                    if let Some(denim_mir::Projection::Field { field_idx, .. }) =
                        p.projections.first()
                        && let Some(fname) = self.cur_local_fields.get(&(did, *field_idx))
                        && !self.cur_used_local_containers.contains(fname)
                    {
                        return false;
                    }
                }
                true
            }
            denim_mir::PlaceBase::Global(_) => false,
        }
    }

    fn emit_fn_blocks(
        &mut self,
        f: &MirFn,
        referenced_blocks: &HashSet<BlockId>,
        live_locals: &HashSet<MirLocalId>,
        body: &mut Vec<CStmt>,
    ) {
        let mut cur_line: u32 = 0;
        for (idx, bb) in f.blocks.iter().enumerate() {
            let is_reachable =
                idx == 0 || referenced_blocks.contains(&bb.id) || !bb.stmts.is_empty();
            if !is_reachable && matches!(bb.terminator, Terminator::Unreachable) {
                continue;
            }
            if referenced_blocks.contains(&bb.id) {
                body.push(CStmt::Label(format!("bb{}", bb.id.0)));
            }

            let mut stmt_idx = 0;
            while stmt_idx < bb.stmts.len() {
                let stmt = &bb.stmts[stmt_idx];
                let (stmt_span, raw_line) = stmt.loc();
                let (resolved_file, resolved_line) =
                    self.mir.resolve_loc(stmt_span, raw_line, f.span);
                if resolved_line > 0 {
                    self.cur_file = resolved_file.to_string();
                    cur_line = resolved_line;
                }
                let before = body.len();
                let consumed = if let Some(next_stmt) = bb.stmts.get(stmt_idx + 1)
                    && self.try_emit_fused_checked_arith(
                        f,
                        stmt,
                        next_stmt,
                        cur_line,
                        live_locals,
                        body,
                    ) {
                    2
                } else {
                    self.emit_stmt(f, stmt, cur_line, live_locals, body);
                    1
                };
                if body.len() > before && cur_line > 0 {
                    stamp_line_directives(body, before, &self.cur_file, cur_line);
                }
                stmt_idx += consumed;
            }

            let next_bb = BlockId(idx + 1);
            match &bb.terminator {
                Terminator::Goto(target) => {
                    if *target != next_bb {
                        body.push(CStmt::Goto(format!("bb{}", target.0)));
                    }
                }
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    line,
                } => {
                    if *line > 0 {
                        let (bf, bl) = self.mir.resolve_loc(f.span, *line, f.span);
                        if bl > 0 {
                            self.cur_file = bf.to_string();
                            cur_line = bl;
                            body.push(CStmt::LineDirective {
                                file: self.cur_file.clone(),
                                line: cur_line,
                            });
                        }
                    }
                    let cond_c = self.emit_operand(f, cond);
                    body.push(CStmt::IfGoto {
                        cond: cond_c,
                        then_label: format!("bb{}", then_bb.0),
                        else_label: format!("bb{}", else_bb.0),
                    });
                }
                Terminator::Return(opt_op) => {
                    // A `return` with nothing to compute is this statement alone, so it
                    // names its own line, for a breakpoint.
                    let (file, line) = self.mir.resolve_loc(bb.term_span, bb.term_line, f.span);
                    if line > 0 && line != cur_line {
                        body.push(CStmt::LineDirective {
                            file: file.to_string(),
                            line,
                        });
                    }
                    let expr = opt_op.as_ref().map(|op| {
                        let value = self.emit_operand(f, op);
                        self.literal_as(value, &f.return_type)
                    });
                    body.push(CStmt::Return(expr));
                }
                Terminator::Unreachable => {
                    if (referenced_blocks.contains(&bb.id) || f.return_type != MirType::Void)
                        && !matches!(
                            body.last(),
                            Some(CStmt::Trap { .. } | CStmt::TrapFmt { .. })
                        )
                    {
                        self.needs_trap = true;
                        body.push(CStmt::Trap {
                            file: self.cur_file.clone(),
                            line: cur_line,
                            use_call_loc: false,
                            check_id: 0,
                            message: "reached unreachable code".to_string(),
                        });
                    }
                }
            }
        }
    }
}

fn stamp_line_directives(body: &mut Vec<CStmt>, from: usize, file: &str, line: u32) {
    let tail = body.split_off(from);
    for mut stmt in tail {
        stamp_nested_line_directives(&mut stmt, file, line);
        if !matches!(stmt, CStmt::Label(_) | CStmt::LineDirective { .. }) {
            body.push(CStmt::LineDirective {
                file: file.to_string(),
                line,
            });
        }
        body.push(stmt);
    }
}

fn stamp_nested_line_directives(stmt: &mut CStmt, file: &str, line: u32) {
    match stmt {
        CStmt::If {
            then_body,
            else_body,
            ..
        } => {
            stamp_line_directives(then_body, 0, file, line);
            stamp_line_directives(else_body, 0, file, line);
        }
        CStmt::While { body, .. } => {
            stamp_line_directives(body, 0, file, line);
        }
        _ => {}
    }
}

fn main_c_fn(body: Vec<CStmt>, with_argv: bool) -> CFn {
    let params = if with_argv {
        vec![
            ("argc".to_string(), CType::CInt),
            ("argv".to_string(), CType::CharPtrPtr),
        ]
    } else {
        Vec::new()
    };
    CFn {
        is_static: false,
        is_inline: false,
        name: "main".to_string(),
        params,
        ret: CType::CInt,
        locals: Vec::new(),
        unused_params: Vec::new(),
        body,
    }
}

fn collect_referenced_blocks(f: &MirFn) -> HashSet<BlockId> {
    let mut referenced_blocks: HashSet<BlockId> = HashSet::new();
    for (idx, bb) in f.blocks.iter().enumerate() {
        let next_bb = BlockId(idx + 1);
        match &bb.terminator {
            Terminator::Goto(target) => {
                if *target != next_bb {
                    referenced_blocks.insert(*target);
                }
            }
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                referenced_blocks.insert(*then_bb);
                referenced_blocks.insert(*else_bb);
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
    }
    referenced_blocks
}

pub(super) fn zero_expr_for_type(ty: &CType, tree: &mut CTree) -> CExpr {
    match ty {
        CType::Bool => CExpr::boolean(false),
        CType::Int(k) => CExpr::int(0, *k),
        CType::Float(k) => CExpr::float(0, *k),
        CType::CInt | CType::Void | CType::Size | CType::UIntPtr => CExpr::int(0, IntKind::Int),
        CType::ConstCharPtr
        | CType::CharPtrPtr
        | CType::VoidPtr
        | CType::DropFnPtr
        | CType::Ptr(_)
        | CType::ConstPtr(_) => CExpr::null(),
        CType::Unnamed(_) | CType::Array { .. } | CType::FnPtr { .. } => {
            unreachable!("no value is declared with {ty:?}")
        }
        CType::Named(_) => CExpr::compound(ty.clone(), child(CInit::Zero, tree)),
    }
}

pub(super) fn alloc_err_expr(res_c_ty: CType, tree: &mut CTree) -> CExpr {
    // `Err(AllocError.OutOfMemory)`: Result Err tag = 1, Enum variant 0 C tag = 1.
    CExpr::compound(
        res_c_ty,
        child(
            CInit::StructFields(vec![
                ("tag".to_string(), CInit::Expr(CExpr::int(1, IntKind::U8))),
                (
                    "data".to_string(),
                    CInit::StructFields(vec![(
                        "err".to_string(),
                        CInit::StructFields(vec![(
                            "f_0".to_string(),
                            CInit::StructFields(vec![(
                                "tag".to_string(),
                                CInit::Expr(CExpr::int(1, IntKind::U8)),
                            )]),
                        )]),
                    )]),
                ),
            ]),
            tree,
        ),
    )
}

pub(super) fn local_c_name(loc: &denim_mir::MirLocal) -> String {
    if loc.is_temp {
        loc.name.clone()
    } else if loc.is_param {
        if loc.name == "_" {
            format!("p___{}", loc.id.0)
        } else {
            format!("p_{}", loc.name)
        }
    } else {
        format!("v_{}_{}", loc.name, loc.id.0)
    }
}

fn helper_needs_trap(helper: &RuntimeHelper) -> bool {
    !matches!(
        helper,
        RuntimeHelper::SignedRem(_) | RuntimeHelper::ConvertFits { .. }
    )
}

pub(super) fn operand_int_kind(f: &MirFn, op: &Operand) -> Option<IntKind> {
    match op {
        Operand::ConstInt(_, k) => Some(*k),
        Operand::ConstIntLimit { .. } => Some(IntKind::Int),
        Operand::Copy(p) | Operand::Move(p) => p.ty.as_int(),
        Operand::ConstRef(_)
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::AddrOf(_)
        | Operand::FnRef(_) => {
            let _ = f;
            None
        }
    }
}

pub(super) fn field_access(base: CExpr, name: &str, tree: &mut CTree) -> CExpr {
    match base.kind {
        CExprKind::Deref(inner) => CExpr::field(inner, name, true, tree),
        _ => CExpr::field(child(base, tree), name, false, tree),
    }
}

pub(super) fn field_access_ptr(base: CExpr, name: &str, tree: &mut CTree) -> CExpr {
    CExpr::field(child(base, tree), name, true, tree)
}
