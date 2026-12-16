//! Checks that string interpolation `{}` only reads values and never acts:
//! rejects `?`, `or { }`, `mut` arguments, capability calls, and nested interpolation.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirCallArg, HirExpr, HirExprKind, HirFn, HirMethod, HirOrFallback, HirStringPart,
};
use crate::hir_walk::{walk_block_exprs, walk_expr};
use crate::types::{FnId, StdIntrinsic};

use super::Checker;
use super::authority::InferredCaps;

const LINE_ABOVE_HINT: &str = "bind the value on the line above (`v := ...`) and interpolate `{v}`";

impl<'a> Checker<'a> {
    pub(super) fn check_string_interp_purity(
        &mut self,
        hir_fns: &[HirFn],
        fn_caps: &HashMap<FnId, InferredCaps>,
    ) {
        let io_fns = collect_io_acting_fns(hir_fns);
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let mut checked_spans: Vec<Span> = Vec::new();
            walk_block_exprs(&f.body, &mut |expr| {
                let parts = match &expr.kind {
                    HirExprKind::StringInterp(parts)
                    | HirExprKind::Print { parts, .. }
                    | HirExprKind::Panic { parts }
                    | HirExprKind::StreamWriteFmt { parts, .. }
                    | HirExprKind::BuilderWriteFmt { parts, .. }
                    | HirExprKind::FmtWriterWriteFmt { parts, .. } => parts.as_slice(),
                    _ => return,
                };
                if span_inside_any(expr.span, &checked_spans) {
                    return;
                }
                checked_spans.push(expr.span);
                for part in parts {
                    if let HirStringPart::Expr { expr: e, .. }
                    | HirStringPart::DebugExpr { expr: e, .. } = part
                        && self.interp_part_spans.contains(&e.span)
                    {
                        self.check_interp_expr(e, fn_caps, &io_fns);
                    }
                }
            });
        }
    }

    fn check_interp_expr(
        &mut self,
        root: &HirExpr,
        fn_caps: &HashMap<FnId, InferredCaps>,
        io_fns: &HashSet<FnId>,
    ) {
        let mut skip_spans: Vec<Span> = Vec::new();
        walk_expr(root, &mut |expr| {
            if span_inside_any(expr.span, &skip_spans) {
                return;
            }
            match &expr.kind {
                HirExprKind::Closure(_) => {
                    skip_spans.push(expr.span);
                }
                HirExprKind::Try { .. } => {
                    self.errors.push(
                        SemaError::new(
                            "`?` is not allowed inside string interpolation `{}`",
                            expr.span,
                        )
                        .with_fix(
                            "bind the value on the line above (`v := ...?`) and interpolate `{v}`",
                        ),
                    );
                    skip_spans.push(expr.span);
                }
                HirExprKind::Or { fallback, .. }
                    if matches!(fallback.as_ref(), HirOrFallback::Block { .. }) =>
                {
                    self.errors.push(
                        SemaError::new(
                            "`or { ... }` is not allowed inside string interpolation `{}`",
                            expr.span,
                        )
                        .with_fix(
                            "bind the value on the line above (`v := ... or { ... }`) and interpolate `{v}`",
                        ),
                    );
                    skip_spans.push(expr.span);
                }
                HirExprKind::StringInterp(_) => {
                    self.errors.push(
                        SemaError::new(
                            "nested string interpolation is not allowed inside `{}`",
                            expr.span,
                        )
                        .with_fix(
                            "bind the inner string on the line above (`s := \"...\"`) and interpolate `{s}`",
                        ),
                    );
                    skip_spans.push(expr.span);
                }
                HirExprKind::Call { callee, args } => {
                    self.check_interp_callee(*callee, expr.span, fn_caps, io_fns);
                    self.check_interp_mut_args(args);
                }
                HirExprKind::CallIndirect { args, .. } => {
                    self.check_interp_mut_args(args);
                }
                HirExprKind::MethodCall { method, args, .. } => {
                    if let HirMethod::User(fid) = method {
                        self.check_interp_callee(*fid, expr.span, fn_caps, io_fns);
                    }
                    self.check_interp_mut_args(args);
                }
                HirExprKind::Print { .. } | HirExprKind::StreamWriteFmt { .. } => {
                    self.errors.push(
                        SemaError::new(
                            "capability call is not allowed inside string interpolation `{}`",
                            expr.span,
                        )
                        .with_fix(LINE_ABOVE_HINT),
                    );
                    skip_spans.push(expr.span);
                }
                HirExprKind::StdIntrinsic { kind, .. } if is_cap_acting_intrinsic(*kind) => {
                    self.errors.push(
                        SemaError::new(
                            "capability call is not allowed inside string interpolation `{}`",
                            expr.span,
                        )
                        .with_fix(LINE_ABOVE_HINT),
                    );
                    skip_spans.push(expr.span);
                }
                _ => {}
            }
        });
    }

    fn check_interp_callee(
        &mut self,
        callee: FnId,
        span: Span,
        fn_caps: &HashMap<FnId, InferredCaps>,
        io_fns: &HashSet<FnId>,
    ) {
        let uses_cap = fn_caps.get(&callee).is_some_and(|c| c.any()) || io_fns.contains(&callee);
        if uses_cap {
            let name = self.fn_sigs[callee.0].name.clone();
            self.errors.push(
                SemaError::new(
                    format!(
                        "capability call `{name}` is not allowed inside string interpolation `{{}}`"
                    ),
                    span,
                )
                .with_fix(LINE_ABOVE_HINT),
            );
        }
    }

    fn check_interp_mut_args(&mut self, args: &[HirCallArg]) {
        for arg in args {
            if arg.mutable {
                self.errors.push(
                    SemaError::new(
                        "`mut` argument is not allowed inside string interpolation `{}`",
                        arg.span,
                    )
                    .with_fix(LINE_ABOVE_HINT),
                );
            }
        }
    }
}

fn span_inside_any(span: Span, outer: &[Span]) -> bool {
    outer
        .iter()
        .any(|o| span.start >= o.start && span.end <= o.end)
}

fn is_cap_acting_intrinsic(kind: StdIntrinsic) -> bool {
    matches!(
        kind,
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
            | StdIntrinsic::ProcStatus
            | StdIntrinsic::OsExit
            | StdIntrinsic::OsCwd
            | StdIntrinsic::OsVar
            | StdIntrinsic::OsVars
            | StdIntrinsic::OsEuid
            | StdIntrinsic::StreamWrite
            | StdIntrinsic::StreamRead
            | StdIntrinsic::StreamClose
            | StdIntrinsic::StreamIsTty
    )
}

fn collect_io_acting_fns(hir_fns: &[HirFn]) -> HashSet<FnId> {
    let mut io_fns: HashSet<FnId> = HashSet::new();
    let mut edges: HashMap<FnId, Vec<FnId>> = HashMap::new();
    for f in hir_fns {
        let mut callees = Vec::new();
        walk_block_exprs(&f.body, &mut |expr| match &expr.kind {
            HirExprKind::Print { .. } | HirExprKind::StreamWriteFmt { .. } => {
                io_fns.insert(f.id);
            }
            HirExprKind::StdIntrinsic { kind, .. } if is_cap_acting_intrinsic(*kind) => {
                io_fns.insert(f.id);
            }
            HirExprKind::Call { callee, .. } => callees.push(*callee),
            HirExprKind::MethodCall {
                method: HirMethod::User(fid),
                ..
            } => callees.push(*fid),
            _ => {}
        });
        edges.insert(f.id, callees);
    }
    loop {
        let mut changed = false;
        for (&fid, callees) in &edges {
            if !io_fns.contains(&fid) && callees.iter().any(|c| io_fns.contains(c)) {
                io_fns.insert(fid);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    io_fns
}
