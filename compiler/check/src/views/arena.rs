//! Interprocedural arena-allocation effect inference and escape checking (`CAP-05`).

use std::collections::{HashMap, HashSet};

use proto_mir::{
    FnId, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase,
    Rvalue, Span,
};

use super::origin::{ViewFlowInfo, operand_arena_origin, place_depth_with_roots, strip_ptr};
use crate::{CheckError, push_unique};

/// Arena block owning a value plus the source span where it was allocated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ArenaOrigin {
    pub holder: MirLocalId,
    pub alloc_span: Span,
}

/// Closure value provenance tracked for `CallIndirect` inside `with Alloc(a)`.
#[derive(Debug, Clone)]
pub(super) struct ClosureRefInfo {
    pub fn_id: FnId,
    pub is_own: bool,
    pub owner_depth: u32,
    pub capture_depths: Vec<u32>,
}

/// Per-function summary: whether calling a fn/closure may store a new allocation into
/// `mut` parameter `i` or `mut` capture `i`.
pub(crate) struct ArenaEffects {
    pub mut_param_stores: Vec<Vec<bool>>,
    pub capture_stores: Vec<Vec<bool>>,
}

pub(crate) fn infer_arena_effects(mir: &MirModule) -> ArenaEffects {
    let mut fx = ArenaEffects {
        mut_param_stores: mir
            .functions
            .iter()
            .map(|f| vec![false; f.params.len()])
            .collect(),
        capture_stores: mir
            .functions
            .iter()
            .map(|f| vec![false; f.closure_captures.len()])
            .collect(),
    };
    let roots: Vec<_> = mir.functions.iter().map(collect_mut_loan_roots).collect();
    loop {
        let mut changed = false;
        for (fid, f) in mir.functions.iter().enumerate() {
            changed |= step_fn_effects(mir, f, fid, &roots[fid], &mut fx);
        }
        if !changed {
            break;
        }
    }
    fx
}

pub(super) fn collect_mut_loan_roots(func: &MirFn) -> HashMap<MirLocalId, MirLocalId> {
    let mut direct = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                mutable: true,
                ..
            } = stmt
                && let PlaceBase::Local(t) | PlaceBase::Deref(t) = target.base
            {
                direct.insert(*holder, t);
            }
        }
    }
    direct
        .keys()
        .map(|&h| {
            let mut cur = h;
            let mut visited = HashSet::new();
            visited.insert(cur);
            while let Some(&n) = direct.get(&cur) {
                if !visited.insert(n) {
                    break;
                }
                cur = n;
            }
            (h, cur)
        })
        .collect()
}

pub(super) fn root_local_of_place(
    p: &Place,
    roots: &HashMap<MirLocalId, MirLocalId>,
) -> Option<MirLocalId> {
    match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(roots.get(&id).copied().unwrap_or(id)),
        PlaceBase::Global(_) => None,
    }
}

fn step_fn_effects(
    mir: &MirModule,
    f: &MirFn,
    fid: usize,
    roots: &HashMap<MirLocalId, MirLocalId>,
    fx: &mut ArenaEffects,
) -> bool {
    let p_idx: HashMap<_, _> = f
        .params
        .iter()
        .enumerate()
        .filter(|&(i, _)| f.param_modes.get(i) == Some(&ParamMode::Mut))
        .map(|(i, &id)| (id, i))
        .collect();
    let c_idx: HashMap<_, _> = f
        .closure_captures
        .iter()
        .enumerate()
        .filter(|(_, c)| c.mutable)
        .map(|(i, c)| (c.local, i))
        .collect();
    if p_idx.is_empty() && c_idx.is_empty() {
        return false;
    }

    let mut tainted = HashSet::new();
    let mut changed = false;
    loop {
        let mut step = false;
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                for r in stmt_alloc_targets(mir, f, stmt, roots, &tainted, fx) {
                    step |= tainted.insert(r);
                    if let Some(&i) = p_idx.get(&r)
                        && !fx.mut_param_stores[fid][i]
                    {
                        fx.mut_param_stores[fid][i] = true;
                        changed = true;
                    }
                    if let Some(&i) = c_idx.get(&r)
                        && !fx.capture_stores[fid][i]
                    {
                        fx.capture_stores[fid][i] = true;
                        changed = true;
                    }
                }
            }
        }
        if !step {
            break;
        }
    }
    changed
}

fn stmt_alloc_targets(
    mir: &MirModule,
    f: &MirFn,
    stmt: &MirStmt,
    roots: &HashMap<MirLocalId, MirLocalId>,
    tainted: &HashSet<MirLocalId>,
    fx: &ArenaEffects,
) -> Vec<MirLocalId> {
    let mut out = Vec::new();
    let mut add = |p: &Place| {
        if let Some(id) = root_local_of_place(p, roots) {
            out.push(id);
        }
    };
    let op_t = |op: &Operand| {
        matches!(op, Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)
        if matches!(p.base, PlaceBase::Local(id) | PlaceBase::Deref(id) if tainted.contains(&id)))
    };
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let mut rv_t = rvalue.allocates_in_context();
            rvalue.visit_origin_locals(|id| rv_t |= tainted.contains(&id));
            if (!mir.is_copy_type(&place.ty) || mir.is_view_type(&place.ty)) && rv_t {
                add(place);
            }
            if let Rvalue::ListTryPush {
                place: lp, value, ..
            }
            | Rvalue::LockReplace {
                place: lp, value, ..
            } = rvalue.as_ref()
                && op_t(value)
            {
                add(lp);
            }
        }
        MirStmt::ListPush { place, value, .. } | MirStmt::LockSet { place, value, .. }
            if op_t(value) =>
        {
            add(place)
        }
        MirStmt::RefCow { place, .. } => add(place),
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest
                && !mir.is_copy_type(&d.ty)
            {
                add(d);
            }
            let modes = mir
                .functions
                .get(callee.0)
                .map(|cf| cf.param_modes.as_slice())
                .unwrap_or(&[]);
            let stores = fx
                .mut_param_stores
                .get(callee.0)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let own_t = args
                .iter()
                .zip(modes)
                .any(|(a, &m)| m == ParamMode::Own && op_t(a));
            for (i, a) in args.iter().enumerate() {
                if modes.get(i) == Some(&ParamMode::Mut)
                    && (stores.get(i).copied().unwrap_or(false) || own_t)
                    && let Operand::AddrOf(ap) = a
                {
                    add(ap);
                }
            }
        }
        MirStmt::CallIndirect {
            dest,
            args,
            arg_modes,
            ..
        } => {
            if let Some(d) = dest
                && !mir.is_copy_type(&d.ty)
            {
                add(d);
            }
            for (a, &m) in args.iter().zip(arg_modes) {
                if m == ParamMode::Mut
                    && let Operand::AddrOf(ap) = a
                    && !mir.is_copy_type(&ap.ty)
                {
                    add(ap);
                }
            }
            for (i, &pid) in f.params.iter().enumerate() {
                if f.param_modes.get(i) == Some(&ParamMode::Mut)
                    && !mir.is_copy_type(strip_ptr(&f.locals[pid.0].ty))
                {
                    out.push(pid);
                }
            }
        }
        _ => {}
    }
    out
}

/// Checks direct or indirect call statements for arena escapes (owned return, `mut` arg,
/// captured `mut` closure, or `own` arena value passed alongside an outer `mut` arg).
#[allow(clippy::too_many_arguments)]
pub(super) fn check_call_arena(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    fx: &ArenaEffects,
    info: &ViewFlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let (dest, callee_id, callee_op, args, modes) = match stmt {
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            let ms = mir
                .functions
                .get(callee.0)
                .map_or(&[][..], |cf| cf.param_modes.as_slice());
            (dest.as_ref(), Some(*callee), None, args.as_slice(), ms)
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_modes,
            ..
        } => (
            dest.as_ref(),
            None,
            Some(callee),
            args.as_slice(),
            arg_modes.as_slice(),
        ),
        _ => return,
    };
    if let Some(holder) = cur_arena {
        let ao = ArenaOrigin {
            holder,
            alloc_span: span,
        };
        if let Some(d) = dest
            && !mir.is_copy_type(&d.ty)
            && !matches!(d.base, PlaceBase::Local(id) if d.projections.is_empty() && func.locals[id.0].is_temp)
        {
            let depth = place_depth_with_roots(func, d, &info.loan_roots);
            report_arena_escape(
                source,
                func,
                ao,
                depth,
                ArenaFixKind::CloneExpr(&d.ty),
                span,
                line,
                reported,
                errors,
            );
        }
        let stores = callee_id.and_then(|id| fx.mut_param_stores.get(id.0));
        for (i, (arg, &mode)) in args.iter().zip(modes).enumerate() {
            if mode == ParamMode::Mut
                && let Operand::AddrOf(ap) = arg
            {
                let may_store = stores.map_or(!mir.is_copy_type(&ap.ty), |s| {
                    s.get(i).copied().unwrap_or(false)
                });
                if may_store {
                    let depth = place_depth_with_roots(func, ap, &info.loan_roots);
                    let fix = ArenaFixKind::Hint(
                        "this call may store an arena allocation into the `mut` argument; copy values out with `.clone_in(mem.heap)`",
                    );
                    report_arena_escape(source, func, ao, depth, fix, span, line, reported, errors);
                }
            }
        }
        if let Some(Operand::Copy(p) | Operand::Move(p)) = callee_op
            && matches!(strip_ptr(&p.ty), MirType::Fn { is_mut: true, .. })
        {
            check_mut_closure_call_arena(
                source, func, p, ao, fx, info, span, line, reported, errors,
            );
        }
    }
    check_own_arg_with_mut_arena(
        source, func, args, modes, info, span, line, reported, errors,
    );
}

#[allow(clippy::too_many_arguments)]
fn check_mut_closure_call_arena(
    source: &str,
    func: &MirFn,
    p: &Place,
    ao: ArenaOrigin,
    fx: &ArenaEffects,
    info: &ViewFlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let fix = ArenaFixKind::Hint(
        "this `mut` closure may store an arena allocation into an outer captured variable; copy values out with `.clone_in(mem.heap)`",
    );
    if p.projections.is_empty()
        && let PlaceBase::Local(cid) | PlaceBase::Deref(cid) = p.base
        && !info.opaque_closures.contains(&cid)
        && let Some(refs) = info.closure_refs.get(&cid)
    {
        for cr in refs {
            for (&may, &cd) in fx.capture_stores[cr.fn_id.0].iter().zip(&cr.capture_depths) {
                if may {
                    let d = if cr.is_own { cr.owner_depth } else { cd };
                    report_arena_escape(source, func, ao, d, fix, span, line, reported, errors);
                }
            }
        }
    } else {
        report_arena_escape(source, func, ao, 0, fix, span, line, reported, errors);
    }
}

#[allow(clippy::too_many_arguments)]
fn check_own_arg_with_mut_arena(
    source: &str,
    func: &MirFn,
    args: &[Operand],
    modes: &[ParamMode],
    info: &ViewFlowInfo,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let min_mut = args
        .iter()
        .zip(modes)
        .filter(|(_, m)| **m == ParamMode::Mut)
        .filter_map(|(a, _)| {
            let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = a else {
                return None;
            };
            Some(place_depth_with_roots(func, p, &info.loan_roots))
        })
        .min();
    if let Some(md) = min_mut {
        for (a, &m) in args.iter().zip(modes) {
            if m == ParamMode::Own
                && let Some(ao) = operand_arena_origin(a, &info.arena_origins)
            {
                report_arena_escape(
                    source,
                    func,
                    ao,
                    md,
                    ArenaFixKind::Hint("copy it out with `.clone_in(mem.heap)`"),
                    span,
                    line,
                    reported,
                    errors,
                );
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum ArenaFixKind<'a> {
    CloneExpr(&'a MirType),
    ReturnExpr(&'a MirType),
    PushArg(&'a MirType),
    Hint(&'a str),
}

#[allow(clippy::too_many_arguments)]
pub(super) fn report_arena_escape(
    source: &str,
    func: &MirFn,
    origin: ArenaOrigin,
    dest_depth: u32,
    fix_kind: ArenaFixKind<'_>,
    span: Span,
    line: u32,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let h = &func.locals[origin.holder.0];
    if dest_depth >= h.scope_depth {
        return;
    }
    let alloc_span = if origin.alloc_span.end > origin.alloc_span.start {
        origin.alloc_span
    } else {
        h.decl_span
    };
    let mut err = CheckError::new("value cannot leave the arena block", span);
    if alloc_span.end > alloc_span.start {
        err = err.with_secondary(alloc_span, "allocated in the arena");
    }
    let same_line = alloc_span.end > alloc_span.start
        && h.decl_span.end > h.decl_span.start
        && line_of_offset(source, alloc_span.start) == line_of_offset(source, h.decl_span.start);
    if h.decl_span.end > h.decl_span.start && !same_line {
        err = err.with_secondary(h.decl_span, "arena block starts here");
    }
    let clonable = |ty: &MirType| {
        !matches!(
            ty,
            MirType::Fn { .. } | MirType::Cap(_) | MirType::Weak { .. }
        )
    };
    let code_fix = match fix_kind {
        ArenaFixKind::CloneExpr(ty) if clonable(ty) => clone_fix(source, span),
        ArenaFixKind::ReturnExpr(ty) if clonable(ty) => {
            source.get(span.start..span.end).and_then(|r| {
                let t = r.strip_prefix("return")?.trim_start();
                clone_fix(source, Span::new(span.start + r.len() - t.len(), span.end))
            })
        }
        ArenaFixKind::PushArg(ty) if clonable(ty) => {
            source.get(span.start..span.end).and_then(|r| {
                let (lp, rp) = (r.find('(')?, r.rfind(')')?);
                let inner = r.get(lp + 1..rp)?;
                let after = inner
                    .trim_start()
                    .strip_prefix("own ")
                    .map_or(inner.trim_start(), str::trim_start);
                let end = after.trim_end();
                let off = lp + 1 + (inner.len() - after.len());
                clone_fix(
                    source,
                    Span::new(span.start + off, span.start + off + end.len()),
                )
            })
        }
        _ => None,
    };
    if let Some((fspan, repl)) = code_fix {
        err = err.with_code_fix(fspan, repl);
    } else {
        err = err.with_fix(match fix_kind {
            ArenaFixKind::Hint(m) => m,
            _ => "copy it out with `.clone_in(mem.heap)`",
        });
    }
    push_unique(
        errors,
        reported,
        line,
        format!("arena_escape_{}", origin.holder.0),
        err,
    );
}

fn line_of_offset(source: &str, offset: usize) -> usize {
    let clamped = offset.min(source.len());
    source.as_bytes()[..clamped]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
        + 1
}

fn clone_fix(source: &str, span: Span) -> Option<(Span, String)> {
    let raw = source.get(span.start..span.end)?;
    let t = raw.trim();
    if t.is_empty() || raw.contains(['\n', '\r']) || t.contains('=') || t.starts_with("own ") {
        return None;
    }
    let parens = t.contains(' ')
        && !(t.starts_with('(') && t.ends_with(')'))
        && !(t.starts_with('"') && t.ends_with('"'));
    Some((
        span,
        if parens {
            format!("({t}).clone_in(mem.heap)")
        } else {
            format!("{t}.clone_in(mem.heap)")
        },
    ))
}
