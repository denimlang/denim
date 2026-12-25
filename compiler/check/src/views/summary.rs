//! Escape summaries: what each function lets its arguments flow into, used to check its callers.

use std::collections::{BTreeSet, HashMap, HashSet};

use denim_mir::{
    CallGraphEdges, CapKind, FnId, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand,
    ParamMode, Place, PlaceBase, Projection, Rvalue, Span, Terminator, build_call_graph,
    compute_sccs,
};

use super::IndirectCall;
use super::keeping::{KeepingFns, fns_used_as_values};
use super::origin::{
    ClosureRefInfo, FlowInfo, FnTarget, LOCAL_ESCAPE, Origin, OriginSource, RvalueSite, ScopeCause,
    arg_borrow_origin, arg_slot_borrow_origin, clone_shared_write_origin, closure_env_borrow,
    concept_result_origin, cur_alloc_origin, extract_fn_targets, indirect_result_origin,
    is_fn_type, is_owned_slot_place, mut_arg_places, needs_slot_borrow, operand_origin,
    owns_nothing, passed_callback_origin, place_borrow_origin, place_origin, propagate_origins,
    root_local_of_place, rvalue_origin, strip_ptr,
};
use super::origin::{concept_raw_write_origin, type_contains_raw_ptr};
use crate::ownership::TextSummary;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum WriteTarget {
    MutParam(usize),
    Capture(usize),
    ThroughParam(usize),
    ThroughCapture(usize),
    Shared,
    OwnedSlot,
    CalleeOuter,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FnInvokeSummary {
    pub alloc_origin: Origin,
    pub arg_origins: Vec<Origin>,
    pub arg_borrow_origins: Vec<Origin>,
    pub arg_slot_borrow_origins: Vec<Origin>,
    pub mut_arg_targets: Vec<BTreeSet<WriteTarget>>,
    pub invoke_span: Span,
}

impl FnInvokeSummary {
    pub(super) fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        let next_alloc = self.alloc_origin.join(&other.alloc_origin);
        if next_alloc != self.alloc_origin {
            self.alloc_origin = next_alloc;
            changed = true;
        }
        if self.arg_origins.len() < other.arg_origins.len() {
            self.arg_origins
                .resize(other.arg_origins.len(), Origin::empty());
            changed = true;
        }
        for (dst, src) in self.arg_origins.iter_mut().zip(&other.arg_origins) {
            let next = dst.join(src);
            if next != *dst {
                *dst = next;
                changed = true;
            }
        }
        if self.arg_borrow_origins.len() < other.arg_borrow_origins.len() {
            self.arg_borrow_origins
                .resize(other.arg_borrow_origins.len(), Origin::empty());
            changed = true;
        }
        for (dst, src) in self
            .arg_borrow_origins
            .iter_mut()
            .zip(&other.arg_borrow_origins)
        {
            let next = dst.join(src);
            if next != *dst {
                *dst = next;
                changed = true;
            }
        }
        if self.arg_slot_borrow_origins.len() < other.arg_slot_borrow_origins.len() {
            self.arg_slot_borrow_origins
                .resize(other.arg_slot_borrow_origins.len(), Origin::empty());
            changed = true;
        }
        for (dst, src) in self
            .arg_slot_borrow_origins
            .iter_mut()
            .zip(&other.arg_slot_borrow_origins)
        {
            let next = dst.join(src);
            if next != *dst {
                *dst = next;
                changed = true;
            }
        }
        if self.mut_arg_targets.len() < other.mut_arg_targets.len() {
            self.mut_arg_targets
                .resize(other.mut_arg_targets.len(), BTreeSet::new());
            changed = true;
        }
        for (dst, src) in self.mut_arg_targets.iter_mut().zip(&other.mut_arg_targets) {
            for &t in src {
                changed |= dst.insert(t);
            }
        }
        if self.invoke_span.start == self.invoke_span.end
            && other.invoke_span.end > other.invoke_span.start
        {
            self.invoke_span = other.invoke_span;
            changed = true;
        }
        changed
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FnEscapeSummary {
    pub(crate) ret_origin: Origin,
    pub(crate) mut_write_origins: Vec<Origin>,
    pub(super) capture_write_origins: Vec<Origin>,
    pub(crate) writes_through_params: Vec<bool>,
    pub(crate) held_through: Vec<bool>,
    pub(super) writes_through_captures: Vec<bool>,
    pub(super) fn_invoke_origins: Vec<Option<FnInvokeSummary>>,
    pub(super) capture_fn_invoke_origins: Vec<Option<FnInvokeSummary>>,
    pub(super) shared_write_origin: Origin,
    pub(super) view_forbidden_params: Vec<bool>,
    pub(super) view_forbidden_captures: Vec<bool>,
    pub(crate) text: Option<TextSummary>,
}

impl FnEscapeSummary {
    pub(super) fn keeps_address_of(&self, k: usize) -> bool {
        let takes = |origin: &Origin| {
            origin.sources.contains(&OriginSource::Param(k))
                || origin.sources.contains(&OriginSource::ParamSlot(k))
        };
        takes(&self.ret_origin)
            || takes(&self.shared_write_origin)
            || self.capture_write_origins.iter().any(takes)
            || self
                .mut_write_origins
                .iter()
                .enumerate()
                .any(|(into, written)| into != k && takes(written))
    }

    pub(super) fn empty(func: &MirFn) -> Self {
        Self {
            ret_origin: Origin::empty(),
            mut_write_origins: vec![Origin::empty(); func.params.len()],
            capture_write_origins: vec![Origin::empty(); func.closure_captures.len()],
            writes_through_params: vec![false; func.params.len()],
            held_through: vec![false; func.params.len()],
            writes_through_captures: vec![false; func.closure_captures.len()],
            fn_invoke_origins: vec![None; func.params.len()],
            capture_fn_invoke_origins: vec![None; func.closure_captures.len()],
            shared_write_origin: Origin::empty(),
            view_forbidden_params: vec![false; func.params.len()],
            view_forbidden_captures: vec![false; func.closure_captures.len()],
            text: None,
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        changed |= join_origin_into(&mut self.ret_origin, &other.ret_origin);
        for (dst, src) in self
            .mut_write_origins
            .iter_mut()
            .zip(&other.mut_write_origins)
        {
            changed |= join_origin_into(dst, src);
        }
        for (dst, src) in self
            .capture_write_origins
            .iter_mut()
            .zip(&other.capture_write_origins)
        {
            changed |= join_origin_into(dst, src);
        }
        changed |= join_flags(
            &mut self.writes_through_params,
            &other.writes_through_params,
        );
        changed |= join_flags(&mut self.held_through, &other.held_through);
        changed |= join_flags(
            &mut self.writes_through_captures,
            &other.writes_through_captures,
        );
        for (dst, src) in self
            .fn_invoke_origins
            .iter_mut()
            .zip(&other.fn_invoke_origins)
        {
            changed |= join_invoke_opt(dst, src);
        }
        for (dst, src) in self
            .capture_fn_invoke_origins
            .iter_mut()
            .zip(&other.capture_fn_invoke_origins)
        {
            changed |= join_invoke_opt(dst, src);
        }
        changed |= join_origin_into(&mut self.shared_write_origin, &other.shared_write_origin);
        for (dst, &src) in self
            .view_forbidden_params
            .iter_mut()
            .zip(&other.view_forbidden_params)
        {
            if src && !*dst {
                *dst = true;
                changed = true;
            }
        }
        for (dst, &src) in self
            .view_forbidden_captures
            .iter_mut()
            .zip(&other.view_forbidden_captures)
        {
            if src && !*dst {
                *dst = true;
                changed = true;
            }
        }
        changed
    }
}

fn join_flags(dst: &mut [bool], src: &[bool]) -> bool {
    let mut changed = false;
    for (dst, &src) in dst.iter_mut().zip(src) {
        if src && !*dst {
            *dst = true;
            changed = true;
        }
    }
    changed
}

fn join_origin_into(dst: &mut Origin, src: &Origin) -> bool {
    let next = dst.join(src);
    if next != *dst {
        *dst = next;
        true
    } else {
        false
    }
}

fn join_invoke_opt(dst: &mut Option<FnInvokeSummary>, src: &Option<FnInvokeSummary>) -> bool {
    match (dst.as_mut(), src.as_ref()) {
        (None, Some(s)) => {
            *dst = Some(s.clone());
            true
        }
        (Some(d), Some(s)) => d.join(s),
        (_, None) => false,
    }
}

pub(crate) fn infer_escape_summaries(mir: &MirModule) -> (Vec<FnEscapeSummary>, KeepingFns) {
    let stored = fns_used_as_values(mir);
    let mut keeping = KeepingFns::default();
    loop {
        let summaries = summarize_all(mir, &keeping);
        if !keeping.add_from(mir, &stored, &summaries) {
            return (summaries, keeping);
        }
    }
}

fn summarize_all(mir: &MirModule, keeping_fns: &KeepingFns) -> Vec<FnEscapeSummary> {
    let mut summaries: Vec<FnEscapeSummary> =
        mir.functions.iter().map(FnEscapeSummary::empty).collect();
    let sccs = compute_sccs(&call_and_clone_graph(mir));

    for scc in sccs {
        if !scc.is_cyclic {
            let fid = scc.members[0];
            summaries[fid] = summarize_or_take_template(mir, fid, &summaries, keeping_fns);
            continue;
        }
        loop {
            let mut changed = false;
            for &fid in &scc.members {
                let next = summarize_or_take_template(mir, fid, &summaries, keeping_fns);
                changed |= summaries[fid].join(&next);
            }
            if !changed {
                break;
            }
        }
    }
    summaries
}

fn call_and_clone_graph(mir: &MirModule) -> Vec<Vec<usize>> {
    let mut graph = build_call_graph(&mir.functions, CallGraphEdges::CallsAndFnRefs);
    for (func, callees) in mir.functions.iter().zip(&mut graph) {
        for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
            let Some(place) = cloned_place(stmt) else {
                continue;
            };
            let mut fns = Vec::new();
            mir.push_clone_fns_in_type(&place.ty, &mut fns, &HashSet::new());
            callees.extend(fns.into_iter().map(|f| f.0));
        }
        callees.sort_unstable();
        callees.dedup();
    }
    graph
}

fn summarize_or_take_template(
    mir: &MirModule,
    fid: usize,
    summaries: &[FnEscapeSummary],
    keeping_fns: &KeepingFns,
) -> FnEscapeSummary {
    let own = summarize_fn(mir, fid, summaries, keeping_fns);
    match &mir.functions[fid].instantiated_from {
        Some(inst) => {
            let mut taken = FnEscapeSummary {
                shared_write_origin: own.shared_write_origin.clone(),
                ..summaries[inst.template_fn.0].clone()
            };
            let func = &mir.functions[fid];
            let keeps_alloc = holds_alloc_at_boundary(mir, func);
            let clones_alloc = keeps_alloc && clones_an_alloc(mir, fid);
            if clones_alloc {
                join_kept_originals(&mut taken, &own);
            }
            for (k, param) in func.params.iter().enumerate() {
                if type_contains_raw_ptr(mir, &func.locals[param.0].ty) {
                    let mut written = own.mut_write_origins[k].clone();
                    if keeps_alloc && !clones_alloc {
                        drop_container_links(mir, func, &taken.mut_write_origins[k], &mut written);
                    }
                    join_origin_into(&mut taken.mut_write_origins[k], &written);
                    taken.writes_through_params[k] |= own.writes_through_params[k];
                    taken.held_through[k] |= own.held_through[k];
                }
            }
            taken
        }
        None => own,
    }
}

fn holds_alloc_at_boundary(mir: &MirModule, func: &MirFn) -> bool {
    func.params
        .iter()
        .any(|p| mir.holds_cap(&func.locals[p.0].ty))
        || mir.holds_cap(&func.return_type)
}

fn drop_container_links(mir: &MirModule, func: &MirFn, generic: &Origin, written: &mut Origin) {
    written.sources.retain(|src| {
        let OriginSource::Param(x) = src else {
            return true;
        };
        generic.sources.contains(src)
            || !func
                .params
                .get(*x)
                .is_some_and(|p| type_contains_raw_ptr(mir, &func.locals[p.0].ty))
    });
}

fn clones_an_alloc(mir: &MirModule, fid: usize) -> bool {
    let graph = build_call_graph(&mir.functions, CallGraphEdges::CallsAndFnRefs);
    let mut seen = HashSet::new();
    let mut todo = vec![fid];
    while let Some(f) = todo.pop() {
        if !seen.insert(f) {
            continue;
        }
        let clones = mir.functions[f]
            .blocks
            .iter()
            .flat_map(|bb| &bb.stmts)
            .any(|stmt| cloned_place(stmt).is_some_and(|p| keeps_alloc_inside(mir, &p.ty)));
        if clones {
            return true;
        }
        todo.extend(&graph[f]);
    }
    false
}

fn keeps_alloc_inside(mir: &MirModule, ty: &MirType) -> bool {
    !matches!(strip_ptr(ty), MirType::Cap(_)) && mir.holds_cap(ty)
}

fn cloned_place(stmt: &MirStmt) -> Option<&Place> {
    let MirStmt::Assign { rvalue, .. } = stmt else {
        return None;
    };
    match rvalue.as_ref() {
        Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. } => Some(place),
        _ => None,
    }
}

fn join_kept_originals(taken: &mut FnEscapeSummary, own: &FnEscapeSummary) {
    join_origin_into(&mut taken.ret_origin, &own.ret_origin);
    for (k, written) in own.mut_write_origins.iter().enumerate() {
        join_origin_into(&mut taken.mut_write_origins[k], written);
        taken.writes_through_params[k] |= own.writes_through_params[k];
        taken.held_through[k] |= own.held_through[k];
    }
}

fn mark_held_through(written: &Origin, out: &mut FnEscapeSummary) {
    for src in &written.sources {
        if let OriginSource::Held(k) = src
            && let Some(flag) = out.held_through.get_mut(*k)
        {
            *flag = true;
        }
    }
}

fn strip_local_scope(orig: &Origin) -> Origin {
    Origin {
        sources: orig.sources.clone(),
        max_scope: 0,
        cause: None,
        is_view: orig.is_view,
        may_own: orig.may_own,
        min_sink: orig.min_sink,
        lent: orig.lent,
    }
}

fn normalize_for_summary(orig: &Origin, callee_id: FnId, invoke_span: Span) -> Origin {
    let mut out = Origin {
        sources: orig.sources.clone(),
        max_scope: 0,
        cause: None,
        is_view: orig.is_view,
        may_own: orig.may_own,
        min_sink: orig.min_sink,
        lent: orig.lent,
    };
    if orig.max_scope > 0 {
        out.max_scope = LOCAL_ESCAPE;
        out.cause = match orig.cause {
            Some(ScopeCause::CalleeLocal { .. }) => orig.cause,
            Some(ScopeCause::Arena { alloc_span, .. }) => Some(ScopeCause::CalleeLocal {
                callee_id,
                invoke_span: if alloc_span.end > alloc_span.start {
                    alloc_span
                } else {
                    invoke_span
                },
                is_arena: true,
            }),
            _ => Some(ScopeCause::CalleeLocal {
                callee_id,
                invoke_span,
                is_arena: false,
            }),
        };
    }
    out
}

pub(crate) struct CallSubst<'a> {
    pub(crate) arg_vals: &'a [Origin],
    pub(crate) arg_borrows: &'a [Origin],
    pub(crate) arg_slot_borrows: &'a [Origin],
    pub(crate) param_modes: &'a [ParamMode],
    pub(crate) cap_vals: &'a [Origin],
    pub(crate) cap_borrows: &'a [Origin],
    pub(crate) ctx_alloc: &'a Origin,
}

impl<'a> CallSubst<'a> {
    pub(crate) fn direct(
        arg_vals: &'a [Origin],
        arg_borrows: &'a [Origin],
        arg_slot_borrows: &'a [Origin],
        param_modes: &'a [ParamMode],
        ctx_alloc: &'a Origin,
    ) -> Self {
        Self {
            arg_vals,
            arg_borrows,
            arg_slot_borrows,
            param_modes,
            cap_vals: &[],
            cap_borrows: &[],
            ctx_alloc,
        }
    }
}

pub(super) fn substitute_write_origin(
    summary_orig: &Origin,
    subst: &CallSubst<'_>,
    into: usize,
) -> Origin {
    let Some(mut rest) = without_held(summary_orig, into) else {
        return Origin::empty();
    };
    let only_owned = rest.sources.iter().all(|src| match src {
        OriginSource::Param(j) => subst.param_modes.get(*j) == Some(&ParamMode::Own),
        OriginSource::CtxAlloc => true,
        _ => false,
    });
    if only_owned && rest != *summary_orig {
        rest.is_view = false;
    }
    substitute_origin(&rest, subst)
}

pub(crate) fn without_held(written: &Origin, into: usize) -> Option<Origin> {
    let mut rest = written.clone();
    if rest.sources.remove(&OriginSource::Held(into))
        && rest.sources.is_empty()
        && rest.max_scope == 0
    {
        return None;
    }
    Some(rest)
}

pub(super) fn held_written_elsewhere(
    written: &Origin,
    subst: &CallSubst<'_>,
    into: usize,
) -> Option<Origin> {
    only_held(written, into).map(|held| substitute_origin(&held, subst))
}

pub(crate) fn only_held(written: &Origin, into: usize) -> Option<Origin> {
    written
        .sources
        .contains(&OriginSource::Held(into))
        .then(|| Origin {
            sources: BTreeSet::from([OriginSource::Held(into)]),
            max_scope: 0,
            cause: None,
            ..written.clone()
        })
}

pub(super) fn substitute_origin(summary_orig: &Origin, subst: &CallSubst<'_>) -> Origin {
    let mut acc = Origin::empty();
    if summary_orig.max_scope > 0 {
        acc.max_scope = LOCAL_ESCAPE;
        acc.cause = summary_orig.cause;
    }
    for &src in &summary_orig.sources {
        match src {
            OriginSource::Param(j) | OriginSource::Held(j) => {
                let use_borrow =
                    summary_orig.is_view && subst.param_modes.get(j) != Some(&ParamMode::Own);
                let slice = if use_borrow {
                    subst.arg_borrows
                } else {
                    subst.arg_vals
                };
                if let Some(ao) = slice.get(j) {
                    acc = acc.join(ao);
                }
            }
            OriginSource::ParamSlot(j) => {
                if let Some(ao) = subst.arg_slot_borrows.get(j) {
                    acc = acc.join(ao);
                }
            }
            OriginSource::ClosureParam(a) => {
                let slice = if summary_orig.is_view {
                    subst.cap_borrows
                } else {
                    subst.cap_vals
                };
                if let Some(co) = slice.get(a) {
                    acc = acc.join(co);
                }
            }
            OriginSource::CtxAlloc => {
                acc = acc.join(subst.ctx_alloc);
            }
        }
    }
    acc.is_view |= summary_orig.is_view;
    acc.may_own |= summary_orig.may_own;
    acc.lent |= summary_orig.lent;
    acc.min_sink = match (acc.min_sink, summary_orig.min_sink) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    };
    acc
}

pub(super) fn closure_capture_origins(
    mir: &MirModule,
    func: &MirFn,
    cr: &ClosureRefInfo,
    callee_place: Option<&Place>,
    info: &FlowInfo,
) -> (Vec<Origin>, Vec<Origin>) {
    let mut vals = Vec::with_capacity(cr.capture_places.len());
    let mut borrows = Vec::with_capacity(cr.capture_places.len());
    let own_callee_borrow = if cr.is_own {
        callee_place.map(|p| place_borrow_origin(mir, func, p, info))
    } else {
        None
    };
    for p in &cr.capture_places {
        let vo = place_origin(mir, p, info);
        let bo = if cr.is_own {
            match &own_callee_borrow {
                Some(cb) => vo.join(cb),
                None => vo.clone(),
            }
        } else {
            place_borrow_origin(mir, func, p, info)
        };
        vals.push(vo);
        borrows.push(bo);
    }
    (vals, borrows)
}

pub(super) fn opaque_stored_worst_case(
    mir: &MirModule,
    args_val: &[Origin],
    arg_tys: &[MirType],
    ctx_alloc: &Origin,
) -> Origin {
    let mut acc = ctx_alloc.clone();
    for (ao, ty) in args_val.iter().zip(arg_tys) {
        if !owns_nothing(mir, ty) && !ao.is_view {
            acc = acc.join(ao);
        }
    }
    acc
}

pub(super) struct CallArgOrigins {
    pub vals: Vec<Origin>,
    pub borrows: Vec<Origin>,
    pub slot_borrows: Vec<Origin>,
    pub tys: Vec<MirType>,
}

pub(super) fn call_arg_origins(
    mir: &MirModule,
    func: &MirFn,
    args: &[Operand],
    info: &FlowInfo,
) -> CallArgOrigins {
    let mut vals = Vec::with_capacity(args.len());
    let mut borrows = Vec::with_capacity(args.len());
    let mut slot_borrows = Vec::with_capacity(args.len());
    let mut tys = Vec::with_capacity(args.len());
    for arg in args {
        vals.push(operand_origin(mir, func, arg, info));
        borrows.push(arg_borrow_origin(mir, func, arg, info));
        slot_borrows.push(arg_slot_borrow_origin(mir, func, arg, info));
        tys.push(operand_ty(arg));
    }
    CallArgOrigins {
        vals,
        borrows,
        slot_borrows,
        tys,
    }
}

fn operand_ty(op: &Operand) -> MirType {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => p.ty.clone(),
        Operand::FnRef(_) => MirType::Fn {
            is_mut: false,
            params: Vec::new(),
            ret: Box::new(MirType::Void),
        },
        Operand::ConstInt(_, k) => MirType::Int(*k),
        Operand::ConstIntLimit { .. } => MirType::Int(denim_mir::IntKind::Int),
        Operand::ConstBool(_) => MirType::Bool,
        Operand::ConstString(_) | Operand::ConstRef(_) => MirType::String,
    }
}

fn bodyless_worst_case_summary(mir: &MirModule, func: &MirFn) -> FnEscapeSummary {
    let mut summary = FnEscapeSummary::empty(func);
    let mut worst = Origin {
        sources: BTreeSet::from([OriginSource::CtxAlloc]),
        max_scope: 0,
        cause: None,
        is_view: false,
        may_own: true,
        min_sink: None,
        lent: false,
    };
    for (k, &pid) in func.params.iter().enumerate() {
        let pty = strip_ptr(&func.locals[pid.0].ty);
        if !owns_nothing(mir, pty) && !mir.is_view_type(pty) {
            worst.sources.insert(OriginSource::Param(k));
        }
    }
    if !owns_nothing(mir, &func.return_type) {
        let mut ret = worst.clone();
        for (k, &pid) in func.params.iter().enumerate() {
            let pty = strip_ptr(&func.locals[pid.0].ty);
            if func.param_modes.get(k) != Some(&ParamMode::Own)
                && needs_slot_borrow(mir, &func.return_type, pty)
            {
                ret.sources.insert(OriginSource::ParamSlot(k));
            }
        }
        ret.is_view =
            mir.is_view_type(&func.return_type) || matches!(func.return_type, MirType::Cap(_));
        ret.may_own = !mir.is_copy_type(&func.return_type);
        summary.ret_origin = ret;
    }
    for (k, &pid) in func.params.iter().enumerate() {
        let pty = strip_ptr(&func.locals[pid.0].ty);
        if !owns_nothing(mir, pty) {
            summary.view_forbidden_params[k] = true;
        }
        if (func.param_modes.get(k) == Some(&ParamMode::Mut) || mir.contains_mut_ptr(pty))
            && !owns_nothing(mir, pty)
        {
            let mut mw = worst.clone();
            for (j, &jpid) in func.params.iter().enumerate() {
                let jty = strip_ptr(&func.locals[jpid.0].ty);
                if j != k
                    && func.param_modes.get(j) != Some(&ParamMode::Own)
                    && needs_slot_borrow(mir, pty, jty)
                {
                    mw.sources.insert(OriginSource::ParamSlot(j));
                }
            }
            summary.mut_write_origins[k] = mw;
            summary.writes_through_params[k] = true;
        }
        if let MirType::Fn { params, .. } = pty {
            summary.fn_invoke_origins[k] = Some(FnInvokeSummary {
                alloc_origin: Origin {
                    sources: BTreeSet::from([OriginSource::CtxAlloc]),
                    max_scope: 0,
                    cause: None,
                    is_view: false,
                    may_own: true,
                    min_sink: None,
                    lent: false,
                },
                arg_origins: vec![worst.clone(); params.len()],
                arg_borrow_origins: vec![worst.clone(); params.len()],
                arg_slot_borrow_origins: vec![worst.clone(); params.len()],
                mut_arg_targets: vec![BTreeSet::new(); params.len()],
                invoke_span: func.span,
            });
        }
    }
    summary.shared_write_origin = worst;
    summary
}

struct CalledFn<'a> {
    target: &'a FnTarget,
    place: Option<&'a Place>,
}

struct SummaryCtx<'a> {
    mir: &'a MirModule,
    func: &'a MirFn,
    fid: FnId,
    summaries: &'a [FnEscapeSummary],
    keeping_fns: &'a KeepingFns,
    info: &'a FlowInfo,
    mut_param_idx: HashMap<MirLocalId, usize>,
    capture_idx: HashMap<MirLocalId, usize>,
}

impl SummaryCtx<'_> {
    fn write_target_for_place(&self, place: &Place) -> Option<WriteTarget> {
        match place.base {
            PlaceBase::Global(_) => Some(WriteTarget::Shared),
            PlaceBase::Local(_) | PlaceBase::Deref(_) => {
                let root = root_local_of_place(place, &self.info.loan_roots)?;
                if let Some(&k) = self.mut_param_idx.get(&root) {
                    Some(WriteTarget::MutParam(k))
                } else {
                    self.capture_idx
                        .get(&root)
                        .copied()
                        .map(WriteTarget::Capture)
                }
            }
        }
    }

    fn mark_view_forbidden(&self, orig: &Origin, out: &mut FnEscapeSummary) {
        for &src in &orig.sources {
            match src {
                OriginSource::Param(k) | OriginSource::ParamSlot(k) | OriginSource::Held(k) => {
                    if let Some(slot) = out.view_forbidden_params.get_mut(k) {
                        *slot = true;
                    }
                }
                OriginSource::ClosureParam(a) => {
                    if let Some(slot) = out.view_forbidden_captures.get_mut(a) {
                        *slot = true;
                    }
                }
                OriginSource::CtxAlloc => {}
            }
        }
    }

    fn record_write(
        &self,
        target: WriteTarget,
        orig: &Origin,
        _span: Span,
        out: &mut FnEscapeSummary,
    ) {
        let exported = strip_local_scope(orig);
        match target {
            WriteTarget::MutParam(k) => {
                join_origin_into(&mut out.mut_write_origins[k], &exported);
            }
            WriteTarget::Capture(a) => {
                join_origin_into(&mut out.capture_write_origins[a], &exported);
            }
            WriteTarget::ThroughParam(k) => {
                join_origin_into(&mut out.mut_write_origins[k], &exported);
                out.writes_through_params[k] = true;
            }
            WriteTarget::ThroughCapture(a) => {
                join_origin_into(&mut out.capture_write_origins[a], &exported);
                out.writes_through_captures[a] = true;
            }
            WriteTarget::Shared => {
                self.mark_view_forbidden(orig, out);
                join_origin_into(&mut out.shared_write_origin, &exported);
            }
            WriteTarget::OwnedSlot => {
                self.mark_view_forbidden(orig, out);
            }
            WriteTarget::CalleeOuter => {}
        }
    }

    fn record_held_write(
        &self,
        place: &Place,
        written: &Origin,
        k: usize,
        out: &mut FnEscapeSummary,
    ) {
        if !written.sources.contains(&OriginSource::Held(k)) {
            return;
        }
        let Some(m) = root_local_of_place(place, &self.info.loan_roots)
            .and_then(|root| self.func.params.iter().position(|&p| p == root))
        else {
            return;
        };
        let held = Origin {
            sources: BTreeSet::from([OriginSource::Held(m)]),
            max_scope: 0,
            cause: None,
            ..written.clone()
        };
        mark_held_through(&held, out);
        self.record_write(WriteTarget::ThroughParam(m), &held, self.func.span, out);
    }

    fn ptr_write_targets(&self, place: &Place) -> Vec<WriteTarget> {
        if !place
            .projections
            .iter()
            .any(|p| matches!(p, Projection::PtrDeref { .. }))
        {
            return Vec::new();
        }
        let base_id = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
            PlaceBase::Global(_) => return Vec::new(),
        };
        let Some(base_orig) = self.info.origins.get(&base_id) else {
            return Vec::new();
        };
        let mut targets = Vec::new();
        for &src in &base_orig.sources {
            match src {
                OriginSource::Param(k) | OriginSource::ParamSlot(k) | OriginSource::Held(k) => {
                    targets.push(WriteTarget::MutParam(k));
                }
                OriginSource::ClosureParam(a) => targets.push(WriteTarget::Capture(a)),
                OriginSource::CtxAlloc => {}
            }
        }
        targets
    }

    fn record_place_write(
        &self,
        place: &Place,
        orig: &Origin,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        if is_owned_slot_place(self.func, place, &self.info.owned_slot_locals) {
            self.mark_view_forbidden(orig, out);
        }
        let ptr_targets = self.ptr_write_targets(place);
        if !ptr_targets.is_empty() {
            for target in ptr_targets {
                self.record_write(target, orig, span, out);
            }
        } else if let Some(target) = self.write_target_for_place(place) {
            self.record_write(target, orig, span, out);
        }
        self.record_raw_write(place, false, orig, span, out);
    }

    fn record_callee_write(
        &self,
        place: &Place,
        through: bool,
        orig: &Origin,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        self.record_place_write(place, orig, span, out);
        if through {
            self.record_raw_write(place, true, orig, span, out);
        }
    }

    fn raw_write_targets(&self, place: &Place, by_callee: bool) -> Vec<WriteTarget> {
        let Some((locals, global)) = self.info.raw_written(self.mir, self.func, place, by_callee)
        else {
            return Vec::new();
        };
        let mut targets = Vec::new();
        if global {
            targets.push(WriteTarget::Shared);
        }
        let param_of = |id| self.func.params.iter().position(|&pid| pid == id);
        let capture_of = |id| {
            self.func
                .closure_captures
                .iter()
                .position(|c| c.local == id)
        };
        for local in locals {
            if self.info.owned_slot_locals.contains(&local)
                || matches!(
                    strip_ptr(&self.func.locals[local.0].ty),
                    MirType::Ref { .. } | MirType::Lock { .. } | MirType::Weak { .. }
                )
            {
                targets.push(WriteTarget::OwnedSlot);
            }
            if let Some(k) = param_of(local) {
                targets.push(WriteTarget::ThroughParam(k));
            } else if let Some(a) = capture_of(local) {
                targets.push(WriteTarget::ThroughCapture(a));
            }
        }
        targets
    }

    fn record_raw_write(
        &self,
        place: &Place,
        by_callee: bool,
        orig: &Origin,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        for target in self.raw_write_targets(place, by_callee) {
            mark_held_through(orig, out);
            self.record_write(target, orig, span, out);
        }
    }

    fn insert_place_write_target(
        &self,
        place: &Place,
        alloc_orig: &Origin,
        out: &mut BTreeSet<WriteTarget>,
    ) {
        out.extend(self.raw_write_targets(place, true));
        let ptr_targets = self.ptr_write_targets(place);
        if !ptr_targets.is_empty() {
            for t in ptr_targets {
                out.insert(t);
            }
            return;
        }
        let mapped = self.write_target_for_place(place);
        if let Some(t) = mapped {
            out.insert(t);
        } else if super::origin::write_dest_depth_with_origins(
            self.func,
            place,
            &self.info.loan_roots,
            &self.info.origins,
        ) < alloc_orig.max_scope
        {
            out.insert(WriteTarget::CalleeOuter);
        }
        if mapped != Some(WriteTarget::Shared)
            && is_owned_slot_place(self.func, place, &self.info.owned_slot_locals)
        {
            out.insert(WriteTarget::OwnedSlot);
        }
    }

    fn apply_direct_call(
        &self,
        callee: FnId,
        args: &[Operand],
        cur_arena: Option<MirLocalId>,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        let Some(cf) = self.mir.functions.get(callee.0) else {
            return;
        };
        let Some(csum) = self.summaries.get(callee.0) else {
            return;
        };
        let arg_origins = call_arg_origins(self.mir, self.func, args, self.info);
        let ctx_alloc = cur_alloc_origin(self.func, cur_arena, span);
        let subst = CallSubst::direct(
            &arg_origins.vals,
            &arg_origins.borrows,
            &arg_origins.slot_borrows,
            &cf.param_modes,
            &ctx_alloc,
        );

        for (k, &forbidden) in csum.view_forbidden_params.iter().enumerate() {
            if forbidden && let Some(ao) = arg_origins.vals.get(k) {
                self.mark_view_forbidden(ao, out);
            }
        }

        for (k, mo) in csum.mut_write_origins.iter().enumerate() {
            if *mo == Origin::empty() {
                continue;
            }
            let written = substitute_write_origin(mo, &subst, k);
            if let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) = args.get(k) {
                let through =
                    csum.writes_through_params[k] || !type_contains_raw_ptr(self.mir, &ap.ty);
                self.record_callee_write(ap, through, &written, span, out);
                if csum.held_through[k] {
                    self.record_held_write(ap, mo, k, out);
                }
            }
        }

        if csum.shared_write_origin != Origin::empty() {
            let shared = substitute_origin(&csum.shared_write_origin, &subst);
            self.record_write(WriteTarget::Shared, &shared, span, out);
        }

        for (k, inv_opt) in csum.fn_invoke_origins.iter().enumerate() {
            let Some(inv) = inv_opt else { continue };
            let Some(cb_arg) = args.get(k) else { continue };
            let sub_inv = substitute_invoke(inv, &subst, |t, alloc_orig, dst| match t {
                WriteTarget::Shared => {
                    dst.insert(WriteTarget::Shared);
                }
                WriteTarget::OwnedSlot => {
                    dst.insert(WriteTarget::OwnedSlot);
                }
                WriteTarget::CalleeOuter => {
                    dst.insert(WriteTarget::CalleeOuter);
                }
                WriteTarget::MutParam(j) => {
                    if let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) =
                        args.get(j)
                    {
                        self.insert_place_write_target(ap, alloc_orig, dst);
                    }
                }
                WriteTarget::ThroughParam(j) => {
                    if let Some(Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap)) =
                        args.get(j)
                    {
                        dst.extend(self.raw_write_targets(ap, true));
                    }
                }
                WriteTarget::Capture(_) | WriteTarget::ThroughCapture(_) => {}
            });
            let mut visited = HashSet::new();
            self.apply_fn_invoke_operand(cb_arg, &sub_inv, None, span, &mut visited, out);
        }
    }

    fn record_call_result(
        &self,
        dest: &Place,
        orig: &Origin,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        if !owns_nothing(self.mir, &dest.ty) {
            self.record_place_write(dest, orig, span, out);
        }
    }

    fn record_direct_call_result(
        &self,
        dest: &Place,
        callee: FnId,
        args: &[Operand],
        cur_arena: Option<MirLocalId>,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        let (Some(cf), Some(csum)) = (
            self.mir.functions.get(callee.0),
            self.summaries.get(callee.0),
        ) else {
            return;
        };
        let arg_origins = call_arg_origins(self.mir, self.func, args, self.info);
        let ctx_alloc = cur_alloc_origin(self.func, cur_arena, span);
        let subst = CallSubst::direct(
            &arg_origins.vals,
            &arg_origins.borrows,
            &arg_origins.slot_borrows,
            &cf.param_modes,
            &ctx_alloc,
        );
        let result = substitute_origin(&csum.ret_origin, &subst);
        self.record_call_result(dest, &result, span, out);
    }

    fn record_indirect_call_result(
        &self,
        call: &IndirectCall<'_>,
        cur_arena: Option<MirLocalId>,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        let Some(dest) = call.dest else { return };
        let arg_origins = call_arg_origins(self.mir, self.func, call.args, self.info);
        let ctx_alloc = cur_alloc_origin(self.func, cur_arena, span);
        let result = indirect_result_origin(
            self.mir,
            self.func,
            self.summaries,
            call,
            &arg_origins,
            &ctx_alloc,
            self.info,
        );
        self.record_call_result(dest, &result, span, out);
    }

    fn apply_indirect_call(
        &self,
        callee: &Operand,
        args: &[Operand],
        arg_modes: &[ParamMode],
        cur_arena: Option<MirLocalId>,
        span: Span,
        out: &mut FnEscapeSummary,
    ) {
        let arg_origins = call_arg_origins(self.mir, self.func, args, self.info);
        let alloc_orig = cur_alloc_origin(self.func, cur_arena, span);
        let mut mut_targets = vec![BTreeSet::new(); args.len()];
        for (places, targets) in mut_arg_places(self.mir, args, arg_modes)
            .iter()
            .zip(&mut mut_targets)
        {
            for place in places {
                self.insert_place_write_target(place, &alloc_orig, targets);
            }
        }
        let inv = FnInvokeSummary {
            alloc_origin: alloc_orig,
            arg_origins: arg_origins.vals,
            arg_borrow_origins: arg_origins.borrows,
            arg_slot_borrow_origins: arg_origins.slot_borrows,
            mut_arg_targets: mut_targets,
            invoke_span: span,
        };
        let mut visited = HashSet::new();
        self.apply_fn_invoke_operand(callee, &inv, Some(args), span, &mut visited, out);
    }

    fn apply_fn_invoke_operand(
        &self,
        cb_op: &Operand,
        inv: &FnInvokeSummary,
        args: Option<&[Operand]>,
        span: Span,
        visited: &mut HashSet<FnId>,
        out: &mut FnEscapeSummary,
    ) {
        let (targets, is_opaque_stored) = extract_fn_targets(cb_op, self.info);
        let callee_place = match cb_op {
            Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
            _ => None,
        };
        let norm_inv = normalize_invoke(inv, self.fid, span);

        for target in &targets {
            match target {
                FnTarget::Param(k) => {
                    if let Some(slot) = out.fn_invoke_origins.get_mut(*k) {
                        join_invoke_opt(slot, &Some(norm_inv.clone()));
                    }
                }
                FnTarget::ClosureParam(a) => {
                    if let Some(slot) = out.capture_fn_invoke_origins.get_mut(*a) {
                        join_invoke_opt(slot, &Some(norm_inv.clone()));
                    }
                }
                FnTarget::DirectFn(fn_id) | FnTarget::Closure(ClosureRefInfo { fn_id, .. }) => {
                    if visited.insert(*fn_id) {
                        let callee = CalledFn {
                            target,
                            place: callee_place,
                        };
                        self.apply_concrete_fn_invoke(callee, inv, args, span, visited, out);
                        visited.remove(fn_id);
                    }
                }
            }
        }

        if is_opaque_stored || targets.is_empty() {
            let may_keep = self.keeping_fns.may_call(self.func, cb_op);
            self.apply_unknown_fn_invoke(inv, may_keep, span, out, |ty| {
                closure_env_borrow(self.mir, self.func, cb_op, ty, self.info)
            });
        }
    }

    fn apply_unknown_fn_invoke(
        &self,
        inv: &FnInvokeSummary,
        may_keep: bool,
        span: Span,
        out: &mut FnEscapeSummary,
        callee: impl Fn(&MirType) -> Origin,
    ) {
        let mut worst_owned = inv.alloc_origin.clone();
        for ao in &inv.arg_origins {
            self.mark_view_forbidden(ao, out);
            if !ao.is_view {
                worst_owned = worst_owned.join(ao);
            }
        }
        let mut worst_slot = worst_owned.clone();
        for asb in &inv.arg_slot_borrow_origins {
            worst_slot = worst_slot.join(asb);
        }
        if may_keep {
            self.record_write(WriteTarget::Shared, &worst_owned, span, out);
        }
        for &t in inv.mut_arg_targets.iter().flatten() {
            match self.write_target_ty(t) {
                Some(ty) if self.mir.ty_may_borrow(ty) => {
                    self.record_write(t, &worst_slot.join(&callee(ty)), span, out);
                }
                _ => self.record_write(t, &worst_owned, span, out),
            }
        }
    }

    fn write_target_ty(&self, target: WriteTarget) -> Option<&MirType> {
        match target {
            WriteTarget::MutParam(k) | WriteTarget::ThroughParam(k) => self
                .func
                .params
                .get(k)
                .map(|&pid| strip_ptr(&self.func.locals[pid.0].ty)),
            WriteTarget::Capture(a) | WriteTarget::ThroughCapture(a) => {
                self.func.closure_captures.get(a).map(|c| strip_ptr(&c.ty))
            }
            WriteTarget::Shared | WriteTarget::OwnedSlot | WriteTarget::CalleeOuter => None,
        }
    }

    fn apply_concrete_fn_invoke(
        &self,
        callee: CalledFn<'_>,
        inv: &FnInvokeSummary,
        args: Option<&[Operand]>,
        span: Span,
        visited: &mut HashSet<FnId>,
        out: &mut FnEscapeSummary,
    ) {
        let (cid, cr) = match callee.target {
            FnTarget::DirectFn(cid) => (*cid, None),
            FnTarget::Closure(cr) => (cr.fn_id, Some(cr)),
            FnTarget::Param(_) | FnTarget::ClosureParam(_) => return,
        };
        let callee_place = cr.and(callee.place);
        let Some(cf) = self.mir.functions.get(cid.0) else {
            return;
        };
        let Some(csum) = self.summaries.get(cid.0) else {
            return;
        };
        let (cap_vals, cap_borrows) = match cr {
            Some(c) => closure_capture_origins(self.mir, self.func, c, callee_place, self.info),
            None => (Vec::new(), Vec::new()),
        };
        let subst = CallSubst {
            arg_vals: &inv.arg_origins,
            arg_borrows: &inv.arg_borrow_origins,
            arg_slot_borrows: &inv.arg_slot_borrow_origins,
            param_modes: &cf.param_modes,
            cap_vals: &cap_vals,
            cap_borrows: &cap_borrows,
            ctx_alloc: &inv.alloc_origin,
        };

        for (k, &forbidden) in csum.view_forbidden_params.iter().enumerate() {
            if forbidden && let Some(ao) = inv.arg_origins.get(k) {
                self.mark_view_forbidden(ao, out);
            }
        }

        if let Some(c) = cr {
            for (a, &forbidden) in csum.view_forbidden_captures.iter().enumerate() {
                if forbidden && let Some(co) = cap_vals.get(a) {
                    self.mark_view_forbidden(co, out);
                }
            }
            for (a, co) in csum.capture_write_origins.iter().enumerate() {
                if *co == Origin::empty() {
                    continue;
                }
                let written = substitute_origin(co, &subst);
                let through = csum.writes_through_captures[a];
                let place = if c.is_own {
                    callee_place
                } else {
                    c.capture_places.get(a)
                };
                if let Some(p) = place {
                    let through = through || !type_contains_raw_ptr(self.mir, &p.ty);
                    self.record_callee_write(p, through, &written, span, out);
                }
            }
            for (a, cap_inv_opt) in csum.capture_fn_invoke_origins.iter().enumerate() {
                let Some(cap_inv) = cap_inv_opt else { continue };
                let Some(cap_place) = c.capture_places.get(a) else {
                    continue;
                };
                let sub = self.substitute_nested_invoke(cap_inv, &subst, inv, cr, callee_place);
                let cap_op = Operand::Copy(cap_place.clone());
                self.apply_fn_invoke_operand(&cap_op, &sub, None, span, visited, out);
            }
        }

        for (k, param_inv) in csum.fn_invoke_origins.iter().enumerate() {
            let Some(param_inv) = param_inv else { continue };
            let sub = self.substitute_nested_invoke(param_inv, &subst, inv, cr, callee_place);
            if let Some(args) = args {
                if let Some(callback) = args.get(k) {
                    self.apply_fn_invoke_operand(callback, &sub, None, span, visited, out);
                }
            } else {
                let callback = passed_callback_origin(&inv.arg_origins, &inv.arg_borrow_origins, k);
                self.apply_unknown_fn_invoke(&sub, true, span, out, |_| callback.clone());
            }
        }

        for (m, mo) in csum.mut_write_origins.iter().enumerate() {
            if *mo == Origin::empty() {
                continue;
            }
            let written = substitute_origin(mo, &subst);
            if let Some(tset) = inv.mut_arg_targets.get(m) {
                let through = csum.writes_through_params[m]
                    || cf
                        .params
                        .get(m)
                        .is_some_and(|p| !type_contains_raw_ptr(self.mir, &cf.locals[p.0].ty));
                for &t in tset {
                    let pointee = matches!(
                        t,
                        WriteTarget::ThroughParam(_) | WriteTarget::ThroughCapture(_)
                    );
                    if through || !pointee {
                        self.record_write(t, &written, span, out);
                    }
                }
            }
        }

        if csum.shared_write_origin != Origin::empty() {
            let shared = substitute_origin(&csum.shared_write_origin, &subst);
            self.record_write(WriteTarget::Shared, &shared, span, out);
        }
    }
}

impl SummaryCtx<'_> {
    fn substitute_nested_invoke(
        &self,
        nested: &FnInvokeSummary,
        subst: &CallSubst<'_>,
        inv: &FnInvokeSummary,
        closure: Option<&ClosureRefInfo>,
        callee_place: Option<&Place>,
    ) -> FnInvokeSummary {
        substitute_invoke(nested, subst, |t, alloc_orig, dst| match t {
            WriteTarget::Shared | WriteTarget::OwnedSlot | WriteTarget::CalleeOuter => {
                dst.insert(t);
            }
            WriteTarget::MutParam(j) | WriteTarget::ThroughParam(j) => {
                if let Some(caller_targets) = inv.mut_arg_targets.get(j) {
                    dst.extend(caller_targets.iter().copied());
                }
            }
            WriteTarget::ThroughCapture(b) => {
                if let Some(p) = closure.and_then(|c| c.capture_places.get(b)) {
                    dst.extend(self.raw_write_targets(p, true));
                }
            }
            WriteTarget::Capture(b) => {
                let place = closure.and_then(|c| {
                    if c.is_own {
                        callee_place
                    } else {
                        c.capture_places.get(b)
                    }
                });
                if let Some(p) = place {
                    self.insert_place_write_target(p, alloc_orig, dst);
                }
            }
        })
    }
}

fn normalize_invoke(inv: &FnInvokeSummary, callee_id: FnId, span: Span) -> FnInvokeSummary {
    FnInvokeSummary {
        alloc_origin: normalize_for_summary(&inv.alloc_origin, callee_id, span),
        arg_origins: inv
            .arg_origins
            .iter()
            .map(|o| normalize_for_summary(o, callee_id, span))
            .collect(),
        arg_borrow_origins: inv
            .arg_borrow_origins
            .iter()
            .map(|o| normalize_for_summary(o, callee_id, span))
            .collect(),
        arg_slot_borrow_origins: inv
            .arg_slot_borrow_origins
            .iter()
            .map(|o| normalize_for_summary(o, callee_id, span))
            .collect(),
        mut_arg_targets: inv.mut_arg_targets.clone(),
        invoke_span: if inv.invoke_span.end > inv.invoke_span.start {
            inv.invoke_span
        } else {
            span
        },
    }
}

pub(super) fn substitute_invoke(
    inv: &FnInvokeSummary,
    subst: &CallSubst<'_>,
    mut map_target: impl FnMut(WriteTarget, &Origin, &mut BTreeSet<WriteTarget>),
) -> FnInvokeSummary {
    let alloc_origin = substitute_origin(&inv.alloc_origin, subst);
    let arg_origins = inv
        .arg_origins
        .iter()
        .map(|o| substitute_origin(o, subst))
        .collect();
    let arg_borrow_origins = inv
        .arg_borrow_origins
        .iter()
        .map(|o| substitute_origin(o, subst))
        .collect();
    let arg_slot_borrow_origins = inv
        .arg_slot_borrow_origins
        .iter()
        .map(|o| substitute_origin(o, subst))
        .collect();
    let mut_arg_targets = inv
        .mut_arg_targets
        .iter()
        .map(|tset| {
            let mut out = BTreeSet::new();
            for &t in tset {
                map_target(t, &alloc_origin, &mut out);
            }
            out
        })
        .collect();
    FnInvokeSummary {
        alloc_origin,
        arg_origins,
        arg_borrow_origins,
        arg_slot_borrow_origins,
        mut_arg_targets,
        invoke_span: inv.invoke_span,
    }
}

fn summarize_fn(
    mir: &MirModule,
    fid: usize,
    summaries: &[FnEscapeSummary],
    keeping_fns: &KeepingFns,
) -> FnEscapeSummary {
    let func = &mir.functions[fid];
    if func.is_global_init {
        return FnEscapeSummary::empty(func);
    }
    if func.blocks.is_empty() {
        if mir.c_bindings.externs.iter().any(|e| e.fn_id == FnId(fid)) {
            return FnEscapeSummary::empty(func);
        }
        return bodyless_worst_case_summary(mir, func);
    }

    let info = propagate_origins(mir, func, summaries);
    let mut_param_idx: HashMap<MirLocalId, usize> = func
        .params
        .iter()
        .enumerate()
        .filter(|&(i, _)| func.param_modes.get(i) == Some(&ParamMode::Mut))
        .map(|(i, &id)| (id, i))
        .collect();
    let capture_idx: HashMap<MirLocalId, usize> = func
        .closure_captures
        .iter()
        .enumerate()
        .filter(|(_, c)| c.mutable)
        .map(|(i, c)| (c.local, i))
        .collect();

    let ctx = SummaryCtx {
        mir,
        func,
        fid: FnId(fid),
        summaries,
        keeping_fns,
        info: &info,
        mut_param_idx,
        capture_idx,
    };
    let mut out = FnEscapeSummary::empty(func);

    for bb in &func.blocks {
        let mut cur_arena = bb.alloc_holder;
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::ContextPush {
                    kind: CapKind::Alloc,
                    holder,
                    ..
                } => cur_arena = *holder,
                MirStmt::ContextPop {
                    kind: CapKind::Alloc,
                    prev_holder,
                    ..
                } => cur_arena = *prev_holder,
                _ => summarize_stmt(&ctx, stmt, cur_arena, &mut out),
            }
        }
        if let Terminator::Return(Some(ret_op)) = &bb.terminator {
            let ret_orig = operand_origin(mir, func, ret_op, &info);
            let mut exported = strip_local_scope(&ret_orig);
            if ret_orig.max_scope > 0 && matches!(ret_orig.cause, Some(ScopeCause::Borrow { .. })) {
                exported.sources.retain(|src| {
                    !matches!(
                        src,
                        OriginSource::Param(p) | OriginSource::ParamSlot(p) | OriginSource::Held(p)
                            if func.param_modes.get(*p) == Some(&ParamMode::Own)
                    )
                });
            }
            join_origin_into(&mut out.ret_origin, &exported);
        }
    }
    let _ = is_fn_type;
    out
}

impl SummaryCtx<'_> {
    fn apply_assign_rvalue_effects(&self, rvalue: &Rvalue, span: Span, out: &mut FnEscapeSummary) {
        match rvalue {
            Rvalue::ListTryPush {
                place: lp, value, ..
            }
            | Rvalue::ListTryInsert {
                place: lp, value, ..
            }
            | Rvalue::Replace {
                place: lp, value, ..
            } => {
                let vo = operand_origin(self.mir, self.func, value, self.info);
                self.record_place_write(lp, &vo, span, out);
            }
            Rvalue::RefNew { value, .. }
            | Rvalue::RefTryNew { value, .. }
            | Rvalue::LockNew { value, .. }
            | Rvalue::LockReplace { value, .. } => {
                let vo = operand_origin(self.mir, self.func, value, self.info);
                self.mark_view_forbidden(&vo, out);
                if matches!(rvalue, Rvalue::LockNew { .. } | Rvalue::LockReplace { .. }) {
                    self.record_write(WriteTarget::Shared, &vo, span, out);
                }
            }
            Rvalue::WeakNew { place: wp, .. } => {
                let po = place_origin(self.mir, wp, self.info);
                self.mark_view_forbidden(&po, out);
            }
            Rvalue::MakeClosure {
                is_own: true,
                captures,
                ..
            } => {
                for c in captures {
                    let po = place_origin(self.mir, &c.outer_place, self.info);
                    let oo = operand_origin(self.mir, self.func, &c.operand, self.info);
                    self.mark_view_forbidden(&po, out);
                    self.mark_view_forbidden(&oo, out);
                }
            }
            _ => {}
        }
    }
}

fn summarize_stmt(
    ctx: &SummaryCtx<'_>,
    stmt: &MirStmt,
    cur_arena: Option<MirLocalId>,
    out: &mut FnEscapeSummary,
) {
    match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            span,
            ..
        } => {
            let rv_site = RvalueSite {
                mir: ctx.mir,
                summaries: ctx.summaries,
                func: ctx.func,
                info: ctx.info,
                cur_arena,
                stmt_span: *span,
            };
            let rv_orig = rvalue_origin(&rv_site, rvalue, &place.ty);
            ctx.record_place_write(place, &rv_orig, *span, out);
            let shared = clone_shared_write_origin(&rv_site, rvalue);
            if shared != Origin::empty() {
                ctx.record_write(WriteTarget::Shared, &shared, *span, out);
            }
            ctx.apply_assign_rvalue_effects(rvalue, *span, out);
        }
        MirStmt::ListPush {
            place, value, span, ..
        }
        | MirStmt::ListInsert {
            place, value, span, ..
        } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
            ctx.record_place_write(place, &vo, *span, out);
        }
        MirStmt::RawWrite {
            ptr, value, span, ..
        } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
            if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = ptr {
                ctx.record_raw_write(p, true, &vo, *span, out);
            }
        }
        MirStmt::LockSet { value, span, .. } => {
            let vo = operand_origin(ctx.mir, ctx.func, value, ctx.info);
            ctx.record_write(WriteTarget::Shared, &vo, *span, out);
        }
        MirStmt::Call {
            dest,
            callee,
            args,
            span,
            ..
        } => {
            if let Some(dest) = dest {
                ctx.record_direct_call_result(dest, *callee, args, cur_arena, *span, out);
            }
            ctx.apply_direct_call(*callee, args, cur_arena, *span, out);
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_modes,
            span,
            ..
        } => {
            let call = IndirectCall {
                dest: dest.as_ref(),
                callee,
                args,
                arg_modes,
            };
            ctx.record_indirect_call_result(&call, cur_arena, *span, out);
            ctx.apply_indirect_call(callee, args, arg_modes, cur_arena, *span, out);
        }
        MirStmt::ConceptCall {
            dest,
            args,
            arg_modes,
            span,
            ..
        } => {
            let arg_origins = call_arg_origins(ctx.mir, ctx.func, args, ctx.info);
            let ctx_alloc = cur_alloc_origin(ctx.func, cur_arena, *span);
            let worst =
                opaque_stored_worst_case(ctx.mir, &arg_origins.vals, &arg_origins.tys, &ctx_alloc);
            if let Some(dest) = dest {
                let result =
                    concept_result_origin(ctx.mir, &dest.ty, &arg_origins, arg_modes, &worst);
                ctx.record_call_result(dest, &result, *span, out);
            }
            for (i, (arg, &mode)) in args.iter().zip(arg_modes).enumerate() {
                if mode == ParamMode::Mut
                    && let Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap) = arg
                    && !owns_nothing(ctx.mir, &ap.ty)
                {
                    let mut mw = worst.clone();
                    for (j, ((ab, (asb, aty)), &amode)) in arg_origins
                        .borrows
                        .iter()
                        .zip(arg_origins.slot_borrows.iter().zip(&arg_origins.tys))
                        .zip(arg_modes)
                        .enumerate()
                    {
                        if j != i && amode != ParamMode::Own {
                            mw = mw.join(ab);
                            if needs_slot_borrow(ctx.mir, &ap.ty, aty) {
                                mw = mw.join(asb);
                            }
                        }
                    }
                    ctx.record_callee_write(ap, true, &mw, *span, out);
                } else if let Operand::AddrOf(ap) | Operand::Copy(ap) | Operand::Move(ap) = arg
                    && let Some(stored) = concept_raw_write_origin(
                        ctx.mir,
                        ctx.func,
                        ctx.info,
                        (args, i),
                        &arg_origins,
                        arg_modes,
                        &ctx_alloc,
                    )
                {
                    ctx.record_raw_write(ap, true, &stored, *span, out);
                }
            }
        }
        _ => {}
    }
}
