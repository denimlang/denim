//! Materialization of inferred requirements for private functions.
//!
//! Turns qualifying `ParamNeed`s into the same `EntryAssume` (callee entry) and
//! `CallerReq` (direct call sites) checks that written top `assert`s use, and
//! synthesizes entry-checking wrappers for functions reached via `Operand::FnRef`.

use std::collections::BTreeMap;

use denim_mir::{
    AssertOrigin, BasicBlock, BinaryOp, BlockId, CheckFact, CheckKind, LenContainer, MirFn,
    MirLocal, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand, ParamMode, Place,
    PlaceBase, Projection, Rvalue, Terminator,
};
use denim_sema::{FnId, IntKind, Span};

use crate::domain::SymLeaf;
use crate::summary::{InferredNeed, ParamNeed, SumSym};

/// Maximum rounds of requirement inference within one SCC before stopping.
pub(crate) const MAX_INFER_ROUNDS: usize = 4;

/// Returns `true` if `func` is a private function eligible for requirement inference.
pub(crate) fn fn_can_infer_reqs(func: &MirFn, entry_fn: Option<FnId>) -> bool {
    !func.vis_pub
        && !func.blocks.is_empty()
        && !func.is_test
        && !func.is_closure
        && !func.is_global_init
        && (func.rule_check_struct.is_some()
            || (!func.is_generic_template && func.instantiated_from.is_none()))
        && !func.name.starts_with("__req_wrap_")
        && Some(func.id) != entry_fn
}

fn is_template_struct_rule_fn(func: &MirFn) -> bool {
    func.is_generic_template && func.rule_check_struct.is_some()
}

fn template_rule_target_ids(callee: &MirFn, functions: &[MirFn]) -> Vec<FnId> {
    let mut targets = vec![callee.id];
    if is_template_struct_rule_fn(callee) {
        for f in functions {
            if f.instantiated_from
                .as_ref()
                .is_some_and(|i| i.template_fn == callee.id)
            {
                targets.push(f.id);
            }
        }
    }
    targets
}

/// Filters `needs` down to the leading prefix of checks whose needs can all be validly
/// materialized in `callee` and at every direct call site to `callee` across `functions`.
/// If any need of a check cannot be materialized, that check stays in `callee` and blocks
/// every later check (no partial moves).
pub(crate) fn filter_materializable_needs(
    mir: &MirModule,
    callee_idx: usize,
    functions: &[MirFn],
    needs: &[InferredNeed],
) -> Vec<InferredNeed> {
    let callee = &functions[callee_idx];
    let callee_id = callee.id;
    let is_tpl_rule = is_template_struct_rule_fn(callee);
    let target_ids = template_rule_target_ids(callee, functions);
    if !has_any_caller(&target_ids, functions, is_tpl_rule) && !any_fn_ref_to(functions, callee_id)
    {
        return Vec::new();
    }
    let mut valid = Vec::new();
    let mut i = 0;
    while i < needs.len() {
        let origin = (
            needs[i].span,
            needs[i].line,
            needs[i].rule_span,
            needs[i].origin_callee,
        );
        let mut end = i + 1;
        while end < needs.len()
            && (
                needs[end].span,
                needs[end].line,
                needs[end].rule_span,
                needs[end].origin_callee,
            ) == origin
        {
            end += 1;
        }
        let all_ok = needs[i..end].iter().all(|item| {
            need_valid_for_callee(mir, callee, &item.need)
                && target_ids
                    .iter()
                    .skip(1)
                    .all(|tid| need_valid_for_callee(mir, &functions[tid.0], &item.need))
                && all_call_sites_resolvable(mir, &target_ids, functions, is_tpl_rule, &item.need)
        });
        if !all_ok {
            break;
        }
        valid.extend_from_slice(&needs[i..end]);
        i = end;
    }
    valid
}

fn has_any_caller(target_ids: &[FnId], functions: &[MirFn], include_templates: bool) -> bool {
    functions.iter().any(|func| {
        !func.blocks.is_empty()
            && (include_templates || !func.is_generic_template)
            && func.blocks.iter().any(|bb| {
                bb.stmts.iter().any(
                    |s| matches!(s, MirStmt::Call { callee, .. } if target_ids.contains(callee)),
                )
            })
    })
}

/// Materializes `needs` into `functions[callee_idx]` (as `EntryAssume` at `bb0` entry)
/// and at every direct `MirStmt::Call` to `callee_idx` across `functions` (as `CallerReq`).
pub(crate) fn apply_inferred_needs(
    mir: &MirModule,
    callee_idx: usize,
    needs: &[InferredNeed],
    functions: &mut [MirFn],
) {
    if needs.is_empty() {
        return;
    }
    if is_template_struct_rule_fn(&functions[callee_idx]) {
        let tpl_id = functions[callee_idx].id;
        let copy_indices: Vec<usize> = functions
            .iter()
            .enumerate()
            .filter_map(|(i, f)| {
                f.instantiated_from
                    .as_ref()
                    .is_some_and(|inst| inst.template_fn == tpl_id)
                    .then_some(i)
            })
            .collect();
        apply_inferred_needs_to_one(mir, callee_idx, needs, functions, true);
        for copy_idx in copy_indices {
            apply_inferred_needs_to_one(mir, copy_idx, needs, functions, false);
        }
        return;
    }
    apply_inferred_needs_to_one(mir, callee_idx, needs, functions, false);
}

fn apply_inferred_needs_to_one(
    mir: &MirModule,
    callee_idx: usize,
    needs: &[InferredNeed],
    functions: &mut [MirFn],
    template_callers_only: bool,
) {
    let callee_id = functions[callee_idx].id;
    let callee_name = functions[callee_idx].name.clone();
    let callee_span = functions[callee_idx].span;
    let callee_decl_line = functions[callee_idx].decl_line;
    let callee_rule_struct = functions[callee_idx].rule_check_struct;
    let callee_rule_elem_ty = functions[callee_idx]
        .rule_check_elem
        .as_ref()
        .and_then(|_| {
            let p0 = *functions[callee_idx].params.first()?;
            Some(functions[callee_idx].locals[p0.0].ty.clone())
        });

    // 1. Insert `EntryAssume` checks at the start of `callee`'s entry block (`bb0`).
    {
        let callee = &mut functions[callee_idx];
        let mut entry_stmts = Vec::new();
        for item in needs {
            let Some((stmts, cond)) =
                emit_need_in_callee(mir, callee, &item.need, callee_span, callee_decl_line)
            else {
                continue;
            };
            entry_stmts.extend(stmts);
            entry_stmts.push(MirStmt::Check {
                kind: CheckKind::Assert,
                span: callee_span,
                line: callee_decl_line,
                fact: Box::new(CheckFact::Assert {
                    cond,
                    message: Vec::new(),
                    is_test: false,
                    walks_list: false,
                    origin: AssertOrigin::EntryAssume,
                }),
                proved: false,
                certified: false,
                check_id: 0,
                template_check_idx: None,
            });
        }
        if !entry_stmts.is_empty() && !callee.blocks.is_empty() {
            let old = std::mem::take(&mut callee.blocks[0].stmts);
            entry_stmts.extend(old);
            callee.blocks[0].stmts = entry_stmts;
        }
    }

    let origin_meta: Vec<Option<(FnId, String, Span)>> = needs
        .iter()
        .map(|item| {
            item.origin_callee
                .and_then(|orig| functions.get(orig.0))
                .map(|f| (f.id, f.name.clone(), f.span))
        })
        .collect();

    // 2. Insert `CallerReq` checks right before every direct call to `callee_id`.
    for caller in functions.iter_mut() {
        if caller.blocks.is_empty() || caller.is_generic_template != template_callers_only {
            continue;
        }
        insert_caller_reqs_in_fn(
            mir,
            caller,
            callee_id,
            &callee_name,
            callee_span,
            callee_rule_struct,
            callee_rule_elem_ty.as_ref(),
            needs,
            &origin_meta,
        );
    }
}

/// Synthesizes `__req_wrap_<id>` wrappers for private functions with inferred requirements
/// that are referenced via `Operand::FnRef`, rewriting those `FnRef`s to the wrapper.
pub(crate) fn wrap_inferred_fn_refs(
    mir: &MirModule,
    functions: &mut Vec<MirFn>,
    inferred_by_fn: &BTreeMap<usize, Vec<InferredNeed>>,
) {
    let mut targets: Vec<usize> = Vec::new();
    for (&callee_idx, needs) in inferred_by_fn {
        if needs.is_empty() {
            continue;
        }
        let callee_id = functions[callee_idx].id;
        let wrap_name = format!("__req_wrap_{}", callee_id.0);
        if functions.iter().any(|f| f.name == wrap_name) {
            // Existing wrapper from written top asserts already received `CallerReq` checks.
            continue;
        }
        if any_fn_ref_to(functions, callee_id) {
            targets.push(callee_idx);
        }
    }

    for callee_idx in targets {
        let Some(needs) = inferred_by_fn.get(&callee_idx) else {
            continue;
        };
        let callee_id = functions[callee_idx].id;
        let wrap_id = FnId(functions.len());
        let wrapper = build_req_wrapper(mir, &functions[callee_idx], wrap_id, needs);
        rewrite_fn_refs(functions, callee_id, wrap_id);
        functions.push(wrapper);
    }
}

pub(crate) fn need_valid_for_callee(mir: &MirModule, callee: &MirFn, need: &ParamNeed) -> bool {
    match need {
        ParamNeed::LowerBound { sym, min } => {
            let Some(ik) = sum_sym_int_kind(mir, callee, sym) else {
                return false;
            };
            *min > ik.min_value_for(callee.int_width) && *min <= ik.max_value_for(callee.int_width)
        }
        ParamNeed::UpperBound { sym, max } => {
            let Some(ik) = sum_sym_int_kind(mir, callee, sym) else {
                return false;
            };
            *max >= ik.min_value_for(callee.int_width) && *max < ik.max_value_for(callee.int_width)
        }
        ParamNeed::NonZero { sym } => sum_sym_int_kind(mir, callee, sym).is_some(),
        ParamNeed::Diff { lhs, rhs, bound } => {
            let (Some(lk), Some(rk)) = (
                sum_sym_int_kind(mir, callee, lhs),
                sum_sym_int_kind(mir, callee, rhs),
            ) else {
                return false;
            };
            let Some(ck) = common_int_kind(lk, rk) else {
                return false;
            };
            let abs_b = bound.unsigned_abs();
            abs_b <= ck.max_value_for(callee.int_width).unsigned_abs()
        }
    }
}

fn field_chain_ty<'a>(
    mir: &'a MirModule,
    base_ty: &'a MirType,
    fields: &[usize],
) -> Option<&'a MirType> {
    let mut cur = base_ty;
    for &fidx in fields {
        let MirType::Struct(sid) = cur else {
            return None;
        };
        cur = &mir.structs.get(sid.0)?.fields.get(fidx)?.ty;
    }
    Some(cur)
}

fn project_place_fields(
    mir: &MirModule,
    base: Place,
    fields: &[usize],
) -> Option<(Place, Vec<String>)> {
    let mut place = base;
    let mut names = Vec::with_capacity(fields.len());
    for &fidx in fields {
        let MirType::Struct(sid) = place.ty else {
            return None;
        };
        let fdef = mir.structs.get(sid.0)?.fields.get(fidx)?;
        place.projections.push(Projection::Field {
            struct_id: sid,
            field_idx: fidx,
            field_ty: fdef.ty.clone(),
        });
        place.ty = fdef.ty.clone();
        names.push(fdef.name.clone());
    }
    Some((place, names))
}

fn sum_sym_int_kind(mir: &MirModule, callee: &MirFn, sym: &SumSym) -> Option<IntKind> {
    match sym {
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Value,
        } => {
            let &pid = callee.params.get(*param_idx)?;
            if callee.param_modes.get(*param_idx) == Some(&ParamMode::Mut) {
                return None;
            }
            match field_chain_ty(mir, &callee.locals[pid.0].ty, fields)? {
                MirType::Int(ik) => Some(*ik),
                _ => None,
            }
        }
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Len,
        } => {
            let &pid = callee.params.get(*param_idx)?;
            if callee.param_modes.get(*param_idx) == Some(&ParamMode::Mut) {
                return None;
            }
            let ty = field_chain_ty(mir, &callee.locals[pid.0].ty, fields)?;
            len_container_of(ty).map(|_| IntKind::Int)
        }
        _ => None,
    }
}

fn common_int_kind(a: IntKind, b: IntKind) -> Option<IntKind> {
    if a == b {
        return Some(a);
    }
    if can_widen_to_int(a) && can_widen_to_int(b) {
        return Some(IntKind::Int);
    }
    None
}

fn can_widen_to_int(ik: IntKind) -> bool {
    matches!(
        ik,
        IntKind::Int
            | IntKind::I8
            | IntKind::I16
            | IntKind::I32
            | IntKind::I64
            | IntKind::U8
            | IntKind::U16
            | IntKind::U32
    )
}

fn len_container_of(ty: &MirType) -> Option<LenContainer> {
    match ty {
        MirType::View { .. } => Some(LenContainer::View),
        MirType::List { .. } => Some(LenContainer::List),
        MirType::String => Some(LenContainer::String),
        MirType::Array { len, .. } => Some(LenContainer::FixedArray(*len)),
        _ => None,
    }
}

fn all_call_sites_resolvable(
    mir: &MirModule,
    target_ids: &[FnId],
    functions: &[MirFn],
    include_templates: bool,
    need: &ParamNeed,
) -> bool {
    for func in functions {
        if func.blocks.is_empty() || (!include_templates && func.is_generic_template) {
            continue;
        }
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Call { callee, args, .. } = stmt
                    && target_ids.contains(callee)
                    && !need_syms_resolvable_in_args(mir, args, need)
                {
                    return false;
                }
            }
        }
    }
    true
}

fn need_syms_resolvable_in_args(mir: &MirModule, args: &[Operand], need: &ParamNeed) -> bool {
    let check_sym = |sym: &SumSym| match sym {
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Value,
        } => args.get(*param_idx).is_some_and(|op| {
            if fields.is_empty() {
                operand_int_kind(op).is_some()
            } else if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
                matches!(field_chain_ty(mir, &p.ty, fields), Some(MirType::Int(_)))
            } else {
                false
            }
        }),
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Len,
        } => args.get(*param_idx).is_some_and(|op| {
            if fields.is_empty() {
                operand_has_len(op)
            } else if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
                field_chain_ty(mir, &p.ty, fields).is_some_and(|t| len_container_of(t).is_some())
            } else {
                false
            }
        }),
        _ => false,
    };
    match need {
        ParamNeed::LowerBound { sym, .. }
        | ParamNeed::UpperBound { sym, .. }
        | ParamNeed::NonZero { sym } => check_sym(sym),
        ParamNeed::Diff { lhs, rhs, .. } => check_sym(lhs) && check_sym(rhs),
    }
}

fn operand_int_kind(op: &Operand) -> Option<IntKind> {
    match op {
        Operand::ConstInt(_, ik) => Some(*ik),
        Operand::Copy(p) | Operand::Move(p) => match p.ty {
            MirType::Int(ik) => Some(ik),
            _ => None,
        },
        _ => None,
    }
}

fn operand_has_len(op: &Operand) -> bool {
    match op {
        Operand::ConstString(_) => true,
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            len_container_of(&p.ty).is_some()
        }
        _ => false,
    }
}

fn alloc_temp(func: &mut MirFn, ty: MirType, span: Span, line: u32) -> MirLocalId {
    let id = MirLocalId(func.locals.len());
    func.locals.push(MirLocal {
        id,
        name: format!("_t{}", id.0),
        ty,
        is_param: false,
        is_temp: true,
        is_mut: false,
        mode: ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth: 0,
        source_expr: None,
        elem_rule: None,
        decl_span: span,
        decl_line: line,
    });
    id
}

fn resolve_callee_sym(
    mir: &MirModule,
    func: &mut MirFn,
    sym: &SumSym,
    span: Span,
    line: u32,
    stmts: &mut Vec<MirStmt>,
) -> Option<(Operand, IntKind)> {
    match sym {
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Value,
        } => {
            let pid = *func.params.get(*param_idx)?;
            let ty = func.locals[pid.0].ty.clone();
            let (place, _) = project_place_fields(mir, Place::local(pid, ty), fields)?;
            let MirType::Int(ik) = place.ty else {
                return None;
            };
            Some((Operand::Copy(place), ik))
        }
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Len,
        } => {
            let pid = *func.params.get(*param_idx)?;
            let ty = func.locals[pid.0].ty.clone();
            let (place, _) = project_place_fields(mir, Place::local(pid, ty), fields)?;
            let kind = len_container_of(&place.ty)?;
            if let LenContainer::FixedArray(n) = kind {
                return Some((Operand::ConstInt(n as i128, IntKind::Int), IntKind::Int));
            }
            let tmp = alloc_temp(func, MirType::Int(IntKind::Int), span, line);
            let dst = Place::local(tmp, MirType::Int(IntKind::Int));
            stmts.push(MirStmt::Assign {
                place: dst.clone(),
                rvalue: Box::new(Rvalue::Len {
                    place,
                    container: kind,
                }),
                span,
                line,
            });
            Some((Operand::Copy(dst), IntKind::Int))
        }
        _ => None,
    }
}

fn resolve_caller_sym(
    mir: &MirModule,
    caller: &mut MirFn,
    args: &[Operand],
    sym: &SumSym,
    span: Span,
    line: u32,
    stmts: &mut Vec<MirStmt>,
) -> Option<(Operand, IntKind, String)> {
    match sym {
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Value,
        } => {
            let arg = args.get(*param_idx)?;
            if fields.is_empty() {
                let ik = operand_int_kind(arg)?;
                let label = format_operand_label(caller, arg);
                let op = match arg {
                    Operand::Move(p) => Operand::Copy(p.clone()),
                    other => other.clone(),
                };
                return Some((op, ik, label));
            }
            let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = arg else {
                return None;
            };
            let base_label = format_operand_label(caller, arg);
            let (place, names) = project_place_fields(mir, p.clone(), fields)?;
            let MirType::Int(ik) = place.ty else {
                return None;
            };
            Some((
                Operand::Copy(place),
                ik,
                format!("{base_label}.{}", names.join(".")),
            ))
        }
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf: SymLeaf::Len,
        } => {
            let arg = args.get(*param_idx)?;
            let base_label = format_operand_label(caller, arg);
            if fields.is_empty()
                && let Operand::ConstString(s) = arg
            {
                return Some((
                    Operand::ConstInt(s.len() as i128, IntKind::Int),
                    IntKind::Int,
                    format!("{base_label}.len"),
                ));
            }
            let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = arg else {
                return None;
            };
            let (place, names) = project_place_fields(mir, p.clone(), fields)?;
            let label = if names.is_empty() {
                format!("{base_label}.len")
            } else {
                format!("{base_label}.{}.len", names.join("."))
            };
            let kind = len_container_of(&place.ty)?;
            if let LenContainer::FixedArray(n) = kind {
                return Some((
                    Operand::ConstInt(n as i128, IntKind::Int),
                    IntKind::Int,
                    label,
                ));
            }
            let tmp = alloc_temp(caller, MirType::Int(IntKind::Int), span, line);
            let dst = Place::local(tmp, MirType::Int(IntKind::Int));
            stmts.push(MirStmt::Assign {
                place: dst.clone(),
                rvalue: Box::new(Rvalue::Len {
                    place,
                    container: kind,
                }),
                span,
                line,
            });
            Some((Operand::Copy(dst), IntKind::Int, label))
        }
        _ => None,
    }
}

fn format_operand_label(func: &MirFn, op: &Operand) -> String {
    match op {
        Operand::ConstInt(v, _) => v.to_string(),
        Operand::ConstString(s) => format!("\"{s}\""),
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            if let PlaceBase::Local(lid) | PlaceBase::Deref(lid) = p.base {
                let loc = &func.locals[lid.0];
                if let Some(ref expr) = loc.source_expr {
                    return expr.clone();
                }
                return loc.name.clone();
            }
            "arg".to_string()
        }
        _ => "arg".to_string(),
    }
}

fn widen_if_needed(
    func: &mut MirFn,
    op: Operand,
    from: IntKind,
    to: IntKind,
    span: Span,
    line: u32,
    stmts: &mut Vec<MirStmt>,
) -> Operand {
    if from == to {
        return op;
    }
    let tmp = alloc_temp(func, MirType::Int(to), span, line);
    let dst = Place::local(tmp, MirType::Int(to));
    stmts.push(MirStmt::Assign {
        place: dst.clone(),
        rvalue: Box::new(Rvalue::Widen {
            operand: op,
            from,
            to,
        }),
        span,
        line,
    });
    Operand::Copy(dst)
}

#[allow(clippy::too_many_arguments)]
fn emit_binary(
    func: &mut MirFn,
    op: BinaryOp,
    lhs: Operand,
    rhs: Operand,
    result_ty: MirType,
    operand_ty: MirType,
    span: Span,
    line: u32,
    stmts: &mut Vec<MirStmt>,
) -> Operand {
    let tmp = alloc_temp(func, result_ty.clone(), span, line);
    let dst = Place::local(tmp, result_ty.clone());
    stmts.push(MirStmt::Assign {
        place: dst.clone(),
        rvalue: Box::new(Rvalue::Binary {
            op,
            lhs,
            rhs,
            operand_ty,
            result_ty,
        }),
        span,
        line,
    });
    Operand::Copy(dst)
}

fn emit_need_cmp(
    func: &mut MirFn,
    need: &ParamNeed,
    lhs_resolved: (Operand, IntKind, String),
    rhs_resolved: Option<(Operand, IntKind, String)>,
    span: Span,
    line: u32,
    stmts: &mut Vec<MirStmt>,
) -> Option<(Operand, String)> {
    let (lhs_op, lhs_ik, lhs_lbl) = lhs_resolved;
    match need {
        ParamNeed::LowerBound { min, .. } => {
            let cond = emit_binary(
                func,
                BinaryOp::GtEq,
                lhs_op,
                Operand::ConstInt(*min, lhs_ik),
                MirType::Bool,
                MirType::Int(lhs_ik),
                span,
                line,
                stmts,
            );
            Some((cond, format!("{lhs_lbl} >= {min}")))
        }
        ParamNeed::UpperBound { max, .. } => {
            let cond = emit_binary(
                func,
                BinaryOp::LtEq,
                lhs_op,
                Operand::ConstInt(*max, lhs_ik),
                MirType::Bool,
                MirType::Int(lhs_ik),
                span,
                line,
                stmts,
            );
            Some((cond, format!("{lhs_lbl} <= {max}")))
        }
        ParamNeed::NonZero { .. } => {
            let cond = emit_binary(
                func,
                BinaryOp::NotEq,
                lhs_op,
                Operand::ConstInt(0, lhs_ik),
                MirType::Bool,
                MirType::Int(lhs_ik),
                span,
                line,
                stmts,
            );
            Some((cond, format!("{lhs_lbl} != 0")))
        }
        ParamNeed::Diff { bound, .. } => emit_diff_cmp(
            func,
            (lhs_op, lhs_ik, lhs_lbl),
            rhs_resolved?,
            *bound,
            span,
            line,
            stmts,
        ),
    }
}

fn emit_diff_cmp(
    func: &mut MirFn,
    lhs: (Operand, IntKind, String),
    rhs: (Operand, IntKind, String),
    bound: i128,
    span: Span,
    line: u32,
    stmts: &mut Vec<MirStmt>,
) -> Option<(Operand, String)> {
    let (lhs_op, lhs_ik, lhs_lbl) = lhs;
    let (rhs_op, rhs_ik, rhs_lbl) = rhs;
    let ck = common_int_kind(lhs_ik, rhs_ik)?;
    let l_op = widen_if_needed(func, lhs_op, lhs_ik, ck, span, line, stmts);
    let r_op = widen_if_needed(func, rhs_op, rhs_ik, ck, span, line, stmts);
    let int_ty = MirType::Int(ck);
    if bound == -1 {
        let cond = emit_binary(
            func,
            BinaryOp::Lt,
            l_op,
            r_op,
            MirType::Bool,
            int_ty,
            span,
            line,
            stmts,
        );
        Some((cond, format!("{lhs_lbl} < {rhs_lbl}")))
    } else if bound == 0 {
        let cond = emit_binary(
            func,
            BinaryOp::LtEq,
            l_op,
            r_op,
            MirType::Bool,
            int_ty,
            span,
            line,
            stmts,
        );
        Some((cond, format!("{lhs_lbl} <= {rhs_lbl}")))
    } else if bound < -1 {
        let k = bound.checked_neg()?;
        let r_adj = emit_binary(
            func,
            BinaryOp::Sub,
            r_op,
            Operand::ConstInt(k, ck),
            int_ty.clone(),
            int_ty.clone(),
            span,
            line,
            stmts,
        );
        let cond = emit_binary(
            func,
            BinaryOp::LtEq,
            l_op,
            r_adj,
            MirType::Bool,
            int_ty,
            span,
            line,
            stmts,
        );
        Some((cond, format!("{lhs_lbl} <= {rhs_lbl} - {k}")))
    } else {
        let l_adj = emit_binary(
            func,
            BinaryOp::Sub,
            l_op,
            Operand::ConstInt(bound, ck),
            int_ty.clone(),
            int_ty.clone(),
            span,
            line,
            stmts,
        );
        let cond = emit_binary(
            func,
            BinaryOp::LtEq,
            l_adj,
            r_op,
            MirType::Bool,
            int_ty,
            span,
            line,
            stmts,
        );
        Some((cond, format!("{lhs_lbl} <= {rhs_lbl} + {bound}")))
    }
}

fn emit_need_in_callee(
    mir: &MirModule,
    callee: &mut MirFn,
    need: &ParamNeed,
    span: Span,
    line: u32,
) -> Option<(Vec<MirStmt>, Operand)> {
    let mut stmts = Vec::new();
    let (lhs_sym, rhs_sym) = need_syms(need);
    let (l_op, l_ik) = resolve_callee_sym(mir, callee, lhs_sym, span, line, &mut stmts)?;
    let r_res = match rhs_sym {
        Some(rs) => {
            let (r_op, r_ik) = resolve_callee_sym(mir, callee, rs, span, line, &mut stmts)?;
            Some((r_op, r_ik, String::new()))
        }
        None => None,
    };
    let (cond, _) = emit_need_cmp(
        callee,
        need,
        (l_op, l_ik, String::new()),
        r_res,
        span,
        line,
        &mut stmts,
    )?;
    Some((stmts, cond))
}

fn emit_need_in_caller(
    mir: &MirModule,
    caller: &mut MirFn,
    args: &[Operand],
    need: &ParamNeed,
    span: Span,
    line: u32,
) -> Option<(Vec<MirStmt>, Operand, String)> {
    let mut stmts = Vec::new();
    let (lhs_sym, rhs_sym) = need_syms(need);
    let l_res = resolve_caller_sym(mir, caller, args, lhs_sym, span, line, &mut stmts)?;
    let r_res = match rhs_sym {
        Some(rs) => Some(resolve_caller_sym(
            mir, caller, args, rs, span, line, &mut stmts,
        )?),
        None => None,
    };
    let (cond, text) = emit_need_cmp(caller, need, l_res, r_res, span, line, &mut stmts)?;
    if let Operand::Copy(p) | Operand::Move(p) = &cond
        && p.projections.is_empty()
        && let PlaceBase::Local(lid) = p.base
    {
        caller.locals[lid.0].source_expr = Some(text.clone());
    }
    Some((stmts, cond, text))
}

fn need_syms(need: &ParamNeed) -> (&SumSym, Option<&SumSym>) {
    match need {
        ParamNeed::LowerBound { sym, .. }
        | ParamNeed::UpperBound { sym, .. }
        | ParamNeed::NonZero { sym } => (sym, None),
        ParamNeed::Diff { lhs, rhs, .. } => (lhs, Some(rhs)),
    }
}

fn format_inferred_trap_msg(
    mir: &MirModule,
    text: &str,
    callee_name: &str,
    callee_span: Span,
    item: &InferredNeed,
) -> String {
    let (_, origin_line) = mir.resolve_loc(item.span, item.line, callee_span);
    match mir.source_expr(item.span) {
        Some(expr) => format!(
            "requirement failed: {text} (needed by {callee_name}, inferred from `{expr}` on line {origin_line})"
        ),
        None => format!(
            "requirement failed: {text} (needed by {callee_name}, inferred from line {origin_line})"
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_caller_req_message_and_origin(
    mir: &MirModule,
    callee_id: FnId,
    callee_name: &str,
    callee_span: Span,
    callee_rule_struct: Option<denim_sema::StructId>,
    callee_rule_elem_ty: Option<&MirType>,
    args: &[Operand],
    text: &str,
    item: &InferredNeed,
    origin_callee_meta: Option<&(FnId, String, Span)>,
) -> (Vec<MirPrintPart>, AssertOrigin) {
    if let Some(sid) = callee_rule_struct {
        let msg = item
            .rule_msg
            .clone()
            .unwrap_or_else(|| format!("rule failed: {text}"));
        return (
            vec![MirPrintPart::Literal(msg)],
            AssertOrigin::StructInvariant {
                struct_id: sid,
                rule_span: item.rule_span.unwrap_or(item.span),
            },
        );
    }
    if let Some(ety) = callee_rule_elem_ty {
        let msg = item
            .rule_msg
            .clone()
            .unwrap_or_else(|| format!("rule failed: {text}"));
        let parts = match args.first() {
            Some(arg0) => {
                let val_op = match arg0 {
                    Operand::Move(p) => Operand::Copy(p.clone()),
                    other => other.clone(),
                };
                vec![
                    MirPrintPart::Literal(format!("{msg} (elem = ")),
                    MirPrintPart::Value {
                        operand: val_op,
                        ty: ety.clone(),
                        debug_label: None,
                        spec: None,
                        format_fn: None,
                    },
                    MirPrintPart::Literal(")".to_string()),
                ]
            }
            None => vec![MirPrintPart::Literal(msg)],
        };
        return (
            parts,
            AssertOrigin::ElemRule {
                rule_span: item.rule_span.unwrap_or(item.span),
            },
        );
    }
    let (eff_callee_id, eff_callee_name, eff_callee_span) = match origin_callee_meta {
        Some((orig, orig_name, orig_span)) => (*orig, orig_name.as_str(), *orig_span),
        None => (callee_id, callee_name, callee_span),
    };
    let trap_msg = if item.origin_inferred {
        format_inferred_trap_msg(mir, text, eff_callee_name, eff_callee_span, item)
    } else {
        format!("requirement failed: {text} (needed by {eff_callee_name})")
    };
    (
        vec![MirPrintPart::Literal(trap_msg)],
        AssertOrigin::CallerReq {
            callee: eff_callee_id,
            req_span: item.span,
            inferred: item.origin_inferred,
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn insert_caller_reqs_in_fn(
    mir: &MirModule,
    caller: &mut MirFn,
    callee_id: FnId,
    callee_name: &str,
    callee_span: Span,
    callee_rule_struct: Option<denim_sema::StructId>,
    callee_rule_elem_ty: Option<&MirType>,
    needs: &[InferredNeed],
    origin_meta: &[Option<(FnId, String, Span)>],
) {
    let nb = caller.blocks.len();
    for bb_idx in 0..nb {
        let has_call = caller.blocks[bb_idx]
            .stmts
            .iter()
            .any(|s| matches!(s, MirStmt::Call { callee, .. } if *callee == callee_id));
        if !has_call {
            continue;
        }
        let old_stmts = std::mem::take(&mut caller.blocks[bb_idx].stmts);
        let mut new_stmts = Vec::with_capacity(old_stmts.len() + needs.len() * 3);
        for stmt in old_stmts {
            if let MirStmt::Call {
                callee,
                ref args,
                span,
                line,
                ..
            } = stmt
                && callee == callee_id
            {
                let args_clone = args.clone();
                for (item, orig_meta) in needs.iter().zip(origin_meta.iter()) {
                    if let Some((prep, cond, text)) =
                        emit_need_in_caller(mir, caller, &args_clone, &item.need, span, line)
                    {
                        let (message, origin) = build_caller_req_message_and_origin(
                            mir,
                            callee_id,
                            callee_name,
                            callee_span,
                            callee_rule_struct,
                            callee_rule_elem_ty,
                            &args_clone,
                            &text,
                            item,
                            orig_meta.as_ref(),
                        );
                        new_stmts.extend(prep);
                        new_stmts.push(MirStmt::Check {
                            kind: CheckKind::Assert,
                            span,
                            line,
                            fact: Box::new(CheckFact::Assert {
                                cond,
                                message,
                                is_test: false,
                                walks_list: false,
                                origin,
                            }),
                            proved: false,
                            certified: false,
                            check_id: 0,
                            template_check_idx: None,
                        });
                    }
                }
            }
            new_stmts.push(stmt);
        }
        caller.blocks[bb_idx].stmts = new_stmts;
    }
}

fn clone_wrapper_params(target: &MirFn) -> (Vec<MirLocal>, Vec<MirLocalId>) {
    let mut locals = Vec::with_capacity(target.params.len() + 8);
    let mut params = Vec::with_capacity(target.params.len());
    for (i, &orig_pid) in target.params.iter().enumerate() {
        let orig = &target.locals[orig_pid.0];
        let new_id = MirLocalId(i);
        params.push(new_id);
        locals.push(MirLocal {
            id: new_id,
            name: orig.name.clone(),
            ty: orig.ty.clone(),
            is_param: true,
            is_temp: false,
            is_mut: orig.is_mut,
            mode: orig.mode,
            is_ghost: false,
            is_with_loan: false,
            is_borrowed: false,
            decl_depth: 0,
            source_expr: None,
            elem_rule: orig.elem_rule.clone(),
            decl_span: orig.decl_span,
            decl_line: orig.decl_line,
        });
    }
    (locals, params)
}

fn build_req_wrapper(
    mir: &MirModule,
    target: &MirFn,
    wrap_id: FnId,
    needs: &[InferredNeed],
) -> MirFn {
    let (locals, params) = clone_wrapper_params(target);
    let mut wrapper = MirFn {
        id: wrap_id,
        vis_pub: false,
        pkg: target.pkg.clone(),
        name: format!("__req_wrap_{}", target.id.0),
        owner: None,
        is_generic_template: false,
        type_params: Vec::new(),
        c_name: None,
        instantiated_from: None,
        params: params.clone(),
        param_modes: target.param_modes.clone(),
        param_enters_type_param: target.param_enters_type_param.clone(),
        return_type: target.return_type.clone(),
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: target.return_elem_rule.clone(),
        is_std: false,
        int_width: target.int_width,
        is_test: false,
        locals,
        blocks: Vec::new(),
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        is_custom_eq: false,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        span: target.span,
        decl_line: target.decl_line,
    };

    let check_args: Vec<Operand> = params
        .iter()
        .map(|&pid| Operand::Copy(Place::local(pid, wrapper.locals[pid.0].ty.clone())))
        .collect();
    let mut stmts = Vec::new();
    for item in needs {
        if let Some((prep, cond, text)) = emit_need_in_caller(
            mir,
            &mut wrapper,
            &check_args,
            &item.need,
            target.span,
            target.decl_line,
        ) {
            let trap_msg = format_inferred_trap_msg(mir, &text, &target.name, target.span, item);
            stmts.extend(prep);
            stmts.push(MirStmt::Check {
                kind: CheckKind::Assert,
                span: target.span,
                line: target.decl_line,
                fact: Box::new(CheckFact::Assert {
                    cond,
                    message: vec![MirPrintPart::Literal(trap_msg)],
                    is_test: false,
                    walks_list: false,
                    origin: AssertOrigin::CallerReq {
                        callee: target.id,
                        req_span: item.span,
                        inferred: true,
                    },
                }),
                proved: false,
                certified: false,
                check_id: 0,
                template_check_idx: None,
            });
        }
    }

    let terminator = emit_wrapper_forward(&mut wrapper, target, &params, &mut stmts);
    wrapper.blocks.push(BasicBlock {
        id: BlockId(0),
        stmts,
        terminator,
        term_line: target.decl_line,
        term_span: target.span,
        alloc_holder: None,
        in_alloc_none: false,
    });
    wrapper
}

fn emit_wrapper_forward(
    wrapper: &mut MirFn,
    target: &MirFn,
    params: &[MirLocalId],
    stmts: &mut Vec<MirStmt>,
) -> Terminator {
    let mut forward_args = Vec::with_capacity(params.len());
    let mut arg_spans = Vec::with_capacity(params.len());
    for (&pid, &mode) in params.iter().zip(target.param_modes.iter()) {
        let ty = wrapper.locals[pid.0].ty.clone();
        arg_spans.push(wrapper.locals[pid.0].decl_span);
        let op = match mode {
            ParamMode::Mut => Operand::AddrOf(Place::deref(pid, ty)),
            ParamMode::Own => Operand::Move(Place::local(pid, ty)),
            ParamMode::Read => Operand::Copy(Place::local(pid, ty)),
        };
        forward_args.push(op);
    }
    if target.return_type == MirType::Void {
        stmts.push(MirStmt::Call {
            dest: None,
            callee: target.id,
            args: forward_args,
            arg_spans,
            span: target.span,
            line: target.decl_line,
        });
        Terminator::Return(None)
    } else {
        let ret_ty = target.return_type.clone();
        let ret_tmp = alloc_temp(wrapper, ret_ty.clone(), target.span, target.decl_line);
        let ret_place = Place::local(ret_tmp, ret_ty);
        stmts.push(MirStmt::Call {
            dest: Some(ret_place.clone()),
            callee: target.id,
            args: forward_args,
            arg_spans,
            span: target.span,
            line: target.decl_line,
        });
        Terminator::Return(Some(Operand::Move(ret_place)))
    }
}

fn any_fn_ref_to(functions: &[MirFn], target: FnId) -> bool {
    for func in functions {
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                let mut found = false;
                visit_stmt_fn_refs(stmt, &mut |fid| {
                    if *fid == target {
                        found = true;
                    }
                });
                if found {
                    return true;
                }
            }
            if let Terminator::Return(Some(Operand::FnRef(fid))) = &bb.terminator
                && *fid == target
            {
                return true;
            }
        }
    }
    false
}

fn rewrite_fn_refs(functions: &mut [MirFn], old_id: FnId, new_id: FnId) {
    for func in functions {
        for bb in &mut func.blocks {
            for stmt in &mut bb.stmts {
                rewrite_stmt_fn_refs(stmt, old_id, new_id);
            }
            if let Terminator::Return(Some(Operand::FnRef(fid))) = &mut bb.terminator
                && *fid == old_id
            {
                *fid = new_id;
            }
        }
    }
}

fn visit_stmt_fn_refs(stmt: &MirStmt, f: &mut impl FnMut(&FnId)) {
    match stmt {
        MirStmt::Assign { rvalue, .. } => {
            rvalue.visit_operands(|op| {
                if let Operand::FnRef(fid) = op {
                    f(fid);
                }
            });
        }
        MirStmt::Call { args, .. }
        | MirStmt::CallIndirect { args, .. }
        | MirStmt::ConceptCall { args, .. } => {
            for op in args {
                if let Operand::FnRef(fid) = op {
                    f(fid);
                }
            }
            if let MirStmt::CallIndirect {
                callee: Operand::FnRef(fid),
                ..
            } = stmt
            {
                f(fid);
            }
        }
        MirStmt::ListPush {
            value: Operand::FnRef(fid),
            ..
        }
        | MirStmt::ListInsert {
            value: Operand::FnRef(fid),
            ..
        } => f(fid),
        _ => {}
    }
}

fn rewrite_operand_fn_ref(op: &mut Operand, old_id: FnId, new_id: FnId) {
    if let Operand::FnRef(fid) = op
        && *fid == old_id
    {
        *fid = new_id;
    }
}

fn rewrite_stmt_fn_refs(stmt: &mut MirStmt, old_id: FnId, new_id: FnId) {
    match stmt {
        MirStmt::Assign { rvalue, .. } => rewrite_rvalue_fn_refs(rvalue, old_id, new_id),
        MirStmt::Call { args, .. } | MirStmt::ConceptCall { args, .. } => {
            for op in args {
                rewrite_operand_fn_ref(op, old_id, new_id);
            }
        }
        MirStmt::CallIndirect { callee, args, .. } => {
            rewrite_operand_fn_ref(callee, old_id, new_id);
            for op in args {
                rewrite_operand_fn_ref(op, old_id, new_id);
            }
        }
        MirStmt::ListPush { value, .. } | MirStmt::ListInsert { value, .. } => {
            rewrite_operand_fn_ref(value, old_id, new_id)
        }
        _ => {}
    }
}

fn rewrite_rvalue_fn_refs(rvalue: &mut Rvalue, old_id: FnId, new_id: FnId) {
    match rvalue {
        Rvalue::Use(op) | Rvalue::OptionSome(op) | Rvalue::ResultErr(op) => {
            rewrite_operand_fn_ref(op, old_id, new_id);
        }
        Rvalue::ResultOk(Some(op)) => rewrite_operand_fn_ref(op, old_id, new_id),
        Rvalue::ArrayLit { elems, .. }
        | Rvalue::ListLit { elems, .. }
        | Rvalue::TryListLit { elems, .. } => {
            for op in elems {
                rewrite_operand_fn_ref(op, old_id, new_id);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                rewrite_operand_fn_ref(op, old_id, new_id);
            }
        }
        Rvalue::EnumLit { args, .. } => {
            for op in args {
                rewrite_operand_fn_ref(op, old_id, new_id);
            }
        }
        Rvalue::MakeClosure { captures, .. } => {
            for cap in captures {
                rewrite_operand_fn_ref(&mut cap.operand, old_id, new_id);
            }
        }
        _ => {}
    }
}
