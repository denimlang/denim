//! Pattern-matrix usefulness, overlap, and exhaustiveness checking (Maranget).

use std::collections::HashSet;

use proto_syntax::ast::BinaryOp;

use crate::hir::{ConstValue, HirPattern, HirRule, HirRuleKind};
use crate::types::{EnumId, IntKind, Type};

use super::Checker;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum PatCtor {
    Bool(bool),
    OptionSome,
    OptionNone,
    ResultOk,
    ResultErr,
    EnumVariant(EnumId, usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum CheckPat {
    Wild,
    IntRange(i128, i128),
    StringLit(String),
    Ctor(PatCtor, Vec<CheckPat>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum PatWitness {
    Wild,
    IntRange(i128, i128),
    Ctor(PatCtor, Vec<PatWitness>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OverlapKind {
    Disjoint,
    WildOnly,
    LiteralCollision,
}

impl<'a> Checker<'a> {
    fn all_ctors_for_type(&self, ty: &Type) -> Option<Vec<PatCtor>> {
        match self.peel_distinct(ty) {
            Type::Bool => Some(vec![PatCtor::Bool(true), PatCtor::Bool(false)]),
            Type::Option(_) => Some(vec![PatCtor::OptionSome, PatCtor::OptionNone]),
            Type::Result { .. } => Some(vec![PatCtor::ResultOk, PatCtor::ResultErr]),
            Type::Enum(eid) => Some(
                (0..self.enum_defs[eid.0].variants.len())
                    .map(|idx| PatCtor::EnumVariant(*eid, idx))
                    .collect(),
            ),
            _ => None,
        }
    }

    fn ctor_field_types(&self, ctor: PatCtor, ty: &Type) -> Vec<Type> {
        match (ctor, self.peel_distinct(ty)) {
            (PatCtor::Bool(_) | PatCtor::OptionNone, _) => Vec::new(),
            (PatCtor::OptionSome, Type::Option(inner)) => vec![(**inner).clone()],
            (PatCtor::ResultOk, Type::Result { ok, .. }) => {
                if **ok == Type::Void {
                    Vec::new()
                } else {
                    vec![(**ok).clone()]
                }
            }
            (PatCtor::ResultErr, Type::Result { err, .. }) => vec![(**err).clone()],
            (PatCtor::EnumVariant(eid, v_idx), _) => self.enum_defs[eid.0].variants[v_idx]
                .fields
                .iter()
                .map(|f| f.ty.clone())
                .collect(),
            _ => Vec::new(),
        }
    }

    pub(super) fn int_domain_for_type(
        &self,
        ty: &Type,
        explicit_rule: Option<&HirRule>,
    ) -> Option<(i128, i128)> {
        let k = self.underlying_int_kind(ty)?;
        let mut bounds = if k != IntKind::Int {
            Some((k.min_value(), k.max_value()))
        } else {
            None
        };
        let mut cur = ty;
        loop {
            match cur {
                Type::Alias { target, .. } => {
                    if let Some((_, rule)) = self.alias_rule_of(cur) {
                        bounds = self.narrow_int_domain(bounds, &rule);
                    }
                    cur = target;
                }
                Type::Distinct(did) => {
                    if let Some(rule) = self.distinct_defs.get(did.0).and_then(|d| d.rule.as_ref())
                    {
                        bounds = self.narrow_int_domain(bounds, rule);
                    }
                    cur = &self.distinct_defs[did.0].repr_ty;
                }
                _ => break,
            }
        }
        if let Some(rule) = explicit_rule {
            bounds = self.narrow_int_domain(bounds, rule);
        }
        bounds.filter(|(lo, hi)| lo <= hi)
    }

    fn narrow_int_domain(
        &self,
        bounds: Option<(i128, i128)>,
        rule: &HirRule,
    ) -> Option<(i128, i128)> {
        match &rule.kind {
            HirRuleKind::Range { lo, hi, inclusive } => {
                let (Some(ConstValue::Int(l)), Some(ConstValue::Int(h))) =
                    (self.eval_hir_const_value(lo), self.eval_hir_const_value(hi))
                else {
                    return bounds;
                };
                let hi_incl = if *inclusive { h } else { h.checked_sub(1)? };
                match bounds {
                    Some((b_lo, b_hi)) => Some((b_lo.max(l), b_hi.min(hi_incl))),
                    None => Some((l, hi_incl)),
                }
            }
            HirRuleKind::Cmp { op, rhs } => {
                let (b_lo, b_hi) = bounds?;
                let Some(ConstValue::Int(r)) = self.eval_hir_const_value(rhs) else {
                    return Some((b_lo, b_hi));
                };
                let (lo, hi) = match op {
                    BinaryOp::Lt => (b_lo, b_hi.min(r.checked_sub(1)?)),
                    BinaryOp::LtEq => (b_lo, b_hi.min(r)),
                    BinaryOp::Gt => (b_lo.max(r.checked_add(1)?), b_hi),
                    BinaryOp::GtEq => (b_lo.max(r), b_hi),
                    BinaryOp::Eq => (b_lo.max(r), b_hi.min(r)),
                    _ => (b_lo, b_hi),
                };
                Some((lo, hi))
            }
        }
    }

    pub(super) fn pat_is_useful(
        &self,
        matrix: &[Vec<CheckPat>],
        row: &[CheckPat],
        tys: &[Type],
        top_rule: Option<&HirRule>,
    ) -> bool {
        if row.is_empty() {
            return matrix.is_empty();
        }
        match &row[0] {
            CheckPat::Ctor(ctor, sub) => {
                let field_tys = self.ctor_field_types(*ctor, &tys[0]);
                let arity = field_tys.len();
                let spec_matrix = specialize_matrix(matrix, *ctor, arity);
                let mut spec_row = sub.clone();
                spec_row.extend_from_slice(&row[1..]);
                let mut spec_tys = field_tys;
                spec_tys.extend_from_slice(&tys[1..]);
                self.pat_is_useful(&spec_matrix, &spec_row, &spec_tys, None)
            }
            CheckPat::IntRange(lo, hi) => {
                let segs = split_int_intervals(*lo, *hi, matrix);
                segs.into_iter().any(|(s, e)| {
                    let spec_matrix = specialize_matrix_int_range(matrix, s, e);
                    self.pat_is_useful(&spec_matrix, &row[1..], &tys[1..], None)
                })
            }
            CheckPat::StringLit(lit) => {
                let spec_matrix = specialize_matrix_string(matrix, lit);
                self.pat_is_useful(&spec_matrix, &row[1..], &tys[1..], None)
            }
            CheckPat::Wild => {
                if let Some((lo, hi)) = self.int_domain_for_type(&tys[0], top_rule) {
                    let segs = split_int_intervals(lo, hi, matrix);
                    return segs.into_iter().any(|(s, e)| {
                        let spec_matrix = specialize_matrix_int_range(matrix, s, e);
                        self.pat_is_useful(&spec_matrix, &row[1..], &tys[1..], None)
                    });
                }
                if let Some(all_ctors) = self.all_ctors_for_type(&tys[0]) {
                    let mentioned: HashSet<PatCtor> = matrix
                        .iter()
                        .filter_map(|r| match r.first() {
                            Some(CheckPat::Ctor(c, _)) => Some(*c),
                            _ => None,
                        })
                        .collect();
                    let is_complete = all_ctors.iter().all(|c| mentioned.contains(c));
                    if is_complete {
                        return all_ctors.iter().any(|&c| {
                            let field_tys = self.ctor_field_types(c, &tys[0]);
                            let arity = field_tys.len();
                            let spec_matrix = specialize_matrix(matrix, c, arity);
                            let mut spec_row = vec![CheckPat::Wild; arity];
                            spec_row.extend_from_slice(&row[1..]);
                            let mut spec_tys = field_tys;
                            spec_tys.extend_from_slice(&tys[1..]);
                            self.pat_is_useful(&spec_matrix, &spec_row, &spec_tys, None)
                        });
                    }
                }
                let def_matrix = default_matrix(matrix);
                self.pat_is_useful(&def_matrix, &row[1..], &tys[1..], None)
            }
        }
    }

    pub(super) fn find_missing_witnesses(
        &self,
        matrix: &[Vec<CheckPat>],
        tys: &[Type],
        top_rule: Option<&HirRule>,
        limit: usize,
    ) -> Vec<Vec<PatWitness>> {
        if tys.is_empty() {
            return if matrix.is_empty() {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        }
        if let Some((lo, hi)) = self.int_domain_for_type(&tys[0], top_rule) {
            let segs = split_int_intervals(lo, hi, matrix);
            let mut out = Vec::new();
            for (s, e) in segs {
                if out.len() >= limit {
                    break;
                }
                let spec_matrix = specialize_matrix_int_range(matrix, s, e);
                let sub_missing =
                    self.find_missing_witnesses(&spec_matrix, &tys[1..], None, limit - out.len());
                for mut rest in sub_missing {
                    rest.insert(0, PatWitness::IntRange(s, e));
                    out.push(rest);
                }
            }
            return out;
        }
        let Some(all_ctors) = self.all_ctors_for_type(&tys[0]) else {
            let def_matrix = default_matrix(matrix);
            return self
                .find_missing_witnesses(&def_matrix, &tys[1..], None, limit)
                .into_iter()
                .map(|mut rest| {
                    rest.insert(0, PatWitness::Wild);
                    rest
                })
                .collect();
        };

        let mut out = Vec::new();
        for ctor in all_ctors {
            if out.len() >= limit {
                break;
            }
            let field_tys = self.ctor_field_types(ctor, &tys[0]);
            let arity = field_tys.len();
            let spec_matrix = specialize_matrix(matrix, ctor, arity);
            if spec_matrix.is_empty() {
                let mut row = vec![PatWitness::Ctor(ctor, vec![PatWitness::Wild; arity])];
                row.extend(std::iter::repeat_n(PatWitness::Wild, tys.len() - 1));
                out.push(row);
            } else {
                let mut spec_tys = field_tys;
                spec_tys.extend_from_slice(&tys[1..]);
                let sub_missing =
                    self.find_missing_witnesses(&spec_matrix, &spec_tys, None, limit - out.len());
                for mut sub_row in sub_missing {
                    let tail = sub_row.split_off(arity);
                    let mut full = vec![PatWitness::Ctor(ctor, sub_row)];
                    full.extend(tail);
                    out.push(full);
                }
            }
        }
        out
    }

    pub(super) fn format_witness(&self, w: &PatWitness) -> String {
        match w {
            PatWitness::Wild => "_".to_string(),
            PatWitness::IntRange(lo, hi) => {
                if lo == hi {
                    lo.to_string()
                } else {
                    format!("{lo}..={hi}")
                }
            }
            PatWitness::Ctor(ctor, args) => {
                if let PatCtor::EnumVariant(eid, v_idx) = *ctor
                    && self.enum_defs[eid.0].is_error_set
                {
                    if let Some(arg) = args.first() {
                        if matches!(arg, PatWitness::Wild)
                            && let Some(f) = self.enum_defs[eid.0].variants[v_idx].fields.first()
                        {
                            return self.format_error_set_member_witness(&f.ty);
                        }
                        return self.format_witness(arg);
                    }
                    return "_".to_string();
                }
                let head = match *ctor {
                    PatCtor::Bool(true) => "true".to_string(),
                    PatCtor::Bool(false) => "false".to_string(),
                    PatCtor::OptionSome => "Some".to_string(),
                    PatCtor::OptionNone => "None".to_string(),
                    PatCtor::ResultOk => "Ok".to_string(),
                    PatCtor::ResultErr => "Err".to_string(),
                    PatCtor::EnumVariant(eid, v_idx) => {
                        format!(
                            "{}.{}",
                            self.enum_names[eid.0], self.enum_defs[eid.0].variants[v_idx].name
                        )
                    }
                };
                if args.is_empty() {
                    if matches!(ctor, PatCtor::ResultOk) {
                        format!("{head}()")
                    } else {
                        head
                    }
                } else {
                    let inner = args
                        .iter()
                        .map(|a| self.format_witness(a))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("{head}({inner})")
                }
            }
        }
    }
}

pub(super) fn hir_to_check_pat(pat: &HirPattern) -> CheckPat {
    match pat {
        HirPattern::Wildcard | HirPattern::Binding(_) => CheckPat::Wild,
        HirPattern::BoolLit(b) => CheckPat::Ctor(PatCtor::Bool(*b), Vec::new()),
        HirPattern::IntRange { lo, hi } => CheckPat::IntRange(*lo, *hi),
        HirPattern::StringLit(s) => CheckPat::StringLit(s.clone()),
        HirPattern::OptionNone => CheckPat::Ctor(PatCtor::OptionNone, Vec::new()),
        HirPattern::OptionSome(inner) => {
            CheckPat::Ctor(PatCtor::OptionSome, vec![hir_to_check_pat(inner)])
        }
        HirPattern::ResultOk(opt) => CheckPat::Ctor(
            PatCtor::ResultOk,
            opt.as_deref().map(hir_to_check_pat).into_iter().collect(),
        ),
        HirPattern::ResultErr(inner) => {
            CheckPat::Ctor(PatCtor::ResultErr, vec![hir_to_check_pat(inner)])
        }
        HirPattern::EnumVariant {
            enum_id,
            variant_idx,
            args,
        } => CheckPat::Ctor(
            PatCtor::EnumVariant(*enum_id, *variant_idx),
            args.iter().map(hir_to_check_pat).collect(),
        ),
    }
}

/// Returns `true` if two pattern rows intersect on at least one overlapping integer range
/// or duplicate string literal (excluding pure wildcard catch-alls).
pub(super) fn row_has_literal_overlap(a: &[CheckPat], b: &[CheckPat]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut saw_lit_collision = false;
    for (pa, pb) in a.iter().zip(b.iter()) {
        match pat_overlap_kind(pa, pb) {
            OverlapKind::Disjoint => return false,
            OverlapKind::WildOnly => {}
            OverlapKind::LiteralCollision => saw_lit_collision = true,
        }
    }
    saw_lit_collision
}

fn pat_overlap_kind(a: &CheckPat, b: &CheckPat) -> OverlapKind {
    match (a, b) {
        (CheckPat::Wild, _) | (_, CheckPat::Wild) => OverlapKind::WildOnly,
        (CheckPat::IntRange(a1, b1), CheckPat::IntRange(a2, b2)) => {
            if a1 <= b2 && a2 <= b1 {
                OverlapKind::LiteralCollision
            } else {
                OverlapKind::Disjoint
            }
        }
        (CheckPat::StringLit(s1), CheckPat::StringLit(s2)) => {
            if s1 == s2 {
                OverlapKind::LiteralCollision
            } else {
                OverlapKind::Disjoint
            }
        }
        (CheckPat::Ctor(c1, sub1), CheckPat::Ctor(c2, sub2))
            if c1 == c2 && sub1.len() == sub2.len() =>
        {
            let mut saw_lit = false;
            for (x, y) in sub1.iter().zip(sub2.iter()) {
                match pat_overlap_kind(x, y) {
                    OverlapKind::Disjoint => return OverlapKind::Disjoint,
                    OverlapKind::WildOnly => {}
                    OverlapKind::LiteralCollision => saw_lit = true,
                }
            }
            if saw_lit {
                OverlapKind::LiteralCollision
            } else {
                OverlapKind::WildOnly
            }
        }
        _ => OverlapKind::Disjoint,
    }
}

fn split_int_intervals(lo: i128, hi: i128, matrix: &[Vec<CheckPat>]) -> Vec<(i128, i128)> {
    let mut cuts = vec![lo];
    for row in matrix {
        if let Some(CheckPat::IntRange(a, b)) = row.first()
            && *a <= hi
            && *b >= lo
        {
            cuts.push((*a).max(lo));
            if *b < hi {
                cuts.push(*b + 1);
            }
        }
    }
    cuts.sort_unstable();
    cuts.dedup();
    let mut segs = Vec::with_capacity(cuts.len());
    for i in 0..cuts.len() {
        let seg_lo = cuts[i];
        let seg_hi = if i + 1 < cuts.len() {
            cuts[i + 1] - 1
        } else {
            hi
        };
        segs.push((seg_lo, seg_hi));
    }
    segs
}

fn specialize_matrix_int_range(matrix: &[Vec<CheckPat>], lo: i128, hi: i128) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match row.first() {
            Some(CheckPat::IntRange(a, b)) if *a <= lo && *b >= hi => {
                out.push(row[1..].to_vec());
            }
            Some(CheckPat::Wild) => {
                out.push(row[1..].to_vec());
            }
            _ => {}
        }
    }
    out
}

fn specialize_matrix_string(matrix: &[Vec<CheckPat>], lit: &str) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match row.first() {
            Some(CheckPat::StringLit(s)) if s == lit => {
                out.push(row[1..].to_vec());
            }
            Some(CheckPat::Wild) => {
                out.push(row[1..].to_vec());
            }
            _ => {}
        }
    }
    out
}

fn specialize_matrix(matrix: &[Vec<CheckPat>], ctor: PatCtor, arity: usize) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match row.first() {
            Some(CheckPat::Ctor(c, sub)) if *c == ctor => {
                let mut next = sub.clone();
                next.extend_from_slice(&row[1..]);
                out.push(next);
            }
            Some(CheckPat::Wild) => {
                let mut next = vec![CheckPat::Wild; arity];
                next.extend_from_slice(&row[1..]);
                out.push(next);
            }
            _ => {}
        }
    }
    out
}

fn default_matrix(matrix: &[Vec<CheckPat>]) -> Vec<Vec<CheckPat>> {
    let mut out = Vec::new();
    for row in matrix {
        if matches!(row.first(), Some(CheckPat::Wild)) {
            out.push(row[1..].to_vec());
        }
    }
    out
}
