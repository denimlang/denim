//! Abstract domain for the Layer 1 prover:
//! - Target-independent integer intervals (`i128`, unbounded for `int`)
//! - Closed sparse difference-bound constraints (`x - y <= c`)
//! - Explicit disequalities (`x != c`, `x != y`)
//! - Lightweight affine expression definitions (e.g., `hi - lo`, `(hi - lo) / 2`)
//! - Per-boolean branch fact tables (`BoolFacts`) for short-circuit `&&`, `||`, `!`

use std::collections::{BTreeMap, BTreeSet, HashSet};

use proto_mir::{
    MirFn, MirLocalId, MirModule, MirType, Place, PlaceBase, Projection,
};
use proto_sema::IntKind;

/// Maximum number of new transitive difference edges per `CoreState` to guarantee
/// linear-ish compile time even on huge synthetic functions.
/// Dropping transitive edges is always sound (enlarges the over-approximation).
const MAX_DIFFS: usize = 2048;

/// Closed integer interval `[lo, hi]` over mathematical integers `Z`.
/// `None` for `lo` represents `-∞`; `None` for `hi` represents `+∞`.
/// A valid `Interval` always satisfies `lo <= hi` whenever both are finite.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub lo: Option<i128>,
    pub hi: Option<i128>,
}

impl Interval {
    pub const TOP: Self = Self { lo: None, hi: None };

    #[must_use]
    pub const fn exact(v: i128) -> Self {
        Self {
            lo: Some(v),
            hi: Some(v),
        }
    }

    #[must_use]
    pub const fn range(lo: i128, hi: i128) -> Self {
        Self {
            lo: Some(lo),
            hi: Some(hi),
        }
    }

    #[must_use]
    pub const fn at_least(lo: i128) -> Self {
        Self {
            lo: Some(lo),
            hi: None,
        }
    }

    #[must_use]
    pub const fn at_most(hi: i128) -> Self {
        Self {
            lo: None,
            hi: Some(hi),
        }
    }

    /// Sound runtime value bounds for an integer type across **every** target with
    /// `int` >= 32 bits.
    ///
    /// CRITICAL SOUNDNESS INVARIANT:
    /// `IntKind::Int` is unbounded (`TOP`) because on 64-bit (or wider) targets an
    /// unconstrained `int` parameter can exceed `i32::MAX` or be below `i32::MIN`.
    /// Fixed-width types have exact target-independent bounds.
    #[must_use]
    pub const fn from_int_kind(k: IntKind) -> Self {
        match k {
            IntKind::Int => Self::TOP,
            other => Self::range(other.min_value(), other.max_value()),
        }
    }

    #[must_use]
    pub const fn from_mir_type(ty: &MirType) -> Self {
        match ty {
            MirType::Int(k) => Self::from_int_kind(*k),
            _ => Self::TOP,
        }
    }

    #[must_use]
    pub const fn as_exact(self) -> Option<i128> {
        match (self.lo, self.hi) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        }
    }

    #[must_use]
    pub const fn contains(self, v: i128) -> bool {
        let lo_ok = match self.lo {
            Some(a) => v >= a,
            None => true,
        };
        let hi_ok = match self.hi {
            Some(b) => v <= b,
            None => true,
        };
        lo_ok && hi_ok
    }

    /// Intersects two intervals; returns `None` if the intersection is empty.
    #[must_use]
    pub fn intersect(self, other: Self) -> Option<Self> {
        let lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        if let (Some(a), Some(b)) = (lo, hi)
            && a > b
        {
            return None;
        }
        Some(Self { lo, hi })
    }

    /// Least upper bound (convex hull) of two intervals.
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        let lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.min(b)),
            _ => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };
        Self { lo, hi }
    }

    /// Widening operator `self ∇ next` (assuming `self ⊑ next`), clamped by `bounds`.
    #[must_use]
    pub fn widen(self, next: Self, bounds: Self) -> Self {
        let lo = if lt_lo(next.lo, self.lo) {
            bounds.lo
        } else {
            self.lo
        };
        let hi = if gt_hi(next.hi, self.hi) {
            bounds.hi
        } else {
            self.hi
        };
        Self { lo, hi }
    }

    /// Returns true iff `self ⊆ other`.
    #[must_use]
    pub const fn is_subset_of(self, other: Self) -> bool {
        let lo_ok = match (self.lo, other.lo) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(b)) => a >= b,
        };
        let hi_ok = match (self.hi, other.hi) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(b)) => a <= b,
        };
        lo_ok && hi_ok
    }

    #[must_use]
    pub fn add(self, rhs: Self) -> Self {
        let lo = match (self.lo, rhs.lo) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        let hi = match (self.hi, rhs.hi) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        Self { lo, hi }
    }

    #[must_use]
    pub fn sub(self, rhs: Self) -> Self {
        let lo = match (self.lo, rhs.hi) {
            (Some(a), Some(b)) => a.checked_sub(b),
            _ => None,
        };
        let hi = match (self.hi, rhs.lo) {
            (Some(a), Some(b)) => a.checked_sub(b),
            _ => None,
        };
        Self { lo, hi }
    }

    #[must_use]
    pub fn neg(self) -> Self {
        let lo = self.hi.and_then(i128::checked_neg);
        let hi = self.lo.and_then(i128::checked_neg);
        Self { lo, hi }
    }

    #[must_use]
    pub fn mul(self, rhs: Self) -> Self {
        if self.as_exact() == Some(0) || rhs.as_exact() == Some(0) {
            return Self::exact(0);
        }
        if let Some(c) = rhs.as_exact() {
            return self.mul_const(c);
        }
        if let Some(c) = self.as_exact() {
            return rhs.mul_const(c);
        }
        match (self.lo, self.hi, rhs.lo, rhs.hi) {
            (Some(a0), Some(a1), Some(b0), Some(b1)) => {
                let p0 = a0.checked_mul(b0);
                let p1 = a0.checked_mul(b1);
                let p2 = a1.checked_mul(b0);
                let p3 = a1.checked_mul(b1);
                if let (Some(v0), Some(v1), Some(v2), Some(v3)) = (p0, p1, p2, p3) {
                    let lo = v0.min(v1).min(v2).min(v3);
                    let hi = v0.max(v1).max(v2).max(v3);
                    return Self::range(lo, hi);
                }
                Self::TOP
            }
            _ => {
                // Non-negative * non-negative is at least a_lo * b_lo >= 0.
                if self.lo.is_some_and(|a| a >= 0) && rhs.lo.is_some_and(|b| b >= 0) {
                    let lo = self
                        .lo
                        .zip(rhs.lo)
                        .and_then(|(a, b)| a.checked_mul(b))
                        .unwrap_or(0);
                    return Self::at_least(lo);
                }
                Self::TOP
            }
        }
    }

    #[must_use]
    pub fn mul_const(self, c: i128) -> Self {
        if c == 0 {
            return Self::exact(0);
        }
        if c > 0 {
            Self {
                lo: self.lo.and_then(|a| a.checked_mul(c)),
                hi: self.hi.and_then(|b| b.checked_mul(c)),
            }
        } else {
            Self {
                lo: self.hi.and_then(|b| b.checked_mul(c)),
                hi: self.lo.and_then(|a| a.checked_mul(c)),
            }
        }
    }

    /// Truncating integer division `self / rhs` (assuming `rhs != 0`).
    #[must_use]
    pub fn div_trunc(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_exact(), rhs.as_exact())
            && b != 0
            && let Some(q) = a.checked_div(b)
        {
            return Self::exact(q);
        }
        if let Some(b_lo) = rhs.lo
            && b_lo >= 1
        {
            let lo = match self.lo {
                Some(a_lo) if a_lo <= 0 => Some(a_lo / b_lo),
                Some(a_lo) => Some(rhs.hi.map_or(0, |b_hi| a_lo / b_hi)),
                None => None,
            };
            let hi = match self.hi {
                Some(a_hi) if a_hi >= 0 => Some(a_hi / b_lo),
                Some(a_hi) => Some(rhs.hi.map_or(0, |b_hi| a_hi / b_hi)),
                None => None,
            };
            return Self { lo, hi };
        }
        if let Some(b_hi) = rhs.hi
            && b_hi <= -1
        {
            let neg_rhs = rhs.neg();
            return self.div_trunc(neg_rhs).neg();
        }
        Self::TOP
    }

    /// Truncating remainder `self % rhs` (sign follows `self`, assuming `rhs != 0`).
    #[must_use]
    pub fn rem_trunc(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_exact(), rhs.as_exact())
            && b != 0
            && let Some(r) = a.checked_rem(b)
        {
            return Self::exact(r);
        }
        let max_mag = match (rhs.lo, rhs.hi) {
            (Some(b0), Some(b1)) => b0
                .checked_abs()
                .zip(b1.checked_abs())
                .map(|(m0, m1)| m0.max(m1))
                .and_then(|m| m.checked_sub(1)),
            _ => None,
        };
        if self.lo.is_some_and(|a| a >= 0) {
            let hi = match (max_mag, self.hi) {
                (Some(m), Some(a_hi)) => Some(m.min(a_hi)),
                (Some(m), None) | (None, Some(m)) => Some(m),
                (None, None) => None,
            };
            return Self { lo: Some(0), hi };
        }
        if let Some(m) = max_mag {
            if self.hi.is_some_and(|a| a <= 0) {
                return Self::range(-m, 0);
            }
            return Self::range(-m, m);
        }
        Self::TOP
    }

    /// Formats this interval in concise programmer notation (e.g. `0..=10`, `>= 0`, `<= 5`).
    #[must_use]
    pub fn display_for(self, name: &str) -> Option<String> {
        match (self.lo, self.hi) {
            (Some(a), Some(b)) if a == b => Some(format!("{name} == {a}")),
            (Some(a), Some(b)) => Some(format!("{name} in {a}..={b}")),
            (Some(a), None) => Some(format!("{name} >= {a}")),
            (None, Some(b)) => Some(format!("{name} <= {b}")),
            (None, None) => None,
        }
    }
}

/// Compares lower bounds where `None` is `-∞`.
const fn lt_lo(a: Option<i128>, b: Option<i128>) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => x < y,
        _ => false,
    }
}

/// Compares upper bounds where `None` is `+∞`.
const fn gt_hi(a: Option<i128>, b: Option<i128>) -> bool {
    match (a, b) {
        (None, Some(_)) => true,
        (Some(x), Some(y)) => x > y,
        _ => false,
    }
}

/// Canonical root of an addressable place without dynamic index projections.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlaceBaseKey {
    Local(usize),
    Deref(usize),
}

/// Canonical key for a local, dereferenced pointer parameter, or struct field chain.
/// Places containing dynamic `Projection::Index` return `None` so array elements are
/// never unsafely conflated.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlaceKey {
    pub base: PlaceBaseKey,
    pub fields: Vec<usize>,
}

impl PlaceKey {
    #[must_use]
    pub fn from_place(place: &Place) -> Option<Self> {
        let base = match place.base {
            PlaceBase::Local(id) => PlaceBaseKey::Local(id.0),
            PlaceBase::Deref(id) => PlaceBaseKey::Deref(id.0),
            PlaceBase::Global(_) => return None,
        };
        let mut fields = Vec::new();
        for proj in &place.projections {
            match proj {
                Projection::Field { field_idx, .. } => fields.push(*field_idx),
                Projection::Index { .. } | Projection::RefDeref { .. } => return None,
            }
        }
        Some(Self { base, fields })
    }

    #[must_use]
    pub const fn base_local_id(&self) -> MirLocalId {
        match self.base {
            PlaceBaseKey::Local(id) | PlaceBaseKey::Deref(id) => MirLocalId(id),
        }
    }

    /// True if writing to `written` may overwrite `self`.
    #[must_use]
    pub fn overlaps_write(&self, written: &Self) -> bool {
        if self.base != written.base {
            return false;
        }
        let min_len = self.fields.len().min(written.fields.len());
        self.fields[..min_len] == written.fields[..min_len]
    }
}

/// Identifies one variant of an `Option`, `Result`, or user `Enum`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PayloadVariant {
    OptionNone,
    OptionSome,
    ResultOk,
    ResultErr,
    Enum { enum_id: usize, variant_idx: usize },
}

impl PayloadVariant {
    #[must_use]
    pub const fn tag_value(self) -> i128 {
        match self {
            Self::OptionNone | Self::ResultOk => 0,
            Self::OptionSome | Self::ResultErr => 1,
            Self::Enum { variant_idx, .. } => variant_idx as i128,
        }
    }

    #[must_use]
    pub const fn from_payload_kind(kind: proto_mir::PayloadKind) -> Self {
        match kind {
            proto_mir::PayloadKind::OptionSome => Self::OptionSome,
            proto_mir::PayloadKind::ResultOk => Self::ResultOk,
            proto_mir::PayloadKind::ResultErr => Self::ResultErr,
            proto_mir::PayloadKind::Enum {
                enum_id,
                variant_idx,
            } => Self::Enum {
                enum_id: enum_id.0,
                variant_idx,
            },
        }
    }
}

/// Which scalar projection of a place/payload/parameter a symbol represents.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SymLeaf {
    Value,
    Len,
    Tag,
}

/// Lists all variants of an `Option`, `Result`, or `Enum` `MirType`.
#[must_use]
pub fn variants_of_type(ty: &MirType, module: &MirModule) -> Vec<PayloadVariant> {
    match ty {
        MirType::Option(_) => vec![PayloadVariant::OptionNone, PayloadVariant::OptionSome],
        MirType::Result { .. } => vec![PayloadVariant::ResultOk, PayloadVariant::ResultErr],
        MirType::Enum(eid) => module
            .enums
            .get(eid.0)
            .map(|e| {
                (0..e.variants.len())
                    .map(|variant_idx| PayloadVariant::Enum {
                        enum_id: eid.0,
                        variant_idx,
                    })
                    .collect()
            })
            .unwrap_or_default(),
        _ => Vec::new(),
    }
}

/// A tracked mathematical integer symbol in `CoreState`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sym {
    /// Integer value stored in a place (`local`, `*ptr`, `s.field`, ...).
    Place(PlaceKey),
    /// Non-negative length `.len` of a view, string, or fixed array place.
    Len(PlaceKey),
    /// Variant discriminant tag of an enum, `Option`, or `Result` place.
    Tag(PlaceKey),
    /// Payload scalar/len/tag inside a tagged variant of `place` (only stored inside
    /// `VariantState::Reachable` conditioned on `Tag(place) == variant.tag_value()`).
    Payload {
        place: PlaceKey,
        variant: PayloadVariant,
        field_idx: usize,
        subfields: Vec<usize>,
        leaf: SymLeaf,
    },
    /// Immutable ghost snapshot of a parameter's value/field/len/tag at function entry,
    /// used to compute relational postconditions (`post(x) == pre(x) + 1`, `ret < pre(xs.len)`).
    EntryParam {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: SymLeaf,
    },
    /// Ephemeral pre-call snapshot symbol used ONLY inside `transfer_call` and
    /// immediately forgotten before returning.
    CallPre {
        idx: usize,
        is_len_or_tag: bool,
        int_kind: Option<IntKind>,
    },
}

impl Sym {
    #[must_use]
    pub const fn place_key(&self) -> Option<&PlaceKey> {
        match self {
            Self::Place(pk) | Self::Len(pk) | Self::Tag(pk) => Some(pk),
            Self::Payload { place, .. } => Some(place),
            Self::EntryParam { .. } | Self::CallPre { .. } => None,
        }
    }

    #[must_use]
    pub const fn base_local_id(&self) -> Option<MirLocalId> {
        match self.place_key() {
            Some(pk) => Some(pk.base_local_id()),
            None => None,
        }
    }

    #[must_use]
    pub const fn is_payload(&self) -> bool {
        matches!(self, Self::Payload { .. })
    }
}

/// Lightweight exact affine/division definition tracked for patterns such as
/// binary search midpoint `lo + (hi - lo) / 2`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprDef {
    /// `sym == a - b` (exact mathematical difference).
    Sub(Sym, Sym),
    /// `sym == a / k` (exact truncating division by constant `k >= 2`).
    DivConst(Sym, i128),
}

impl ExprDef {
    #[must_use]
    pub fn mentions(&self, pred: &impl Fn(&Sym) -> bool) -> bool {
        match self {
            Self::Sub(a, b) => pred(a) || pred(b),
            Self::DivConst(a, _) => pred(a),
        }
    }
}

/// Static function-level context used by domain operations.
pub struct FnEnv<'a> {
    pub module: &'a MirModule,
    pub func: &'a MirFn,
    /// Locals whose address is ever taken via `Operand::AddrOf(PlaceBase::Local(id))`.
    pub addr_taken_locals: HashSet<MirLocalId>,
    /// Number of locals with `MirType::Ptr(_)` in this function.
    pub ptr_local_count: usize,
    /// Human-readable alias for temps holding `Rvalue::Len { place }` (e.g. `a.len`).
    pub temp_len_names: BTreeMap<MirLocalId, String>,
    /// For each local holding a `mut fn` value: `Some(places)` lists the exact outer places
    /// mutated by its closure(s) (empty for `own` closures); `None` means unknown origin.
    pub closure_mut_targets: BTreeMap<MirLocalId, Option<Vec<Place>>>,
}

impl<'a> FnEnv<'a> {
    /// Resolves a struct field chain starting from `ty`.
    #[must_use]
    pub fn field_chain_type(&self, mut cur: &'a MirType, fields: &[usize]) -> Option<&'a MirType> {
        for &fidx in fields {
            match cur {
                MirType::Struct(sid) => {
                    cur = &self.module.structs.get(sid.0)?.fields.get(fidx)?.ty;
                }
                _ => return None,
            }
        }
        Some(cur)
    }

    /// Resolves the `MirType` of a `PlaceKey`.
    #[must_use]
    pub fn place_type(&self, pk: &PlaceKey) -> Option<&'a MirType> {
        let loc = self.func.locals.get(pk.base_local_id().0)?;
        let cur: &'a MirType = match pk.base {
            PlaceBaseKey::Local(_) => &loc.ty,
            PlaceBaseKey::Deref(_) => match &loc.ty {
                MirType::Ptr(inner) => inner.as_ref(),
                other => other,
            },
        };
        self.field_chain_type(cur, &pk.fields)
    }

    /// Resolves the `MirType` of a variant payload field (plus optional struct subfield chain).
    #[must_use]
    pub fn payload_type(
        &self,
        place: &PlaceKey,
        variant: PayloadVariant,
        field_idx: usize,
        subfields: &[usize],
    ) -> Option<&'a MirType> {
        let base_ty = self.place_type(place)?;
        let field_ty: &'a MirType = match (base_ty, variant) {
            (MirType::Option(inner), PayloadVariant::OptionSome) if field_idx == 0 => {
                inner.as_ref()
            }
            (MirType::Result { ok, .. }, PayloadVariant::ResultOk) if field_idx == 0 => {
                ok.as_ref()
            }
            (MirType::Result { err, .. }, PayloadVariant::ResultErr) if field_idx == 0 => {
                err.as_ref()
            }
            (MirType::Enum(eid), PayloadVariant::Enum { enum_id, variant_idx })
                if eid.0 == enum_id =>
            {
                &self
                    .module
                    .enums
                    .get(eid.0)?
                    .variants
                    .get(variant_idx)?
                    .fields
                    .get(field_idx)?
                    .ty
            }
            _ => return None,
        };
        self.field_chain_type(field_ty, subfields)
    }

    /// Resolves the `MirType` of an `EntryParam` (unwrapping `MirType::Ptr` for `mut` params).
    #[must_use]
    pub fn entry_param_type(&self, param_idx: usize, fields: &[usize]) -> Option<&'a MirType> {
        let lid = *self.func.params.get(param_idx)?;
        let loc = self.func.locals.get(lid.0)?;
        let base_ty: &'a MirType = match &loc.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        };
        self.field_chain_type(base_ty, fields)
    }

    /// Returns the static type-level value interval for `sym`.
    #[must_use]
    pub fn sym_type_bounds(&self, sym: &Sym) -> Interval {
        match sym {
            Sym::Place(pk) => self
                .place_type(pk)
                .map_or(Interval::TOP, Interval::from_mir_type),
            Sym::Len(pk) => match self.place_type(pk) {
                Some(MirType::Array { len, .. }) => {
                    Interval::exact(i128::try_from(*len).unwrap_or(0))
                }
                _ => Interval::at_least(0),
            },
            Sym::Tag(_) => Interval::at_least(0),
            Sym::Payload {
                place,
                variant,
                field_idx,
                subfields,
                leaf,
            } => match leaf {
                SymLeaf::Value => self
                    .payload_type(place, *variant, *field_idx, subfields)
                    .map_or(Interval::TOP, Interval::from_mir_type),
                SymLeaf::Len => match self.payload_type(place, *variant, *field_idx, subfields) {
                    Some(MirType::Array { len, .. }) => {
                        Interval::exact(i128::try_from(*len).unwrap_or(0))
                    }
                    _ => Interval::at_least(0),
                },
                SymLeaf::Tag => Interval::at_least(0),
            },
            Sym::EntryParam {
                param_idx,
                fields,
                leaf,
            } => match leaf {
                SymLeaf::Value => self
                    .entry_param_type(*param_idx, fields)
                    .map_or(Interval::TOP, Interval::from_mir_type),
                SymLeaf::Len => match self.entry_param_type(*param_idx, fields) {
                    Some(MirType::Array { len, .. }) => {
                        Interval::exact(i128::try_from(*len).unwrap_or(0))
                    }
                    _ => Interval::at_least(0),
                },
                SymLeaf::Tag => Interval::at_least(0),
            },
            Sym::CallPre {
                is_len_or_tag,
                int_kind,
                ..
            } => {
                if *is_len_or_tag {
                    Interval::at_least(0)
                } else {
                    int_kind.map_or(Interval::TOP, Interval::from_int_kind)
                }
            }
        }
    }

    /// Returns the `IntKind` of `sym` if it represents a runtime integer value.
    #[must_use]
    pub fn sym_int_kind(&self, sym: &Sym) -> Option<IntKind> {
        match sym {
            Sym::Place(pk) => self.place_type(pk)?.as_int(),
            Sym::Len(_) | Sym::Tag(_) => Some(IntKind::Int),
            Sym::Payload {
                place,
                variant,
                field_idx,
                subfields,
                leaf,
            } => match leaf {
                SymLeaf::Value => self
                    .payload_type(place, *variant, *field_idx, subfields)?
                    .as_int(),
                SymLeaf::Len | SymLeaf::Tag => Some(IntKind::Int),
            },
            Sym::EntryParam {
                param_idx,
                fields,
                leaf,
            } => match leaf {
                SymLeaf::Value => self.entry_param_type(*param_idx, fields)?.as_int(),
                SymLeaf::Len | SymLeaf::Tag => Some(IntKind::Int),
            },
            Sym::CallPre {
                is_len_or_tag,
                int_kind,
                ..
            } => {
                if *is_len_or_tag {
                    Some(IntKind::Int)
                } else {
                    *int_kind
                }
            }
        }
    }

    /// Returns whether every runtime value of `sym` is guaranteed to lie inside
    /// `[MIN_T, MAX_T]` of `target` on every target width `W >= 32`.
    #[must_use]
    pub fn is_target_valid_for(&self, sym: &Sym, target: IntKind) -> bool {
        self.sym_int_kind(sym)
            .is_some_and(|k| k.can_widen_to(target))
    }

    /// Returns true if `sym` is backed by a compiler-generated temporary local
    /// (not a user variable and not a `.len` alias), or an internal tag/payload/snapshot symbol.
    #[must_use]
    pub fn is_temp_place_sym(&self, sym: &Sym) -> bool {
        match sym {
            Sym::Place(pk) => {
                let loc = &self.func.locals[pk.base_local_id().0];
                loc.is_temp && !self.temp_len_names.contains_key(&loc.id)
            }
            Sym::Len(_) => false,
            Sym::Tag(_) | Sym::Payload { .. } | Sym::EntryParam { .. } | Sym::CallPre { .. } => {
                true
            }
        }
    }

    /// Formats a `PlaceKey` in readable programmer syntax (e.g. `self.pos`, `a`).
    #[must_use]
    pub fn format_place_key(&self, pk: &PlaceKey) -> String {
        let loc = &self.func.locals[pk.base_local_id().0];
        let mut s = if loc.is_temp && pk.fields.is_empty() {
            if let Some(src) = &loc.source_expr {
                return src.clone();
            }
            if let Some(alias) = self.temp_len_names.get(&loc.id) {
                return alias.clone();
            }
            loc.name.clone()
        } else if loc.is_temp {
            loc.source_expr.clone().unwrap_or_else(|| loc.name.clone())
        } else {
            loc.name.clone()
        };
        let mut cur_ty: Option<&MirType> = Some(match pk.base {
            PlaceBaseKey::Local(_) => &loc.ty,
            PlaceBaseKey::Deref(_) => match &loc.ty {
                MirType::Ptr(inner) => inner.as_ref(),
                other => other,
            },
        });
        for &fidx in &pk.fields {
            if let Some(MirType::Struct(sid)) = cur_ty
                && let Some(st) = self.module.structs.get(sid.0)
                && let Some(field) = st.fields.get(fidx)
            {
                s.push('.');
                s.push_str(&field.name);
                cur_ty = Some(&field.ty);
            } else {
                s.push_str(&format!(".{fidx}"));
                cur_ty = None;
            }
        }
        s
    }
}

/// Provenance metadata recording which 1-based source line established each fact.
/// Kept boxed so `CoreState` / `AbsState` stay compact; ignored by `PartialEq` and lattice ops.
#[derive(Debug, Clone, Default)]
pub struct Provenance {
    /// Current 1-based source line being transferred (`0` = implicit/unknown).
    pub cur_line: u32,
    /// Source line where each symbol's lower bound was last tightened.
    pub lo_line: BTreeMap<Sym, u32>,
    /// Source line where each symbol's upper bound was last tightened.
    pub hi_line: BTreeMap<Sym, u32>,
    /// Source line where each difference bound `x - y <= c` was established.
    pub diff_line: BTreeMap<(Sym, Sym), u32>,
    /// Source line where each constant disequality `x != c` was established.
    pub diseq_const_line: BTreeMap<(Sym, i128), u32>,
    /// Source line where each symbolic disequality `x != y` was established.
    pub diseq_sym_line: BTreeMap<(Sym, Sym), u32>,
}

/// Core relational numeric abstract state (always represents a non-empty set of states;
/// unreachability / Bottom is represented by `Option<CoreState>::None`).
#[derive(Debug, Clone, Default)]
pub struct CoreState {
    /// Tightened intervals per symbol (only stored when tighter than `sym_type_bounds`).
    pub intervals: BTreeMap<Sym, Interval>,
    /// Closed upper bounds `x - y <= c` (i.e., `x <= y + c`) for `x != y`.
    pub diffs: BTreeMap<(Sym, Sym), i128>,
    /// Known disequalities `x != c`.
    pub diseqs_const: BTreeSet<(Sym, i128)>,
    /// Known disequalities `x != y` (stored canonically with `x < y`).
    pub diseqs_sym: BTreeSet<(Sym, Sym)>,
    /// Lightweight symbolic expression definitions for midpoint/difference reasoning.
    pub expr_defs: BTreeMap<Sym, ExprDef>,
    /// Boxed provenance metadata (ignored by `PartialEq` / lattice ordering).
    pub prov: Box<Provenance>,
}

impl PartialEq for CoreState {
    fn eq(&self, other: &Self) -> bool {
        self.intervals == other.intervals
            && self.diffs == other.diffs
            && self.diseqs_const == other.diseqs_const
            && self.diseqs_sym == other.diseqs_sym
            && self.expr_defs == other.expr_defs
    }
}

impl Eq for CoreState {}

fn non_zero_line(line: u32) -> Option<u32> {
    (line != 0).then_some(line)
}

fn merge_lines(a: Option<u32>, b: Option<u32>) -> Option<u32> {
    match (a, b) {
        (Some(la), Some(lb)) if la == lb => Some(la),
        (Some(la), Some(lb)) => Some(la.min(lb)),
        _ => None,
    }
}

fn ordered_pair(a: Sym, b: Sym) -> (Sym, Sym) {
    if a <= b { (a, b) } else { (b, a) }
}

impl CoreState {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn interval_of(&self, sym: &Sym, env: &FnEnv<'_>) -> Interval {
        self.intervals
            .get(sym)
            .copied()
            .unwrap_or_else(|| env.sym_type_bounds(sym))
    }

    /// Returns an upper bound `c` such that `x - y <= c` holds in `self`, using both
    /// explicit `diffs` and interval endpoints.
    #[must_use]
    pub fn diff_bound(&self, x: &Sym, y: &Sym, env: &FnEnv<'_>) -> Option<i128> {
        if x == y {
            return Some(0);
        }
        let explicit = self.diffs.get(&(x.clone(), y.clone())).copied();
        let ix = self.interval_of(x, env);
        let iy = self.interval_of(y, env);
        let from_iv = ix
            .hi
            .zip(iy.lo)
            .and_then(|(xh, yl)| xh.checked_sub(yl));
        match (explicit, from_iv) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        }
    }

    /// Returns true iff `self` proves `x != c`.
    #[must_use]
    pub fn knows_neq_const(&self, x: &Sym, c: i128, env: &FnEnv<'_>) -> bool {
        if !self.interval_of(x, env).contains(c) {
            return true;
        }
        self.diseqs_const.contains(&(x.clone(), c))
    }

    /// Returns true iff `self` proves `x != y`.
    #[must_use]
    pub fn knows_neq_sym(&self, x: &Sym, y: &Sym, env: &FnEnv<'_>) -> bool {
        if x == y {
            return false;
        }
        if self.diff_bound(x, y, env).is_some_and(|c| c <= -1)
            || self.diff_bound(y, x, env).is_some_and(|c| c <= -1)
        {
            return true;
        }
        self.diseqs_sym.contains(&ordered_pair(x.clone(), y.clone()))
    }

    /// Checks whether `self ⊑ other` (every constraint in `other` holds in `self`).
    #[must_use]
    pub fn is_subset_of(&self, other: &Self, env: &FnEnv<'_>) -> bool {
        for (sym, &other_iv) in &other.intervals {
            if !self.interval_of(sym, env).is_subset_of(other_iv) {
                return false;
            }
        }
        for ((x, y), &c_other) in &other.diffs {
            if !self.diff_bound(x, y, env).is_some_and(|c| c <= c_other) {
                return false;
            }
        }
        for (s, c) in &other.diseqs_const {
            if !self.knows_neq_const(s, *c, env) {
                return false;
            }
        }
        for (x, y) in &other.diseqs_sym {
            if !self.knows_neq_sym(x, y, env) {
                return false;
            }
        }
        for (s, def) in &other.expr_defs {
            if self.expr_defs.get(s) != Some(def) {
                return false;
            }
        }
        true
    }

    /// Tightens `sym`'s interval by intersecting with `iv`, propagating along `diffs`.
    /// Returns `false` if the state becomes contradictory (`Bottom`).
    pub fn tighten_interval(&mut self, sym: &Sym, iv: Interval, env: &FnEnv<'_>) -> bool {
        let mut worklist = vec![(sym.clone(), iv)];
        let max_steps = self.diffs.len().saturating_mul(2) + 32;
        let mut steps = 0usize;

        while let Some((cur_sym, req_iv)) = worklist.pop() {
            steps += 1;
            if steps > max_steps {
                break;
            }
            let type_b = env.sym_type_bounds(&cur_sym);
            let old = self.interval_of(&cur_sym, env);
            let Some(mut next) = old.intersect(req_iv).and_then(|v| v.intersect(type_b)) else {
                return false;
            };

            // Apply known constant disequalities at interval endpoints.
            loop {
                let mut tightened_end = false;
                if let Some(lo) = next.lo
                    && self.diseqs_const.contains(&(cur_sym.clone(), lo))
                {
                    let Some(new_lo) = lo.checked_add(1) else {
                        return false;
                    };
                    let Some(n) = next.intersect(Interval::at_least(new_lo)) else {
                        return false;
                    };
                    next = n;
                    tightened_end = true;
                }
                if let Some(hi) = next.hi
                    && self.diseqs_const.contains(&(cur_sym.clone(), hi))
                {
                    let Some(new_hi) = hi.checked_sub(1) else {
                        return false;
                    };
                    let Some(n) = next.intersect(Interval::at_most(new_hi)) else {
                        return false;
                    };
                    next = n;
                    tightened_end = true;
                }
                if !tightened_end {
                    break;
                }
            }

            if next == old {
                continue;
            }
            if self.prov.cur_line != 0 {
                if next.lo != old.lo && next.lo != type_b.lo {
                    self.prov.lo_line.insert(cur_sym.clone(), self.prov.cur_line);
                }
                if next.hi != old.hi && next.hi != type_b.hi {
                    self.prov.hi_line.insert(cur_sym.clone(), self.prov.cur_line);
                }
            }
            if next == type_b {
                self.intervals.remove(&cur_sym);
                self.prov.lo_line.remove(&cur_sym);
                self.prov.hi_line.remove(&cur_sym);
            } else {
                self.intervals.insert(cur_sym.clone(), next);
            }

            // Propagate interval bounds through `diffs`:
            // (cur_sym, v) <= c  =>  v >= cur_sym - c >= next.lo - c
            // (u, cur_sym) <= c  =>  u <= cur_sym + c <= next.hi + c
            let mut prop = Vec::new();
            for ((u, v), &c) in &self.diffs {
                if u == &cur_sym
                    && let Some(lo) = next.lo
                    && let Some(v_lo) = lo.checked_sub(c)
                {
                    prop.push((v.clone(), Interval::at_least(v_lo)));
                }
                if v == &cur_sym
                    && let Some(hi) = next.hi
                    && let Some(u_hi) = hi.checked_add(c)
                {
                    prop.push((u.clone(), Interval::at_most(u_hi)));
                }
            }
            worklist.extend(prop);
        }
        true
    }

    /// Adds the constraint `x - y <= c` (i.e., `x <= y + c`) and maintains transitive closure.
    /// Returns `false` if the state becomes contradictory (`Bottom`).
    pub fn add_diff(&mut self, x: Sym, y: Sym, mut c: i128, env: &FnEnv<'_>) -> bool {
        if x == y {
            return c >= 0;
        }
        if c == 0 && self.diseqs_sym.contains(&ordered_pair(x.clone(), y.clone())) {
            c = -1;
        }
        if let Some(&old) = self.diffs.get(&(x.clone(), y.clone()))
            && old <= c
        {
            return true;
        }
        if let Some(&rev) = self.diffs.get(&(y.clone(), x.clone())) {
            if c.checked_add(rev).is_some_and(|sum| sum < 0) {
                return false;
            }
            if c == 0 && rev == 0 && self.diseqs_sym.contains(&ordered_pair(x.clone(), y.clone())) {
                return false;
            }
        }

        // Collect neighbors before inserting so we compute exact 1-edge incremental closure.
        let mut incoming: Vec<(Sym, i128, u32)> = Vec::new();
        let mut outgoing: Vec<(Sym, i128, u32)> = Vec::new();
        for ((u, v), &w) in &self.diffs {
            let l = self.prov.diff_line.get(&(u.clone(), v.clone())).copied().unwrap_or(0);
            if v == &x && u != &y {
                incoming.push((u.clone(), w, l));
            }
            if u == &y && v != &x {
                outgoing.push((v.clone(), w, l));
            }
        }

        let cur_l = self.prov.cur_line;
        let mut new_edges: Vec<(Sym, Sym, i128, u32)> = Vec::with_capacity(
            1 + incoming.len() + outgoing.len() + incoming.len().saturating_mul(outgoing.len()).min(64),
        );
        new_edges.push((x.clone(), y.clone(), c, cur_l));
        for &(ref u, c1, l1) in &incoming {
            if let Some(w) = c1.checked_add(c) {
                let edge_l = if c == 0 && l1 != 0 { l1 } else { cur_l };
                new_edges.push((u.clone(), y.clone(), w, edge_l));
            }
        }
        for &(ref v, c2, l2) in &outgoing {
            if let Some(w) = c.checked_add(c2) {
                let edge_l = if c == 0 && l2 != 0 { l2 } else { cur_l };
                new_edges.push((x.clone(), v.clone(), w, edge_l));
            }
        }
        for &(ref u, c1, l1) in &incoming {
            for &(ref v, c2, l2) in &outgoing {
                if let Some(w) = c1.checked_add(c).and_then(|s| s.checked_add(c2)) {
                    if u == v {
                        if w < 0 {
                            return false;
                        }
                    } else {
                        let edge_l = if c == 0 && l1 != 0 && l2 == 0 {
                            l1
                        } else if c == 0 && l2 != 0 && l1 == 0 {
                            l2
                        } else {
                            cur_l
                        };
                        new_edges.push((u.clone(), v.clone(), w, edge_l));
                    }
                }
            }
        }

        let mut interval_updates: Vec<(Sym, Interval)> = Vec::new();
        for (u, v, mut w, edge_l) in new_edges {
            if u == v {
                if w < 0 {
                    return false;
                }
                continue;
            }
            if w == 0 && self.diseqs_sym.contains(&ordered_pair(u.clone(), v.clone())) {
                w = -1;
            }
            if let Some(&rev) = self.diffs.get(&(v.clone(), u.clone())) {
                if w.checked_add(rev).is_some_and(|sum| sum < 0) {
                    return false;
                }
                if w == 0
                    && rev == 0
                    && self.diseqs_sym.contains(&ordered_pair(u.clone(), v.clone()))
                {
                    return false;
                }
            }
            let key = (u.clone(), v.clone());
            let should_insert = match self.diffs.get(&key) {
                Some(&old) => w < old,
                None => self.diffs.len() < MAX_DIFFS || (u == x && v == y),
            };
            if should_insert {
                if edge_l != 0 {
                    self.prov.diff_line.insert(key.clone(), edge_l);
                }
                self.diffs.insert(key, w);
                let iu = self.interval_of(&u, env);
                let iv = self.interval_of(&v, env);
                if let Some(v_hi) = iv.hi
                    && let Some(u_hi) = v_hi.checked_add(w)
                {
                    interval_updates.push((u.clone(), Interval::at_most(u_hi)));
                }
                if let Some(u_lo) = iu.lo
                    && let Some(v_lo) = u_lo.checked_sub(w)
                {
                    interval_updates.push((v.clone(), Interval::at_least(v_lo)));
                }
            }
        }

        for (sym, iv) in interval_updates {
            if !self.tighten_interval(&sym, iv, env) {
                return false;
            }
        }
        true
    }

    /// Adds `x == y + c` (i.e., `x - y <= c` and `y - x <= -c`).
    pub fn add_eq_offset(&mut self, x: Sym, y: Sym, c: i128, env: &FnEnv<'_>) -> bool {
        if !self.add_diff(x.clone(), y.clone(), c, env) {
            return false;
        }
        if let Some(neg_c) = c.checked_neg()
            && !self.add_diff(y, x, neg_c, env)
        {
            return false;
        }
        true
    }

    /// Adds `sym != c`. Returns `false` if contradictory.
    pub fn add_neq_const(&mut self, sym: Sym, c: i128, env: &FnEnv<'_>) -> bool {
        let iv = self.interval_of(&sym, env);
        if iv.as_exact() == Some(c) {
            return false;
        }
        if !iv.contains(c) {
            return true;
        }
        if self.diseqs_const.insert((sym.clone(), c)) && self.prov.cur_line != 0 {
            self.prov
                .diseq_const_line
                .insert((sym.clone(), c), self.prov.cur_line);
        }
        if iv.lo == Some(c) {
            let Some(new_lo) = c.checked_add(1) else {
                return false;
            };
            if !self.tighten_interval(&sym, Interval::at_least(new_lo), env) {
                return false;
            }
        }
        if iv.hi == Some(c) {
            let Some(new_hi) = c.checked_sub(1) else {
                return false;
            };
            if !self.tighten_interval(&sym, Interval::at_most(new_hi), env) {
                return false;
            }
        }
        // Also propagate to symbols known equal to `sym` (`u == sym`).
        let equals: Vec<Sym> = self
            .diffs
            .iter()
            .filter_map(|((u, v), &w)| {
                if v == &sym && w == 0 && self.diffs.get(&(sym.clone(), u.clone())) == Some(&0) {
                    Some(u.clone())
                } else {
                    None
                }
            })
            .collect();
        for u in equals {
            if self.diseqs_const.insert((u.clone(), c)) {
                if self.prov.cur_line != 0 {
                    self.prov
                        .diseq_const_line
                        .insert((u.clone(), c), self.prov.cur_line);
                }
                let uiv = self.interval_of(&u, env);
                if uiv.as_exact() == Some(c) {
                    return false;
                }
                if uiv.lo == Some(c)
                    && let Some(new_lo) = c.checked_add(1)
                    && !self.tighten_interval(&u, Interval::at_least(new_lo), env)
                {
                    return false;
                }
                if uiv.hi == Some(c)
                    && let Some(new_hi) = c.checked_sub(1)
                    && !self.tighten_interval(&u, Interval::at_most(new_hi), env)
                {
                    return false;
                }
            }
        }
        true
    }

    /// Adds `x != y`. Returns `false` if contradictory.
    pub fn add_neq_sym(&mut self, x: Sym, y: Sym, env: &FnEnv<'_>) -> bool {
        if x == y {
            return false;
        }
        let xy_le = self.diff_bound(&x, &y, env).is_some_and(|c| c <= 0);
        let yx_le = self.diff_bound(&y, &x, env).is_some_and(|c| c <= 0);
        if xy_le && yx_le {
            return false;
        }
        let pair = ordered_pair(x.clone(), y.clone());
        if self.diseqs_sym.insert(pair.clone()) && self.prov.cur_line != 0 {
            self.prov.diseq_sym_line.insert(pair, self.prov.cur_line);
        }
        if xy_le {
            return self.add_diff(x, y, -1, env);
        }
        if yx_le {
            return self.add_diff(y, x, -1, env);
        }
        if let Some(c) = self.interval_of(&y, env).as_exact() {
            return self.add_neq_const(x, c, env);
        }
        if let Some(c) = self.interval_of(&x, env).as_exact() {
            return self.add_neq_const(y, c, env);
        }
        true
    }

    /// Shifts a symbol in place: `sym := sym + delta` (for provably non-wrapping arithmetic).
    pub fn shift_sym_in_place(&mut self, sym: &Sym, delta: i128, env: &FnEnv<'_>) {
        // Drop any expr_defs mentioning `sym` (the old symbolic definition is stale).
        self.expr_defs
            .retain(|k, def| k != sym && !def.mentions(&|s| s == sym));

        let type_b = env.sym_type_bounds(sym);
        let old_iv = self.interval_of(sym, env);
        let shifted = old_iv.add(Interval::exact(delta));
        if let Some(clamped) = shifted.intersect(type_b) {
            if clamped == type_b {
                self.intervals.remove(sym);
            } else {
                self.intervals.insert(sym.clone(), clamped);
            }
        } else {
            self.intervals.remove(sym);
        }

        // Transform difference bounds:
        // (sym, v) <= d  =>  (sym + delta) - v <= d + delta
        // (u, sym) <= d  =>  u - (sym + delta) <= d - delta
        let old_diffs = std::mem::take(&mut self.diffs);
        let old_diff_lines = std::mem::take(&mut self.prov.diff_line);
        for ((u, v), d) in old_diffs {
            let src_line = old_diff_lines.get(&(u.clone(), v.clone())).copied();
            if &u == sym {
                if let Some(nd) = d.checked_add(delta) {
                    if let Some(l) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diff_line.insert((u.clone(), v.clone()), l);
                    }
                    self.diffs.insert((u, v), nd);
                }
            } else if &v == sym {
                if let Some(nd) = d.checked_sub(delta) {
                    if let Some(l) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diff_line.insert((u.clone(), v.clone()), l);
                    }
                    self.diffs.insert((u, v), nd);
                }
            } else {
                if let Some(l) = src_line {
                    self.prov.diff_line.insert((u.clone(), v.clone()), l);
                }
                self.diffs.insert((u, v), d);
            }
        }

        // Transform constant disequalities: `sym != c` => `sym_new != c + delta`.
        let old_dc = std::mem::take(&mut self.diseqs_const);
        let old_dc_lines = std::mem::take(&mut self.prov.diseq_const_line);
        for (s, c) in old_dc {
            let src_line = old_dc_lines.get(&(s.clone(), c)).copied();
            if &s == sym {
                if let Some(nc) = c.checked_add(delta) {
                    if let Some(l) = src_line.or_else(|| non_zero_line(self.prov.cur_line)) {
                        self.prov.diseq_const_line.insert((s.clone(), nc), l);
                    }
                    self.diseqs_const.insert((s, nc));
                }
            } else {
                if let Some(l) = src_line {
                    self.prov.diseq_const_line.insert((s.clone(), c), l);
                }
                self.diseqs_const.insert((s, c));
            }
        }

        // Drop symbolic disequalities mentioning `sym` (shifting may make them equal).
        self.diseqs_sym.retain(|(a, b)| a != sym && b != sym);
        self.prov
            .diseq_sym_line
            .retain(|(a, b), _| a != sym && b != sym);
    }

    /// Forgets all facts mentioning any symbol matching `pred`.
    /// Because `diffs` is kept transitively closed, forgetting a temporary preserves
    /// all derived relations between surviving symbols.
    pub fn forget_matching(&mut self, pred: impl Fn(&Sym) -> bool) {
        self.intervals.retain(|s, _| !pred(s));
        self.diffs.retain(|(u, v), _| !pred(u) && !pred(v));
        self.diseqs_const.retain(|(s, _)| !pred(s));
        self.diseqs_sym.retain(|(a, b)| !pred(a) && !pred(b));
        self.expr_defs
            .retain(|k, def| !pred(k) && !def.mentions(&pred));
        self.prov.lo_line.retain(|s, _| !pred(s));
        self.prov.hi_line.retain(|s, _| !pred(s));
        self.prov.diff_line.retain(|(u, v), _| !pred(u) && !pred(v));
        self.prov.diseq_const_line.retain(|(s, _), _| !pred(s));
        self.prov.diseq_sym_line.retain(|(a, b), _| !pred(a) && !pred(b));
    }

    /// Least upper bound of two non-bottom `CoreState`s.
    #[must_use]
    pub fn join(&self, other: &Self, env: &FnEnv<'_>) -> Self {
        let mut out = Self::new();

        // Intervals: a key missing from either map means `sym_type_bounds(s)`,
        // so only keys present in both can remain tighter than `sym_type_bounds(s)`.
        for (s, &ia) in &self.intervals {
            if let Some(&ib) = other.intervals.get(s) {
                let joined = ia.join(ib);
                let type_b = env.sym_type_bounds(s);
                if joined != type_b {
                    out.intervals.insert(s.clone(), joined);
                    if joined.lo != type_b.lo
                        && let Some(l) = merge_lines(
                            self.prov.lo_line.get(s).copied(),
                            other.prov.lo_line.get(s).copied(),
                        )
                    {
                        out.prov.lo_line.insert(s.clone(), l);
                    }
                    if joined.hi != type_b.hi
                        && let Some(l) = merge_lines(
                            self.prov.hi_line.get(s).copied(),
                            other.prov.hi_line.get(s).copied(),
                        )
                    {
                        out.prov.hi_line.insert(s.clone(), l);
                    }
                }
            }
        }

        // Differences: keep `(x, y)` if bounded in both states (via explicit diff or intervals),
        // and discover new relational invariants (such as `count <= i` for loop counters) when
        // both branches satisfy a tighter difference bound than their joined intervals imply.
        let mut diff_keys: BTreeSet<(Sym, Sym)> = self.diffs.keys().cloned().collect();
        diff_keys.extend(other.diffs.keys().cloned());
        for (x, y) in diff_keys {
            if let (Some(ca), Some(cb)) = (self.diff_bound(&x, &y, env), other.diff_bound(&x, &y, env)) {
                let key = (x, y);
                if let Some(l) = merge_lines(
                    self.prov.diff_line.get(&key).copied(),
                    other.prov.diff_line.get(&key).copied(),
                ) {
                    out.prov.diff_line.insert(key.clone(), l);
                }
                out.diffs.insert(key, ca.max(cb));
            }
        }
        let shared_syms: Vec<&Sym> = out.intervals.keys().collect();
        if shared_syms.len() <= 24 {
            for (ix, &x) in shared_syms.iter().enumerate() {
                let x_iv = out.intervals[x];
                for (iy, &y) in shared_syms.iter().enumerate() {
                    if ix == iy || out.diffs.len() >= MAX_DIFFS {
                        continue;
                    }
                    if out.diffs.contains_key(&(x.clone(), y.clone())) {
                        continue;
                    }
                    if let (Some(ca), Some(cb)) =
                        (self.diff_bound(x, y, env), other.diff_bound(x, y, env))
                    {
                        let c = ca.max(cb);
                        let y_iv = out.intervals[y];
                        let iv_implied = x_iv
                            .hi
                            .and_then(|xh| y_iv.lo.and_then(|yl| xh.checked_sub(yl)));
                        if iv_implied.is_none_or(|imp| c < imp) {
                            out.diffs.insert((x.clone(), y.clone()), c);
                        }
                    }
                }
            }
        }

        // Constant disequalities: keep any `(s, c)` that holds in both states,
        // plus preserve `s != 0` and `s != -1` when excluded by both branches' intervals
        // (e.g. `if flag { d = 2 } else { d = -3 }`).
        let mut dc_candidates: BTreeSet<(Sym, i128)> = self.diseqs_const.clone();
        dc_candidates.extend(other.diseqs_const.iter().cloned());
        for s in self.intervals.keys() {
            if other.intervals.contains_key(s) {
                dc_candidates.insert((s.clone(), 0));
                dc_candidates.insert((s.clone(), -1));
            }
        }
        for (s, c) in dc_candidates {
            if self.knows_neq_const(&s, c, env)
                && other.knows_neq_const(&s, c, env)
                && out.interval_of(&s, env).contains(c)
            {
                out.diseqs_const.insert((s, c));
            }
        }

        // Symbolic disequalities.
        let mut ds_candidates: BTreeSet<(Sym, Sym)> = self.diseqs_sym.clone();
        ds_candidates.extend(other.diseqs_sym.iter().cloned());
        for (x, y) in ds_candidates {
            if self.knows_neq_sym(&x, &y, env) && other.knows_neq_sym(&x, &y, env) {
                out.diseqs_sym.insert((x, y));
            }
        }

        // Expression definitions: keep only definitions identical on both branches.
        for (s, def) in &self.expr_defs {
            if other.expr_defs.get(s) == Some(def) {
                out.expr_defs.insert(s.clone(), def.clone());
            }
        }

        out
    }

    /// Widening operator `self ∇ next` (assuming `self ⊑ next`).
    /// Strictly drops unstable bounds so fixpoint iteration terminates rapidly.
    #[must_use]
    pub fn widen(&self, next: &Self, env: &FnEnv<'_>) -> Self {
        let mut out = Self::new();

        for (s, &ia) in &self.intervals {
            if let Some(&ib) = next.intervals.get(s) {
                let bounds = env.sym_type_bounds(s);
                let widened = ia.widen(ib, bounds);
                if widened != bounds {
                    out.intervals.insert(s.clone(), widened);
                    if widened.lo == ia.lo
                        && let Some(&l) = self.prov.lo_line.get(s)
                    {
                        out.prov.lo_line.insert(s.clone(), l);
                    }
                    if widened.hi == ia.hi
                        && let Some(&l) = self.prov.hi_line.get(s)
                    {
                        out.prov.hi_line.insert(s.clone(), l);
                    }
                }
            }
        }

        for ((x, y), &ca) in &self.diffs {
            if let Some(&cb) = next.diffs.get(&(x.clone(), y.clone()))
                && cb <= ca
            {
                let key = (x.clone(), y.clone());
                if let Some(&l) = self.prov.diff_line.get(&key) {
                    out.prov.diff_line.insert(key.clone(), l);
                }
                out.diffs.insert(key, ca);
            }
        }

        for pair in &self.diseqs_const {
            if next.diseqs_const.contains(pair) {
                if let Some(&l) = self.prov.diseq_const_line.get(pair) {
                    out.prov.diseq_const_line.insert(pair.clone(), l);
                }
                out.diseqs_const.insert(pair.clone());
            }
        }

        for pair in &self.diseqs_sym {
            if next.diseqs_sym.contains(pair) {
                if let Some(&l) = self.prov.diseq_sym_line.get(pair) {
                    out.prov.diseq_sym_line.insert(pair.clone(), l);
                }
                out.diseqs_sym.insert(pair.clone());
            }
        }

        for (s, def) in &self.expr_defs {
            if next.expr_defs.get(s) == Some(def) {
                out.expr_defs.insert(s.clone(), def.clone());
            }
        }

        out
    }

    /// Intersects `self` with all constraints from `other`. Returns `false` if contradictory.
    pub fn meet_with(&mut self, other: &Self, env: &FnEnv<'_>) -> bool {
        let saved_line = self.prov.cur_line;
        for (s, &iv) in &other.intervals {
            let line = other
                .prov
                .lo_line
                .get(s)
                .or_else(|| other.prov.hi_line.get(s))
                .copied()
                .filter(|&l| l != 0)
                .unwrap_or(saved_line);
            self.prov.cur_line = line;
            if !self.tighten_interval(s, iv, env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        for ((x, y), &c) in &other.diffs {
            let key = (x.clone(), y.clone());
            let line = other
                .prov
                .diff_line
                .get(&key)
                .copied()
                .filter(|&l| l != 0)
                .unwrap_or(saved_line);
            self.prov.cur_line = line;
            if !self.add_diff(x.clone(), y.clone(), c, env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        for (s, c) in &other.diseqs_const {
            let line = other
                .prov
                .diseq_const_line
                .get(&(s.clone(), *c))
                .copied()
                .filter(|&l| l != 0)
                .unwrap_or(saved_line);
            self.prov.cur_line = line;
            if !self.add_neq_const(s.clone(), *c, env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        for (x, y) in &other.diseqs_sym {
            let line = other
                .prov
                .diseq_sym_line
                .get(&(x.clone(), y.clone()))
                .copied()
                .filter(|&l| l != 0)
                .unwrap_or(saved_line);
            self.prov.cur_line = line;
            if !self.add_neq_sym(x.clone(), y.clone(), env) {
                self.prov.cur_line = saved_line;
                return false;
            }
        }
        self.prov.cur_line = saved_line;
        for (s, def) in &other.expr_defs {
            self.expr_defs.entry(s.clone()).or_insert_with(|| def.clone());
        }
        true
    }

    /// Materializes interval-implied difference bounds between `target` and other tracked
    /// symbols (e.g., if `target == 0` and `xs.len >= 1`, inserts `target - xs.len <= -1`)
    /// so projecting out non-target intervals preserves relational inequalities.
    pub fn materialize_diffs_for(&mut self, target: &Sym, env: &FnEnv<'_>) {
        let tiv = self.interval_of(target, env);
        let others: Vec<(Sym, Interval)> = self
            .intervals
            .iter()
            .filter(|(s, _)| *s != target)
            .map(|(s, &iv)| (s.clone(), iv))
            .collect();
        for (other, oiv) in others {
            if self.diffs.len() >= MAX_DIFFS {
                break;
            }
            if let (Some(th), Some(ol)) = (tiv.hi, oiv.lo)
                && let Some(d) = th.checked_sub(ol)
            {
                let key = (target.clone(), other.clone());
                match self.diffs.get(&key) {
                    Some(&old) if old <= d => {}
                    _ => {
                        self.diffs.insert(key, d);
                    }
                }
            }
            if let (Some(oh), Some(tl)) = (oiv.hi, tiv.lo)
                && let Some(d) = oh.checked_sub(tl)
            {
                let key = (other, target.clone());
                match self.diffs.get(&key) {
                    Some(&old) if old <= d => {}
                    _ => {
                        self.diffs.insert(key, d);
                    }
                }
            }
        }
    }

    /// Extracts a compact projection keeping ONLY constraints that mention at least one
    /// symbol satisfying `is_anchor` (used to build compact `VariantState` payload states).
    #[must_use]
    pub fn project_anchored(&self, is_anchor: impl Fn(&Sym) -> bool) -> Self {
        let mut out = Self::new();
        for (s, &iv) in &self.intervals {
            if is_anchor(s) {
                out.intervals.insert(s.clone(), iv);
                if let Some(&l) = self.prov.lo_line.get(s) {
                    out.prov.lo_line.insert(s.clone(), l);
                }
                if let Some(&l) = self.prov.hi_line.get(s) {
                    out.prov.hi_line.insert(s.clone(), l);
                }
            }
        }
        for ((u, v), &c) in &self.diffs {
            if is_anchor(u) || is_anchor(v) {
                out.diffs.insert((u.clone(), v.clone()), c);
                if let Some(&l) = self.prov.diff_line.get(&(u.clone(), v.clone())) {
                    out.prov.diff_line.insert((u.clone(), v.clone()), l);
                }
            }
        }
        for (s, c) in &self.diseqs_const {
            if is_anchor(s) {
                out.diseqs_const.insert((s.clone(), *c));
                if let Some(&l) = self.prov.diseq_const_line.get(&(s.clone(), *c)) {
                    out.prov.diseq_const_line.insert((s.clone(), *c), l);
                }
            }
        }
        for (x, y) in &self.diseqs_sym {
            if is_anchor(x) || is_anchor(y) {
                out.diseqs_sym.insert((x.clone(), y.clone()));
                if let Some(&l) = self.prov.diseq_sym_line.get(&(x.clone(), y.clone())) {
                    out.prov.diseq_sym_line.insert((x.clone(), y.clone()), l);
                }
            }
        }
        out
    }

    /// Returns true iff this `CoreState` carries no non-trivial constraints.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
            && self.diffs.is_empty()
            && self.diseqs_const.is_empty()
            && self.diseqs_sym.is_empty()
            && self.expr_defs.is_empty()
    }
}

/// Facts guaranteed to hold when a boolean local is `true` vs `false`.
/// `None` means that truth value is unreachable on every path reaching this point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoolFacts {
    pub if_true: Option<CoreState>,
    pub if_false: Option<CoreState>,
}

impl BoolFacts {
    #[must_use]
    pub fn from_const(b: bool, cur: &CoreState) -> Self {
        if b {
            Self {
                if_true: Some(cur.clone()),
                if_false: None,
            }
        } else {
            Self {
                if_true: None,
                if_false: Some(cur.clone()),
            }
        }
    }

    #[must_use]
    pub fn negated(&self) -> Self {
        Self {
            if_true: self.if_false.clone(),
            if_false: self.if_true.clone(),
        }
    }

    pub fn forget_matching(&mut self, pred: &impl Fn(&Sym) -> bool) {
        if let Some(st) = &mut self.if_true {
            st.forget_matching(pred);
        }
        if let Some(st) = &mut self.if_false {
            st.forget_matching(pred);
        }
    }

    #[must_use]
    pub fn join(&self, other: &Self, env: &FnEnv<'_>) -> Self {
        Self {
            if_true: join_opt_core(&self.if_true, &other.if_true, env),
            if_false: join_opt_core(&self.if_false, &other.if_false, env),
        }
    }

    #[must_use]
    pub fn widen(&self, next: &Self, env: &FnEnv<'_>) -> Self {
        Self {
            if_true: widen_opt_core(&self.if_true, &next.if_true, env),
            if_false: widen_opt_core(&self.if_false, &next.if_false, env),
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, env: &FnEnv<'_>) -> bool {
        opt_core_subset(&self.if_true, &other.if_true, env)
            && opt_core_subset(&self.if_false, &other.if_false, env)
    }
}

fn join_opt_core(a: &Option<CoreState>, b: &Option<CoreState>, env: &FnEnv<'_>) -> Option<CoreState> {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(sa), Some(sb)) => Some(sa.join(sb, env)),
    }
}

fn widen_opt_core(
    a: &Option<CoreState>,
    b: &Option<CoreState>,
    env: &FnEnv<'_>,
) -> Option<CoreState> {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(sa), Some(sb)) => Some(sa.widen(sb, env)),
    }
}

fn opt_core_subset(a: &Option<CoreState>, b: &Option<CoreState>, env: &FnEnv<'_>) -> bool {
    match (a, b) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(sa), Some(sb)) => sa.is_subset_of(sb, env),
    }
}

/// Facts guaranteed to hold for one variant of a tagged place (`Option`, `Result`, `Enum`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VariantState {
    /// This variant is provably impossible for this place at this program point (Bottom).
    Unreachable,
    /// Whenever `Tag(place) == variant.tag_value()`, these payload-anchored facts hold.
    Reachable(CoreState),
}

/// Per-variant payload facts for a tagged place (`Option`, `Result`, `Enum`).
/// Absence of a `PayloadVariant` key means unconstrained (Top).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VariantFacts {
    pub entries: BTreeMap<PayloadVariant, VariantState>,
}

impl VariantFacts {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn forget_matching(&mut self, pred: &impl Fn(&Sym) -> bool) {
        self.entries.retain(|_, vs| match vs {
            VariantState::Unreachable => true,
            VariantState::Reachable(core) => {
                core.forget_matching(pred);
                !core.is_empty()
            }
        });
    }

    /// Remaps payload symbols when copying a tagged value from `src_pk` to `dst_pk`.
    #[must_use]
    pub fn remap_place(&self, src_pk: &PlaceKey, dst_pk: &PlaceKey) -> Self {
        let mut out = Self::new();
        for (&variant, vs) in &self.entries {
            match vs {
                VariantState::Unreachable => {
                    out.entries.insert(variant, VariantState::Unreachable);
                }
                VariantState::Reachable(core) => {
                    let remapped = remap_core_payload_place(core, src_pk, dst_pk);
                    if !remapped.is_empty() {
                        out.entries.insert(variant, VariantState::Reachable(remapped));
                    }
                }
            }
        }
        out
    }
}

fn remap_payload_sym(sym: &Sym, src_pk: &PlaceKey, dst_pk: &PlaceKey) -> Sym {
    match sym {
        Sym::Payload {
            place,
            variant,
            field_idx,
            subfields,
            leaf,
        } if place == src_pk => Sym::Payload {
            place: dst_pk.clone(),
            variant: *variant,
            field_idx: *field_idx,
            subfields: subfields.clone(),
            leaf: *leaf,
        },
        other => other.clone(),
    }
}

fn remap_core_payload_place(core: &CoreState, src_pk: &PlaceKey, dst_pk: &PlaceKey) -> CoreState {
    let mut out = CoreState::new();
    for (s, &iv) in &core.intervals {
        let ns = remap_payload_sym(s, src_pk, dst_pk);
        out.intervals.insert(ns.clone(), iv);
        if let Some(&l) = core.prov.lo_line.get(s) {
            out.prov.lo_line.insert(ns.clone(), l);
        }
        if let Some(&l) = core.prov.hi_line.get(s) {
            out.prov.hi_line.insert(ns, l);
        }
    }
    for ((u, v), &c) in &core.diffs {
        let nu = remap_payload_sym(u, src_pk, dst_pk);
        let nv = remap_payload_sym(v, src_pk, dst_pk);
        if nu != nv {
            if let Some(&l) = core.prov.diff_line.get(&(u.clone(), v.clone())) {
                out.prov.diff_line.insert((nu.clone(), nv.clone()), l);
            }
            out.diffs.insert((nu, nv), c);
        }
    }
    for (s, c) in &core.diseqs_const {
        let ns = remap_payload_sym(s, src_pk, dst_pk);
        if let Some(&l) = core.prov.diseq_const_line.get(&(s.clone(), *c)) {
            out.prov.diseq_const_line.insert((ns.clone(), *c), l);
        }
        out.diseqs_const.insert((ns, *c));
    }
    for (x, y) in &core.diseqs_sym {
        let nx = remap_payload_sym(x, src_pk, dst_pk);
        let ny = remap_payload_sym(y, src_pk, dst_pk);
        if nx != ny {
            let pair = ordered_pair(nx, ny);
            if let Some(&l) = core.prov.diseq_sym_line.get(&(x.clone(), y.clone())) {
                out.prov.diseq_sym_line.insert(pair.clone(), l);
            }
            out.diseqs_sym.insert(pair);
        }
    }
    out
}

fn effective_variant_state<'a>(
    pk: &PlaceKey,
    variant: PayloadVariant,
    vf: Option<&'a VariantFacts>,
    core: &CoreState,
    env: &FnEnv<'_>,
) -> Option<&'a VariantState> {
    if let Some(f) = vf
        && let Some(vs) = f.entries.get(&variant)
    {
        return Some(vs);
    }
    let tag_sym = Sym::Tag(pk.clone());
    let tv = variant.tag_value();
    if !core.interval_of(&tag_sym, env).contains(tv) || core.knows_neq_const(&tag_sym, tv, env) {
        static UNREACH: VariantState = VariantState::Unreachable;
        return Some(&UNREACH);
    }
    None
}

fn join_variant_facts(
    pk: &PlaceKey,
    va: Option<&VariantFacts>,
    ca: &CoreState,
    vb: Option<&VariantFacts>,
    cb: &CoreState,
    env: &FnEnv<'_>,
) -> VariantFacts {
    let mut keys: BTreeSet<PayloadVariant> = BTreeSet::new();
    if let Some(a) = va {
        keys.extend(a.entries.keys().copied());
    }
    if let Some(b) = vb {
        keys.extend(b.entries.keys().copied());
    }
    let mut out = VariantFacts::new();
    for v in keys {
        let ea = effective_variant_state(pk, v, va, ca, env);
        let eb = effective_variant_state(pk, v, vb, cb, env);
        match (ea, eb) {
            (Some(VariantState::Unreachable), Some(x))
            | (Some(x), Some(VariantState::Unreachable)) => {
                out.entries.insert(v, x.clone());
            }
            (Some(VariantState::Reachable(fa)), Some(VariantState::Reachable(fb))) => {
                let joined = fa.join(fb, env);
                if !joined.is_empty() {
                    out.entries.insert(v, VariantState::Reachable(joined));
                }
            }
            // Either side is Top -> result is Top (omitted).
            _ => {}
        }
    }
    out
}

fn widen_variant_facts(
    pk: &PlaceKey,
    va: Option<&VariantFacts>,
    ca: &CoreState,
    vb: Option<&VariantFacts>,
    cb: &CoreState,
    env: &FnEnv<'_>,
) -> VariantFacts {
    let mut keys: BTreeSet<PayloadVariant> = BTreeSet::new();
    if let Some(a) = va {
        keys.extend(a.entries.keys().copied());
    }
    if let Some(b) = vb {
        keys.extend(b.entries.keys().copied());
    }
    let mut out = VariantFacts::new();
    for v in keys {
        let ea = effective_variant_state(pk, v, va, ca, env);
        let eb = effective_variant_state(pk, v, vb, cb, env);
        match (ea, eb) {
            (Some(VariantState::Unreachable), Some(x))
            | (Some(x), Some(VariantState::Unreachable)) => {
                out.entries.insert(v, x.clone());
            }
            (Some(VariantState::Reachable(fa)), Some(VariantState::Reachable(fb))) => {
                let widened = fa.widen(fb, env);
                if !widened.is_empty() {
                    out.entries.insert(v, VariantState::Reachable(widened));
                }
            }
            _ => {}
        }
    }
    out
}

fn variant_facts_subset(
    pk: &PlaceKey,
    va: Option<&VariantFacts>,
    ca: &CoreState,
    vb: &VariantFacts,
    env: &FnEnv<'_>,
) -> bool {
    for (&v, eb) in &vb.entries {
        let ea = effective_variant_state(pk, v, va, ca, env);
        let ok = match (ea, eb) {
            (Some(VariantState::Unreachable), _) => true,
            (_, VariantState::Unreachable) => false,
            (Some(VariantState::Reachable(fa)), VariantState::Reachable(fb)) => {
                fa.is_subset_of(fb, env)
            }
            (None, VariantState::Reachable(fb)) => CoreState::new().is_subset_of(fb, env),
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Complete abstract state at a program point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbsState {
    /// Provably unreachable program point (empty set of concrete states).
    Bottom,
    /// Reachable state with relational numeric facts, live boolean branch facts,
    /// and per-variant payload facts for tagged unions (`Option`, `Result`, `Enum`).
    Live {
        core: CoreState,
        bools: BTreeMap<MirLocalId, BoolFacts>,
        variants: BTreeMap<PlaceKey, VariantFacts>,
    },
}

impl AbsState {
    #[must_use]
    pub fn top() -> Self {
        Self::Live {
            core: CoreState::new(),
            bools: BTreeMap::new(),
            variants: BTreeMap::new(),
        }
    }

    #[must_use]
    pub const fn is_bottom(&self) -> bool {
        matches!(self, Self::Bottom)
    }

    /// Invalidates all facts (in `core`, `bools`, and `variants`) for symbols
    /// matching `pred`.
    pub fn forget_matching(&mut self, pred: impl Fn(&Sym) -> bool) {
        if let Self::Live {
            core,
            bools,
            variants,
        } = self
        {
            core.forget_matching(&pred);
            for bf in bools.values_mut() {
                bf.forget_matching(&pred);
            }
            variants.retain(|pk, vf| {
                // If `pk` itself is forgotten (tag/place overwritten), drop its entire `VariantFacts`.
                if pred(&Sym::Tag(pk.clone())) || pred(&Sym::Place(pk.clone())) {
                    return false;
                }
                vf.forget_matching(&pred);
                !vf.is_empty()
            });
        }
    }

    /// Projects out dead temporary locals before traversing a CFG edge to keep states compact.
    pub fn prune_dead_temps(
        &mut self,
        live_locals: &HashSet<MirLocalId>,
        live_bools: &HashSet<MirLocalId>,
        env: &FnEnv<'_>,
    ) {
        if let Self::Live {
            core,
            bools,
            variants,
        } = self
        {
            bools.retain(|id, _| live_bools.contains(id));
            let is_dead_temp = |s: &Sym| {
                let Some(lid) = s.base_local_id() else {
                    return false;
                };
                let loc = &env.func.locals[lid.0];
                loc.is_temp
                    && !live_locals.contains(&lid)
                    && !env.addr_taken_locals.contains(&lid)
            };
            core.forget_matching(is_dead_temp);
            for bf in bools.values_mut() {
                bf.forget_matching(&is_dead_temp);
            }
            variants.retain(|pk, vf| {
                let lid = pk.base_local_id();
                let loc = &env.func.locals[lid.0];
                if loc.is_temp
                    && !live_locals.contains(&lid)
                    && !env.addr_taken_locals.contains(&lid)
                {
                    return false;
                }
                vf.forget_matching(&is_dead_temp);
                !vf.is_empty()
            });
        }
    }

    #[must_use]
    pub fn join(&self, other: &Self, env: &FnEnv<'_>) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (
                Self::Live {
                    core: ca,
                    bools: ba,
                    variants: va,
                },
                Self::Live {
                    core: cb,
                    bools: bb,
                    variants: vb,
                },
            ) => {
                let core = ca.join(cb, env);
                let mut bools = BTreeMap::new();
                for (id, bfa) in ba {
                    if let Some(bfb) = bb.get(id) {
                        bools.insert(*id, bfa.join(bfb, env));
                    }
                }
                let mut variants = BTreeMap::new();
                let mut vkeys: BTreeSet<&PlaceKey> = va.keys().collect();
                vkeys.extend(vb.keys());
                for pk in vkeys {
                    let joined = join_variant_facts(pk, va.get(pk), ca, vb.get(pk), cb, env);
                    if !joined.is_empty() {
                        variants.insert(pk.clone(), joined);
                    }
                }
                Self::Live {
                    core,
                    bools,
                    variants,
                }
            }
        }
    }

    #[must_use]
    pub fn widen(&self, next: &Self, env: &FnEnv<'_>) -> Self {
        match (self, next) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (
                Self::Live {
                    core: ca,
                    bools: ba,
                    variants: va,
                },
                Self::Live {
                    core: cb,
                    bools: bb,
                    variants: vb,
                },
            ) => {
                let core = ca.widen(cb, env);
                let mut bools = BTreeMap::new();
                for (id, bfa) in ba {
                    if let Some(bfb) = bb.get(id) {
                        bools.insert(*id, bfa.widen(bfb, env));
                    }
                }
                let mut variants = BTreeMap::new();
                let mut vkeys: BTreeSet<&PlaceKey> = va.keys().collect();
                vkeys.extend(vb.keys());
                for pk in vkeys {
                    let widened = widen_variant_facts(pk, va.get(pk), ca, vb.get(pk), cb, env);
                    if !widened.is_empty() {
                        variants.insert(pk.clone(), widened);
                    }
                }
                Self::Live {
                    core,
                    bools,
                    variants,
                }
            }
        }
    }

    #[must_use]
    pub fn is_subset_of(&self, other: &Self, env: &FnEnv<'_>) -> bool {
        match (self, other) {
            (Self::Bottom, _) => true,
            (Self::Live { .. }, Self::Bottom) => false,
            (
                Self::Live {
                    core: ca,
                    bools: ba,
                    variants: va,
                },
                Self::Live {
                    core: cb,
                    bools: bb,
                    variants: vb,
                },
            ) => {
                if !ca.is_subset_of(cb, env) {
                    return false;
                }
                for (id, bfb) in bb {
                    let Some(bfa) = ba.get(id) else {
                        return false;
                    };
                    if !bfa.is_subset_of(bfb, env) {
                        return false;
                    }
                }
                for (pk, vfb) in vb {
                    if !variant_facts_subset(pk, va.get(pk), ca, vfb, env) {
                        return false;
                    }
                }
                true
            }
        }
    }
}

/// Returns true if a value of type `container` may inline-contain a sub-object of type `needle`.
#[must_use]
pub fn type_contains(container: &MirType, needle: &MirType, module: &MirModule, depth: usize) -> bool {
    if container == needle {
        return true;
    }
    if depth == 0 {
        return true;
    }
    match container {
        MirType::Array { elem, .. } | MirType::Option(elem) => {
            type_contains(elem, needle, module, depth - 1)
        }
        MirType::Result { ok, err } => {
            type_contains(ok, needle, module, depth - 1)
                || type_contains(err, needle, module, depth - 1)
        }
        MirType::Struct(sid) => module.structs.get(sid.0).is_some_and(|s| {
            s.fields
                .iter()
                .any(|f| type_contains(&f.ty, needle, module, depth - 1))
        }),
        MirType::Enum(eid) => module.enums.get(eid.0).is_some_and(|e| {
            e.variants.iter().any(|v| {
                v.fields
                    .iter()
                    .any(|f| type_contains(&f.ty, needle, module, depth - 1))
            })
        }),
        _ => false,
    }
}

/// Returns true if two types `a` and `b` could overlap in memory (one inline-contains the other).
#[must_use]
pub fn types_may_overlap(a: &MirType, b: &MirType, module: &MirModule) -> bool {
    type_contains(a, b, module, 8) || type_contains(b, a, module, 8)
}

/// Returns true if a write of type `ty` could overwrite a `View`/`String` length field.
#[must_use]
pub fn type_may_contain_len(ty: &MirType, module: &MirModule) -> bool {
    type_may_contain_len_depth(ty, module, 8)
}

fn type_may_contain_len_depth(ty: &MirType, module: &MirModule, depth: usize) -> bool {
    if depth == 0 {
        return true;
    }
    match ty {
        MirType::View { .. } | MirType::List { .. } | MirType::String => true,
        MirType::Array { elem, .. }
        | MirType::Option(elem)
        | MirType::Ptr(elem)
        | MirType::Ref { inner: elem }
        | MirType::Lock { inner: elem } => type_may_contain_len_depth(elem, module, depth - 1),
        MirType::Result { ok, err } => {
            type_may_contain_len_depth(ok, module, depth - 1)
                || type_may_contain_len_depth(err, module, depth - 1)
        }
        MirType::Struct(sid) => module.structs.get(sid.0).is_some_and(|s| {
            s.fields
                .iter()
                .any(|f| type_may_contain_len_depth(&f.ty, module, depth - 1))
        }),
        MirType::Enum(eid) => module.enums.get(eid.0).is_some_and(|e| {
            e.variants.iter().any(|v| {
                v.fields
                    .iter()
                    .any(|f| type_may_contain_len_depth(&f.ty, module, depth - 1))
            })
        }),
        MirType::Int(_)
        | MirType::Bool
        | MirType::Void
        | MirType::Weak { .. }
        | MirType::Atomic { .. }
        | MirType::Fn { .. }
        | MirType::Env
        | MirType::Out => false,
    }
}

/// Returns true if a write of type `ty` could overwrite an `Enum`/`Option`/`Result` tag.
#[must_use]
pub fn type_may_contain_tag(ty: &MirType, module: &MirModule) -> bool {
    type_may_contain_tag_depth(ty, module, 8)
}

fn type_may_contain_tag_depth(ty: &MirType, module: &MirModule, depth: usize) -> bool {
    if depth == 0 {
        return true;
    }
    match ty {
        MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => true,
        MirType::Array { elem, .. }
        | MirType::Ptr(elem)
        | MirType::List { elem }
        | MirType::Ref { inner: elem }
        | MirType::Lock { inner: elem } => type_may_contain_tag_depth(elem, module, depth - 1),
        MirType::Struct(sid) => module.structs.get(sid.0).is_some_and(|s| {
            s.fields
                .iter()
                .any(|f| type_may_contain_tag_depth(&f.ty, module, depth - 1))
        }),
        MirType::Int(_)
        | MirType::Bool
        | MirType::String
        | MirType::Void
        | MirType::View { .. }
        | MirType::Weak { .. }
        | MirType::Atomic { .. }
        | MirType::Fn { .. }
        | MirType::Env
        | MirType::Out => false,
    }
}
