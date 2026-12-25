//! Abstract domain for the Layer 1 prover:
//! - Target-independent integer intervals (`i128`, unbounded for `int`)
//! - Closed sparse difference-bound constraints (`x - y <= c`)
//! - Explicit disequalities (`x != c`, `x != y`)
//! - Lightweight affine expression definitions (e.g., `hi - lo`, `(hi - lo) / 2`)
//! - Per-boolean branch fact tables (`BoolFacts`) for short-circuit `&&`, `||`, `!`

mod abs;
mod core;
mod core_lattice;
mod interval;

use std::collections::{BTreeMap, HashSet};

use denim_certify::linear::ElemStep;
use denim_mir::{MirFn, MirLocalId, MirModule, MirType, Place, PlaceBase, Projection};
use denim_sema::{IntKind, IntWidth};

pub use abs::{AbsState, BoolFacts, VariantFacts, VariantState};
pub use core::{CoreState, Provenance};
pub use interval::Interval;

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
        let mut base = match place.base {
            PlaceBase::Local(id) => PlaceBaseKey::Local(id.0),
            PlaceBase::Deref(id) => PlaceBaseKey::Deref(id.0),
            PlaceBase::Global(_) => return None,
        };
        let mut fields = Vec::new();
        for (idx, proj) in place.projections.iter().enumerate() {
            match proj {
                Projection::Field { field_idx, .. } => fields.push(*field_idx),
                Projection::PtrDeref { .. } if idx == 0 => match base {
                    PlaceBaseKey::Local(id) => base = PlaceBaseKey::Deref(id),
                    PlaceBaseKey::Deref(_) => return None,
                },
                Projection::Index { .. }
                | Projection::RefDeref { .. }
                | Projection::PtrDeref { .. } => return None,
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
    pub const fn from_payload_kind(kind: denim_mir::PayloadKind) -> Self {
        match kind {
            denim_mir::PayloadKind::OptionSome => Self::OptionSome,
            denim_mir::PayloadKind::ResultOk => Self::ResultOk,
            denim_mir::PayloadKind::ResultErr => Self::ResultErr,
            denim_mir::PayloadKind::Enum {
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
    /// Length of a container reached through an index: `ks[oi].segs.len` has the root `ks`
    /// and the step `[oi].segs`. Forgotten by any write that could change an element, and by
    /// a write to a local used as an index.
    ElemLen {
        root: PlaceKey,
        steps: Vec<ElemStep>,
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
    /// Symbolic target `int.MAX` (`MaxInt`).
    MaxInt,
    /// Symbolic target `int.MIN` (`MinInt`).
    MinInt,
}

impl Sym {
    #[must_use]
    pub const fn from_place_leaf(pk: PlaceKey, leaf: SymLeaf) -> Self {
        match leaf {
            SymLeaf::Value => Self::Place(pk),
            SymLeaf::Len => Self::Len(pk),
            SymLeaf::Tag => Self::Tag(pk),
        }
    }

    #[must_use]
    pub const fn place_key(&self) -> Option<&PlaceKey> {
        match self {
            Self::Place(pk) | Self::Len(pk) | Self::Tag(pk) => Some(pk),
            Self::Payload { place, .. } | Self::ElemLen { root: place, .. } => Some(place),
            Self::EntryParam { .. } | Self::CallPre { .. } | Self::MaxInt | Self::MinInt => None,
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
    /// `sym == a + b` (exact mathematical sum).
    Add(Sym, Sym),
    /// `sym == a - b` (exact mathematical difference).
    Sub(Sym, Sym),
    /// `sym == a * b` (exact mathematical product, `a <= b`).
    Mul(Sym, Sym),
    /// `sym == a / k` (exact truncating division by constant `k >= 2`).
    DivConst(Sym, i128),
}

impl ExprDef {
    #[must_use]
    pub fn mentions(&self, pred: &impl Fn(&Sym) -> bool) -> bool {
        match self {
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) => pred(a) || pred(b),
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
    /// Pointer-typed `mut` function parameters that are never reassigned as locals.
    /// Such an incoming caller pointer can never point to a local variable of this function.
    pub param_ptrs: HashSet<MirLocalId>,
    /// Number of locals with `MirType::Ptr(_)` in this function.
    pub ptr_local_count: usize,
    /// For each local holding a `mut fn` value: `Some(places)` lists the exact outer places
    /// mutated by its closure(s) (empty for `own` closures); `None` means unknown origin.
    pub closure_mut_targets: BTreeMap<MirLocalId, Option<Vec<Place>>>,
}

pub(crate) fn len_bounds_for_type(ty: Option<&MirType>) -> Interval {
    match ty {
        Some(MirType::Array { len, .. }) => Interval::exact(i128::try_from(*len).unwrap_or(0)),
        _ => Interval::at_least(0),
    }
}

pub(crate) fn leaf_bounds_for_type(ty: Option<&MirType>, leaf: SymLeaf) -> Interval {
    match leaf {
        SymLeaf::Value => ty.map_or(Interval::TOP, Interval::from_mir_type),
        SymLeaf::Len => len_bounds_for_type(ty),
        SymLeaf::Tag => Interval::at_least(0),
    }
}

pub(crate) fn resolve_field_chain<'a>(
    mut cur: &'a MirType,
    fields: &[usize],
    module: &'a MirModule,
) -> Option<&'a MirType> {
    for &fidx in fields {
        match cur {
            MirType::Struct(sid) => {
                cur = &module.structs.get(sid.0)?.fields.get(fidx)?.ty;
            }
            _ => return None,
        }
    }
    Some(cur)
}

pub(crate) fn resolve_payload_field_type<'a>(
    base_ty: &'a MirType,
    variant: PayloadVariant,
    field_idx: usize,
    subfields: &[usize],
    module: &'a MirModule,
) -> Option<&'a MirType> {
    let field_ty: &'a MirType = match (base_ty, variant) {
        (MirType::Option(inner), PayloadVariant::OptionSome) if field_idx == 0 => inner.as_ref(),
        (MirType::Result { ok, .. }, PayloadVariant::ResultOk) if field_idx == 0 => ok.as_ref(),
        (MirType::Result { err, .. }, PayloadVariant::ResultErr) if field_idx == 0 => err.as_ref(),
        (
            MirType::Enum(eid),
            PayloadVariant::Enum {
                enum_id,
                variant_idx,
            },
        ) if eid.0 == enum_id => {
            &module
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
    resolve_field_chain(field_ty, subfields, module)
}

impl<'a> FnEnv<'a> {
    /// Resolves a struct field chain starting from `ty`.
    #[must_use]
    pub fn field_chain_type(&self, cur: &'a MirType, fields: &[usize]) -> Option<&'a MirType> {
        resolve_field_chain(cur, fields, self.module)
    }

    /// Resolves the `MirType` of a `PlaceKey`.
    #[must_use]
    pub fn place_type(&self, pk: &PlaceKey) -> Option<&'a MirType> {
        let loc = self.func.locals.get(pk.base_local_id().0)?;
        let cur: &'a MirType = match pk.base {
            PlaceBaseKey::Local(_) => &loc.ty,
            PlaceBaseKey::Deref(_) => match &loc.ty {
                MirType::Ptr(inner) | MirType::ViewPtr { inner, .. } => inner.as_ref(),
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
        resolve_payload_field_type(base_ty, variant, field_idx, subfields, self.module)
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
            Sym::Place(pk) => leaf_bounds_for_type(self.place_type(pk), SymLeaf::Value),
            Sym::Len(pk) => len_bounds_for_type(self.place_type(pk)),
            Sym::Tag(_) | Sym::ElemLen { .. } => Interval::at_least(0),
            Sym::Payload {
                place,
                variant,
                field_idx,
                subfields,
                leaf,
            } => leaf_bounds_for_type(
                self.payload_type(place, *variant, *field_idx, subfields),
                *leaf,
            ),
            Sym::EntryParam {
                param_idx,
                fields,
                leaf,
            } => leaf_bounds_for_type(self.entry_param_type(*param_idx, fields), *leaf),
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
            Sym::MaxInt => match self.int_width() {
                denim_sema::IntWidth::Pin64 => Interval::exact(i64::MAX as i128),
                denim_sema::IntWidth::Portable32Or64 => Interval {
                    lo: Some(i32::MAX as i128),
                    hi: Some(i64::MAX as i128),
                },
            },
            Sym::MinInt => match self.int_width() {
                denim_sema::IntWidth::Pin64 => Interval::exact(i64::MIN as i128),
                denim_sema::IntWidth::Portable32Or64 => Interval {
                    lo: Some(i64::MIN as i128),
                    hi: Some(i32::MIN as i128),
                },
            },
        }
    }

    /// Returns the `IntKind` of `sym` if it represents a runtime integer value.
    #[must_use]
    pub fn sym_int_kind(&self, sym: &Sym) -> Option<IntKind> {
        match sym {
            Sym::Place(pk) => self.place_type(pk)?.as_int(),
            Sym::Len(_) | Sym::Tag(_) | Sym::ElemLen { .. } | Sym::MaxInt | Sym::MinInt => {
                Some(IntKind::Int)
            }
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

    /// Returns the `int` width rule for the function being analyzed.
    #[must_use]
    pub const fn int_width(&self) -> IntWidth {
        self.func.int_width
    }

    /// Returns whether `kind` has exact compile-time min/max bounds in this function.
    #[must_use]
    pub fn is_int_pinned(&self, kind: IntKind) -> bool {
        kind != IntKind::Int || self.func.int_width == IntWidth::Pin64
    }

    /// Minimum value guaranteed to fit in `kind` for this function's `int` width rule.
    #[must_use]
    pub const fn int_min(&self, kind: IntKind) -> i128 {
        kind.min_value_for(self.func.int_width)
    }

    /// Maximum value guaranteed to fit in `kind` for this function's `int` width rule.
    #[must_use]
    pub const fn int_max(&self, kind: IntKind) -> i128 {
        kind.max_value_for(self.func.int_width)
    }

    /// Guaranteed bit width of `kind` for this function's `int` width rule.
    #[must_use]
    pub const fn int_bit_width(&self, kind: IntKind) -> u32 {
        kind.bit_width_for(self.func.int_width)
    }

    /// Returns whether every runtime value of `sym` is guaranteed to lie inside
    /// `[MIN_T, MAX_T]` of `target` under this function's `int` width rule.
    #[must_use]
    pub fn is_target_valid_for(&self, sym: &Sym, target: IntKind) -> bool {
        self.sym_int_kind(sym).is_some_and(|k| {
            k.can_widen_to(target)
                || (!target.is_wrapping()
                    && k.possible_min_value() >= self.int_min(target)
                    && k.possible_max_value() <= self.int_max(target))
        })
    }
}

/// Returns true if a value of type `container` may inline-contain a sub-object of type `needle`.
#[must_use]
pub fn type_contains(
    container: &MirType,
    needle: &MirType,
    module: &MirModule,
    depth: usize,
) -> bool {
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

/// Returns true if a write of type `ty` could overwrite a `View`/`List`/`String` length field.
#[must_use]
pub fn type_may_contain_len(ty: &MirType, module: &MirModule) -> bool {
    type_may_contain_pred(ty, module, 8, &|t| {
        matches!(
            t,
            MirType::View { .. } | MirType::List { .. } | MirType::String
        )
    })
}

/// Returns true if a write of type `ty` could overwrite an `Enum`/`Option`/`Result` tag.
#[must_use]
pub fn type_may_contain_tag(ty: &MirType, module: &MirModule) -> bool {
    type_may_contain_pred(ty, module, 8, &|t| {
        matches!(
            t,
            MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. }
        )
    })
}

fn type_may_contain_pred(
    ty: &MirType,
    module: &MirModule,
    depth: usize,
    pred: &impl Fn(&MirType) -> bool,
) -> bool {
    if pred(ty) || depth == 0 {
        return true;
    }
    match ty {
        MirType::Array { elem, .. }
        | MirType::Option(elem)
        | MirType::Ptr(elem)
        | MirType::ViewPtr { inner: elem, .. }
        | MirType::List { elem }
        | MirType::Ref { inner: elem }
        | MirType::Lock { inner: elem } => type_may_contain_pred(elem, module, depth - 1, pred),
        MirType::Result { ok, err } => {
            type_may_contain_pred(ok, module, depth - 1, pred)
                || type_may_contain_pred(err, module, depth - 1, pred)
        }
        MirType::Struct(sid) => module.structs.get(sid.0).is_some_and(|s| {
            s.fields
                .iter()
                .any(|f| type_may_contain_pred(&f.ty, module, depth - 1, pred))
        }),
        MirType::Enum(eid) => module.enums.get(eid.0).is_some_and(|e| {
            e.variants.iter().any(|v| {
                v.fields
                    .iter()
                    .any(|f| type_may_contain_pred(&f.ty, module, depth - 1, pred))
            })
        }),
        _ => false,
    }
}
