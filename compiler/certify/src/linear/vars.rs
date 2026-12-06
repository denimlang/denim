//! Integer variables tracked by the linear certificate checker (`certify-linear.md`).

use proto_mir::{MirType, PayloadKind, Place, PlaceBase, Projection};

/// Minimum guaranteed value of target `MAXINT` (`int` is at least 32 bits, `CHK-10`).
pub const MIN_MAXINT: i128 = i32::MAX as i128;

/// Canonical field path under a local or dereferenced `mut` parameter.
/// Places behind an array/list index, a `ref`, or a global are not tracked.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlacePath {
    pub deref: bool,
    pub local: usize,
    pub fields: Vec<usize>,
}

impl PlacePath {
    /// Builds a tracked `PlacePath` for a local or dereferenced pointer with field steps only.
    #[must_use]
    pub fn from_place(place: &Place) -> Option<Self> {
        let (deref, local) = match place.base {
            PlaceBase::Local(id) => (false, id.0),
            PlaceBase::Deref(id) => (true, id.0),
            PlaceBase::Global(_) => return None,
        };
        let mut fields = Vec::with_capacity(place.projections.len());
        for proj in &place.projections {
            match proj {
                Projection::Field { field_idx, .. } => fields.push(*field_idx),
                Projection::Index { .. } | Projection::RefDeref { .. } => return None,
            }
        }
        Some(Self {
            deref,
            local,
            fields,
        })
    }

    /// Creates a `PlacePath` directly for a local variable (no deref, no fields).
    #[must_use]
    pub const fn local(local: usize) -> Self {
        Self {
            deref: false,
            local,
            fields: Vec::new(),
        }
    }

    /// Creates a `PlacePath` directly for a dereferenced `mut` parameter (`*p`).
    #[must_use]
    pub const fn deref(local: usize) -> Self {
        Self {
            deref: true,
            local,
            fields: Vec::new(),
        }
    }

    /// Appends one struct field index to this path.
    #[must_use]
    pub fn field(&self, field_idx: usize) -> Self {
        let mut fields = self.fields.clone();
        fields.push(field_idx);
        Self {
            deref: self.deref,
            local: self.local,
            fields,
        }
    }

    /// True if `self` is at or nested inside `prefix`.
    #[must_use]
    pub fn is_at_or_under(&self, prefix: &Self) -> bool {
        self.deref == prefix.deref
            && self.local == prefix.local
            && self.fields.starts_with(&prefix.fields)
    }
}

/// Which integer attribute of a tracked place a variable names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VarLeaf {
    /// The scalar value itself (`int`-like or `bool`).
    Value,
    /// Container length (`len(p)` for views, lists, strings, arrays).
    Len,
    /// Variant tag (`tag(p)` for `Option`, `Result`, enums).
    Tag,
}

/// Unversioned integer variable used in block states and function contracts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BaseVar {
    /// Symbolic target `int` maximum (`MAXINT >= 2^31 - 1`).
    MaxInt,
    /// Symbolic target `int` minimum (`MININT = -MAXINT - 1`).
    MinInt,
    /// Scalar value, `.len`, or `.tag` of a local/deref field path.
    Place { path: PlacePath, leaf: VarLeaf },
    /// Field `field_idx` (and optional subfields) of variant `tag` of `path`.
    Payload {
        path: PlacePath,
        tag: i128,
        field_idx: usize,
        subfields: Vec<usize>,
        leaf: VarLeaf,
    },
    /// Snapshot of parameter `param_idx` at function entry (never changes inside the body).
    EntryParam {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: VarLeaf,
    },
}

impl BaseVar {
    /// Returns the tracked `PlacePath` owned by this variable, if it depends on mutable state.
    #[must_use]
    pub fn place_path(&self) -> Option<&PlacePath> {
        match self {
            Self::Place { path, .. } | Self::Payload { path, .. } => Some(path),
            Self::MaxInt | Self::MinInt | Self::EntryParam { .. } => None,
        }
    }

    /// True when this variable never changes version inside a block.
    #[must_use]
    pub const fn is_immutable(&self) -> bool {
        matches!(self, Self::MaxInt | Self::MinInt | Self::EntryParam { .. })
    }

    /// Convenience constructor for a scalar value variable.
    #[must_use]
    pub const fn place_val(path: PlacePath) -> Self {
        Self::Place {
            path,
            leaf: VarLeaf::Value,
        }
    }

    /// Convenience constructor for a `.len` variable.
    #[must_use]
    pub const fn place_len(path: PlacePath) -> Self {
        Self::Place {
            path,
            leaf: VarLeaf::Len,
        }
    }

    /// Convenience constructor for a `.tag` variable.
    #[must_use]
    pub const fn place_tag(path: PlacePath) -> Self {
        Self::Place {
            path,
            leaf: VarLeaf::Tag,
        }
    }
}

/// Versioned integer variable inside one basic block (`0` = block entry).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var {
    pub base: BaseVar,
    pub version: u32,
}

impl Var {
    #[must_use]
    pub const fn new(base: BaseVar, version: u32) -> Self {
        Self { base, version }
    }

    #[must_use]
    pub const fn max_int() -> Self {
        Self {
            base: BaseVar::MaxInt,
            version: 0,
        }
    }

    #[must_use]
    pub const fn min_int() -> Self {
        Self {
            base: BaseVar::MinInt,
            version: 0,
        }
    }
}

/// Maps a MIR `PayloadKind` to its canonical integer discriminant tag.
#[must_use]
pub const fn payload_tag(kind: PayloadKind) -> i128 {
    match kind {
        PayloadKind::ResultOk => 0,
        PayloadKind::OptionSome | PayloadKind::ResultErr => 1,
        PayloadKind::Enum { variant_idx, .. } => variant_idx as i128,
    }
}

/// Unwraps one layer of `MirType::Ptr` for a dereferenced `mut` parameter.
#[must_use]
pub fn deref_mir_type(ty: &MirType) -> &MirType {
    match ty {
        MirType::Ptr(inner) => inner.as_ref(),
        other => other,
    }
}
