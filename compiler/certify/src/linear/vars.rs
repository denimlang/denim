use denim_mir::{MirType, PayloadKind, Place, PlaceBase, Projection};

pub const MIN_MAXINT: i128 = i32::MAX as i128;
pub const MAX_MAXINT: i128 = i64::MAX as i128;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlacePath {
    pub deref: bool,
    pub local: usize,
    pub fields: Vec<usize>,
}

impl PlacePath {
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

    #[must_use]
    pub const fn local(local: usize) -> Self {
        Self {
            deref: false,
            local,
            fields: Vec::new(),
        }
    }

    #[must_use]
    pub const fn deref(local: usize) -> Self {
        Self {
            deref: true,
            local,
            fields: Vec::new(),
        }
    }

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

    #[must_use]
    pub fn is_at_or_under(&self, prefix: &Self) -> bool {
        self.deref == prefix.deref
            && self.local == prefix.local
            && self.fields.starts_with(&prefix.fields)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VarLeaf {
    Value,
    Len,
    Tag,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BaseVar {
    MaxInt,
    MinInt,
    Place {
        path: PlacePath,
        leaf: VarLeaf,
    },
    Payload {
        path: PlacePath,
        tag: i128,
        field_idx: usize,
        subfields: Vec<usize>,
        leaf: VarLeaf,
    },
    EntryParam {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: VarLeaf,
    },
}

impl BaseVar {
    #[must_use]
    pub fn place_path(&self) -> Option<&PlacePath> {
        match self {
            Self::Place { path, .. } | Self::Payload { path, .. } => Some(path),
            Self::MaxInt | Self::MinInt | Self::EntryParam { .. } => None,
        }
    }

    #[must_use]
    pub const fn is_immutable(&self) -> bool {
        matches!(self, Self::MaxInt | Self::MinInt | Self::EntryParam { .. })
    }

    #[must_use]
    pub const fn place_val(path: PlacePath) -> Self {
        Self::Place {
            path,
            leaf: VarLeaf::Value,
        }
    }

    #[must_use]
    pub const fn place_len(path: PlacePath) -> Self {
        Self::Place {
            path,
            leaf: VarLeaf::Len,
        }
    }

    #[must_use]
    pub const fn place_tag(path: PlacePath) -> Self {
        Self::Place {
            path,
            leaf: VarLeaf::Tag,
        }
    }
}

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

#[must_use]
pub const fn payload_tag(kind: PayloadKind) -> i128 {
    match kind {
        PayloadKind::ResultOk => 0,
        PayloadKind::OptionSome | PayloadKind::ResultErr => 1,
        PayloadKind::Enum { variant_idx, .. } => variant_idx as i128,
    }
}

#[must_use]
pub fn deref_mir_type(ty: &MirType) -> &MirType {
    match ty {
        MirType::Ptr(inner) => inner.as_ref(),
        other => other,
    }
}
