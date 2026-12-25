//! Variables of the linear facts: versioned values, lengths and tags of places, their products, and the `int` limits.

use denim_mir::{MirType, Operand, PayloadKind, Place, PlaceBase, Projection};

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
        let (mut deref, local) = match place.base {
            PlaceBase::Local(id) => (false, id.0),
            PlaceBase::Deref(id) => (true, id.0),
            PlaceBase::Global(_) => return None,
        };
        let mut fields = Vec::with_capacity(place.projections.len());
        for (idx, proj) in place.projections.iter().enumerate() {
            match proj {
                Projection::Field { field_idx, .. } => fields.push(*field_idx),
                Projection::PtrDeref { .. } if idx == 0 && !deref => deref = true,
                Projection::Index { .. }
                | Projection::RefDeref { .. }
                | Projection::PtrDeref { .. } => return None,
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
pub enum ElemIndex {
    Const(i128),
    Local(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ElemStep {
    pub index: ElemIndex,
    pub fields: Vec<usize>,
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
    ElemLen {
        root: PlacePath,
        steps: Vec<ElemStep>,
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
            Self::Place { path, .. }
            | Self::Payload { path, .. }
            | Self::ElemLen { root: path, .. } => Some(path),
            Self::MaxInt | Self::MinInt | Self::EntryParam { .. } => None,
        }
    }

    #[must_use]
    pub fn elem_len(place: &Place) -> Option<Self> {
        let first = place
            .projections
            .iter()
            .position(|proj| matches!(proj, Projection::Index { .. }))?;
        let root = PlacePath::from_place(&Place {
            base: place.base,
            projections: place.projections[..first].to_vec(),
            ty: place.ty.clone(),
        })?;
        let mut steps: Vec<ElemStep> = Vec::new();
        for proj in &place.projections[first..] {
            match proj {
                Projection::Index { index, .. } => steps.push(ElemStep {
                    index: elem_index(index)?,
                    fields: Vec::new(),
                }),
                Projection::Field { field_idx, .. } => {
                    steps.last_mut()?.fields.push(*field_idx);
                }
                Projection::RefDeref { .. } | Projection::PtrDeref { .. } => return None,
            }
        }
        Some(Self::ElemLen { root, steps })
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

fn elem_index(index: &Operand) -> Option<ElemIndex> {
    match index {
        Operand::ConstInt(v, _) => Some(ElemIndex::Const(*v)),
        Operand::Copy(place) if place.projections.is_empty() => match place.base {
            PlaceBase::Local(id) => Some(ElemIndex::Local(id.0)),
            PlaceBase::Deref(_) | PlaceBase::Global(_) => None,
        },
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AtomVar {
    pub base: BaseVar,
    pub version: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Var {
    Single(AtomVar),
    Prod(Box<(AtomVar, AtomVar)>),
}

impl Var {
    #[must_use]
    pub const fn new(base: BaseVar, version: u32) -> Self {
        Self::Single(AtomVar { base, version })
    }

    #[must_use]
    pub fn prod(a: &Self, b: &Self) -> Option<Self> {
        let (Self::Single(va), Self::Single(vb)) = (a, b) else {
            return None;
        };
        let pair = if va <= vb {
            (va.clone(), vb.clone())
        } else {
            (vb.clone(), va.clone())
        };
        Some(Self::Prod(Box::new(pair)))
    }

    #[must_use]
    pub const fn is_prod(&self) -> bool {
        matches!(self, Self::Prod(_))
    }

    #[must_use]
    pub const fn as_single(&self) -> Option<&AtomVar> {
        match self {
            Self::Single(atom) => Some(atom),
            Self::Prod(_) => None,
        }
    }

    #[must_use]
    pub fn as_prod(&self) -> Option<(&AtomVar, &AtomVar)> {
        match self {
            Self::Single(_) => None,
            Self::Prod(pair) => Some((&pair.0, &pair.1)),
        }
    }

    #[must_use]
    pub const fn is_min_or_max(&self) -> bool {
        matches!(
            self,
            Self::Single(AtomVar {
                base: BaseVar::MinInt | BaseVar::MaxInt,
                ..
            })
        )
    }

    #[must_use]
    pub const fn max_int() -> Self {
        Self::new(BaseVar::MaxInt, 0)
    }

    #[must_use]
    pub const fn min_int() -> Self {
        Self::new(BaseVar::MinInt, 0)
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
