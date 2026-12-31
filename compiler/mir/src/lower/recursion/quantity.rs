//! An integer read from a parameter, and where the same number is found again: in a
//! function's own body, in the arguments of a call, and after a write.

use std::collections::HashMap;

use denim_sema::{BinaryOp, IntKind, ParamMode};

use crate::StructId;
use crate::ir::{
    LenContainer, MirFn, MirLocalId, MirModule, MirType, Operand, Place, PlaceBase, Projection,
    Rvalue,
};

/// A field of a struct parameter.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Field {
    pub(super) struct_id: StructId,
    pub(super) index: usize,
    pub(super) ty: MirType,
}

/// `n`, `self.pos`, `xs.len` or `self.rest.len`.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Quantity {
    pub(super) param: usize,
    pub(super) field: Option<Field>,
    pub(super) len: Option<LenContainer>,
}

impl Quantity {
    pub(super) fn kind(&self, func: &MirFn) -> Option<IntKind> {
        if self.len.is_some() {
            return Some(IntKind::Int);
        }
        match &self.field {
            Some(field) => field.ty.as_int(),
            None => param_type(func, self.param).as_int(),
        }
    }

    pub(super) fn name(&self, module: &MirModule, func: &MirFn) -> String {
        let mut name = func.locals[func.params[self.param].0].name.clone();
        if let Some(field) = &self.field {
            name.push('.');
            name.push_str(&module.structs[field.struct_id.0].fields[field.index].name);
        }
        if self.len.is_some() {
            name.push_str(".len");
        }
        name
    }

    /// The place holding the number, or for a length the list, view or string measured.
    pub(super) fn place(&self, object: Place) -> Place {
        let mut place = object;
        if let Some(field) = &self.field {
            place.projections.push(Projection::Field {
                struct_id: field.struct_id,
                field_idx: field.index,
                field_ty: field.ty.clone(),
            });
            place.ty = field.ty.clone();
        }
        place
    }

    /// The parameter as the function itself names it.
    pub(super) fn own_object(&self, func: &MirFn) -> Place {
        param_place(func, self.param)
    }

    /// The value the callee will find in its parameter, as the caller can read it.
    pub(super) fn passed_object(&self, args: &[Operand]) -> Option<Place> {
        match args.get(self.param)? {
            Operand::AddrOf(p) => Some(p.clone()),
            Operand::Copy(p) | Operand::Move(p) => Some(match (&p.ty, p.base) {
                (MirType::Ptr(inner), PlaceBase::Local(id)) if p.projections.is_empty() => {
                    Place::deref(id, inner.as_ref().clone())
                }
                _ => p.clone(),
            }),
            _ => None,
        }
    }
}

pub(super) fn param_type(func: &MirFn, param: usize) -> &MirType {
    match &func.locals[func.params[param].0].ty {
        MirType::Ptr(inner) => inner,
        other => other,
    }
}

/// A parameter taken `mut` is a pointer to the caller's own place.
pub(super) fn by_reference(func: &MirFn, param: usize) -> bool {
    matches!(func.locals[func.params[param].0].ty, MirType::Ptr(_))
}

fn param_place(func: &MirFn, param: usize) -> Place {
    let local = func.params[param];
    match &func.locals[local.0].ty {
        MirType::Ptr(inner) => Place::deref(local, inner.as_ref().clone()),
        other => Place::local(local, other.clone()),
    }
}

/// Every integer a parameter offers.
pub(super) fn candidates(module: &MirModule, func: &MirFn) -> Vec<Quantity> {
    let mut out = Vec::new();
    for param in 0..func.params.len() {
        let quantity = |field: Option<Field>, ty: &MirType| {
            let len = match ty {
                MirType::Int(_) => None,
                MirType::View { .. } => Some(LenContainer::View),
                MirType::List { .. } => Some(LenContainer::List),
                MirType::String => Some(LenContainer::String),
                _ => return None,
            };
            Some(Quantity { param, field, len })
        };
        let ty = param_type(func, param);
        out.extend(quantity(None, ty));
        if let MirType::Struct(sid) = ty {
            for (index, f) in module.structs[sid.0].fields.iter().enumerate() {
                let field = Field {
                    struct_id: *sid,
                    index,
                    ty: f.ty.clone(),
                };
                out.extend(quantity(Some(field), &f.ty));
            }
        }
    }
    out
}

/// Which way a value has moved from the quantity it was computed from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Trend {
    Same,
    Down,
    Up,
}

/// A value of the body read back to what it came from.
pub(super) enum Value {
    Const(i128, IntKind),
    /// A parameter or a field of one, possibly stepped or sliced.
    Read {
        param: usize,
        field: Option<usize>,
        len: bool,
        trend: Trend,
    },
    Other,
}

/// The single assignment of each local that has only one.
pub(super) struct Definitions<'a> {
    func: &'a MirFn,
    single: HashMap<MirLocalId, Option<&'a Rvalue>>,
}

impl<'a> Definitions<'a> {
    pub(super) fn of(func: &'a MirFn) -> Self {
        let mut single = HashMap::new();
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if let crate::ir::MirStmt::Assign { place, rvalue, .. } = stmt
                    && let PlaceBase::Local(id) = place.base
                    && place.projections.is_empty()
                {
                    single
                        .entry(id)
                        .and_modify(|v| *v = None)
                        .or_insert(Some(rvalue.as_ref()));
                }
            }
        }
        Self { func, single }
    }

    pub(super) fn operand(&self, op: &Operand) -> Value {
        self.operand_within(op, 0)
    }

    /// The way a value was stepped from anything by a constant, as `p - 1` or `mid + 1`.
    pub(super) fn constant_step(&self, op: &Operand) -> Option<Trend> {
        let (Operand::Copy(place) | Operand::Move(place)) = op else {
            return None;
        };
        let PlaceBase::Local(id) = place.base else {
            return None;
        };
        match self.single.get(&id)? {
            Some(Rvalue::Binary {
                op,
                rhs: Operand::ConstInt(..),
                ..
            }) => match op {
                BinaryOp::Add => Some(Trend::Up),
                BinaryOp::Sub => Some(Trend::Down),
                _ => None,
            },
            Some(Rvalue::Use(inner)) => self.constant_step(inner),
            _ => None,
        }
    }

    /// The parameter that `op` is an exact, non-zero step from, as `n - 1` is from `n`, and
    /// the way it went. The parameter must be one that the function never writes.
    pub(super) fn exact_step(&self, op: &Operand) -> Option<(usize, Trend)> {
        let (Operand::Copy(place) | Operand::Move(place)) = op else {
            return None;
        };
        let PlaceBase::Local(id) = place.base else {
            return None;
        };
        if !place.projections.is_empty() {
            return None;
        }
        match self.single.get(&id).copied().flatten()? {
            Rvalue::Use(inner) => self.exact_step(inner),
            Rvalue::Binary {
                op,
                lhs: Operand::Copy(from),
                rhs: Operand::ConstInt(1.., _),
                result_ty: MirType::Int(kind),
                ..
            } if !kind.is_wrapping() && from.projections.is_empty() => {
                let trend = match op {
                    BinaryOp::Sub => Trend::Down,
                    BinaryOp::Add => Trend::Up,
                    _ => return None,
                };
                let is_read = |&p: &MirLocalId| from.base == PlaceBase::Local(p);
                let param = self.func.params.iter().position(is_read)?;
                (self.func.param_modes.get(param) == Some(&ParamMode::Read))
                    .then_some((param, trend))
            }
            _ => None,
        }
    }

    fn operand_within(&self, op: &Operand, depth: usize) -> Value {
        match op {
            Operand::ConstInt(v, k) => Value::Const(*v, *k),
            Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => self.place(p, depth),
            _ => Value::Other,
        }
    }

    fn place(&self, place: &Place, depth: usize) -> Value {
        let (PlaceBase::Local(id) | PlaceBase::Deref(id)) = place.base else {
            return Value::Other;
        };
        if let Some(param) = self.func.params.iter().position(|&p| p == id) {
            let field = match place.projections.as_slice() {
                [] => None,
                [Projection::Field { field_idx, .. }] => Some(*field_idx),
                _ => return Value::Other,
            };
            return Value::Read {
                param,
                field,
                len: false,
                trend: Trend::Same,
            };
        }
        match self.single.get(&id) {
            Some(Some(value)) if place.projections.is_empty() && depth < 16 => {
                self.rvalue(value, depth + 1)
            }
            _ => Value::Other,
        }
    }

    fn rvalue(&self, value: &Rvalue, depth: usize) -> Value {
        match value {
            Rvalue::Use(op) => self.operand_within(op, depth),
            Rvalue::Len { place, .. } => match self.place(place, depth) {
                Value::Read {
                    param,
                    field,
                    len: false,
                    trend,
                } => Value::Read {
                    param,
                    field,
                    len: true,
                    trend,
                },
                _ => Value::Other,
            },
            Rvalue::ListToView { place, .. }
            | Rvalue::ArrayToView { place, .. }
            | Rvalue::ReadString(place) => self.place(place, depth),
            Rvalue::Slice { place, .. } => stepped(self.place(place, depth), Trend::Down),
            Rvalue::Binary { op, lhs, rhs, .. } => {
                let left = self.operand_within(lhs, depth);
                match op {
                    BinaryOp::Sub | BinaryOp::Div | BinaryOp::Shr => stepped(left, Trend::Down),
                    BinaryOp::Add if matches!(left, Value::Read { .. }) => stepped(left, Trend::Up),
                    BinaryOp::Add => stepped(self.operand_within(rhs, depth), Trend::Up),
                    _ => Value::Other,
                }
            }
            _ => Value::Other,
        }
    }
}

/// A second step is followed only when it goes the same way.
fn stepped(value: Value, way: Trend) -> Value {
    match value {
        Value::Read {
            param,
            field,
            len,
            trend,
        } if trend == Trend::Same || trend == way => Value::Read {
            param,
            field,
            len,
            trend: way,
        },
        _ => Value::Other,
    }
}
