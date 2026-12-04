//! Mid-level IR (MIR) data structures for M1.

use proto_sema::hir::ConstValue;
use proto_sema::{BinaryOp, ConstId, EnumId, FnId, IntKind, Span, StructId, TypeOwner, UnaryOp};

/// Identifier of a basic block within a MIR function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BlockId(pub usize);

/// Identifier of a local variable, parameter, or temporary within a MIR function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MirLocalId(pub usize);

/// A lowered MIR module ready for checking, lowering, or C code generation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirModule {
    pub file_name: String,
    pub structs: Vec<MirStruct>,
    pub enums: Vec<MirEnum>,
    pub consts: Vec<MirConst>,
    pub functions: Vec<MirFn>,
    pub entry_fn: Option<FnId>,
}

/// A lowered enum layout (tagged union).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEnum {
    pub id: EnumId,
    pub name: String,
    pub variants: Vec<MirEnumVariant>,
}

/// One variant of a lowered MIR enum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEnumVariant {
    pub name: String,
    pub fields: Vec<MirField>,
}

/// A lowered struct layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirStruct {
    pub id: StructId,
    pub name: String,
    pub fields: Vec<MirField>,
}

/// One field of a MIR struct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirField {
    pub name: String,
    pub ty: MirType,
}

/// A lowered top-level constant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirConst {
    pub id: ConstId,
    pub name: String,
    pub ty: MirType,
    pub init: MirConstInit,
}

/// Compile-time constant initializer representable directly in C11.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirConstInit {
    Int(i128, IntKind),
    Bool(bool),
    String(String),
    Array {
        elem_ty: MirType,
        elems: Vec<MirConstInit>,
    },
    ArrayZero {
        len: usize,
        elem_ty: MirType,
    },
    Struct {
        struct_id: StructId,
        fields: Vec<(usize, MirConstInit)>,
    },
    EnumVariant {
        enum_id: EnumId,
        variant_idx: usize,
        args: Vec<MirConstInit>,
    },
    OptionSome(Box<MirConstInit>),
    OptionNone,
    ResultOk(Option<Box<MirConstInit>>),
    ResultErr(Box<MirConstInit>),
}

impl MirConstInit {
    #[must_use]
    pub fn from_const_value(val: &ConstValue, ty: &MirType) -> Option<Self> {
        match (val, ty) {
            (ConstValue::Int(v), MirType::Int(k)) => Some(Self::Int(*v, *k)),
            (ConstValue::Bool(b), MirType::Bool) => Some(Self::Bool(*b)),
            (ConstValue::String(s), MirType::String) => Some(Self::String(s.clone())),
            _ => None,
        }
    }
}

/// Concrete types in MIR.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MirType {
    Int(IntKind),
    Bool,
    String,
    Void,
    Array { len: usize, elem: Box<MirType> },
    View { elem: Box<MirType> },
    Struct(StructId),
    Enum(EnumId),
    Option(Box<MirType>),
    Result { ok: Box<MirType>, err: Box<MirType> },
    /// Mutable borrow pointer used for `mut` parameters, `mut self`, and `for mut` bindings.
    Ptr(Box<MirType>),
    Env,
    Out,
}

impl MirType {
    #[must_use]
    pub const fn as_int(&self) -> Option<IntKind> {
        match self {
            Self::Int(k) => Some(*k),
            _ => None,
        }
    }
}

/// A MIR function represented as a control-flow graph of basic blocks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFn {
    pub id: FnId,
    pub name: String,
    pub owner: Option<TypeOwner>,
    pub params: Vec<MirLocalId>,
    pub return_type: MirType,
    pub locals: Vec<MirLocal>,
    pub blocks: Vec<BasicBlock>,
}

/// A local slot (parameter, user local, or compiler temporary).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirLocal {
    pub id: MirLocalId,
    pub name: String,
    pub ty: MirType,
    pub is_param: bool,
    pub is_temp: bool,
    /// Original source expression text for compiler temporaries (used in proof reports
    /// so compiler-made names like `_t6` never leak into user-facing diagnostics).
    pub source_expr: Option<String>,
}

/// One basic block in a MIR function's CFG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: BlockId,
    pub stmts: Vec<MirStmt>,
    pub terminator: Terminator,
}

/// An addressable memory location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub base: PlaceBase,
    pub projections: Vec<Projection>,
    pub ty: MirType,
}

impl Place {
    #[must_use]
    pub const fn local(id: MirLocalId, ty: MirType) -> Self {
        Self {
            base: PlaceBase::Local(id),
            projections: Vec::new(),
            ty,
        }
    }

    #[must_use]
    pub const fn deref(id: MirLocalId, pointee_ty: MirType) -> Self {
        Self {
            base: PlaceBase::Deref(id),
            projections: Vec::new(),
            ty: pointee_ty,
        }
    }
}

/// Root of a `Place`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlaceBase {
    Local(MirLocalId),
    /// Dereference of a `MirType::Ptr` local (`mut` parameter, `mut self`, or `for mut` binding).
    Deref(MirLocalId),
}

/// Kind of indexable container for bounds checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexContainer {
    FixedArray(usize),
    View,
}

/// Kind of container that exposes `.len`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LenContainer {
    FixedArray(usize),
    View,
    String,
}

/// One step projecting into a `Place`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Projection {
    Field {
        struct_id: StructId,
        field_idx: usize,
        field_ty: MirType,
    },
    Index {
        index: Operand,
        elem_ty: MirType,
        container: IndexContainer,
    },
}

/// A value operand used by MIR statements and terminators.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    Copy(Place),
    ConstInt(i128, IntKind),
    ConstBool(bool),
    ConstString(String),
    ConstRef(ConstId),
    AddrOf(Place),
}

/// A right-hand side computation assigned to a `Place`.
///
/// Operations here are unchecked: any safety obligation is emitted beforehand as
/// a `MirStmt::Check` so later proof passes can discharge and delete checks cleanly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rvalue {
    Use(Operand),
    Unary {
        op: UnaryOp,
        operand: Operand,
        ty: MirType,
    },
    Binary {
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        operand_ty: MirType,
        result_ty: MirType,
    },
    Widen {
        operand: Operand,
        from: IntKind,
        to: IntKind,
    },
    Convert {
        operand: Operand,
        from: IntKind,
        to: IntKind,
    },
    ArrayToView {
        place: Place,
        len: usize,
        elem_ty: MirType,
    },
    Slice {
        place: Place,
        container: IndexContainer,
        elem_ty: MirType,
        start: Operand,
        end: Operand,
        inclusive: bool,
    },
    Len {
        place: Place,
        container: LenContainer,
    },
    ArrayLit {
        elem_ty: MirType,
        elems: Vec<Operand>,
    },
    ArrayZero {
        len: usize,
        elem_ty: MirType,
    },
    StructLit {
        struct_id: StructId,
        fields: Vec<(usize, Operand)>,
    },
    /// Construct a user enum variant (`tag = variant_idx`).
    EnumLit {
        enum_id: EnumId,
        variant_idx: usize,
        args: Vec<Operand>,
    },
    /// Construct `Option.Some(val)` (`tag = 1`).
    OptionSome(Operand),
    /// Construct `Option.None` (`tag = 0`).
    OptionNone,
    /// Construct `Result.Ok(val)` or `Result.Ok()` (`tag = 0`).
    ResultOk(Option<Operand>),
    /// Construct `Result.Err(val)` (`tag = 1`).
    ResultErr(Operand),
    /// Read the integer discriminant tag of an `Enum`, `Option`, or `Result`.
    ReadTag(Place),
    /// Read a payload field from a tagged union variant.
    ReadPayload {
        place: Place,
        kind: PayloadKind,
        field_idx: usize,
    },
}

/// Identifies which variant payload `Rvalue::ReadPayload` extracts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PayloadKind {
    Enum { enum_id: EnumId, variant_idx: usize },
    OptionSome,
    ResultOk,
    ResultErr,
}

/// Kind of proof obligation / runtime check in MIR (`plan.md` §4.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CheckKind {
    Overflow,
    Bounds,
    DivZero,
    ShiftRange,
    ConvRange,
    Panic,
}

/// Structured safety fact that a `MirStmt::Check` requires to hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckFact {
    /// `lhs <op> rhs` fits in `kind` (for non-wrapping `+`, `-`, `*`).
    ArithNoOverflow {
        op: BinaryOp,
        kind: IntKind,
        lhs: Operand,
        rhs: Operand,
    },
    /// `-operand` fits in `kind` (`operand != MIN`).
    NegNoOverflow {
        kind: IntKind,
        operand: Operand,
    },
    /// `!(lhs == MIN && rhs == -1)` for signed `/` or `%`.
    DivNoOverflow {
        kind: IntKind,
        lhs: Operand,
        rhs: Operand,
    },
    /// `lhs << rhs` fits in `kind` (for non-wrapping left shift, given `0 <= rhs < width`).
    ShlNoOverflow {
        kind: IntKind,
        lhs: Operand,
        rhs: Operand,
    },
    /// `divisor != 0` (`is_rem` distinguishes remainder from division).
    NonZero {
        kind: IntKind,
        divisor: Operand,
        is_rem: bool,
    },
    /// `0 <= shift && shift < kind.bit_width()`.
    ShiftInRange {
        kind: IntKind,
        shift: Operand,
    },
    /// `0 <= index && index < len`.
    InBounds {
        index: Operand,
        len: Operand,
    },
    /// Slice bounds within `0..=len` (`0 <= start <= hi <= len`).
    SliceInBounds {
        start: Operand,
        end: Operand,
        len: Operand,
        inclusive: bool,
    },
    /// `to.min() <= value && value <= to.max()`.
    InIntRange {
        value: Operand,
        from: IntKind,
        to: IntKind,
    },
    /// Unreachable / explicit `panic("...")` obligation.
    Panic {
        parts: Vec<MirPrintPart>,
    },
}

impl CheckFact {
    /// Formats this fact in readable form (e.g. `0 <= i && i < len`, `b != 0`).
    #[must_use]
    pub fn describe(&self, f: &MirFn) -> String {
        match self {
            Self::ArithNoOverflow { op, kind, lhs, rhs } => format!(
                "{} {} {} in {}",
                fmt_operand(f, lhs),
                op.as_str(),
                fmt_operand(f, rhs),
                kind.name()
            ),
            Self::NegNoOverflow { kind, operand } => {
                format!("-{} in {}", fmt_operand(f, operand), kind.name())
            }
            Self::DivNoOverflow { kind, lhs, rhs } => format!(
                "{} / {} in {}",
                fmt_operand(f, lhs),
                fmt_operand(f, rhs),
                kind.name()
            ),
            Self::ShlNoOverflow { kind, lhs, rhs } => format!(
                "{} << {} in {}",
                fmt_operand(f, lhs),
                fmt_operand(f, rhs),
                kind.name()
            ),
            Self::NonZero { divisor, .. } => format!("{} != 0", fmt_operand(f, divisor)),
            Self::ShiftInRange { kind, shift } => {
                format!("0 <= {} < {}", fmt_operand(f, shift), kind.bit_width())
            }
            Self::InBounds { index, len } => {
                let i = fmt_operand(f, index);
                format!("0 <= {i} && {i} < {}", fmt_operand(f, len))
            }
            Self::SliceInBounds {
                start,
                end,
                len,
                inclusive,
            } => {
                let s = fmt_operand(f, start);
                let e = fmt_operand(f, end);
                let l = fmt_operand(f, len);
                if *inclusive {
                    format!("0 <= {s} && {s} <= {e} && {e} < {l}")
                } else {
                    format!("0 <= {s} && {s} <= {e} && {e} <= {l}")
                }
            }
            Self::InIntRange { value, to, .. } => {
                format!("{} in {}", fmt_operand(f, value), to.name())
            }
            Self::Panic { .. } => "unreachable (panic)".to_string(),
        }
    }
}

fn fmt_operand(f: &MirFn, op: &Operand) -> String {
    match op {
        Operand::Copy(p) => fmt_place(f, p),
        Operand::ConstInt(v, _) => v.to_string(),
        Operand::ConstBool(b) => b.to_string(),
        Operand::ConstString(s) => format!("{s:?}"),
        Operand::ConstRef(cid) => format!("const#{}", cid.0),
        Operand::AddrOf(p) => format!("&{}", fmt_place(f, p)),
    }
}

fn fmt_place(f: &MirFn, p: &Place) -> String {
    let mut s = match p.base {
        PlaceBase::Local(id) => f.locals[id.0].name.clone(),
        PlaceBase::Deref(id) => format!("*{}", f.locals[id.0].name),
    };
    for proj in &p.projections {
        match proj {
            Projection::Field { field_idx, .. } => {
                s.push_str(&format!(".{field_idx}"));
            }
            Projection::Index { index, .. } => {
                s.push_str(&format!("[{}]", fmt_operand(f, index)));
            }
        }
    }
    s
}

/// One piece of a `Print` statement (`env.out.print(...)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirPrintPart {
    Literal(String),
    Value { operand: Operand, ty: MirType },
}

/// A single straight-line MIR statement inside a `BasicBlock`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStmt {
    Assign {
        place: Place,
        rvalue: Box<Rvalue>,
        line: u32,
    },
    /// Named proof obligation / runtime check placed before an unchecked op.
    Check {
        kind: CheckKind,
        span: Span,
        line: u32,
        fact: Box<CheckFact>,
        proved: bool,
    },
    Call {
        dest: Option<Place>,
        callee: FnId,
        args: Vec<Operand>,
    },
    Print {
        parts: Vec<MirPrintPart>,
    },
}

/// Control-flow terminator at the end of a `BasicBlock`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    Goto(BlockId),
    Branch {
        cond: Operand,
        then_bb: BlockId,
        else_bb: BlockId,
        line: u32,
    },
    Return(Option<Operand>),
    Unreachable,
}
