//! Mid-level IR (MIR) data structures for M1.

use proto_sema::hir::ConstValue;
use proto_sema::{BinaryOp, ConstId, FnId, IntKind, StructId, UnaryOp};

/// Identifier of a basic block within a MIR function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockId(pub usize);

/// Identifier of a local variable, parameter, or temporary within a MIR function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MirLocalId(pub usize);

/// A lowered MIR module ready for checking, lowering, or C code generation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirModule {
    pub file_name: String,
    pub structs: Vec<MirStruct>,
    pub consts: Vec<MirConst>,
    pub functions: Vec<MirFn>,
    pub entry_fn: Option<FnId>,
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
    pub owner: Option<StructId>,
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
        line: u32,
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
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rvalue {
    Use(Operand),
    Unary {
        op: UnaryOp,
        operand: Operand,
        ty: MirType,
        line: u32,
    },
    Binary {
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        operand_ty: MirType,
        result_ty: MirType,
        line: u32,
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
        line: u32,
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
        start: Option<Operand>,
        end: Option<Operand>,
        inclusive: bool,
        line: u32,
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
    },
    Return(Option<Operand>),
    Unreachable,
}
