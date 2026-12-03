//! Safe C11 abstract syntax tree (plan.md §4.1).
//!
//! By construction, this AST has no nodes for raw signed arithmetic, unchecked shifts,
//! unchecked array indexing, or arbitrary pointer casts.

use std::collections::BTreeSet;

use proto_sema::IntKind;

/// A complete C11 translation unit ready to be printed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CFile {
    pub needs_string_h: bool,
    pub needs_inttypes_h: bool,
    pub needs_stdio_h: bool,
    pub needs_trap: bool,
    pub helpers: BTreeSet<RuntimeHelper>,
    pub typedefs: Vec<CTypedef>,
    pub globals: Vec<CGlobal>,
    pub prototypes: Vec<CFnProto>,
    pub functions: Vec<CFn>,
}

/// On-demand `static inline` runtime helpers emitted only when referenced.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuntimeHelper {
    Add(IntKind),
    Sub(IntKind),
    Mul(IntKind),
    Div(IntKind),
    Rem(IntKind),
    Neg(IntKind),
    Shl(IntKind),
    Shr(IntKind),
    Convert { from: IntKind, to: IntKind },
    Bounds,
    SliceCheck,
}

/// A C11 `typedef struct { ... } Name;` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CTypedef {
    pub name: String,
    pub kind: CTypedefKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CTypedefKind {
    Struct(Vec<(String, CType)>),
    FixedArray { elem: CType, len: usize },
    View { elem: CType },
    EmptyMarker,
}

/// A C11 `static const` top-level constant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CGlobal {
    pub name: String,
    pub ty: CType,
    pub init: CInit,
}

/// A C11 function forward declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CFnProto {
    pub is_static: bool,
    pub name: String,
    pub params: Vec<(String, CType)>,
    pub ret: CType,
}

/// A C11 function definition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CFn {
    pub is_static: bool,
    pub name: String,
    pub params: Vec<(String, CType)>,
    pub ret: CType,
    pub locals: Vec<(String, CType)>,
    pub unused_params: Vec<String>,
    pub body: Vec<CStmt>,
}

/// A C11 type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CType {
    Void,
    /// ISO C `int` (used for the C entry point `int main(void)`).
    CInt,
    Bool,
    Int(IntKind),
    ConstCharPtr,
    Named(String),
    Ptr(Box<CType>),
}

/// Safe C11 statements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CStmt {
    Label(String),
    Assign {
        lhs: CExpr,
        rhs: CExpr,
    },
    Expr(CExpr),
    Goto(String),
    IfGoto {
        cond: CExpr,
        then_label: String,
        else_label: String,
    },
    Return(Option<CExpr>),
    Printf {
        fmt_parts: Vec<CFmtPart>,
        args: Vec<CExpr>,
    },
    Trap {
        file: String,
        line: u32,
        message: String,
    },
    /// Declares and initializes a local variable inline (used in `main` wrapper).
    VarDecl {
        name: String,
        ty: CType,
        init: CInit,
    },
}

/// One piece of a `printf` format string (literal text or `<inttypes.h>` macro).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CFmtPart {
    Literal(String),
    Macro(&'static str),
}

/// A C11 initializer (`expr`, `{0}`, `{ a, b }`, `{ .f = v }`, `{ { a, b } }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CInit {
    Expr(CExpr),
    Zero,
    StructFields(Vec<(String, CInit)>),
    ArrayElems(Vec<CInit>),
}

/// Checked arithmetic operators (always emitted through overflow-checking helpers).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

/// Wrapping arithmetic operators (strictly for `w8`..`w64`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CWrapOp {
    Add,
    Sub,
    Mul,
}

/// Checked shift operators (always emitted through shift-range-checking helpers).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CShiftOp {
    Shl,
    Shr,
}

/// Bitwise operators (`&`, `|`, `^`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CBitOp {
    And,
    Or,
    Xor,
}

/// Comparison operators (`==`, `!=`, `<`, `<=`, `>`, `>=`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CCmpOp {
    Eq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
}

/// Safe C11 expressions. No raw signed arithmetic, unchecked shifts, or unchecked indexing exist.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CExpr {
    Ident(String),
    IntLit(i128, IntKind),
    BoolLit(bool),
    StringLit(String),
    Cmp {
        op: CCmpOp,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
    },
    BoolNot(Box<CExpr>),
    BitNot {
        expr: Box<CExpr>,
        kind: IntKind,
    },
    Bitwise {
        op: CBitOp,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
        kind: IntKind,
    },
    CheckedNeg {
        kind: IntKind,
        expr: Box<CExpr>,
        file: String,
        line: u32,
    },
    CheckedArith {
        op: CArithOp,
        kind: IntKind,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
        file: String,
        line: u32,
    },
    WrapArith {
        op: CWrapOp,
        kind: IntKind,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
    },
    CheckedShift {
        op: CShiftOp,
        kind: IntKind,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
        rhs_unsigned64: bool,
        file: String,
        line: u32,
    },
    Widen {
        expr: Box<CExpr>,
        to: IntKind,
    },
    CheckedConvert {
        expr: Box<CExpr>,
        from: IntKind,
        to: IntKind,
        file: String,
        line: u32,
    },
    /// Always prints as `arr[proto_rt_bounds(index, len, file, line)]`.
    BoundsIndex {
        arr: Box<CExpr>,
        index: Box<CExpr>,
        len: Box<CExpr>,
        file: String,
        line: u32,
    },
    Field {
        base: Box<CExpr>,
        name: String,
        via_ptr: bool,
    },
    AddrOf(Box<CExpr>),
    Deref(Box<CExpr>),
    Call {
        callee: String,
        args: Vec<CExpr>,
    },
    CompoundLit {
        ty: CType,
        init: Box<CInit>,
    },
    Ternary {
        cond: Box<CExpr>,
        then_expr: Box<CExpr>,
        else_expr: Box<CExpr>,
    },
    StrLen(Box<CExpr>),
    /// Computes checked slice view `(proto_rt_view_T){ .data = ptr + lo, .len = hi - lo }`.
    SliceConstruct {
        view_ty: CType,
        data_ptr: Box<CExpr>,
        container_len: Box<CExpr>,
        start: Box<CExpr>,
        end: Box<CExpr>,
        inclusive: bool,
        file: String,
        line: u32,
    },
}
