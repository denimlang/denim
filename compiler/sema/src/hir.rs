//! Typed high-level IR (HIR) produced by `proto-sema`.

use proto_syntax::Span;
use proto_syntax::ast::{AssignOp, BinaryOp, Receiver, UnaryOp, Visibility};

use crate::types::{ConstId, EnumId, FnId, IntKind, LocalId, StructId, Type, TypeOwner};

/// A fully resolved and type-checked module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirModule {
    pub structs: Vec<HirStruct>,
    pub enums: Vec<HirEnum>,
    pub consts: Vec<HirConst>,
    pub functions: Vec<HirFn>,
}

/// A resolved struct declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirStruct {
    pub id: StructId,
    pub vis: Visibility,
    pub name: String,
    pub fields: Vec<HirFieldDef>,
    pub span: Span,
}

/// A resolved field in a struct declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirFieldDef {
    pub vis: Visibility,
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

/// A resolved enum declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirEnum {
    pub id: EnumId,
    pub vis: Visibility,
    pub name: String,
    pub variants: Vec<HirEnumVariant>,
    pub span: Span,
}

/// One variant of a resolved enum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirEnumVariant {
    pub name: String,
    pub fields: Vec<HirEnumField>,
    pub span: Span,
}

/// One named payload field in an enum variant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirEnumField {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

/// A compile-time constant value (used for array lengths and constant propagation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstValue {
    Int(i128),
    Bool(bool),
    String(String),
}

/// A resolved top-level constant declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirConst {
    pub id: ConstId,
    pub vis: Visibility,
    pub name: String,
    pub ty: Type,
    pub value: HirExpr,
    pub const_val: Option<ConstValue>,
    pub span: Span,
}

/// A resolved function or `impl` method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirFn {
    pub id: FnId,
    pub vis: Visibility,
    pub owner: Option<TypeOwner>,
    pub name: String,
    pub receiver: Option<Receiver>,
    pub params: Vec<HirParam>,
    pub return_type: Type,
    pub locals: Vec<HirLocal>,
    pub body: HirBlock,
    pub span: Span,
}

/// A resolved function parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirParam {
    pub local_id: LocalId,
    pub mutable: bool,
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

/// Metadata for a local variable or parameter slot in a function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirLocal {
    pub id: LocalId,
    pub name: String,
    pub mutable: bool,
    pub ty: Type,
    pub span: Span,
}

/// A typed block of statements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirBlock {
    pub stmts: Vec<HirStmt>,
    pub span: Span,
}

/// A typed statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirStmt {
    pub kind: HirStmtKind,
    pub span: Span,
}

/// Kinds of typed statements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirStmtKind {
    LocalDecl {
        local: LocalId,
        mutable: bool,
        value: HirExpr,
    },
    Assign {
        target: HirExpr,
        op: AssignOp,
        value: HirExpr,
    },
    If {
        branches: Vec<HirIfBranch>,
        else_block: Option<HirBlock>,
    },
    For {
        kind: HirForKind,
        body: HirBlock,
    },
    Switch(Box<HirSwitch>),
    Defer(HirBlock),
    Return(Option<HirExpr>),
    Break,
    Continue,
    Expr(HirExpr),
}

/// One typed `if` or `else if` branch in a value `if ... then ... else ...` expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirIfExprBranch {
    pub cond: HirExpr,
    pub value: HirExpr,
    pub span: Span,
}

/// A typed value-producing `if ... then ... else ...` expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirIfExpr {
    pub branches: Vec<HirIfExprBranch>,
    pub else_expr: HirExpr,
}

/// A typed `switch` statement or expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirSwitch {
    pub scrutinee: HirExpr,
    pub cases: Vec<HirSwitchCase>,
    pub result_ty: Type,
    pub span: Span,
}

/// One typed `case` or `default` clause of a `switch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirSwitchCase {
    pub patterns: Vec<HirPattern>,
    pub body: HirBlock,
    /// Value expression when `switch` is used in value position and the clause does not diverge.
    pub value: Option<HirExpr>,
    pub span: Span,
}

/// A resolved (possibly nested) pattern in a `match` arm.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirPattern {
    Wildcard,
    /// Binds the matched value at this position to `LocalId`.
    Binding(LocalId),
    BoolLit(bool),
    /// Inclusive integer range (`lo == hi` for a single integer/character constant).
    IntRange { lo: i128, hi: i128 },
    /// String constant pattern (`"help"`).
    StringLit(String),
    EnumVariant {
        enum_id: EnumId,
        variant_idx: usize,
        /// Sub-patterns for each variant field.
        args: Vec<HirPattern>,
    },
    OptionSome(Box<HirPattern>),
    OptionNone,
    /// `Some(pat)` for non-void `Result[T, E]`, `None` for `Result[void, E]`.
    ResultOk(Option<Box<HirPattern>>),
    ResultErr(Box<HirPattern>),
}

/// Kind of `?` propagation in typed HIR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirTryKind {
    Option,
    Result { err_ty: Type },
}

/// Fallback branch of an `or` expression in typed HIR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirOrFallback {
    Default(HirExpr),
    Block {
        err_local: Option<LocalId>,
        body: HirBlock,
    },
}

/// One typed `if` or `else if` branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirIfBranch {
    pub cond: HirExpr,
    pub body: HirBlock,
    pub span: Span,
}

/// The three forms of `for` in typed HIR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirForKind {
    Infinite,
    While(HirExpr),
    ForRange {
        binding: LocalId,
        start: HirExpr,
        end: HirExpr,
        inclusive: bool,
    },
    ForEach {
        binding: LocalId,
        mutable: bool,
        iter: HirExpr,
    },
}

/// A typed expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirExpr {
    pub kind: HirExprKind,
    pub ty: Type,
    pub span: Span,
}

/// Kinds of typed expressions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirExprKind {
    IntLit(i128),
    BoolLit(bool),
    StringLit(String),
    StringInterp(Vec<HirStringPart>),
    Local(LocalId),
    Const(ConstId),
    SelfRef,
    Unary {
        op: UnaryOp,
        expr: Box<HirExpr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<HirExpr>,
        rhs: Box<HirExpr>,
    },
    /// Automatic value-preserving integer widening.
    Widen {
        expr: Box<HirExpr>,
        from: IntKind,
        to: IntKind,
    },
    /// Explicit checked or wrapping integer conversion (`u16(x)`, `w32(x)`, `u32(h)`).
    Convert {
        expr: Box<HirExpr>,
        from: IntKind,
        to: IntKind,
    },
    /// Zero-copy coercion from fixed array `[N]T` to view `[]T`.
    ArrayToView(Box<HirExpr>),
    Call {
        callee: FnId,
        args: Vec<HirCallArg>,
    },
    MethodCall {
        receiver: Box<HirExpr>,
        method: HirMethod,
        args: Vec<HirCallArg>,
    },
    Field {
        object: Box<HirExpr>,
        field: HirField,
    },
    Index {
        object: Box<HirExpr>,
        index: Box<HirExpr>,
    },
    Slice {
        object: Box<HirExpr>,
        start: Option<Box<HirExpr>>,
        end: Option<Box<HirExpr>>,
        inclusive: bool,
    },
    ArrayLit(Vec<HirExpr>),
    /// Struct literal with unspecified fields zero-initialized.
    StructLit {
        struct_id: StructId,
        fields: Vec<(usize, HirExpr)>,
    },
    /// Fixed-array zero-value literal (`[16]u16{}`).
    ArrayZero {
        len: usize,
        elem: Type,
    },
    /// User enum variant construction (`Shape.Point`, `Shape.Circle(5)`).
    EnumVariant {
        enum_id: EnumId,
        variant_idx: usize,
        args: Vec<HirExpr>,
    },
    /// Prelude `Some(val)`.
    OptionSome(Box<HirExpr>),
    /// Prelude `None`.
    OptionNone,
    /// Prelude `Ok(val)` or `Ok()` (when `None`, for `Result[void, E]`).
    ResultOk(Option<Box<HirExpr>>),
    /// Prelude `Err(val)`.
    ResultErr(Box<HirExpr>),
    /// `if cond then a else b` used as a value expression.
    If(Box<HirIfExpr>),
    /// `switch` used as a value expression.
    Switch(Box<HirSwitch>),
    /// Postfix `?` propagation.
    Try {
        expr: Box<HirExpr>,
        kind: HirTryKind,
    },
    /// `expr or default`, `expr or { ... }`, or `expr or e { ... }`.
    Or {
        expr: Box<HirExpr>,
        fallback: Box<HirOrFallback>,
    },
    /// Built-in `panic("...")` diverging expression.
    Panic {
        parts: Vec<HirStringPart>,
    },
    /// Placeholder produced after a type error.
    Error,
}

/// One segment of a typed interpolated string.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirStringPart {
    Literal(String),
    Expr(HirExpr),
}

/// A resolved call argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirCallArg {
    pub mutable: bool,
    pub value: HirExpr,
    pub span: Span,
}

/// Resolved target of a method call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirMethod {
    User(FnId),
    OutPrint,
}

/// Resolved target of a field access.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirField {
    StructField(usize),
    EnvOut,
    Len,
}
