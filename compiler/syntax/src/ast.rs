//! Abstract syntax tree (AST) definitions for M1 syntax.

use crate::span::Span;

/// A parsed source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFile {
    pub items: Vec<Item>,
    pub span: Span,
}

/// A spanned identifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

impl Ident {
    #[must_use]
    pub fn new(name: impl Into<String>, span: Span) -> Self {
        Self {
            name: name.into(),
            span,
        }
    }
}

/// Visibility of an item or struct field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Visibility {
    Private,
    Pub,
}

/// A top-level item in a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Fn(FnDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Impl(ImplBlock),
    Const(ConstDecl),
}

/// A function or method declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub receiver: Option<Receiver>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub body: Block,
    pub span: Span,
}

/// A method receiver (`self` or `mut self`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Receiver {
    pub mutable: bool,
    pub span: Span,
}

/// A function or method parameter (`name: Type` or `mut name: Type`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub mutable: bool,
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// A struct declaration (`[pub] struct Name { ... }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub fields: Vec<StructField>,
    pub span: Span,
}

/// A single field in a struct declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructField {
    pub vis: Visibility,
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// An enum declaration (`[pub] enum Name { Variant, Variant(f: T, ...), ... }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

/// One variant (plain or with data fields) in an `enum` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumVariant {
    pub name: Ident,
    pub fields: Vec<EnumVariantField>,
    pub span: Span,
}

/// One named payload field in an enum variant (`r: int`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumVariantField {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// An `impl TypeName { ... }` block holding methods.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplBlock {
    pub target: Ident,
    pub methods: Vec<FnDecl>,
    pub span: Span,
}

/// A constant declaration (`[pub] const NAME [: Type] = value`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub ty: Option<TypeExpr>,
    pub value: Expr,
    pub span: Span,
}

/// A type expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeExpr {
    pub kind: TypeKind,
    pub span: Span,
}

/// Kinds of type expressions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeKind {
    /// A named type (`int`, `u8`, `w32`, `bool`, `string`, `void`, `Env`, `Point`, ...).
    Named(Ident),
    /// A parameterized type (`Option[int]`, `Result[int, ParseError]`, `Result[void, string]`).
    Generic(Box<GenericType>),
    /// A fixed-size array type (`[4]int`, `[MAX_BITS + 1]u16`).
    Array {
        len: Box<Expr>,
        elem: Box<TypeExpr>,
    },
    /// A borrowed slice/view type (`[]int`, `[]u8`).
    View { elem: Box<TypeExpr> },
}

/// A generic type instantiation (`Option[T]`, `Result[T, E]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericType {
    pub name: Ident,
    pub args: Vec<TypeExpr>,
}

/// A brace-delimited block of statements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

/// A statement inside a block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

/// Kinds of M1 statements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StmtKind {
    /// Local variable declaration: `name := expr` or `mut name := expr`.
    LocalDecl {
        mutable: bool,
        name: Ident,
        value: Expr,
    },
    /// Assignment or compound assignment: `target = value`, `target += value`, etc.
    Assign {
        target: Expr,
        op: AssignOp,
        value: Expr,
    },
    /// Conditional statement: `if cond { ... } [else if ...] [else { ... }]`.
    If(IfStmt),
    /// Loop statement in one of the three forms of `for`.
    For(ForStmt),
    /// `switch expr { case ...: ... default: ... }`
    Switch(Box<SwitchExpr>),
    /// `defer stmt` or `defer { ... }`
    Defer(Box<Block>),
    /// `return [expr]`
    Return(Option<Expr>),
    /// `break`
    Break,
    /// `continue`
    Continue,
    /// Expression evaluated for its side effects.
    Expr(Expr),
}

/// Assignment operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
}

impl AssignOp {
    /// Returns the source-level operator spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Assign => "=",
            Self::AddAssign => "+=",
            Self::SubAssign => "-=",
            Self::MulAssign => "*=",
            Self::DivAssign => "/=",
            Self::RemAssign => "%=",
            Self::BitAndAssign => "&=",
            Self::BitOrAssign => "|=",
            Self::BitXorAssign => "^=",
            Self::ShlAssign => "<<=",
            Self::ShrAssign => ">>=",
        }
    }
}

/// One `if` or `else if` branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfBranch {
    pub cond: Expr,
    pub body: Block,
    pub span: Span,
}

/// An `if` statement stored flat so long `else if` chains never overflow the stack.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfStmt {
    pub branches: Vec<IfBranch>,
    pub else_block: Option<Block>,
    pub span: Span,
}

/// A `for` loop in one of its three forms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForStmt {
    pub kind: ForKind,
    pub body: Block,
    pub span: Span,
}

/// The three forms of `for`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForKind {
    /// `for { ... }`
    Infinite,
    /// `for cond { ... }`
    While(Expr),
    /// `for [mut] binding in iter { ... }`
    ForIn {
        mutable: bool,
        binding: Ident,
        iter: Expr,
    },
}

/// One `if` or `else if` branch in a value `if ... then ... else ...` expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfExprBranch {
    pub cond: Expr,
    pub value: Expr,
    pub span: Span,
}

/// A value-producing conditional: `if cond then a else b` (stored flat for deep chains).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfExpr {
    pub branches: Vec<IfExprBranch>,
    pub else_expr: Box<Expr>,
    pub span: Span,
}

/// A `switch` statement or value expression (`switch expr { case ...: ... default: ... }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwitchExpr {
    pub scrutinee: Box<Expr>,
    pub cases: Vec<SwitchCase>,
    pub span: Span,
}

/// Header of a `switch` clause (`case p1, p2:` or `default:`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwitchCaseHeader {
    /// `case pat1, pat2, ...:`
    Patterns(Vec<Pattern>),
    /// `default:`
    Default(Span),
}

/// Body of a `switch` clause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SwitchCaseBody {
    /// Statement `switch`: zero or more statements running to the next `case`/`default`/`}`.
    Stmts(Block),
    /// Value `switch`: a single expression.
    Expr(Box<Expr>),
}

/// One `case` or `default` clause of a `switch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwitchCase {
    pub header: SwitchCaseHeader,
    pub body: SwitchCaseBody,
    pub span: Span,
}

/// A pattern in a `match` arm.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

/// Kinds of `switch` patterns.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternKind {
    /// Wildcard `_`.
    Wildcard,
    /// Boolean literal `true` or `false`.
    BoolLit(bool),
    /// Integer or character constant literal (`0`, `'a'`, `-1`).
    IntLit { negative: bool, value: u128 },
    /// Negated constant name (`-LIMIT`).
    NegConst(Ident),
    /// String literal (`"help"`).
    StringLit(String),
    /// Constant range (`'0'..='9'`, `0..10`, `LO..=HI`).
    Range {
        start: Box<Pattern>,
        end: Box<Pattern>,
        inclusive: bool,
    },
    /// Variant, constant name, or binding pattern:
    /// `None`, `Some(h)`, `Ok()`, `Shape.Circle(r)`, `Err(E.Bad(c))`, `MAX`.
    Variant {
        qualifier: Option<Ident>,
        name: Ident,
        /// `Some(args)` when `(...)` was written, `None` for bare names (`None`, `Point`, `h`, `MAX`).
        args: Option<Vec<Pattern>>,
    },
}

/// The right-hand side of an `or` expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OrFallback {
    /// `expr or default_expr`
    Default(Box<Expr>),
    /// `expr or { ... }` or `expr or e { ... }`
    Block { binding: Option<Ident>, body: Block },
}

/// A spanned expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// Kinds of M1 expressions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    IntLit(u128),
    BoolLit(bool),
    StringLit(String),
    StringInterp(Vec<StringPart>),
    Ident(Ident),
    SelfExpr,
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Range {
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
        inclusive: bool,
    },
    Group(Box<Expr>),
    Call {
        callee: Box<Expr>,
        args: Vec<CallArg>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: Ident,
        args: Vec<CallArg>,
    },
    Field {
        object: Box<Expr>,
        field: Ident,
    },
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
    },
    ArrayLit(Vec<Expr>),
    /// Struct or zero-value literal: `Counter{}`, `Reader{pos: 2}`, `[16]u16{}`.
    StructLit {
        ty: TypeExpr,
        fields: Vec<FieldInit>,
    },
    /// `if cond then a else b` used as a value expression.
    If(Box<IfExpr>),
    /// `switch expr { case ...: expr ... }` used as an expression.
    Switch(Box<SwitchExpr>),
    /// Postfix `?` error/option propagation (`expr?`).
    Try(Box<Expr>),
    /// `expr or default`, `expr or { ... }`, or `expr or e { ... }`.
    Or {
        expr: Box<Expr>,
        fallback: Box<OrFallback>,
    },
}

/// One segment of an interpolated string literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StringPart {
    Literal(String),
    Expr(Expr),
}

/// One argument in a function or method call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallArg {
    pub mutable: bool,
    pub value: Expr,
    pub span: Span,
}

/// One `name: value` initializer inside a struct literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
    pub span: Span,
}

/// Unary prefix operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
}

/// Binary operators (precedence follows C; mixing bit ops with other ops requires parens).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    // Multiplicative
    Mul,
    Div,
    Rem,
    // Additive
    Add,
    Sub,
    // Shifts
    Shl,
    Shr,
    // Relational
    Lt,
    LtEq,
    Gt,
    GtEq,
    // Equality
    Eq,
    NotEq,
    // Bitwise AND
    BitAnd,
    // Bitwise XOR
    BitXor,
    // Bitwise OR
    BitOr,
    // Logical AND
    And,
    // Logical OR
    Or,
}

impl BinaryOp {
    /// Returns whether this operator is one of the bitwise operators (`&`, `|`, `^`, `<<`, `>>`).
    #[must_use]
    pub const fn is_bitwise(self) -> bool {
        matches!(
            self,
            Self::BitAnd | Self::BitOr | Self::BitXor | Self::Shl | Self::Shr
        )
    }

    /// Returns the source spelling of this operator.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Add => "+",
            Self::Sub => "-",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::Lt => "<",
            Self::LtEq => "<=",
            Self::Gt => ">",
            Self::GtEq => ">=",
            Self::Eq => "==",
            Self::NotEq => "!=",
            Self::BitAnd => "&",
            Self::BitXor => "^",
            Self::BitOr => "|",
            Self::And => "&&",
            Self::Or => "||",
        }
    }
}
