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

/// Passing mode for a parameter, receiver, or call-site argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ParamMode {
    Read,
    Mut,
    Own,
}

impl ParamMode {
    #[must_use]
    pub const fn is_mut(self) -> bool {
        matches!(self, Self::Mut)
    }

    #[must_use]
    pub const fn is_own(self) -> bool {
        matches!(self, Self::Own)
    }
}

/// A top-level item in a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Use(UseDecl),
    Fn(FnDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Concept(ConceptDecl),
    Builtin(BuiltinDecl),
    Const(ConstDecl),
    Global(GlobalDecl),
    Type(TypeDecl),
    Test(TestDecl),
}

impl Item {
    /// The type this item declares and the methods written in its body, when it has any.
    #[must_use]
    pub fn type_methods(&self) -> Option<(&Ident, &[FnDecl])> {
        let (name, methods) = match self {
            Self::Struct(d) => (&d.name, &d.methods),
            Self::Enum(d) => (&d.name, &d.methods),
            Self::Type(d) => (&d.name, &d.methods),
            Self::Builtin(d) => (&d.name, &d.methods),
            _ => return None,
        };
        (!methods.is_empty()).then_some((name, methods.as_slice()))
    }
}

/// A generic type parameter (`T`, `T: Bound`, or `T: pkg.Bound`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeParam {
    pub name: Ident,
    pub bound_pkg: Option<Ident>,
    pub bound: Option<Ident>,
    pub span: Span,
}

/// A `concept Name { fn method(...) ... }` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConceptDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub methods: Vec<ConceptMethod>,
    pub span: Span,
}

/// One method signature inside a `concept` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConceptMethod {
    pub name: Ident,
    pub is_unsafe: bool,
    pub receiver: Option<Receiver>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub span: Span,
}

/// A top-level type alias / distinct / ruled type definition (`[pub] type Name = [distinct] T [rule]`).
/// Only a `distinct` type may have methods (`type Id = distinct u64 { fn ... }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub vis: Visibility,
    pub name: Ident,
    /// Only on `distinct` types; an alias has none.
    pub claims: Vec<Claim>,
    pub is_distinct: bool,
    pub ty: TypeExpr,
    pub methods: Vec<FnDecl>,
    pub span: Span,
}

/// A top-level `test "name" { ... }` block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestDecl {
    pub name: String,
    pub name_span: Span,
    pub body: Block,
    pub span: Span,
}

/// A package import (`use std.fs`, `use helper`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseDecl {
    pub path: Vec<Ident>,
    pub span: Span,
}

/// A top-level mutable global declaration (`[pub] mut NAME [: Type] = expr`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GlobalDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub ty: Option<TypeExpr>,
    pub value: Expr,
    pub span: Span,
}

/// A function or method declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnDecl {
    pub vis: Visibility,
    pub is_unsafe: bool,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub receiver: Option<Receiver>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub body: Block,
    pub span: Span,
    /// Set on the two declarations made from one `extern fn` line of a facts file.
    pub c_extern: Option<Box<CExtern>>,
}

/// What an `extern fn` of a facts file adds to an ordinary function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CExtern {
    /// The function Denim code calls: the `assert` lines of the facts file, then the call.
    Wrapper,
    /// The C function itself, which has no body. `caps` is the `caps [..]` line, if any.
    Function {
        c_name: String,
        caps: Option<Vec<Ident>>,
    },
}

/// A method receiver (`self`, `mut self`, or `own self`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Receiver {
    pub mutable: bool,
    pub mode: ParamMode,
    pub span: Span,
}

/// A function or method parameter (`name: Type`, `mut name: Type`, or `own name: Type`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub mutable: bool,
    pub mode: ParamMode,
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// A struct-level `assert(cond)` or `test assert(cond)` invariant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructRule {
    pub is_test: bool,
    pub cond: Expr,
    pub span: Span,
}

/// A struct declaration (`[pub] struct Name { ... }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub claims: Vec<Claim>,
    pub fields: Vec<StructField>,
    /// Struct-level `assert(cond)` / `test assert(cond)` invariant rules.
    pub rules: Vec<StructRule>,
    pub methods: Vec<FnDecl>,
    pub span: Span,
}

/// A concept named on a type's first line: `Show` or `dep.Show` in `struct A: Show, dep.Show`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    pub pkg: Option<Ident>,
    pub name: Ident,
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
    pub type_params: Vec<TypeParam>,
    pub claims: Vec<Claim>,
    pub variants: Vec<EnumVariant>,
    pub methods: Vec<FnDecl>,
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

/// `builtin string { ... }`: the methods std.core gives a built-in type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuiltinDecl {
    /// `string`, `u8` or `[]u8`.
    pub name: Ident,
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
    /// A named type (`int`, `u8`, `w32`, `bool`, `string`, `void`, `Fs`, `Point`, ...).
    Named(Ident),
    /// A package-qualified type (`fs.Error`, `io.Stream`).
    Qualified(Box<QualifiedType>),
    /// A parameterized type (`Option[int]`, `Result[int, ParseError]`, `Result[void, string]`).
    Generic(Box<GenericType>),
    /// A fixed-size array type (`[4]int`, `[MAX_BITS + 1]u16`).
    Array { len: Box<Expr>, elem: Box<TypeExpr> },
    /// A borrowed slice/view type (`[]int`, `[]u8`).
    View { elem: Box<TypeExpr> },
    /// A growable owned list type (`[..]int`, `[..]u8`).
    List { elem: Box<TypeExpr> },
    /// An ARC-managed shared read-only reference (`ref Config`).
    Ref { inner: Box<TypeExpr> },
    /// A non-owning weak reference (`weak Node`).
    Weak { inner: Box<TypeExpr> },
    /// A function/closure type (`fn(int, mut []u8) -> bool`).
    Fn(Box<FnType>),
    /// A type constrained by an inline rule (`int in 0..=100`, `int >= lo`).
    Ruled {
        base: Box<TypeExpr>,
        rule: Box<TypeRule>,
    },
}

/// An inline rule attached to a type (`in lo..hi`, `in lo..=hi`, `>= lo`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeRule {
    pub kind: TypeRuleKind,
    pub span: Span,
}

/// Kinds of inline type rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeRuleKind {
    Range {
        lo: Box<Expr>,
        hi: Box<Expr>,
        inclusive: bool,
    },
    Cmp {
        op: BinaryOp,
        rhs: Box<Expr>,
    },
}

/// A function or closure type expression (`fn(T1, mut T2) -> R`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnType {
    pub is_mut: bool,
    pub params: Vec<FnTypeParam>,
    pub return_type: Option<TypeExpr>,
}

/// One parameter in a `fn(...)` type expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnTypeParam {
    pub mode: ParamMode,
    pub ty: TypeExpr,
    pub span: Span,
}

/// A package-qualified type name (`fs.Error`, `io.Stream`, `pkg.Stack[int]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QualifiedType {
    pub pkg: Ident,
    pub name: Ident,
    pub args: Vec<TypeExpr>,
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
    /// A local that is assigned once, later: `name: T`.
    DeclareLater { name: Ident, ty: TypeExpr },
    /// Assignment or compound assignment: `target = value`, `target += value`, etc.
    Assign {
        target: Expr,
        op: AssignOp,
        op_span: Span,
        value_mut: bool,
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
    /// Scoped loan / view-struct block: `with [mut] name := place { ... }`.
    With(Box<WithStmt>),
    /// Scoped context override: `with Kind = value { ... }`.
    WithContext(Box<WithContextStmt>),
    /// `assert(cond)` or `test assert(cond)`.
    Assert { is_test: bool, cond: Box<Expr> },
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

/// A `with [mut] name := place { ... }` scoped loan block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WithStmt {
    pub mutable: bool,
    pub name: Ident,
    pub value: Expr,
    pub body: Block,
    pub span: Span,
}

/// A `with Kind = value { ... }` context-override block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WithContextStmt {
    pub kind: Ident,
    /// `None` represents `with Alloc.none { ... }`.
    pub value: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

/// Optional binding in `if [mut] x := opt { ... }` or `if x := opt then ... else ...`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfBind {
    pub mutable: bool,
    pub name: Ident,
}

/// One `if` or `else if` branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfBranch {
    pub bind: Option<IfBind>,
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
    /// `for [mut] binding[, value_binding] in iter { ... }`
    ForIn {
        mutable: bool,
        binding: Ident,
        value_binding: Option<Ident>,
        iter: Expr,
    },
    /// `for [mut] binding := expr { ... }`
    ForOpt {
        mutable: bool,
        binding: Ident,
        expr: Expr,
    },
}

/// One `if` or `else if` branch in a value `if ... then ... else ...` expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfExprBranch {
    pub bind: Option<IfBind>,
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
    /// `None`, `Some(h)`, `Ok()`, `Shape.Circle(r)`, `fs.Error.NotFound`, `Err(E.Bad(c))`, `MAX`.
    Variant {
        pkg: Option<Box<Ident>>,
        qualifier: Option<Ident>,
        name: Ident,
        /// `Some(args)` when `(...)` was written, `None` for bare names (`None`, `Point`, `h`, `MAX`).
        args: Option<Vec<Pattern>>,
        /// `true` when written with a leading dot (`.Red`, `.Ident(s)`).
        leading_dot: bool,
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
    FloatLit(String),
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
        type_args: Vec<TypeExpr>,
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
    /// Growable list literal: `[..]int{1, 2, 3}`, `[..]string{}`, or untyped `[..]{1, 2}` (rejected in sema).
    ListLit(Box<ListLitExpr>),
    /// Struct or zero-value literal: `Counter{}`, `Reader{pos: 2}`, `[16]u16{}`.
    StructLit {
        ty: TypeExpr,
        fields: Vec<FieldInit>,
    },
    /// Explicit type conversion with a compound type target: `[..]int(own r)`, `[4]u8(a)`.
    TypeConv(Box<TypeConvExpr>),
    /// Explicit generic call: `list[u8](0x89, 0x50)`, `f[Option[int]](1, Some(2))`.
    GenericCall(Box<GenericCallExpr>),
    /// Parameterized type receiver before `.`: `Stack[int].new()`, `Tree[int].Leaf(1)`.
    GenericTypeRef(Box<TypeExpr>),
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
    /// Binding `else`: `x := T(v) else { ... }` or `x := T(v) else value`. Only the parser
    /// for a local declaration builds it, around the declaration's whole value; the
    /// fallback never has a binding.
    BindElse {
        expr: Box<Expr>,
        fallback: Box<OrFallback>,
    },
    /// `ref expr` — allocate an ARC-managed shared reference.
    Ref(Box<Expr>),
    /// `weak expr` — create a weak handle to an existing `ref`.
    Weak(Box<Expr>),
    /// `own place` — explicitly move ownership out of a named place.
    Own(Box<Expr>),
    /// Arrow closure: `x => expr`, `(a, b) => { ... }`, `own (x) => ...`.
    Closure(Box<ClosureExpr>),
    /// Brackets placed before an identifier without `{}` or `()`, e.g. `[..]data`, `[]data`, `[N]data`.
    PrefixBracket(Box<PrefixBracketExpr>),
    /// Context-inferred enum variant: `.Red`, `.Rgb(1, 2, 3)`.
    ContextVariant {
        variant: Ident,
        args: Option<Vec<CallArg>>,
    },
    /// `unsafe { ... }` block expression or statement.
    Unsafe(Box<Block>),
}

/// Prefix-bracket form written in expression position without `{}` or `()`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrefixBracketKind {
    List,
    View,
    Array(Box<Expr>),
}

/// Expression with brackets written on the left of a name, diagnosed by `denim-sema`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrefixBracketExpr {
    pub kind: PrefixBracketKind,
    pub name: Ident,
}

/// Explicit conversion with a non-identifier type target: `[..]int(own r)`, `[4]u8(a)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeConvExpr {
    pub ty: TypeExpr,
    pub args: Vec<CallArg>,
}

/// Growable list literal: `[..]T{e0, e1}`, `[..]T{}`, or missing-type `[..]{e0, e1}`.
/// A bare `{e0, e1}` inside another list or array literal is a row: `is_row`, with no `ty`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListLitExpr {
    pub ty: Option<TypeExpr>,
    pub is_row: bool,
    pub elems: Vec<Expr>,
}

/// Explicit generic call: `name[T](e0, ...)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericCallExpr {
    pub callee: Ident,
    pub type_args: Vec<TypeExpr>,
    pub args: Vec<CallArg>,
}

/// An arrow closure expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureExpr {
    pub is_mut: bool,
    pub is_own: bool,
    pub params: Vec<ClosureParam>,
    pub return_type: Option<TypeExpr>,
    pub body: ClosureBody,
    pub span: Span,
}

/// One parameter of an arrow closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureParam {
    pub mode: ParamMode,
    pub name: Ident,
    pub ty: Option<TypeExpr>,
    pub span: Span,
}

/// Body of an arrow closure: either a single expression or a `{ ... }` block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosureBody {
    Expr(Box<Expr>),
    Block(Block),
}

/// Alignment direction in a `{expr:spec}` format spec.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FormatAlign {
    Right,
    Left,
}

/// Integer radix in a `{expr:spec}` format spec.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FormatRadix {
    Dec,
    HexLower,
    HexUpper,
    Octal,
    Bin,
}

impl FormatRadix {
    /// Returns the single-letter suffix for non-decimal radixes.
    #[must_use]
    pub const fn letter(self) -> Option<char> {
        match self {
            Self::Dec => None,
            Self::HexLower => Some('x'),
            Self::HexUpper => Some('X'),
            Self::Octal => Some('o'),
            Self::Bin => Some('b'),
        }
    }
}

/// Parsed `{expr:spec}` formatting spec (`[-|0][width][.prec][x|X|o|b]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FormatSpec {
    pub align: FormatAlign,
    pub zero_pad: bool,
    pub width: Option<u32>,
    pub precision: Option<u32>,
    pub radix: FormatRadix,
    pub span: Span,
}

impl FormatSpec {
    /// Formats this spec back as `:spec` (or empty if no fields remain) with selected flags dropped.
    #[must_use]
    pub fn render_filtered(self, keep_zero: bool, keep_prec: bool, keep_radix: bool) -> String {
        let mut s = String::new();
        if self.align == FormatAlign::Left {
            s.push('-');
        } else if keep_zero && self.zero_pad {
            s.push('0');
        }
        if let Some(w) = self.width {
            s.push_str(&w.to_string());
        }
        if keep_prec && let Some(p) = self.precision {
            s.push('.');
            s.push_str(&p.to_string());
        }
        if keep_radix && let Some(ch) = self.radix.letter() {
            s.push(ch);
        }
        if s.is_empty() { s } else { format!(":{s}") }
    }
}

/// One segment of an interpolated string literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StringPart {
    Literal(String),
    Expr {
        expr: Expr,
        spec: Option<FormatSpec>,
    },
    /// Debug interpolation `{expr=}`: prints `<text> = <value>`.
    DebugExpr {
        expr: Expr,
        text: String,
    },
}

/// One argument in a function or method call.
/// Whether it's mutable, with what value, span of text
/// and with what mode(is arg being read, owned or mutated?)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallArg {
    pub mutable: bool,
    pub mode: ParamMode,
    pub value: Expr,
    pub span: Span,
}

/// One `name: value` initializer inside a struct literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldInit {
    pub name: Ident,
    pub mutable: bool,
    pub value: Expr,
    pub span: Span,
}

/// Unary prefix operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
    Deref,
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
