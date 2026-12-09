//! Typed high-level IR (HIR) produced by `proto-sema`.

use proto_syntax::Span;
use proto_syntax::ast::{AssignOp, BinaryOp, ParamMode, Receiver, UnaryOp, Visibility};

use crate::types::{
    CapKind, ConstId, DistinctId, EnumId, FnId, GlobalId, IntKind, LocalId, StdIntrinsic, StructId,
    Type, TypeOwner,
};

/// A fully resolved and type-checked module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirModule {
    pub structs: Vec<HirStruct>,
    pub enums: Vec<HirEnum>,
    pub distincts: Vec<HirDistinct>,
    pub consts: Vec<HirConst>,
    pub globals: Vec<HirGlobal>,
    pub functions: Vec<HirFn>,
    pub tests: Vec<HirTest>,
    pub entry_fn: Option<FnId>,
}

/// A resolved `type Name = distinct T [rule]` declaration (`TYP-19`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirDistinct {
    pub id: DistinctId,
    pub vis: Visibility,
    /// Package prefix for named packages; `None` for single-file programs without a manifest.
    pub pkg: Option<String>,
    pub name: String,
    /// Immediate base type (peeled of aliases; may be another `Distinct`).
    pub base_ty: Type,
    /// Concrete underlying representation type (peeled of both aliases and nested `Distinct`s).
    pub repr_ty: Type,
    pub rule: Option<HirRule>,
    pub elem_rule: Option<HirRule>,
    pub is_copy: bool,
    pub needs_drop: bool,
    pub span: Span,
}

/// A compiled `test "name" { ... }` entry point (`CNT-12`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirTest {
    pub name: String,
    pub fn_id: FnId,
    pub span: Span,
}

/// A resolved top-level mutable global (`Atomic`/`Lock`, `STM-13`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirGlobal {
    pub id: GlobalId,
    pub vis: Visibility,
    /// Package prefix for named packages; `None` for single-file programs without a manifest.
    pub pkg: Option<String>,
    pub name: String,
    pub ty: Type,
    pub value: HirExpr,
    pub span: Span,
}

/// A type-checked inline rule attached to a value (`in lo..hi`, `in lo..=hi`, `>= lo`; `CNT-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirRule {
    pub kind: HirRuleKind,
    /// Human-readable rule condition text (e.g. `hi >= lo`, `p in 0..=100`) for traps and diagnostics.
    pub text: String,
    pub span: Span,
}

/// Kinds of inline type rules (`CNT-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirRuleKind {
    Range {
        lo: Box<HirExpr>,
        hi: Box<HirExpr>,
        inclusive: bool,
    },
    Cmp {
        op: BinaryOp,
        rhs: Box<HirExpr>,
    },
}

/// A return-position contract rule (`CNT-02`, `CNT-03`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirReturnRule {
    /// Applies directly to the returned value (`-> int in lo..=hi`, `-> Percent`).
    Value(HirRule),
    /// Applies only to the `Ok` payload of `Result[T <rule>, E]` (`CNT-03`).
    ResultOk(HirRule),
    /// Applies only to the `Some` payload of `Option[T <rule>]` (`CNT-03`).
    OptionSome(HirRule),
    /// Applies to every element of a returned `[..]T` / `[]T` / `[N]T`.
    Elem(HirRule),
}

/// A typed struct-level invariant `assert(cond)` or `test assert(cond)` (`CNT-06`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirStructInvariant {
    pub is_test: bool,
    /// Condition evaluated with struct fields as `HirExprKind::Field { object: SelfRef, .. }`.
    pub cond: HirExpr,
    /// Indices of fields referenced by this invariant (for incremental re-checking).
    pub referenced_fields: Vec<usize>,
    /// True if evaluating `cond` calls a function that loops (walks a list; `CNT-06`).
    pub walks_list: bool,
    /// Source text of `cond` for runtime trap messages.
    pub text: String,
    pub span: Span,
}

/// A resolved struct declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirStruct {
    pub id: StructId,
    pub vis: Visibility,
    /// Package prefix for built-in std packages (e.g. `Some("std_io")`); `None` for user items.
    pub pkg: Option<String>,
    pub name: String,
    pub fields: Vec<HirFieldDef>,
    /// Struct-level `assert(cond)` and `test assert(cond)` invariants (`CNT-06`).
    pub invariants: Vec<HirStructInvariant>,
    /// True for runtime-owned resource handles like `io.Stream` that close on drop.
    pub is_resource: bool,
    /// True for one-level cursor structs (`Split`, `Lines`, `PathParts`; `TYP-05`).
    pub is_cursor: bool,
    /// True if this struct declares any field rule or `assert(...)` invariant rule (`CNT-06`, `TYP-25`).
    pub has_rules: bool,
    /// True iff this struct owns nothing and copies freely (`TYP-22`).
    pub is_copy: bool,
    /// True iff this struct owns resources that need cleanup on drop (`TYP-18`).
    pub needs_drop: bool,
    pub span: Span,
}

/// A resolved field in a struct declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirFieldDef {
    pub vis: Visibility,
    pub name: String,
    pub ty: Type,
    /// Optional inline/named rule on this field's value (`hi: int >= lo`, `p: Percent`; `CNT-02`).
    pub rule: Option<HirRule>,
    /// Optional element rule on a collection field (`codes: [..]CodeLen`; `CNT-02`).
    pub elem_rule: Option<HirRule>,
    /// Indices of sibling fields referenced by `rule` (for incremental re-checking).
    pub rule_deps: Vec<usize>,
    /// True if this `pub` field is named in a struct rule and therefore read-only outside its package (`TYP-25`).
    pub read_only_outside: bool,
    pub span: Span,
}

/// A resolved enum declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirEnum {
    pub id: EnumId,
    pub vis: Visibility,
    /// Package prefix for built-in std packages (e.g. `Some("std_fs")`); `None` for user items.
    pub pkg: Option<String>,
    pub name: String,
    pub variants: Vec<HirEnumVariant>,
    /// True iff this enum was synthesized for an inferred error set `Result[T, _]` (`TYP-14`).
    pub is_error_set: bool,
    /// True iff this enum owns nothing and copies freely (`TYP-22`).
    pub is_copy: bool,
    /// True iff this enum owns resources that need cleanup on drop (`TYP-18`).
    pub needs_drop: bool,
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
    /// Package prefix for named packages; `None` for single-file programs without a manifest.
    pub pkg: Option<String>,
    pub name: String,
    pub ty: Type,
    /// Optional element rule (`CNT-02`) on a `const` array (e.g. `[29]ExtraBits`).
    pub elem_rule: Option<HirRule>,
    pub value: HirExpr,
    pub const_val: Option<ConstValue>,
    pub span: Span,
}

/// A resolved function or `impl` method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirFn {
    pub id: FnId,
    pub vis: Visibility,
    /// Package prefix for built-in std packages (e.g. `Some("std_fs")`); `None` for user items.
    pub pkg: Option<String>,
    pub owner: Option<TypeOwner>,
    pub name: String,
    pub receiver: Option<Receiver>,
    pub params: Vec<HirParam>,
    pub return_type: Type,
    /// Optional return contract rule (`CNT-02`, `CNT-03`).
    pub return_rule: Option<HirReturnRule>,
    /// Number of leading statements forming "the top" (`assert`, `defer assert`, top ghosts; `CNT-04`).
    pub top_stmt_count: usize,
    /// True if this function directly contains a loop or transitively calls one (`CNT-06`).
    pub has_loop: bool,
    pub locals: Vec<HirLocal>,
    pub body: HirBlock,
    pub span: Span,
}

/// A resolved function parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirParam {
    pub local_id: LocalId,
    pub mutable: bool,
    pub mode: ParamMode,
    pub name: String,
    pub ty: Type,
    /// Optional inline/named rule on this parameter (`hi: int >= lo`, `p: Percent`; `CNT-02`).
    pub rule: Option<HirRule>,
    /// Optional element rule on a collection parameter (`xs: []CodeLen`; `CNT-02`).
    pub elem_rule: Option<HirRule>,
    pub span: Span,
}

/// Metadata for a local variable or parameter slot in a function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirLocal {
    pub id: LocalId,
    pub name: String,
    pub mutable: bool,
    pub mode: ParamMode,
    pub ty: Type,
    /// Optional element rule when this local holds a ruled collection (`[..]CodeLen`, `[]CodeLen`, `[N]CodeLen`).
    pub elem_rule: Option<HirRule>,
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
    /// Scoped loan / view-struct block (`STM-09`).
    With {
        local: LocalId,
        mutable: bool,
        value: HirExpr,
        body: HirBlock,
    },
    /// Scoped context override (`STM-10`, `CAP-04`).
    WithContext {
        kind: CapKind,
        value: HirExpr,
        body: HirBlock,
    },
    /// `assert(cond)` or `test assert(cond)` (`CNT-05` / M3).
    Assert {
        is_test: bool,
        cond: HirExpr,
    },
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
    pub scrutinee_is_mut: bool,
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
    IntRange {
        lo: i128,
        hi: i128,
    },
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
    Result {
        err_ty: Type,
    },
    /// Wraps a single incoming error `err_ty` into `target_enum`'s 1-field variant `variant_idx`.
    ResultWrap {
        err_ty: Type,
        target_enum: EnumId,
        variant_idx: usize,
    },
    /// Maps each variant `i` of an inferred error-set `source_enum` into `target_enum`'s variant `variant_map[i]`.
    ResultWrapSet {
        source_enum: EnumId,
        target_enum: EnumId,
        variant_map: Vec<usize>,
    },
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
    ForCursor {
        binding: LocalId,
        iter: HirExpr,
        start_fn: FnId,
        next_fn: FnId,
        elem_ty: Type,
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
    Global(GlobalId),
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
    /// Explicit checked or wrapping integer conversion (`u16(x)`, `w32(x)`, `Digit(x)`).
    Convert {
        expr: Box<HirExpr>,
        from: IntKind,
        to: IntKind,
        /// Optional subset-type rule (`TYP-19`, e.g., `Digit(x)`) checked in one step.
        rule: Option<Box<(String, HirRule)>>,
    },
    /// Zero-cost representation-preserving cast between a `distinct` type and its base (`TYP-19`).
    DistinctCast(Box<HirExpr>),
    /// Zero-copy coercion from fixed array `[N]T` to view `[]T`.
    ArrayToView(Box<HirExpr>),
    /// Zero-copy coercion from growable list `[..]T` to view `[]T`.
    ListToView(Box<HirExpr>),
    /// Empty growable list literal (`[..]T{}`).
    ListZero {
        elem: Type,
        elem_rule: Option<Box<HirRule>>,
    },
    /// Allocate an ARC-managed shared reference (`ref expr`).
    Ref(Box<HirExpr>),
    /// Fallible ARC allocation (`ref.try_new(expr) -> Result[ref T, AllocError]`, `CAP-05`).
    RefTryNew(Box<HirExpr>),
    /// Create a weak handle from an existing `ref` (`weak expr`).
    Weak(Box<HirExpr>),
    /// Identity comparison on two `ref T` values (`ref.same(a, b)`).
    RefSame {
        lhs: Box<HirExpr>,
        rhs: Box<HirExpr>,
    },
    /// Dereference a `ref T` to access its inner value/fields.
    RefDeref(Box<HirExpr>),
    /// `Atomic.new(val)`.
    AtomicNew(Box<HirExpr>),
    /// `Lock.new(val)`.
    LockNew(Box<HirExpr>),
    /// Reference to a top-level function as a `fn(...) -> R` value.
    FnRef(FnId),
    /// Arrow closure (`x => ...`, `own (x) => ...`).
    Closure(Box<HirClosure>),
    /// Indirect call through a `fn(...) -> R` value or closure.
    CallIndirect {
        callee: Box<HirExpr>,
        args: Vec<HirCallArg>,
    },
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
    /// Built-in `list(e0, ...)` or `try_list(e0, ...)` heap list constructor (`TYP-10`, `CAP-05`).
    ListLit {
        elems: Vec<HirExpr>,
        fallible: bool,
    },
    /// Struct literal with unspecified fields zero-initialized.
    StructLit {
        struct_id: StructId,
        fields: Vec<(usize, HirExpr)>,
    },
    /// Fixed-array zero-value literal (`[16]u16{}`).
    ArrayZero {
        len: usize,
        elem: Type,
        elem_rule: Option<Box<HirRule>>,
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
    /// Built-in `print("...")` statement expression (`CAP-07`).
    Print {
        parts: Vec<HirStringPart>,
    },
    /// Allocation-free formatted write into `io.Stream` (`CAP-05`, `LEX-12`).
    StreamWriteFmt {
        receiver: Box<HirExpr>,
        parts: Vec<HirStringPart>,
    },
    /// Streamed formatted write into `strings.Builder` (`CAP-05`, `LEX-12`, no temp string).
    BuilderWriteFmt {
        receiver: Box<HirExpr>,
        parts: Vec<HirStringPart>,
        fallible: bool,
    },
    /// Compiler-internal runtime intrinsic (only inside `std/` packages).
    StdIntrinsic {
        kind: StdIntrinsic,
        args: Vec<HirCallArg>,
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
    /// Debug interpolation `{expr=}` (`LEX-12`): prints `<text> = <value>`.
    DebugExpr {
        text: String,
        expr: HirExpr,
    },
}

/// A typed arrow closure (`EXP-14`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirClosure {
    pub is_mut: bool,
    pub is_own: bool,
    pub params: Vec<HirParam>,
    pub return_type: Type,
    pub locals: Vec<HirLocal>,
    pub captures: Vec<HirCapture>,
    pub mutates_capture: bool,
    pub body: HirBlock,
    pub span: Span,
}

/// One outer local captured by an arrow closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirCapture {
    pub outer_local: LocalId,
    pub inner_local: LocalId,
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub mutated: bool,
    pub by_move: bool,
    pub span: Span,
}

/// A resolved call argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirCallArg {
    pub mutable: bool,
    pub mode: ParamMode,
    pub value: HirExpr,
    pub span: Span,
}

/// Resolved target of a method call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirMethod {
    User(FnId),
    ListPush,
    ListTryPush,
    ListPop,
    ListClear,
    ListTruncate,
    ListReserve,
    ListTryReserve,
    ListClone,
    ListTryClone,
    ValueClone,
    ValueTryClone,
    CloneIn,
    TryCloneIn,
    RefClone,
    RefGet,
    RefMakeMut,
    RefTryMakeMut,
    WeakUpgrade,
    WeakClone,
    AtomicLoad,
    AtomicStore,
    AtomicAdd,
    LockGet,
    LockSet,
    LockReplace,
}

/// Resolved target of a field access.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirField {
    StructField(usize),
    Len,
}

/// Decides copy-vs-move (`TYP-22`) and drop-need (`TYP-18`) once per struct, enum, and distinct
/// declaration after all fields and variants are resolved, storing both flags on each
/// declaration so MIR and lowering read them without re-walking declarations.
pub(crate) fn compute_copy_and_drop_flags(
    structs: &mut [HirStruct],
    enums: &mut [HirEnum],
    distincts: &mut [HirDistinct],
) {
    let struct_copy: Vec<bool> = (0..structs.len())
        .map(|i| {
            let mut vs = std::collections::HashSet::new();
            let mut ve = std::collections::HashSet::new();
            compute_type_is_copy(
                &Type::Struct(StructId(i)),
                structs,
                enums,
                distincts,
                &mut vs,
                &mut ve,
            )
        })
        .collect();
    let enum_copy: Vec<bool> = (0..enums.len())
        .map(|i| {
            let mut vs = std::collections::HashSet::new();
            let mut ve = std::collections::HashSet::new();
            compute_type_is_copy(
                &Type::Enum(EnumId(i)),
                structs,
                enums,
                distincts,
                &mut vs,
                &mut ve,
            )
        })
        .collect();
    let distinct_copy: Vec<bool> = (0..distincts.len())
        .map(|i| {
            let mut vs = std::collections::HashSet::new();
            let mut ve = std::collections::HashSet::new();
            compute_type_is_copy(
                &distincts[i].repr_ty,
                structs,
                enums,
                distincts,
                &mut vs,
                &mut ve,
            )
        })
        .collect();
    let struct_drop: Vec<bool> = (0..structs.len())
        .map(|i| {
            let mut vs = std::collections::HashSet::new();
            let mut ve = std::collections::HashSet::new();
            compute_type_needs_drop(
                &Type::Struct(StructId(i)),
                structs,
                enums,
                distincts,
                &mut vs,
                &mut ve,
            )
        })
        .collect();
    let enum_drop: Vec<bool> = (0..enums.len())
        .map(|i| {
            let mut vs = std::collections::HashSet::new();
            let mut ve = std::collections::HashSet::new();
            compute_type_needs_drop(
                &Type::Enum(EnumId(i)),
                structs,
                enums,
                distincts,
                &mut vs,
                &mut ve,
            )
        })
        .collect();
    let distinct_drop: Vec<bool> = (0..distincts.len())
        .map(|i| {
            let mut vs = std::collections::HashSet::new();
            let mut ve = std::collections::HashSet::new();
            compute_type_needs_drop(
                &distincts[i].repr_ty,
                structs,
                enums,
                distincts,
                &mut vs,
                &mut ve,
            )
        })
        .collect();
    for ((s, copy), drop) in structs.iter_mut().zip(struct_copy).zip(struct_drop) {
        s.is_copy = copy;
        s.needs_drop = drop;
    }
    for ((e, copy), drop) in enums.iter_mut().zip(enum_copy).zip(enum_drop) {
        e.is_copy = copy;
        e.needs_drop = drop;
    }
    for ((d, copy), drop) in distincts.iter_mut().zip(distinct_copy).zip(distinct_drop) {
        d.is_copy = copy;
        d.needs_drop = drop;
    }
}

fn compute_type_needs_drop(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
    visited_s: &mut std::collections::HashSet<StructId>,
    visited_e: &mut std::collections::HashSet<EnumId>,
) -> bool {
    match ty.peel_alias() {
        Type::String
        | Type::List(_)
        | Type::Ref(_)
        | Type::Weak(_)
        | Type::Fn { .. }
        | Type::Cap(_) => true,
        Type::Lock(inner) | Type::Array { elem: inner, .. } | Type::Option(inner) => {
            compute_type_needs_drop(inner, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Result { ok, err } => {
            compute_type_needs_drop(ok, structs, enums, distincts, visited_s, visited_e)
                || compute_type_needs_drop(err, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Struct(sid) => {
            if !visited_s.insert(*sid) {
                return false;
            }
            structs.get(sid.0).is_some_and(|s| {
                s.is_resource
                    || s.fields.iter().any(|f| {
                        compute_type_needs_drop(
                            &f.ty, structs, enums, distincts, visited_s, visited_e,
                        )
                    })
            })
        }
        Type::Enum(eid) => {
            if !visited_e.insert(*eid) {
                return false;
            }
            enums.get(eid.0).is_some_and(|e| {
                e.variants.iter().any(|v| {
                    v.fields.iter().any(|f| {
                        compute_type_needs_drop(
                            &f.ty, structs, enums, distincts, visited_s, visited_e,
                        )
                    })
                })
            })
        }
        Type::Distinct(did) => distincts.get(did.0).is_some_and(|d| {
            compute_type_needs_drop(&d.repr_ty, structs, enums, distincts, visited_s, visited_e)
        }),
        _ => false,
    }
}

fn compute_type_is_copy(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
    visited_s: &mut std::collections::HashSet<StructId>,
    visited_e: &mut std::collections::HashSet<EnumId>,
) -> bool {
    match ty.peel_alias() {
        Type::Int(_) | Type::Bool | Type::Void | Type::Never | Type::View(_) | Type::Error => true,
        Type::String
        | Type::List(_)
        | Type::Ref(_)
        | Type::Weak(_)
        | Type::Atomic(_)
        | Type::Lock(_)
        | Type::Fn { .. }
        | Type::Cap(_) => false,
        Type::Array { elem, .. } | Type::Option(elem) => {
            compute_type_is_copy(elem, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Result { ok, err } => {
            compute_type_is_copy(ok, structs, enums, distincts, visited_s, visited_e)
                && compute_type_is_copy(err, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Struct(sid) => {
            if !visited_s.insert(*sid) {
                return true;
            }
            structs.get(sid.0).is_none_or(|s| {
                !s.is_resource
                    && s.fields.iter().all(|f| {
                        compute_type_is_copy(&f.ty, structs, enums, distincts, visited_s, visited_e)
                    })
            })
        }
        Type::Enum(eid) => {
            if !visited_e.insert(*eid) {
                return true;
            }
            enums.get(eid.0).is_none_or(|e| {
                e.variants.iter().all(|v| {
                    v.fields.iter().all(|f| {
                        compute_type_is_copy(&f.ty, structs, enums, distincts, visited_s, visited_e)
                    })
                })
            })
        }
        Type::Distinct(did) => distincts.get(did.0).is_none_or(|d| {
            compute_type_is_copy(&d.repr_ty, structs, enums, distincts, visited_s, visited_e)
        }),
        Type::Alias { .. } => unreachable!("peeled above"),
    }
}

/// Returns `true` if `ty` owns nothing and copies freely (`TYP-22`).
///
/// Reads the precomputed `is_copy` flag stored on `HirStruct`, `HirEnum`, and `HirDistinct`.
#[must_use]
pub fn is_copy_type(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    match ty.peel_alias() {
        Type::Int(_) | Type::Bool | Type::Void | Type::Never | Type::View(_) | Type::Error => true,
        Type::String
        | Type::List(_)
        | Type::Ref(_)
        | Type::Weak(_)
        | Type::Atomic(_)
        | Type::Lock(_)
        | Type::Fn { .. }
        | Type::Cap(_) => false,
        Type::Array { elem, .. } | Type::Option(elem) => {
            is_copy_type(elem, structs, enums, distincts)
        }
        Type::Result { ok, err } => {
            is_copy_type(ok, structs, enums, distincts)
                && is_copy_type(err, structs, enums, distincts)
        }
        Type::Struct(sid) => structs.get(sid.0).is_none_or(|s| s.is_copy),
        Type::Enum(eid) => enums.get(eid.0).is_none_or(|e| e.is_copy),
        Type::Distinct(did) => distincts.get(did.0).is_none_or(|d| d.is_copy),
        Type::Alias { .. } => unreachable!("peeled above"),
    }
}

/// Returns `true` if `ty` owns resources that need cleanup on drop (`TYP-18`).
///
/// Reads the precomputed `needs_drop` flag stored on `HirStruct`, `HirEnum`, and `HirDistinct`.
#[must_use]
pub fn type_needs_drop(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    match ty.peel_alias() {
        Type::String
        | Type::List(_)
        | Type::Ref(_)
        | Type::Weak(_)
        | Type::Fn { .. }
        | Type::Cap(_) => true,
        Type::Lock(inner) | Type::Array { elem: inner, .. } | Type::Option(inner) => {
            type_needs_drop(inner, structs, enums, distincts)
        }
        Type::Result { ok, err } => {
            type_needs_drop(ok, structs, enums, distincts)
                || type_needs_drop(err, structs, enums, distincts)
        }
        Type::Struct(sid) => structs.get(sid.0).is_some_and(|s| s.needs_drop),
        Type::Enum(eid) => enums.get(eid.0).is_some_and(|e| e.needs_drop),
        Type::Distinct(did) => distincts.get(did.0).is_some_and(|d| d.needs_drop),
        _ => false,
    }
}

/// Returns `true` if `ty` is a view `[]T` or contains any view transitively (`TYP-09`).
#[must_use]
pub fn is_view_type(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    let mut visited_s = std::collections::HashSet::new();
    let mut visited_e = std::collections::HashSet::new();
    is_view_type_inner(
        ty,
        structs,
        enums,
        distincts,
        &mut visited_s,
        &mut visited_e,
    )
}

fn is_view_type_inner(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
    visited_s: &mut std::collections::HashSet<StructId>,
    visited_e: &mut std::collections::HashSet<EnumId>,
) -> bool {
    match ty.peel_alias() {
        Type::View(_) => true,
        Type::Array { elem, .. }
        | Type::Option(elem)
        | Type::List(elem)
        | Type::Ref(elem)
        | Type::Weak(elem)
        | Type::Lock(elem)
        | Type::Atomic(elem) => {
            is_view_type_inner(elem, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Result { ok, err } => {
            is_view_type_inner(ok, structs, enums, distincts, visited_s, visited_e)
                || is_view_type_inner(err, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Struct(sid) => {
            if !visited_s.insert(*sid) {
                return false;
            }
            structs.get(sid.0).is_some_and(|s| {
                s.fields.iter().any(|f| {
                    is_view_type_inner(&f.ty, structs, enums, distincts, visited_s, visited_e)
                })
            })
        }
        Type::Enum(eid) => {
            if !visited_e.insert(*eid) {
                return false;
            }
            enums.get(eid.0).is_some_and(|e| {
                e.variants.iter().any(|v| {
                    v.fields.iter().any(|f| {
                        is_view_type_inner(&f.ty, structs, enums, distincts, visited_s, visited_e)
                    })
                })
            })
        }
        Type::Distinct(did) => distincts.get(did.0).is_some_and(|d| {
            is_view_type_inner(&d.repr_ty, structs, enums, distincts, visited_s, visited_e)
        }),
        _ => false,
    }
}

/// Returns `true` if struct `sid` is a view struct (holds a `[]T` directly or transitively; `TYP-09`).
#[must_use]
pub fn is_view_struct(
    sid: StructId,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    is_view_type(&Type::Struct(sid), structs, enums, distincts)
}

/// Returns `true` if `ty` contains a function/closure type (`TYP-23`, disallowed in `==`).
#[must_use]
pub fn contains_fn_or_sync_type(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> Option<&'static str> {
    let mut visited_s = std::collections::HashSet::new();
    let mut visited_e = std::collections::HashSet::new();
    contains_fn_or_sync_inner(
        ty,
        structs,
        enums,
        distincts,
        &mut visited_s,
        &mut visited_e,
    )
}

fn contains_fn_or_sync_inner(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
    visited_s: &mut std::collections::HashSet<StructId>,
    visited_e: &mut std::collections::HashSet<EnumId>,
) -> Option<&'static str> {
    match ty.peel_alias() {
        Type::Fn { .. } => Some("function or closure"),
        Type::Lock(_) => Some("`Lock`"),
        Type::Atomic(_) => Some("`Atomic`"),
        Type::Array { elem, .. }
        | Type::View(elem)
        | Type::List(elem)
        | Type::Ref(elem)
        | Type::Weak(elem)
        | Type::Option(elem) => {
            contains_fn_or_sync_inner(elem, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Result { ok, err } => {
            contains_fn_or_sync_inner(ok, structs, enums, distincts, visited_s, visited_e).or_else(
                || contains_fn_or_sync_inner(err, structs, enums, distincts, visited_s, visited_e),
            )
        }
        Type::Struct(sid) => {
            if !visited_s.insert(*sid) {
                return None;
            }
            let s = structs.get(sid.0)?;
            for f in &s.fields {
                if let Some(k) = contains_fn_or_sync_inner(
                    &f.ty, structs, enums, distincts, visited_s, visited_e,
                ) {
                    return Some(k);
                }
            }
            None
        }
        Type::Enum(eid) => {
            if !visited_e.insert(*eid) {
                return None;
            }
            let e = enums.get(eid.0)?;
            for v in &e.variants {
                for f in &v.fields {
                    if let Some(k) = contains_fn_or_sync_inner(
                        &f.ty, structs, enums, distincts, visited_s, visited_e,
                    ) {
                        return Some(k);
                    }
                }
            }
            None
        }
        Type::Distinct(did) => {
            let d = distincts.get(did.0)?;
            contains_fn_or_sync_inner(&d.repr_ty, structs, enums, distincts, visited_s, visited_e)
        }
        _ => None,
    }
}
