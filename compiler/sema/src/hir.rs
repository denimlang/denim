//! Typed high-level IR (HIR) produced by `denim-sema`.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{AssignOp, BinaryOp, ParamMode, Receiver, UnaryOp, Visibility};

use crate::types::{
    CapKind, ConceptBound, ConceptId, ConstId, DistinctId, EnumId, FloatKind, FnId, GlobalId,
    IntKind, IntWidth, LocalId, StdIntrinsic, StructId, Type, TypeOwner, TypeParamId,
};

/// A resolved generic type parameter (`T` or `T: Bound`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirTypeParam {
    pub id: TypeParamId,
    pub name: String,
    pub bound: Option<ConceptBound>,
    pub span: Span,
}

/// A resolved `concept Name { fn method(...) ... }` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirConcept {
    pub id: ConceptId,
    pub vis: Visibility,
    pub pkg: Option<String>,
    pub name: String,
    pub methods: Vec<HirConceptMethod>,
    pub span: Span,
}

/// One resolved method signature inside a `concept`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirConceptMethod {
    pub name: String,
    pub is_unsafe: bool,
    pub receiver_mode: ParamMode,
    pub params: Vec<(String, ParamMode, Type)>,
    pub return_type: Type,
    pub span: Span,
}

/// Provenance recorded on a monomorphized concrete copy of a generic function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirInstantiation {
    pub template_fn: FnId,
    pub type_args: Vec<(TypeParamId, Type)>,
    /// Call site in user code that first demanded this concrete copy.
    pub call_span: Span,
}

/// Kind of `unsafe` site recorded for `denim report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirUnsafeSiteKind {
    Fn,
    Block,
}

/// One `unsafe fn` or `unsafe { ... }` block recorded in the module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirUnsafeSite {
    pub kind: HirUnsafeSiteKind,
    pub name: String,
    pub pkg: Option<String>,
    pub span: Span,
    /// The site is in std, which is counted apart from the program's own.
    pub is_std: bool,
}

/// A C function declared by an `extern fn` line of a facts file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirExtern {
    /// The function without a body that stands for the C one.
    pub fn_id: FnId,
    /// The C package whose facts file declares it.
    pub pkg: String,
    /// The package's name in messages.
    pub shown: String,
    /// Its name in C.
    pub c_name: String,
    /// The `caps [..]` line, sorted; `None` means it may use any capability.
    pub caps: Option<Vec<String>>,
    pub span: Span,
}

/// One call of a C function, recorded for `denim report`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirCCall {
    /// As source code writes it, such as `zlib.crc32`.
    pub name: String,
    pub span: Span,
}

/// A concept that a type meets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirTypeConcept {
    pub owner: TypeOwner,
    /// As the type's file writes it: `Show`, `dep.Load`.
    pub name: String,
    pub claimed: bool,
    /// The type's methods that the concept asks for.
    pub methods: Vec<String>,
}

/// A fully resolved and type-checked module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirModule {
    pub concepts: Vec<HirConcept>,
    /// Which concepts each declared type meets, for the editor.
    pub type_concepts: Vec<HirTypeConcept>,
    pub type_params: Vec<HirTypeParam>,
    pub structs: Vec<HirStruct>,
    pub enums: Vec<HirEnum>,
    pub distincts: Vec<HirDistinct>,
    pub type_alias_rules: HashMap<String, HirRule>,
    pub consts: Vec<HirConst>,
    pub globals: Vec<HirGlobal>,
    pub functions: Vec<HirFn>,
    pub tests: Vec<HirTest>,
    pub entry_fn: Option<FnId>,
    /// True if any package in this workspace pins `targets = ["64-bit"]`.
    pub pin_64_bit: bool,
    /// Blocks and branch values of `target.os` that only a system missing from `targets`
    /// reaches. They are neither proved nor emitted.
    pub unlisted_code: HashSet<Span>,
    /// Every `unsafe fn` and `unsafe { ... }` block in the module.
    pub unsafe_sites: Vec<HirUnsafeSite>,
    /// Every C function declared in a facts file.
    pub c_externs: Vec<HirExtern>,
    /// Every call of one of them written in the program.
    pub c_calls: Vec<HirCCall>,
}

/// A resolved `type Name = distinct T [rule]` declaration.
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
    pub eq_fn: Option<FnId>,
    pub hash_fn: Option<FnId>,
    pub is_copy: bool,
    pub needs_drop: bool,
    pub span: Span,
}

/// A compiled `test "name" { ... }` entry point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirTest {
    pub name: String,
    pub fn_id: FnId,
    pub span: Span,
}

/// A resolved top-level mutable global (`Atomic`/`Lock`).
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

/// A type-checked inline rule attached to a value (`in lo..hi`, `in lo..=hi`, `>= lo`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirRule {
    pub kind: HirRuleKind,
    /// Human-readable rule condition text (e.g. `hi >= lo`, `p in 0..=100`) for traps and diagnostics.
    pub text: String,
    pub span: Span,
}

/// Kinds of inline type rules.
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

/// A return-position contract rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirReturnRule {
    /// Applies directly to the returned value (`-> int in lo..=hi`, `-> Percent`).
    Value(HirRule),
    /// Applies only to the `Ok` payload of `Result[T <rule>, E]`.
    ResultOk(HirRule),
    /// Applies only to the `Some` payload of `Option[T <rule>]`.
    OptionSome(HirRule),
    /// Applies to every element of a returned `[..]T` / `[]T` / `[N]T`.
    Elem(HirRule),
}

/// A typed struct-level invariant `assert(cond)` or `test assert(cond)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirStructInvariant {
    pub is_test: bool,
    /// Condition evaluated with struct fields as `HirExprKind::Field { object: SelfRef, .. }`.
    pub cond: HirExpr,
    /// Indices of fields referenced by this invariant (for incremental re-checking).
    pub referenced_fields: Vec<usize>,
    /// True if evaluating `cond` calls a function that loops (walks a list).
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
    /// Non-empty for generic struct templates (`struct Stack[T]`).
    pub type_params: Vec<TypeParamId>,
    /// True if this struct is a generic template or parameterized over an outer type param (never emitted to C).
    pub is_generic_template: bool,
    /// Readable C identifier stem for concrete generic instantiations (e.g., `Stack_int`).
    pub c_name: Option<String>,
    /// For a concrete instantiation, the generic template struct and its concrete type arguments.
    pub template: Option<(StructId, Vec<Type>)>,
    pub fields: Vec<HirFieldDef>,
    /// Struct-level `assert(cond)` and `test assert(cond)` invariants.
    pub invariants: Vec<HirStructInvariant>,
    /// True for runtime-owned resource handles like `io.Stream` that close on drop.
    pub is_resource: bool,
    /// True for one-level cursor structs (`Split`, `Lines`, `PathParts`).
    pub is_cursor: bool,
    /// True if this struct declares any field rule or `assert(...)` invariant rule.
    pub has_rules: bool,
    /// Custom `fn eq(self, other: Self) -> bool` method, if defined.
    pub eq_fn: Option<FnId>,
    /// Custom `fn hash(self, mut h: Hasher)` method, if defined.
    pub hash_fn: Option<FnId>,
    /// Custom `fn drop(mut self)` method, if defined.
    pub drop_fn: Option<FnId>,
    /// Custom `fn clone(self) -> Self` method, if defined.
    pub clone_fn: Option<FnId>,
    /// Custom `fn try_clone(self) -> Result[Self, AllocError]` method, if defined.
    pub try_clone_fn: Option<FnId>,
    /// True iff this struct owns nothing and copies freely.
    pub is_copy: bool,
    /// True iff this struct owns resources that need cleanup on drop.
    pub needs_drop: bool,
    pub span: Span,
}

/// A resolved field in a struct declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirFieldDef {
    pub vis: Visibility,
    pub name: String,
    pub ty: Type,
    /// Optional inline/named rule on this field's value (`hi: int >= lo`, `p: Percent`).
    pub rule: Option<HirRule>,
    /// Optional element rule on a collection field (`codes: [..]CodeLen`).
    pub elem_rule: Option<HirRule>,
    /// Indices of sibling fields referenced by `rule` (for incremental re-checking).
    pub rule_deps: Vec<usize>,
    /// True if this `pub` field is named in a struct rule and therefore read-only outside its package.
    pub read_only_outside: bool,
    /// True if this field's type in the generic template was or contained a type parameter `T`.
    pub enters_type_param: bool,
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
    /// Non-empty for generic enum templates (`enum Tree[T]`).
    pub type_params: Vec<TypeParamId>,
    /// True if this enum is a generic template or parameterized over an outer type param (never emitted to C).
    pub is_generic_template: bool,
    /// Readable C identifier stem for concrete generic instantiations (e.g., `Tree_int`).
    pub c_name: Option<String>,
    /// For a concrete instantiation, the generic template enum and its concrete type arguments.
    pub template: Option<(EnumId, Vec<Type>)>,
    pub variants: Vec<HirEnumVariant>,
    /// True iff this enum was synthesized for an inferred error set `Result[T, _]`.
    pub is_error_set: bool,
    /// Custom `fn eq(self, other: Self) -> bool` method, if defined.
    pub eq_fn: Option<FnId>,
    /// Custom `fn hash(self, mut h: Hasher)` method, if defined.
    pub hash_fn: Option<FnId>,
    /// Custom `fn drop(mut self)` method, if defined.
    pub drop_fn: Option<FnId>,
    /// Custom `fn clone(self) -> Self` method, if defined.
    pub clone_fn: Option<FnId>,
    /// Custom `fn try_clone(self) -> Result[Self, AllocError]` method, if defined.
    pub try_clone_fn: Option<FnId>,
    /// True iff this enum owns nothing and copies freely.
    pub is_copy: bool,
    /// True iff this enum owns resources that need cleanup on drop.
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
    pub rule: Option<HirRule>,
    /// True if this variant field's type in the generic template was or contained a type parameter `T`.
    pub enters_type_param: bool,
    pub span: Span,
}

/// A compile-time constant value (used for array lengths and constant propagation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstValue {
    Int(i128),
    Float(u64, FloatKind),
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
    /// Optional element rule on a `const` array (e.g. `[29]ExtraBits`).
    pub elem_rule: Option<HirRule>,
    pub value: HirExpr,
    pub const_val: Option<ConstValue>,
    pub span: Span,
}

/// A resolved function or method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirFn {
    pub id: FnId,
    pub vis: Visibility,
    /// Package prefix for built-in std packages (e.g. `Some("std_fs")`); `None` for user items.
    pub pkg: Option<String>,
    pub owner: Option<TypeOwner>,
    pub name: String,
    /// True if declared `unsafe fn`.
    pub is_unsafe: bool,
    /// Generic type parameters declared on this function or method (not counting the owner struct/enum's params).
    pub type_params: Vec<TypeParamId>,
    /// True if this function is a generic template (checked and proved once; never emitted directly to C).
    pub is_generic_template: bool,
    /// Readable C identifier stem for concrete generic instantiations (e.g., `max_i8`, `Stack_int`).
    pub c_name: Option<String>,
    /// Present on monomorphized concrete copies of generic functions/methods.
    pub instantiated_from: Option<HirInstantiation>,
    pub receiver: Option<Receiver>,
    pub params: Vec<HirParam>,
    pub return_type: Type,
    /// Optional return contract rule.
    pub return_rule: Option<HirReturnRule>,
    /// Number of leading statements forming "the top" (`assert`, `defer assert`, top ghosts).
    pub top_stmt_count: usize,
    /// True if this function directly contains a loop or transitively calls one.
    pub has_loop: bool,
    pub locals: Vec<HirLocal>,
    pub body: HirBlock,
    /// Target `int` width mode of the package that defined this function.
    pub int_width: IntWidth,
    pub span: Span,
}

/// Whether the compiler itself calls a method of this name, as `==`, a drop, a clone, a hash,
/// `{x}` and `for x in` do. Nobody writes such a call, so there is no caller to ask: what the
/// method needs is checked inside it, never where it is called.
#[must_use]
pub fn is_called_by_compiler(name: &str) -> bool {
    matches!(
        name,
        "eq" | "hash" | "drop" | "clone" | "try_clone" | "format"
    )
}

impl HirFn {
    /// Whether its `assert`s at the top are checked inside it, see [`is_called_by_compiler`].
    #[must_use]
    pub fn checks_its_own_requirements(&self) -> bool {
        self.owner.is_some() && is_called_by_compiler(&self.name)
    }
}

/// A resolved function parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirParam {
    pub local_id: LocalId,
    pub mutable: bool,
    pub mode: ParamMode,
    pub name: String,
    pub ty: Type,
    /// Optional inline/named rule on this parameter (`hi: int >= lo`, `p: Percent`).
    pub rule: Option<HirRule>,
    /// Optional element rule on a collection parameter (`xs: []CodeLen`).
    pub elem_rule: Option<HirRule>,
    /// True if this `own` parameter's type in the generic template was or contained a type parameter `T`.
    pub enters_type_param: bool,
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
    /// `name: T`: a local assigned once, later, by `Assign`. `rule` is the rule of `T`.
    DeclareLater {
        local: LocalId,
        name_span: Span,
        rule: Option<HirRule>,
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
    /// Scoped loan / view-struct block.
    With {
        local: LocalId,
        mutable: bool,
        value: HirExpr,
        body: HirBlock,
    },
    /// Scoped context override.
    WithContext {
        kind: CapKind,
        value: HirExpr,
        body: HirBlock,
    },
    /// `assert(cond)` or `test assert(cond)`.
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
    pub binding: Option<LocalId>,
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
    pub binding: Option<LocalId>,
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
        start_type_args: Vec<Type>,
        next_fn: FnId,
        next_type_args: Vec<Type>,
        cursor_ty: Type,
        elem_ty: Type,
    },
    ForOpt {
        binding: LocalId,
        expr: HirExpr,
    },
}

/// A typed expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirExpr {
    pub kind: HirExprKind,
    pub ty: Type,
    pub span: Span,
}

/// Integer literal value or symbolic type limit (`T.MIN` / `T.MAX`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HirIntLit {
    Val(i128),
    Min,
    Max,
}

impl HirIntLit {
    #[must_use]
    pub const fn as_val(self) -> Option<i128> {
        match self {
            Self::Val(v) => Some(v),
            Self::Min | Self::Max => None,
        }
    }
}

/// Kinds of typed expressions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirExprKind {
    IntLit(HirIntLit),
    FloatLit {
        bits: u64,
        kind: FloatKind,
    },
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
        /// Optional subset-type rule (e.g., `Digit(x)`) checked in one step.
        rule: Option<Box<(String, HirRule)>>,
    },
    /// Explicit conversion involving a float: `int <-> float` or `f32 <-> f64`.
    FloatConv {
        expr: Box<HirExpr>,
        from: Type,
        to: Type,
    },
    /// Zero-cost representation-preserving cast between a `distinct` type and its base.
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
    /// Fallible ARC allocation (`ref.try_new(expr) -> Result[ref T, AllocError]`).
    RefTryNew(Box<HirExpr>),
    /// Create a weak handle from an existing `ref` (`weak expr`).
    Weak(Box<HirExpr>),
    /// Explicitly move ownership out of a named place (`own place`).
    Own(Box<HirExpr>),
    /// Identity comparison on two `ref T` values (`ref.same(a, b)`).
    RefSame {
        lhs: Box<HirExpr>,
        rhs: Box<HirExpr>,
    },
    /// Borrow the address of a place as `Ptr[T]` or `MutPtr[T]`.
    AddrOf {
        place: Box<HirExpr>,
        mutable: bool,
    },
    /// Dereference a `Ptr[T]` or `MutPtr[T]` (explicit `*p` or reach-through).
    Deref(Box<HirExpr>),
    /// Address identity comparison on two `Ptr[T]` / `MutPtr[T]` values (`Ptr.same(a, b)`).
    PtrSame {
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
    /// Call to a generic template function with resolved type arguments (monomorphized to `Call`).
    GenericCall {
        callee: FnId,
        type_args: Vec<Type>,
        args: Vec<HirCallArg>,
    },
    /// Call to a method declared on a concept bound (`x.step(1)` inside a generic body).
    ConceptMethodCall {
        receiver: Box<HirExpr>,
        concept: ConceptId,
        method_idx: usize,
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
    /// Growable list literal `[..]T{e0, ...}`.
    ListLit {
        elems: Vec<HirExpr>,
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
    /// Binding `else`: `expr` is a conversion or struct literal whose own rules
    /// (range, type rule, field rules, struct `assert`s) choose `fallback` instead of
    /// trapping. The fallback never binds an error.
    BindElse {
        expr: Box<HirExpr>,
        fallback: Box<HirOrFallback>,
    },
    /// Built-in `print("...")` or `eprint("...")` statement expression.
    Print {
        parts: Vec<HirStringPart>,
        to_stderr: bool,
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
    /// `unsafe { ... }` block expression or statement.
    Unsafe {
        body: HirBlock,
        value: Option<Box<HirExpr>>,
    },
    /// `size_of[T]() -> int`.
    SizeOf(Type),
    /// `align_of[T]() -> int`.
    AlignOf(Type),
    /// `p.read() -> T` (moves value out of raw pointer).
    RawRead(Box<HirExpr>),
    /// `p.write(own v)` (moves value into raw mutable pointer without dropping old value).
    RawWrite {
        ptr: Box<HirExpr>,
        value: Box<HirExpr>,
    },
    /// `p.slice(len) -> []T` (creates a slice from raw pointer plus length).
    RawSlice {
        ptr: Box<HirExpr>,
        len: Box<HirExpr>,
        mutable: bool,
    },
    /// Raw pointer cast, address extraction, or pointer/integer conversion.
    PtrCast {
        expr: Box<HirExpr>,
        to: Type,
    },
    /// Placeholder produced after a type error.
    Error,
}

/// One segment of a typed interpolated string.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirStringPart {
    Literal(String),
    Expr {
        expr: HirExpr,
        spec: Option<denim_syntax::ast::FormatSpec>,
        format_fn: Option<FnId>,
    },
    /// Debug interpolation `{expr=}`: prints `<text> = <value>`.
    DebugExpr {
        text: String,
        expr: HirExpr,
    },
}

/// A typed arrow closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirClosure {
    pub is_mut: bool,
    pub is_own: bool,
    pub params: Vec<HirParam>,
    pub return_type: Type,
    pub locals: Vec<HirLocal>,
    pub captures: Vec<HirCapture>,
    pub mutates_capture: bool,
    /// True if this closure is passed where a generic function expects a closure returning a type parameter `T`.
    pub returns_type_param: bool,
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
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HirMethod {
    User(FnId),
    /// Generic method call on a generic type or generic method (monomorphized to `User`).
    UserGeneric {
        fn_id: FnId,
        type_args: Vec<Type>,
    },
    /// Concrete method resolved from a concept method call; runs entry requirements at call.
    ConceptDispatched(FnId),
    /// Built-in or custom `Key` hash call (`k.hash(mut h)`).
    KeyHash,
    ListPush,
    ListTryPush,
    ListInsert,
    ListTryInsert,
    ListAppend,
    ListTryAppend,
    ListPop,
    Take,
    MemReplace,
    ListClear,
    ListTruncate,
    ListReserve,
    ListTryReserve,
    /// `xs.swap(i, j)` on a mutable list or view.
    ListSwap,
    ListClone,
    ListTryClone,
    ResultIsOk,
    ResultIsErr,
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
    AtomicCompareExchange,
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

/// Decides copy-vs-move and drop-need once per struct, enum, and distinct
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
        Type::TypeParam { is_copy, .. } => !*is_copy,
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
                    || s.drop_fn.is_some()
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
                e.drop_fn.is_some()
                    || e.variants.iter().any(|v| {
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
        Type::Int(_)
        | Type::Float(_)
        | Type::Bool
        | Type::Void
        | Type::Never
        | Type::View(_)
        | Type::Ptr(_)
        | Type::RawPtr(_)
        | Type::RawMutPtr(_)
        | Type::Error => true,
        Type::String
        | Type::MutPtr(_)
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
                    && s.drop_fn.is_none()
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
                e.drop_fn.is_none()
                    && e.variants.iter().all(|v| {
                        v.fields.iter().all(|f| {
                            compute_type_is_copy(
                                &f.ty, structs, enums, distincts, visited_s, visited_e,
                            )
                        })
                    })
            })
        }
        Type::Distinct(did) => distincts.get(did.0).is_none_or(|d| {
            compute_type_is_copy(&d.repr_ty, structs, enums, distincts, visited_s, visited_e)
        }),
        Type::TypeParam { is_copy, .. } => *is_copy,
        Type::Alias { .. } => unreachable!("peeled above"),
    }
}

/// Returns `true` if `ty` owns nothing and copies freely.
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
        Type::Int(_)
        | Type::Float(_)
        | Type::Bool
        | Type::Void
        | Type::Never
        | Type::View(_)
        | Type::Ptr(_)
        | Type::RawPtr(_)
        | Type::RawMutPtr(_)
        | Type::Error => true,
        Type::String
        | Type::MutPtr(_)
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
        Type::TypeParam { is_copy, .. } => *is_copy,
        Type::Alias { .. } => unreachable!("peeled above"),
    }
}

/// Returns `true` if `ty` owns resources that need cleanup on drop.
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
        Type::TypeParam { is_copy, .. } => !*is_copy,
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

/// Returns `true` if `ty` is a view `[]T` or contains any view transitively.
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
        Type::View(_) | Type::Ptr(_) | Type::MutPtr(_) => true,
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

/// Returns `true` if struct `sid` is a view struct (holds a `[]T`, `Ptr[T]`, or `MutPtr[T]`).
#[must_use]
pub fn is_view_struct(
    sid: StructId,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    is_view_type(&Type::Struct(sid), structs, enums, distincts)
}

/// Returns `true` if `ty` is `MutPtr[T]` or contains a `MutPtr` transitively.
#[must_use]
pub fn contains_mut_ptr(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
) -> bool {
    let mut visited_s = std::collections::HashSet::new();
    let mut visited_e = std::collections::HashSet::new();
    contains_mut_ptr_inner(
        ty,
        structs,
        enums,
        distincts,
        &mut visited_s,
        &mut visited_e,
    )
}

fn contains_mut_ptr_inner(
    ty: &Type,
    structs: &[HirStruct],
    enums: &[HirEnum],
    distincts: &[HirDistinct],
    visited_s: &mut std::collections::HashSet<StructId>,
    visited_e: &mut std::collections::HashSet<EnumId>,
) -> bool {
    match ty.peel_alias() {
        Type::MutPtr(_) => true,
        Type::Array { elem, .. }
        | Type::Option(elem)
        | Type::List(elem)
        | Type::Ref(elem)
        | Type::Weak(elem)
        | Type::Lock(elem)
        | Type::Atomic(elem)
        | Type::View(elem)
        | Type::Ptr(elem) => {
            contains_mut_ptr_inner(elem, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Result { ok, err } => {
            contains_mut_ptr_inner(ok, structs, enums, distincts, visited_s, visited_e)
                || contains_mut_ptr_inner(err, structs, enums, distincts, visited_s, visited_e)
        }
        Type::Struct(sid) => {
            if !visited_s.insert(*sid) {
                return false;
            }
            structs.get(sid.0).is_some_and(|s| {
                s.fields.iter().any(|f| {
                    contains_mut_ptr_inner(&f.ty, structs, enums, distincts, visited_s, visited_e)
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
                        contains_mut_ptr_inner(
                            &f.ty, structs, enums, distincts, visited_s, visited_e,
                        )
                    })
                })
            })
        }
        Type::Distinct(did) => distincts.get(did.0).is_some_and(|d| {
            contains_mut_ptr_inner(&d.repr_ty, structs, enums, distincts, visited_s, visited_e)
        }),
        _ => false,
    }
}

/// Returns `true` if `ty` is `Ptr`/`MutPtr` or holds one outside an `Option` (no zero value).
#[must_use]
pub fn requires_ptr_init(ty: &Type, structs: &[HirStruct], distincts: &[HirDistinct]) -> bool {
    let mut visited_s = std::collections::HashSet::new();
    requires_ptr_init_inner(ty, structs, distincts, &mut visited_s)
}

fn requires_ptr_init_inner(
    ty: &Type,
    structs: &[HirStruct],
    distincts: &[HirDistinct],
    visited_s: &mut std::collections::HashSet<StructId>,
) -> bool {
    match ty.peel_alias() {
        Type::Ptr(_) | Type::MutPtr(_) | Type::RawPtr(_) | Type::RawMutPtr(_) => true,
        Type::Option(_) => false,
        Type::Array { len, elem } => {
            *len > 0 && requires_ptr_init_inner(elem, structs, distincts, visited_s)
        }
        Type::Struct(sid) => {
            if !visited_s.insert(*sid) {
                return false;
            }
            structs.get(sid.0).is_some_and(|s| {
                s.fields
                    .iter()
                    .any(|f| requires_ptr_init_inner(&f.ty, structs, distincts, visited_s))
            })
        }
        Type::Distinct(did) => distincts
            .get(did.0)
            .is_some_and(|d| requires_ptr_init_inner(&d.repr_ty, structs, distincts, visited_s)),
        _ => false,
    }
}

/// Returns `true` if `ty` contains a function/closure type (disallowed in `==`).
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
        | Type::Ptr(elem)
        | Type::MutPtr(elem)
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
            if s.eq_fn.is_some() {
                return None;
            }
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
            if e.eq_fn.is_some() {
                return None;
            }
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
            if d.eq_fn.is_some() {
                return None;
            }
            contains_fn_or_sync_inner(&d.base_ty, structs, enums, distincts, visited_s, visited_e)
        }
        _ => None,
    }
}
