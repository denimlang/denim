//! Safe C11 abstract syntax tree.
//!
//! By construction, this AST has no nodes for raw signed arithmetic, unchecked shifts,
//! unchecked array indexing, or arbitrary pointer casts.

use std::collections::{BTreeSet, HashMap};

use denim_sema::{FloatKind, IntKind};

/// A complete C11 translation unit ready to be printed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CFile {
    pub pin_64_bit: bool,
    pub needs_errno_h: bool,
    pub needs_stddef_h: bool,
    pub needs_string_h: bool,
    pub needs_inttypes_h: bool,
    pub needs_stdio_h: bool,
    pub needs_stdlib_h: bool,
    pub needs_unistd_h: bool,
    /// Whether `main` reports an `Err` with `denim_rt_eprintf`.
    pub needs_eprintf: bool,
    /// Whether the `denim test` harness parses its test index argument.
    pub needs_test_idx: bool,
    pub needs_trap: bool,
    pub needs_alloc_fn: bool,
    pub needs_realloc_fn: bool,
    pub needs_free_fn: bool,
    pub needs_cap_context: bool,
    pub needs_argv: bool,
    pub needs_fmt_writer: bool,
    pub needs_fmt_str: bool,
    pub needs_fmt_cb: bool,
    pub needs_static_str_alloc: bool,
    pub alloc_hdr_c_name: Option<String>,
    pub std_helpers: BTreeSet<StdRuntimeHelper>,
    pub helpers: BTreeSet<RuntimeHelper>,
    pub forward_decls: Vec<String>,
    pub typedefs: Vec<CTypedef>,
    pub rc_typedefs: Vec<CTypedef>,
    pub globals: Vec<CGlobal>,
    pub mut_globals: Vec<(String, CType)>,
    /// Static zero-initialized dummy objects whose addresses represent empty `[]T` views
    /// so valid empty views always have non-null `.data` (`Option[[]T]` niche).
    pub empty_sentinels: Vec<(String, CType)>,
    pub rt_prototypes: Vec<CFnProto>,
    pub eq_helpers: Vec<CFn>,
    pub prototypes: Vec<CFnProto>,
    pub functions: Vec<CFn>,
    /// The file and line of each user function's `fn`, keyed by its C name, for the `#line`
    /// before its definition.
    pub fn_starts: HashMap<String, (String, u32)>,
}

/// On-demand C11 helpers for M4a built-in `std` intrinsics (emitted only when called).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StdRuntimeHelper {
    StreamWrite,
    StreamRead,
    StreamClose,
    StreamDrop,
    OsExit,
    FsExists,
    FsIsDir,
    FsStat,
    FsRead,
    FsWrite,
    FsOpen,
    FsDir,
    FsLink,
    FsReadLink,
    FsSetMode,
    FsSetLen,
    FsTempDir,
    SimDiskNew,
    SimDiskAdd,
    SimDiskFs,
    SimDiskDrop,
    MemHeap,
    CurAlloc,
    AllocNone,
    AllocCurrent,
    AllocFrom,
    AllocThrough,
    StrDrop,
    StrClone,
    FmtStdout,
    FmtStderr,
    FmtMeasure,
    FmtCstr,
    FmtStr,
    FmtQuoted,
    FmtI64,
    FmtU64,
    FmtBool,
    FmtNlIndent,
    FmtPadded,
    FmtStrPadded,
    FmtBoolPadded,
    FmtWriteByte,
    FmtI64Spec,
    FmtU64Spec,
    FmtFixed,
    FloatOps,
    FloatPrintF64,
    FloatPrintF32,
    FloatPrintFixed,
    FloatParseF64,
    FmtFloatBuf,
    HashSip13,
}

/// On-demand `static inline void` runtime check helpers emitted only when referenced.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuntimeHelper {
    CheckAdd(IntKind),
    CheckSub(IntKind),
    CheckMul(IntKind),
    CheckNeg(IntKind),
    CheckDivZero { kind: IntKind, is_rem: bool },
    CheckDivOverflow(IntKind),
    CheckShiftRange(IntKind),
    CheckShlOverflow(IntKind),
    CheckConvert { from: IntKind, to: IntKind },
    ConvertFits { from: IntKind, to: IntKind },
    CheckBounds,
    CheckSlice,
    CheckAssert,
    CheckBorrowDistinct,
    SignedRem(IntKind),
}

impl CExpr {
    /// A value of type `kind` as Denim sees it. C keeps `char` for `c_char`, whose sign
    /// differs between targets, so its byte is read here and nowhere else.
    #[must_use]
    pub fn read_int(expr: Self, kind: IntKind) -> Self {
        if kind == IntKind::CChar {
            Self::IntCast {
                expr: Box::new(expr),
                to: IntKind::U8,
            }
        } else {
            expr
        }
    }
}

/// A C11 `typedef struct { ... } Name;` or `struct Name { ... };` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CTypedef {
    pub name: String,
    pub kind: CTypedefKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CTypedefKind {
    Struct(Vec<(String, CType)>),
    /// Body of a forward-declared `typedef struct Name Name;`.
    ForwardStruct(Vec<(String, CType)>),
    /// Tagged union (`<tag_kind> tag;` plus optional `union { struct { ... } v; ... } data;`).
    TaggedUnion {
        tag_kind: IntKind,
        variants: Vec<(String, Vec<(String, CType)>)>,
    },
    /// Same layout path as `TaggedUnion` (`tag` + `data.<v>.f_0`), using a
    /// `struct` instead of a `union` for small `Result[T, E]` payloads so
    /// C11 compound literals never leave union tail padding that triggers
    /// stack-protector/zeroing overhead in clang.
    TaggedStruct {
        tag_kind: IntKind,
        variants: Vec<(String, Vec<(String, CType)>)>,
    },
    /// Body of a forward-declared tagged union `typedef struct Name Name;`.
    ForwardTaggedUnion {
        tag_kind: IntKind,
        variants: Vec<(String, Vec<(String, CType)>)>,
    },
    FixedArray {
        elem: CType,
        len: usize,
    },
    View {
        elem: CType,
    },
    /// Growable heap list (`T *data; intptr_t len; intptr_t cap;`).
    List {
        elem: CType,
    },
    /// Closure / function value (`ret (*fn)(void *, params...); void *env; void (*drop)(void *);`).
    FnStruct {
        params: Vec<CType>,
        ret: CType,
    },
    EmptyMarker,
    ForwardEmptyMarker,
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
    pub is_inline: bool,
    pub name: String,
    pub params: Vec<(String, CType)>,
    pub ret: CType,
}

/// A C11 function definition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CFn {
    pub is_static: bool,
    pub is_inline: bool,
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
    Float(FloatKind),
    Size,
    UIntPtr,
    ConstCharPtr,
    CharPtrPtr,
    VoidPtr,
    /// `void (*name)(void *)` destructor callback pointer for closures.
    DropFnPtr,
    Named(String),
    Ptr(Box<CType>),
    ConstPtr(Box<CType>),
}

impl CType {
    /// Returns true when this C type's zero-initializer is `NULL` (requiring `<stddef.h>`).
    #[must_use]
    pub const fn uses_null_zero_init(&self) -> bool {
        matches!(
            self,
            Self::ConstCharPtr
                | Self::CharPtrPtr
                | Self::VoidPtr
                | Self::DropFnPtr
                | Self::Ptr(_)
                | Self::ConstPtr(_)
        )
    }
}

/// Safe C11 statements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CStmt {
    Label(String),
    Assign {
        lhs: CExpr,
        rhs: CExpr,
    },
    /// Runtime trap check lowered directly from `MirStmt::Check`.
    Check(Box<CCheck>, u32),
    Expr(CExpr),
    Goto(String),
    IfGoto {
        cond: CExpr,
        then_label: String,
        else_label: String,
    },
    If {
        cond: CExpr,
        then_body: Vec<CStmt>,
        else_body: Vec<CStmt>,
    },
    While {
        cond: CExpr,
        body: Vec<CStmt>,
    },
    Return(Option<CExpr>),
    FprintfStderr {
        fmt_parts: Vec<CFmtPart>,
        args: Vec<CExpr>,
    },
    Trap {
        file: String,
        line: u32,
        use_call_loc: bool,
        check_id: u32,
        message: String,
    },
    /// Formatted runtime trap (used for interpolated `panic("...{x}...")`).
    TrapFmt {
        file: String,
        line: u32,
        use_call_loc: bool,
        check_id: u32,
        fmt_parts: Vec<CFmtPart>,
        args: Vec<CExpr>,
    },
    /// Declares and initializes a local variable inline (used in `main` wrapper and helpers).
    VarDecl {
        name: String,
        ty: CType,
        init: CInit,
    },
    /// C preprocessor `#line <line> "<file>"` directive emitted before a statement's C.
    LineDirective {
        file: String,
        line: u32,
    },
    /// Guarded `#ifdef DENIM_CHECK_LEAKS` leak check emitted at normal exit of `main`.
    LeakCheckExit,
    /// Compiler optimization hint (`DENIM_ASSUME(cond)`), guaranteed true by Denim.
    Assume(CExpr),
}

/// One runtime check statement emitted before an unchecked op.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CCheck {
    ArithOverflow {
        op: CWrapOp,
        kind: IntKind,
        lhs: CExpr,
        rhs: CExpr,
        file: String,
        line: u32,
    },
    NegOverflow {
        kind: IntKind,
        expr: CExpr,
        file: String,
        line: u32,
    },
    DivZero {
        kind: IntKind,
        divisor: CExpr,
        is_rem: bool,
        file: String,
        line: u32,
    },
    DivOverflow {
        kind: IntKind,
        lhs: CExpr,
        rhs: CExpr,
        file: String,
        line: u32,
    },
    ShiftRange {
        kind: IntKind,
        shift: CExpr,
        shift_unsigned64: bool,
        file: String,
        line: u32,
    },
    ShlOverflow {
        kind: IntKind,
        lhs: CExpr,
        rhs: CExpr,
        rhs_unsigned64: bool,
        file: String,
        line: u32,
    },
    ConvRange {
        expr: CExpr,
        from: IntKind,
        to: IntKind,
        file: String,
        line: u32,
    },
    Bounds {
        index: CExpr,
        len: CExpr,
        file: String,
        line: u32,
    },
    SliceBounds {
        start: CExpr,
        end: CExpr,
        len: CExpr,
        inclusive: bool,
        file: String,
        line: u32,
    },
    Assert {
        cond: CExpr,
        file: String,
        line: u32,
    },
    BorrowDistinct {
        a_lo: CExpr,
        a_hi: CExpr,
        a_incl: bool,
        b_lo: CExpr,
        b_hi: CExpr,
        b_incl: bool,
        file: String,
        line: u32,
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

/// Division/remainder operators (always preceded by `CStmt::Check` in MIR).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CDivOp {
    Div,
    Rem,
}

/// Unsigned-modular arithmetic operators (`+`, `-`, `*`) — never trigger C signed-overflow UB.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CWrapOp {
    Add,
    Sub,
    Mul,
}

/// IEEE 754 floating-point binary arithmetic operators (`+`, `-`, `*`, `/`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CFloatOp {
    Add,
    Sub,
    Mul,
    Div,
}

/// Shift operators (preceded by `CStmt::Check` in MIR; `Shl` uses unsigned shift in C).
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
    FloatLit {
        bits: u64,
        kind: FloatKind,
    },
    BoolLit(bool),
    StringLit(String),
    FloatNeg(Box<CExpr>),
    FloatArith {
        op: CFloatOp,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
    },
    Cmp {
        op: CCmpOp,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
    },
    LogicalAnd(Box<CExpr>, Box<CExpr>),
    LogicalOr(Box<CExpr>, Box<CExpr>),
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
    /// Unsigned two's-complement negation (never triggers C signed-overflow UB).
    WrapNeg {
        kind: IntKind,
        expr: Box<CExpr>,
    },
    /// Unsigned two's-complement `+`, `-`, `*` (never triggers C signed-overflow UB).
    WrapArith {
        op: CWrapOp,
        kind: IntKind,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
    },
    /// Unchecked division/remainder (preceded by `CStmt::Check` in MIR).
    DivRem {
        op: CDivOp,
        kind: IntKind,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
    },
    /// Unchecked shift (preceded by `CStmt::Check` in MIR; `Shl` uses unsigned shift).
    Shift {
        op: CShiftOp,
        kind: IntKind,
        lhs: Box<CExpr>,
        rhs: Box<CExpr>,
    },
    /// Integer cast (widening or post-check narrowing).
    IntCast {
        expr: Box<CExpr>,
        to: IntKind,
    },
    /// Explicit C type cast (used for `void *` <-> typed pointers in runtime helpers).
    Cast {
        ty: CType,
        expr: Box<CExpr>,
    },
    /// `sizeof(T)` expression for safe heap allocation sizing.
    SizeOf(CType),
    /// `_Alignof(T)` expression.
    AlignOf(CType),
    /// Raw pointer arithmetic (`ptr + offset` or `ptr - offset`).
    PtrArith {
        ptr: Box<CExpr>,
        offset: Box<CExpr>,
        sub: bool,
    },
    /// `size_t` multiplication (preceded by `SIZE_MAX / sizeof(T)` overflow guard).
    SizeMul(Box<CExpr>, Box<CExpr>),
    /// `size_t` division (e.g. `SIZE_MAX / sizeof(T)`).
    SizeDiv(Box<CExpr>, Box<CExpr>),
    /// Unchecked array/pointer indexing (preceded by `CStmt::Check(Bounds)` in MIR).
    Index {
        arr: Box<CExpr>,
        index: Box<CExpr>,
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
    /// Indirect call through a function pointer expression (`f.fn(f.env, args...)`).
    CallIndirect {
        fn_expr: Box<CExpr>,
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
    /// Casts a non-negative `intptr_t` length to `int` for `printf("%.*s", ...)`.
    CastToCInt(Box<CExpr>),
    /// Casts a non-negative `intptr_t` length to `size_t` for `memcmp` / allocation sizes.
    CastToSize(Box<CExpr>),
    /// Computes slice view `(denim_rt_view_T){ .data = ptr ? ptr + start : &empty, .len = hi - start }`
    /// (preceded by `CStmt::Check(SliceBounds)` in MIR).
    SliceConstruct {
        view_ty: CType,
        data_ptr: Box<CExpr>,
        empty_sentinel: String,
        start: Box<CExpr>,
        end: Box<CExpr>,
        inclusive: bool,
        is_string: bool,
    },
}
