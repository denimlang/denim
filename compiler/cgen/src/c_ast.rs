//! Safe C11 abstract syntax tree.
//!
//! By construction, this AST has no nodes for raw signed arithmetic, unchecked shifts,
//! unchecked array indexing, or arbitrary pointer casts.

use std::collections::{BTreeSet, HashMap};
use std::ops::Index;

use denim_sema::{FloatKind, IntKind};

/// The nodes of a tree. A node is in one of these lists, and its parent holds its place there
/// as a `u32`, not a `Box`. A node is in its list once and never changes, so two ids are equal
/// exactly when their trees are, the types included, and parents may share a child.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CTree {
    exprs: Vec<CExpr>,
    types: Vec<CType>,
    inits: Vec<CInit>,
    /// Where each node already is. Only looked up, never walked.
    expr_places: HashMap<CExpr, ExprId>,
    type_places: HashMap<CType, TypeId>,
    init_places: HashMap<CInit, InitId>,
    /// The declared type of each struct member, by the struct's name and the member's.
    members: HashMap<(String, String), CType>,
    /// What each declared function returns, by name.
    returns: HashMap<String, CType>,
    /// The type of the pointer to each function the file declares, by name.
    pointers: HashMap<String, CType>,
}

/// The place of an expression in a [`CTree`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExprId(u32);

/// The place of a type in a [`CTree`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeId(u32);

/// The place of an initializer in a [`CTree`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InitId(u32);

/// Something that goes into a [`CTree`] to be the child of another node.
pub trait Node {
    type Id;
    fn add_to(self, tree: &mut CTree) -> Self::Id;
}

/// Adds `node` to `tree` and returns the id its parent keeps. The node comes first so that
/// building it may itself use `tree`.
pub fn child<N: Node>(node: N, tree: &mut CTree) -> N::Id {
    node.add_to(tree)
}

fn next_id(len: usize) -> u32 {
    u32::try_from(len).expect("fewer than 2^32 tree nodes")
}

impl Node for CExpr {
    type Id = ExprId;
    fn add_to(self, tree: &mut CTree) -> ExprId {
        if let Some(&id) = tree.expr_places.get(&self) {
            return id;
        }
        let id = ExprId(next_id(tree.exprs.len()));
        tree.exprs.push(self.clone());
        tree.expr_places.insert(self, id);
        id
    }
}

impl Node for CType {
    type Id = TypeId;
    fn add_to(self, tree: &mut CTree) -> TypeId {
        if let Some(&id) = tree.type_places.get(&self) {
            return id;
        }
        let id = TypeId(next_id(tree.types.len()));
        tree.types.push(self.clone());
        tree.type_places.insert(self, id);
        id
    }
}

impl Node for CInit {
    type Id = InitId;
    fn add_to(self, tree: &mut CTree) -> InitId {
        if let Some(&id) = tree.init_places.get(&self) {
            return id;
        }
        let id = InitId(next_id(tree.inits.len()));
        tree.inits.push(self.clone());
        tree.init_places.insert(self, id);
        id
    }
}

/// What member accesses need to know about the structs they reach into.
impl CTree {
    pub fn declare_member(&mut self, owner: &str, name: &str, ty: CType) {
        self.members
            .insert((owner.to_string(), name.to_string()), ty);
    }

    /// Records what a function that the file declares takes and returns.
    pub fn declare_fn(&mut self, name: &str, params: &[(String, CType)], ret: CType) {
        let pointer = if matches!(ret, CType::Void) && matches!(params, [(_, CType::VoidPtr)]) {
            CType::DropFnPtr
        } else {
            let params = params
                .iter()
                .map(|(_, ty)| child(ty.clone(), self))
                .collect();
            let ret = child(ret.clone(), self);
            CType::FnPtr { ret, params }
        };
        self.pointers.insert(name.to_string(), pointer);
        self.declare_return(name, ret);
    }

    /// Records what a function of the runtime headers returns.
    pub fn declare_return(&mut self, name: &str, ret: CType) {
        self.returns.insert(name.to_string(), ret);
    }

    /// The type of the function `name` used as a value.
    #[must_use]
    pub fn pointer_of(&self, name: &str) -> Option<CType> {
        self.pointers.get(name).cloned()
    }

    #[must_use]
    pub fn return_of(&self, name: &str) -> Option<CType> {
        self.returns.get(name).cloned()
    }

    /// The declared type of `base.name`, or of `base->name` when `via_ptr`.
    #[must_use]
    pub fn member_of(&self, base: ExprId, name: &str, via_ptr: bool) -> Option<CType> {
        let mut ty = self[base].ty.clone();
        if via_ptr {
            ty = self.pointee(&ty)?;
        }
        let (CType::Named(owner) | CType::Unnamed(owner)) = ty else {
            return None;
        };
        self.members.get(&(owner, name.to_string())).cloned()
    }

    /// The declared type of the member `name` of a `ty`.
    #[must_use]
    pub fn member_type_of(&self, ty: &CType, name: &str) -> Option<CType> {
        let (CType::Named(owner) | CType::Unnamed(owner)) = ty else {
            return None;
        };
        self.members
            .get(&(owner.clone(), name.to_string()))
            .cloned()
    }

    /// The place of `ty`, when some node has it as a child.
    #[must_use]
    pub fn find_type(&self, ty: &CType) -> Option<TypeId> {
        self.type_places.get(ty).copied()
    }

    /// Records the members of a struct that the file declares.
    pub fn declare_typedef(&mut self, td: &CTypedef) {
        let name = td.name.as_str();
        let int = CType::Int(IntKind::Int);
        match &td.kind {
            CTypedefKind::Struct(fields) | CTypedefKind::ForwardStruct(fields) => {
                for (field, ty) in fields {
                    self.declare_member(name, field, ty.clone());
                }
            }
            CTypedefKind::TaggedUnion { tag_kind, variants }
            | CTypedefKind::TaggedStruct { tag_kind, variants }
            | CTypedefKind::ForwardTaggedUnion { tag_kind, variants } => {
                self.declare_member(name, "tag", CType::Int(*tag_kind));
                let data = format!("{name}.data");
                self.declare_member(name, "data", CType::Unnamed(data.clone()));
                for (variant, fields) in variants {
                    let of_variant = format!("{data}.{variant}");
                    self.declare_member(&data, variant, CType::Unnamed(of_variant.clone()));
                    for (field, ty) in fields {
                        self.declare_member(&of_variant, field, ty.clone());
                    }
                }
            }
            CTypedefKind::FixedArray { elem, len } => {
                let elem = child(elem.clone(), self);
                self.declare_member(name, "data", CType::Array { elem, len: *len });
            }
            CTypedefKind::View { elem } => {
                let data = CType::Ptr(child(elem.clone(), self));
                self.declare_member(name, "data", data);
                self.declare_member(name, "len", int);
            }
            CTypedefKind::List { elem } => {
                let data = CType::Ptr(child(elem.clone(), self));
                self.declare_member(name, "data", data);
                self.declare_member(name, "len", int.clone());
                self.declare_member(name, "cap", int);
                self.declare_member(name, "alloc", CType::VoidPtr);
            }
            CTypedefKind::FnStruct { params, ret } => {
                let mut all = vec![child(CType::VoidPtr, self)];
                for param in params {
                    all.push(child(param.clone(), self));
                }
                let ret = child(ret.clone(), self);
                self.declare_member(name, "fn", CType::FnPtr { ret, params: all });
                self.declare_member(name, "env", CType::VoidPtr);
                self.declare_member(name, "drop", CType::DropFnPtr);
                let void_ptr = child(CType::VoidPtr, self);
                let out = child(CType::Ptr(void_ptr), self);
                let clone = CType::FnPtr {
                    ret: child(CType::Bool, self),
                    params: vec![void_ptr, void_ptr, out],
                };
                self.declare_member(name, "clone", clone);
            }
            CTypedefKind::EmptyMarker | CTypedefKind::ForwardEmptyMarker => {
                self.declare_member(name, "_unused", CType::Int(IntKind::U8));
            }
        }
    }
}

impl Index<ExprId> for CTree {
    type Output = CExpr;
    fn index(&self, id: ExprId) -> &CExpr {
        &self.exprs[id.0 as usize]
    }
}

impl Index<TypeId> for CTree {
    type Output = CType;
    fn index(&self, id: TypeId) -> &CType {
        &self.types[id.0 as usize]
    }
}

impl Index<InitId> for CTree {
    type Output = CInit;
    fn index(&self, id: InitId) -> &CInit {
        &self.inits[id.0 as usize]
    }
}

/// A complete C11 translation unit ready to be printed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CFile {
    /// The nodes that the statements, expressions and types below refer to.
    pub tree: CTree,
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
    /// The stack test of recursive functions, `runtime/stack.h`.
    StackCheck,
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
    pub fn read_int(expr: Self, kind: IntKind, tree: &mut CTree) -> Self {
        if kind == IntKind::CChar {
            Self::int_cast(child(expr, tree), IntKind::U8)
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
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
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
    /// The unnamed struct or union of a member of a named type, such as `T.data.ok`. It is
    /// never written out in C.
    Unnamed(String),
    /// The fixed array a `data` member holds. It is never written out in C.
    Array {
        elem: TypeId,
        len: usize,
    },
    /// A function pointer member or a function's address. It is never written out in C.
    FnPtr {
        ret: TypeId,
        params: Vec<TypeId>,
    },
    Ptr(TypeId),
    ConstPtr(TypeId),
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
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CInit {
    Expr(CExpr),
    Zero,
    StructFields(Vec<(String, CInit)>),
    ArrayElems(Vec<CInit>),
}

/// Division/remainder operators (always preceded by `CStmt::Check` in MIR).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CDivOp {
    Div,
    Rem,
}

/// Unsigned-modular arithmetic operators (`+`, `-`, `*`) — never trigger C signed-overflow UB.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CWrapOp {
    Add,
    Sub,
    Mul,
}

/// IEEE 754 floating-point binary arithmetic operators (`+`, `-`, `*`, `/`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CFloatOp {
    Add,
    Sub,
    Mul,
    Div,
}

/// Shift operators (preceded by `CStmt::Check` in MIR; `Shl` uses unsigned shift in C).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CShiftOp {
    Shl,
    Shr,
}

/// Bitwise operators (`&`, `|`, `^`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CBitOp {
    And,
    Or,
    Xor,
}

/// Comparison operators (`==`, `!=`, `<`, `<=`, `>`, `>=`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CCmpOp {
    Eq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
}

/// A C11 expression and the C type of its value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CExpr {
    pub kind: CExprKind,
    pub ty: CType,
}

/// What a C11 expression is. No raw signed arithmetic, unchecked shifts, or unchecked indexing
/// exist.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CExprKind {
    Ident(String),
    IntLit(i128, IntKind),
    FloatLit {
        bits: u64,
        kind: FloatKind,
    },
    BoolLit(bool),
    StringLit(String),
    FloatNeg(ExprId),
    FloatArith {
        op: CFloatOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Cmp {
        op: CCmpOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    LogicalAnd(ExprId, ExprId),
    LogicalOr(ExprId, ExprId),
    BoolNot(ExprId),
    BitNot {
        expr: ExprId,
        kind: IntKind,
    },
    Bitwise {
        op: CBitOp,
        lhs: ExprId,
        rhs: ExprId,
        kind: IntKind,
    },
    /// Unsigned two's-complement negation (never triggers C signed-overflow UB).
    WrapNeg {
        kind: IntKind,
        expr: ExprId,
    },
    /// Unsigned two's-complement `+`, `-`, `*` (never triggers C signed-overflow UB).
    WrapArith {
        op: CWrapOp,
        kind: IntKind,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// Unchecked division/remainder (preceded by `CStmt::Check` in MIR).
    DivRem {
        op: CDivOp,
        kind: IntKind,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// Unchecked shift (preceded by `CStmt::Check` in MIR; `Shl` uses unsigned shift).
    Shift {
        op: CShiftOp,
        kind: IntKind,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// Integer cast (widening or post-check narrowing).
    IntCast {
        expr: ExprId,
        to: IntKind,
    },
    /// Explicit C type cast (used for `void *` <-> typed pointers in runtime helpers).
    Cast {
        ty: CType,
        expr: ExprId,
    },
    /// `sizeof(T)` expression for safe heap allocation sizing.
    SizeOf(CType),
    /// `_Alignof(T)` expression.
    AlignOf(CType),
    /// Raw pointer arithmetic (`ptr + offset` or `ptr - offset`).
    PtrArith {
        ptr: ExprId,
        offset: ExprId,
        sub: bool,
    },
    /// `size_t` multiplication (preceded by `SIZE_MAX / sizeof(T)` overflow guard).
    SizeMul(ExprId, ExprId),
    /// `size_t` division (e.g. `SIZE_MAX / sizeof(T)`).
    SizeDiv(ExprId, ExprId),
    /// Unchecked array/pointer indexing (preceded by `CStmt::Check(Bounds)` in MIR).
    Index {
        arr: ExprId,
        index: ExprId,
    },
    Field {
        base: ExprId,
        name: String,
        via_ptr: bool,
    },
    AddrOf(ExprId),
    Deref(ExprId),
    Call {
        callee: String,
        args: Vec<CExpr>,
    },
    /// Indirect call through a function pointer expression (`f.fn(f.env, args...)`).
    CallIndirect {
        fn_expr: ExprId,
        args: Vec<CExpr>,
    },
    CompoundLit {
        ty: CType,
        init: InitId,
    },
    Ternary {
        cond: ExprId,
        then_expr: ExprId,
        else_expr: ExprId,
    },
    /// A conversion that C makes by itself, so it is not written in the C. `ty` of the node is
    /// the type converted to.
    Implicit(ExprId),
    /// Casts a non-negative `intptr_t` length to `int` for `printf("%.*s", ...)`.
    CastToCInt(ExprId),
    /// Casts a non-negative `intptr_t` length to `size_t` for `memcmp` / allocation sizes.
    CastToSize(ExprId),
    /// Computes slice view `(denim_rt_view_T){ .data = ptr ? ptr + start : &empty, .len = hi - start }`
    /// (preceded by `CStmt::Check(SliceBounds)` in MIR).
    SliceConstruct {
        view_ty: CType,
        data_ptr: ExprId,
        empty_sentinel: String,
        start: ExprId,
        end: ExprId,
        inclusive: bool,
        is_string: bool,
    },
}
