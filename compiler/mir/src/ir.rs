//! Mid-level IR (MIR) data structures for M1.

use std::collections::HashSet;

use proto_sema::hir::ConstValue;
use proto_sema::{
    BinaryOp, ConstId, EnumId, FnId, GlobalId, IntKind, ParamMode, Span, StructId, TypeOwner,
    UnaryOp,
};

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
    pub globals: Vec<MirGlobal>,
    pub functions: Vec<MirFn>,
    pub entry_fn: Option<FnId>,
}

/// A lowered top-level mutable global (`Atomic[T]` or `Lock[T]`, `STM-13`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirGlobal {
    pub id: GlobalId,
    pub name: String,
    pub ty: MirType,
    /// Synthesized zero-arg function that evaluates the global's initial value.
    pub init_fn: FnId,
}

impl MirModule {
    /// Returns `true` if `ty` owns nothing and copies freely (`TYP-22`).
    #[must_use]
    pub fn is_copy_type(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.is_copy_type_inner(ty, &mut vs, &mut ve)
    }

    fn is_copy_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::Int(_)
            | MirType::Bool
            | MirType::String
            | MirType::Void
            | MirType::View { .. }
            | MirType::Ptr(_)
            | MirType::Env
            | MirType::Out => true,
            MirType::List { .. }
            | MirType::Ref { .. }
            | MirType::Weak { .. }
            | MirType::Atomic { .. }
            | MirType::Lock { .. }
            | MirType::Fn { .. } => false,
            MirType::Array { elem, .. } | MirType::Option(elem) => {
                self.is_copy_type_inner(elem, vs, ve)
            }
            MirType::Result { ok, err } => {
                self.is_copy_type_inner(ok, vs, ve) && self.is_copy_type_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return true;
                }
                self.structs
                    .get(sid.0)
                    .is_none_or(|s| s.fields.iter().all(|f| self.is_copy_type_inner(&f.ty, vs, ve)))
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return true;
                }
                self.enums.get(eid.0).is_none_or(|e| {
                    e.variants
                        .iter()
                        .all(|v| v.fields.iter().all(|f| self.is_copy_type_inner(&f.ty, vs, ve)))
                })
            }
        }
    }

    /// Returns `true` if `ty` owns resources that need cleanup on drop (`TYP-18`).
    #[must_use]
    pub fn needs_drop(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.needs_drop_inner(ty, &mut vs, &mut ve)
    }

    fn needs_drop_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::List { .. }
            | MirType::Ref { .. }
            | MirType::Weak { .. }
            | MirType::Fn { .. } => true,
            MirType::Lock { inner } => self.needs_drop_inner(inner, vs, ve),
            MirType::Array { elem, .. } | MirType::Option(elem) => {
                self.needs_drop_inner(elem, vs, ve)
            }
            MirType::Result { ok, err } => {
                self.needs_drop_inner(ok, vs, ve) || self.needs_drop_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return false;
                }
                self.structs
                    .get(sid.0)
                    .is_some_and(|s| s.fields.iter().any(|f| self.needs_drop_inner(&f.ty, vs, ve)))
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return false;
                }
                self.enums.get(eid.0).is_some_and(|e| {
                    e.variants
                        .iter()
                        .any(|v| v.fields.iter().any(|f| self.needs_drop_inner(&f.ty, vs, ve)))
                })
            }
            _ => false,
        }
    }

    /// Returns `true` if `ty` is a view `[]T` or contains any view transitively (`TYP-09`).
    #[must_use]
    pub fn is_view_type(&self, ty: &MirType) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.is_view_type_inner(ty, &mut vs, &mut ve)
    }

    fn is_view_type_inner(
        &self,
        ty: &MirType,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            MirType::View { .. } => true,
            MirType::Ptr(inner)
            | MirType::Array { elem: inner, .. }
            | MirType::Option(inner)
            | MirType::List { elem: inner }
            | MirType::Ref { inner }
            | MirType::Weak { inner }
            | MirType::Lock { inner }
            | MirType::Atomic { inner } => self.is_view_type_inner(inner, vs, ve),
            MirType::Result { ok, err } => {
                self.is_view_type_inner(ok, vs, ve) || self.is_view_type_inner(err, vs, ve)
            }
            MirType::Struct(sid) => {
                if !vs.insert(*sid) {
                    return false;
                }
                self.structs
                    .get(sid.0)
                    .is_some_and(|s| s.fields.iter().any(|f| self.is_view_type_inner(&f.ty, vs, ve)))
            }
            MirType::Enum(eid) => {
                if !ve.insert(*eid) {
                    return false;
                }
                self.enums.get(eid.0).is_some_and(|e| {
                    e.variants
                        .iter()
                        .any(|v| v.fields.iter().any(|f| self.is_view_type_inner(&f.ty, vs, ve)))
                })
            }
            _ => false,
        }
    }

    /// Returns `true` if struct `sid` is a view struct (`TYP-09`).
    #[must_use]
    pub fn is_view_struct(&self, sid: StructId) -> bool {
        self.is_view_type(&MirType::Struct(sid))
    }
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

/// One parameter type inside a `MirType::Fn`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MirFnParamType {
    pub mode: ParamMode,
    pub ty: MirType,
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
    /// Growable owned heap list (`[..]T`, `TYP-10`).
    List { elem: Box<MirType> },
    /// ARC-managed shared reference (`ref T`, `TYP-19`).
    Ref { inner: Box<MirType> },
    /// Non-owning weak reference (`weak T`, `TYP-19`).
    Weak { inner: Box<MirType> },
    /// Atomic scalar cell (`Atomic[T]`, `STM-13`).
    Atomic { inner: Box<MirType> },
    /// Mutex-guarded interior cell (`Lock[T]`, `STM-13` / `TYP-19`).
    Lock { inner: Box<MirType> },
    /// Function or closure value (`fn(...) -> R` or `mut fn(...) -> R`, `EXP-14`).
    Fn {
        is_mut: bool,
        params: Vec<MirFnParamType>,
        ret: Box<MirType>,
    },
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

/// Metadata for one captured variable in a synthesized closure function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirClosureCapture {
    pub local: MirLocalId,
    pub name: String,
    pub ty: MirType,
    pub mutable: bool,
    pub by_move: bool,
}

/// A MIR function represented as a control-flow graph of basic blocks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFn {
    pub id: FnId,
    pub name: String,
    pub owner: Option<TypeOwner>,
    pub params: Vec<MirLocalId>,
    /// Passing mode for each entry in `params` (`Read`, `Mut`, or `Own`).
    pub param_modes: Vec<ParamMode>,
    pub return_type: MirType,
    pub locals: Vec<MirLocal>,
    pub blocks: Vec<BasicBlock>,
    /// True if synthesized from an arrow closure (`EXP-14`).
    pub is_closure: bool,
    /// True if synthesized from an `own (...) => ...` closure.
    pub is_own_closure: bool,
    /// Captures passed via the closure environment pointer (empty for normal fns).
    pub closure_captures: Vec<MirClosureCapture>,
    /// True if synthesized as a top-level global initializer (`STM-13`).
    pub is_global_init: bool,
    /// `(entry_bb, after_bb)` regions for `test assert(...)` statements so `proto-lower`
    /// can bypass the entire condition evaluation and its checks in non-test builds (`CNT-07`).
    pub test_assert_regions: Vec<(BlockId, BlockId)>,
    pub span: Span,
}

/// A local slot (parameter, user local, or compiler temporary).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirLocal {
    pub id: MirLocalId,
    pub name: String,
    pub ty: MirType,
    pub is_param: bool,
    pub is_temp: bool,
    pub is_mut: bool,
    pub mode: ParamMode,
    /// True if `proto-check` classifies this local as ghost (`CNT-05`).
    pub is_ghost: bool,
    /// True if this local was bound by `with [mut] name := ...` (`STM-09`).
    pub is_with_loan: bool,
    /// True if this local is a read-only borrowed alias (`for`, read-only `with`, non-temp `switch`)
    /// that does not own its value and cannot be moved out of (`TYP-18`).
    pub is_borrowed: bool,
    /// Lexical block depth at declaration (`defer_scopes.len()`); used to prevent inner
    /// borrowing closures from escaping into outer `mut` locals (`EXP-14`, `TYP-09`).
    pub scope_depth: u32,
    /// Original source expression text for compiler temporaries (used in proof reports
    /// so compiler-made names like `_t6` never leak into user-facing diagnostics).
    pub source_expr: Option<String>,
    pub decl_span: Span,
    pub decl_line: u32,
}

/// One basic block in a MIR function's CFG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: BlockId,
    pub stmts: Vec<MirStmt>,
    pub terminator: Terminator,
    /// 1-based source line of `terminator` (0 if synthetic).
    pub term_line: u32,
    /// Exact source span of `terminator` (e.g. `return v`).
    pub term_span: Span,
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
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PlaceBase {
    Local(MirLocalId),
    /// Dereference of a `MirType::Ptr` local (`mut` parameter, `mut self`, or `for mut` binding).
    Deref(MirLocalId),
    /// Top-level synchronized global (`Atomic[T]` / `Lock[T]`, `STM-13`).
    Global(GlobalId),
}

/// Kind of indexable container for bounds checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexContainer {
    FixedArray(usize),
    View,
    List,
}

/// Kind of container that exposes `.len`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LenContainer {
    FixedArray(usize),
    View,
    List,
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
    /// Dereference of a `ref T` handle to access inner fields/value (`TYP-19`).
    RefDeref {
        inner_ty: MirType,
    },
}

/// A value operand used by MIR statements and terminators.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    Copy(Place),
    /// Ownership-transferring move of a non-copy place (`TYP-18`, `TYP-22`).
    Move(Place),
    ConstInt(i128, IntKind),
    ConstBool(bool),
    ConstString(String),
    ConstRef(ConstId),
    AddrOf(Place),
    /// Reference to a top-level function as a `fn(...) -> R` value.
    FnRef(FnId),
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
    /// When `move_out` is true, ownership transfers out of `place` and the source slot is zeroed.
    ReadPayload {
        place: Place,
        kind: PayloadKind,
        field_idx: usize,
        move_out: bool,
    },
    /// Take the address (`MirType::Ptr`) of a tagged union variant's payload field in place
    /// (used for `mut` `switch`/`case` bindings on mutable scrutinees, `STM-14`).
    AddrOfPayload {
        place: Place,
        kind: PayloadKind,
        field_idx: usize,
    },
    /// Zero-copy coercion from `[..]T` to `[]T`.
    ListToView {
        place: Place,
        elem_ty: MirType,
    },
    /// Empty growable list literal `[..]T{}`.
    ListZero {
        elem_ty: MirType,
    },
    /// `xs.pop()` -> `Option[T]`.
    ListPop {
        place: Place,
        elem_ty: MirType,
    },
    /// `xs.clone()` -> `[..]T` (traps on OOM).
    ListClone {
        place: Place,
        elem_ty: MirType,
    },
    /// `xs.try_clone()` -> `Result[[..]T, AllocError]`.
    ListTryClone {
        place: Place,
        elem_ty: MirType,
        err_enum: EnumId,
    },
    /// `xs.try_push(val)` -> `Result[void, AllocError]`.
    ListTryPush {
        place: Place,
        elem_ty: MirType,
        value: Operand,
        err_enum: EnumId,
    },
    /// `xs.try_reserve(cap)` -> `Result[void, AllocError]`.
    ListTryReserve {
        place: Place,
        elem_ty: MirType,
        cap: Operand,
        err_enum: EnumId,
    },
    /// Allocate an ARC control block (`ref val`, `TYP-19`).
    RefNew {
        inner_ty: MirType,
        value: Operand,
    },
    /// Increment strong refcount (`r.clone()`).
    RefClone {
        place: Place,
        inner_ty: MirType,
    },
    /// Copy inner value out of `ref T` (`r.get()`).
    RefGet {
        place: Place,
        inner_ty: MirType,
    },
    /// Identity comparison on two `ref T` handles (`ref.same(a, b)`, `TYP-23`).
    RefSame {
        lhs: Operand,
        rhs: Operand,
        inner_ty: MirType,
    },
    /// Create a weak handle from `ref T` (`weak r`, `TYP-19`).
    WeakNew {
        place: Place,
        inner_ty: MirType,
    },
    /// Upgrade `weak T` to `Option[ref T]` (`w.upgrade()`).
    WeakUpgrade {
        place: Place,
        inner_ty: MirType,
    },
    /// Clone `weak T` (`w.clone()`).
    WeakClone {
        place: Place,
        inner_ty: MirType,
    },
    /// `Atomic.new(val)`.
    AtomicNew {
        inner_ty: MirType,
        value: Operand,
    },
    /// `a.load()`.
    AtomicLoad {
        place: Place,
        inner_ty: MirType,
    },
    /// `a.add(delta)`.
    AtomicAdd {
        place: Place,
        inner_ty: MirType,
        delta: Operand,
    },
    /// `Lock.new(val)`.
    LockNew {
        inner_ty: MirType,
        value: Operand,
    },
    /// `l.get()`.
    LockGet {
        place: Place,
        inner_ty: MirType,
    },
    /// `l.replace(val)`.
    LockReplace {
        place: Place,
        inner_ty: MirType,
        value: Operand,
    },
    /// Construct an arrow closure (`EXP-14`).
    MakeClosure {
        fn_id: FnId,
        is_own: bool,
        mutates_capture: bool,
        captures: Vec<MirCaptureInit>,
        fn_ty: MirType,
    },
}

/// One captured value initializer inside `Rvalue::MakeClosure`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirCaptureInit {
    pub operand: Operand,
    pub outer_place: Place,
    pub ty: MirType,
    pub mutable: bool,
    pub mutated: bool,
    pub by_move: bool,
    pub span: Span,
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
    /// `assert(cond)` or `defer assert(cond)` (always-checked proof obligation; prover may assume `cond`).
    Assert,
    /// `test assert(cond)` (compiled only under `proto test`; prover NEVER assumes `cond`).
    TestAssert,
    /// `CHK-08`: two simultaneous indexed accesses to the same container with a writer require `i != j`.
    BorrowDistinct,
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
    /// `assert(cond)` or `test assert(cond)` obligation.
    Assert {
        cond: Operand,
        is_test: bool,
    },
    /// `CHK-08`: two index expressions must be distinct (`lhs != rhs`).
    NotEqual {
        lhs: Operand,
        rhs: Operand,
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
            Self::Assert { cond, is_test } => {
                if *is_test {
                    format!("test assert({})", fmt_operand(f, cond))
                } else {
                    format!("assert({})", fmt_operand(f, cond))
                }
            }
            Self::NotEqual { lhs, rhs } => {
                format!("{} != {}", fmt_operand(f, lhs), fmt_operand(f, rhs))
            }
        }
    }
}

fn fmt_operand(f: &MirFn, op: &Operand) -> String {
    match op {
        Operand::Copy(p) | Operand::Move(p) => fmt_place(f, p),
        Operand::ConstInt(v, _) => v.to_string(),
        Operand::ConstBool(b) => b.to_string(),
        Operand::ConstString(s) => format!("{s:?}"),
        Operand::ConstRef(cid) => format!("const#{}", cid.0),
        Operand::AddrOf(p) => format!("&{}", fmt_place(f, p)),
        Operand::FnRef(fid) => format!("fn#{}", fid.0),
    }
}

fn fmt_place(f: &MirFn, p: &Place) -> String {
    let mut s = match p.base {
        PlaceBase::Local(id) => f.locals[id.0].name.clone(),
        PlaceBase::Deref(id) => format!("*{}", f.locals[id.0].name),
        PlaceBase::Global(gid) => format!("global#{}", gid.0),
    };
    for proj in &p.projections {
        match proj {
            Projection::Field { field_idx, .. } => {
                s.push_str(&format!(".{field_idx}"));
            }
            Projection::Index { index, .. } => {
                s.push_str(&format!("[{}]", fmt_operand(f, index)));
            }
            Projection::RefDeref { .. } => {
                s.push_str(".*");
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

/// Origin of a scoped loan for accurate diagnostics and NLL view-loan expiry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoanKind {
    With,
    For,
    Switch,
    View,
    Closure,
}

/// A single straight-line MIR statement inside a `BasicBlock`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStmt {
    Assign {
        place: Place,
        rvalue: Box<Rvalue>,
        span: Span,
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
        arg_spans: Vec<Span>,
        span: Span,
        line: u32,
    },
    /// Indirect call through a `fn(...) -> R` value or closure (`EXP-14`).
    CallIndirect {
        dest: Option<Place>,
        callee: Operand,
        args: Vec<Operand>,
        arg_spans: Vec<Span>,
        arg_modes: Vec<ParamMode>,
        ret_ty: MirType,
        span: Span,
        line: u32,
    },
    /// `xs.push(val)` (traps on OOM).
    ListPush {
        place: Place,
        elem_ty: MirType,
        value: Operand,
        span: Span,
        line: u32,
    },
    /// `xs.clear()`.
    ListClear {
        place: Place,
        elem_ty: MirType,
        span: Span,
        line: u32,
    },
    /// `xs.truncate(new_len)`.
    ListTruncate {
        place: Place,
        elem_ty: MirType,
        new_len: Operand,
        span: Span,
        line: u32,
    },
    /// `xs.reserve(cap)` (traps on OOM).
    ListReserve {
        place: Place,
        elem_ty: MirType,
        cap: Operand,
        span: Span,
        line: u32,
    },
    /// `a.store(val)`.
    AtomicStore {
        place: Place,
        inner_ty: MirType,
        value: Operand,
        span: Span,
        line: u32,
    },
    /// `l.set(val)` (drops previous inner value).
    LockSet {
        place: Place,
        inner_ty: MirType,
        value: Operand,
        span: Span,
        line: u32,
    },
    /// Copy-on-write check before mutating through `mut r: ref T` (`TYP-19`).
    RefCow {
        place: Place,
        inner_ty: MirType,
    },
    /// Marks the start of a scoped loan (`with`, `for`, `switch`, view local, borrowing closure).
    LoanStart {
        loan_id: u32,
        holder: MirLocalId,
        target: Place,
        mutable: bool,
        kind: LoanKind,
        span: Span,
        line: u32,
    },
    /// Marks the end of a scoped loan.
    LoanEnd(u32),
    /// Marks the exact LIFO end-of-lifetime point for a local (interleaved with `defer`).
    /// `proto-lower` converts this into `MirStmt::Drop` for owning types.
    LiveEnd {
        local: MirLocalId,
    },
    /// Destructor inserted by `proto-lower` (runs idempotent null-safe cleanup + zeroes slot).
    Drop {
        place: Place,
        ty: MirType,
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
