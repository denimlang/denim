//! MIR places, operands, rvalues, checks, statements, and terminators.

use denim_sema::{
    BinaryOp, CapKind, ConstId, EnumId, FloatKind, FnId, GlobalId, IntKind, ParamMode, Span,
    StdIntrinsic, StructId, UnaryOp,
};

use super::types::{BlockId, MirLocalId, MirType};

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
    /// Top-level synchronized global (`Atomic[T]` / `Lock[T]`).
    Global(GlobalId),
}

/// Kind of indexable container for bounds checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexContainer {
    FixedArray(usize),
    View,
    List,
    String,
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
    /// Dereference of a `ref T` handle to access inner fields/value.
    RefDeref { inner_ty: MirType },
    /// Dereference of a user `Ptr[T]` or `MutPtr[T]` handle.
    PtrDeref { inner_ty: MirType },
}

/// A value operand used by MIR statements and terminators.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    Copy(Place),
    /// Ownership-transferring move of a non-copy place.
    Move(Place),
    ConstInt(i128, IntKind),
    /// Symbolic integer limit (`int.MIN`/`int.MAX`, or `T.MIN`/`T.MAX` before `[T: Int]` specialization).
    ConstIntLimit {
        is_max: bool,
        type_param: Option<denim_sema::TypeParamId>,
    },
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
    /// Constant float bit pattern (`f32` in low 32 bits, `f64` in all 64 bits).
    ConstFloat {
        bits: u64,
        kind: FloatKind,
    },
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
    /// Whether `operand` lies inside `to`'s range, computed without trapping.
    IntFits {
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
    /// (used for `mut` `switch`/`case` bindings on mutable scrutinees).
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
    /// Non-owning read of a `string` place: copies `{ data, len }` with `alloc = NULL`.
    ReadString(Place),
    /// Empty growable list literal `[..]T{}`.
    ListZero {
        elem_ty: MirType,
    },
    /// Growable list literal `[..]T{e0, ...}`: single allocation of capacity `elems.len()`, traps on OOM.
    ListLit {
        elem_ty: MirType,
        elems: Vec<Operand>,
    },
    /// `xs.pop()` -> `Option[T]`.
    ListPop {
        place: Place,
        elem_ty: MirType,
    },
    /// Atomic exchange: `place.take()` or `mem.replace(mut place, value)` -> `T`.
    Replace {
        place: Place,
        value: Operand,
        ty: MirType,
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
    /// `xs.try_insert(index, val)` -> `Result[void, AllocError]`.
    ListTryInsert {
        place: Place,
        elem_ty: MirType,
        index: Operand,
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
    /// Allocate an ARC control block (`ref val`).
    RefNew {
        inner_ty: MirType,
        value: Operand,
    },
    /// Increment strong refcount (`r.clone()`).
    RefClone {
        place: Place,
        inner_ty: MirType,
    },
    /// Fallible ARC allocation (`ref.try_new(val) -> Result[ref T, AllocError]`).
    RefTryNew {
        inner_ty: MirType,
        value: Operand,
        err_enum: EnumId,
    },
    /// Deep clone of any cloneable value using current allocator (`x.clone()`).
    ValueClone {
        place: Place,
        ty: MirType,
    },
    /// Fallible deep clone using current allocator (`x.try_clone()`).
    ValueTryClone {
        place: Place,
        ty: MirType,
        err_enum: EnumId,
    },
    /// Deep clone into the heap (`x.clone_in(mem.heap)`).
    CloneIn {
        place: Place,
        ty: MirType,
    },
    /// Fallible deep clone into the heap (`x.try_clone_in(mem.heap)`).
    TryCloneIn {
        place: Place,
        ty: MirType,
        err_enum: EnumId,
    },
    /// Copy inner value out of `ref T` (`r.get()`).
    RefGet {
        place: Place,
        inner_ty: MirType,
    },
    /// Exclusive mutable borrow of `ref T`, cloning into `r`'s allocator if shared (`with mut s := r.clone_mut()`).
    /// No `weak` handle of it can be upgraded until `MirStmt::RefMakeMutEnd`.
    RefMakeMut {
        place: Place,
        inner_ty: MirType,
    },
    /// Fallible exclusive mutable borrow of `ref T` (`with mut s := r.try_make_mut()?`).
    RefTryMakeMut {
        place: Place,
        inner_ty: MirType,
        err_enum: EnumId,
    },
    /// Identity comparison on two `ref T` handles (`ref.same(a, b)`).
    RefSame {
        lhs: Operand,
        rhs: Operand,
        inner_ty: MirType,
    },
    /// Take a `Ptr[T]` or `MutPtr[T]` pointer to `place`.
    ViewAddrOf {
        place: Place,
        mutable: bool,
    },
    /// Identity comparison on two `Ptr[T]` / `MutPtr[T]` handles (`Ptr.same(a, b)`).
    PtrSame {
        lhs: Operand,
        rhs: Operand,
    },
    /// Create a weak handle from `ref T` (`weak r`).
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
    /// `a.compare_exchange(current, new)`: stores `new` if the value is `current`.
    AtomicCompareExchange {
        place: Place,
        inner_ty: MirType,
        current: Operand,
        new: Operand,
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
    /// Compiler-internal runtime intrinsic (only inside `std/` packages).
    StdIntrinsic {
        kind: StdIntrinsic,
        args: Vec<Operand>,
        ret_ty: MirType,
    },
    /// Construct an arrow closure.
    MakeClosure {
        fn_id: FnId,
        is_own: bool,
        mutates_capture: bool,
        captures: Vec<MirCaptureInit>,
        fn_ty: MirType,
    },
    /// Format interpolated string into an allocated `string` or directly into an `io.Stream`.
    Format {
        kind: FormatKind,
        parts: Vec<MirPrintPart>,
    },
    /// `size_of[T]() -> int`.
    SizeOf(MirType),
    /// `align_of[T]() -> int`.
    AlignOf(MirType),
    /// `p.read() -> T`.
    RawRead {
        ptr: Operand,
        ty: MirType,
    },
    /// `p.slice(len) -> []T`.
    RawSlice {
        ptr: Operand,
        len: Operand,
        elem_ty: MirType,
        mutable: bool,
    },
    /// Raw pointer cast, address extraction, or pointer/integer conversion.
    PtrCast {
        operand: Operand,
        from: MirType,
        to: MirType,
    },
}

/// Destination for `Rvalue::Format`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormatKind {
    /// Allocate a new formatted `string` in `context.Alloc`.
    String,
    /// Streamed formatted write into any writer method (`string` or `[]u8` sink).
    Writer {
        receiver: Operand,
        write_fn: FnId,
        arg_is_str: bool,
        ret_ty: MirType,
    },
}

impl Rvalue {
    /// The std intrinsics that end the program: `os.exit` and `mem.oom`, the latter being
    /// operation 4 of `__rt_alloc_through`.
    #[must_use]
    pub fn stops_the_program(&self) -> bool {
        let Self::StdIntrinsic { kind, args, .. } = self else {
            return false;
        };
        *kind == denim_sema::StdIntrinsic::OsExit
            || (*kind == denim_sema::StdIntrinsic::AllocThrough
                && matches!(args.get(1), Some(Operand::ConstInt(4, _))))
    }

    /// Returns `true` when evaluating this rvalue allocates memory from `context.Alloc`.
    #[must_use]
    pub fn allocates_in_context(&self) -> bool {
        matches!(
            self,
            Self::ListZero { .. }
                | Self::ListLit { .. }
                | Self::RefNew { .. }
                | Self::RefTryNew { .. }
                | Self::ListClone { .. }
                | Self::ListTryClone { .. }
                | Self::ValueClone { .. }
                | Self::ValueTryClone { .. }
                | Self::StdIntrinsic {
                    kind: StdIntrinsic::FsRead
                        | StdIntrinsic::FsWrite
                        | StdIntrinsic::FsReadLink
                        | StdIntrinsic::FsTempDir,
                    ..
                }
                | Self::MakeClosure { is_own: true, .. }
                | Self::Format {
                    kind: FormatKind::String,
                    ..
                }
        )
    }

    /// Visits every operand directly contained in this rvalue.
    pub fn visit_operands(&self, mut visit: impl FnMut(&Operand)) {
        match self {
            Self::Use(op)
            | Self::Unary { operand: op, .. }
            | Self::Widen { operand: op, .. }
            | Self::Convert { operand: op, .. }
            | Self::IntFits { operand: op, .. }
            | Self::OptionSome(op)
            | Self::ResultErr(op)
            | Self::ResultOk(Some(op))
            | Self::ListTryPush { value: op, .. }
            | Self::ListTryReserve { cap: op, .. }
            | Self::RefNew { value: op, .. }
            | Self::RefTryNew { value: op, .. }
            | Self::AtomicNew { value: op, .. }
            | Self::AtomicAdd { delta: op, .. }
            | Self::LockNew { value: op, .. }
            | Self::LockReplace { value: op, .. }
            | Self::Replace { value: op, .. }
            | Self::RawRead { ptr: op, .. }
            | Self::PtrCast { operand: op, .. } => visit(op),
            Self::Binary { lhs, rhs, .. }
            | Self::RefSame { lhs, rhs, .. }
            | Self::PtrSame { lhs, rhs } => {
                visit(lhs);
                visit(rhs);
            }
            Self::Slice { start, end, .. } => {
                visit(start);
                visit(end);
            }
            Self::RawSlice { ptr, len, .. } => {
                visit(ptr);
                visit(len);
            }
            Self::ListTryInsert { index, value, .. } => {
                visit(index);
                visit(value);
            }
            Self::ArrayLit { elems, .. } | Self::ListLit { elems, .. } => {
                elems.iter().for_each(visit)
            }
            Self::StructLit { fields, .. } => fields.iter().for_each(|(_, op)| visit(op)),
            Self::AtomicCompareExchange { current, new, .. } => {
                visit(current);
                visit(new);
            }
            Self::EnumLit { args, .. } | Self::StdIntrinsic { args, .. } => {
                args.iter().for_each(visit);
            }
            Self::MakeClosure { captures, .. } => {
                captures.iter().for_each(|c| visit(&c.operand));
            }
            Self::Format { .. } => self.visit_format_operands(visit),
            Self::ConstFloat { .. }
            | Self::ArrayToView { .. }
            | Self::ListToView { .. }
            | Self::ReadString(_)
            | Self::ListZero { .. }
            | Self::ListPop { .. }
            | Self::ListClone { .. }
            | Self::ListTryClone { .. }
            | Self::ValueClone { .. }
            | Self::ValueTryClone { .. }
            | Self::CloneIn { .. }
            | Self::TryCloneIn { .. }
            | Self::RefClone { .. }
            | Self::RefGet { .. }
            | Self::RefMakeMut { .. }
            | Self::RefTryMakeMut { .. }
            | Self::WeakNew { .. }
            | Self::WeakUpgrade { .. }
            | Self::WeakClone { .. }
            | Self::AtomicLoad { .. }
            | Self::LockGet { .. }
            | Self::Len { .. }
            | Self::ArrayZero { .. }
            | Self::OptionNone
            | Self::ResultOk(None)
            | Self::ReadTag(_)
            | Self::ReadPayload { .. }
            | Self::AddrOfPayload { .. }
            | Self::ViewAddrOf { .. }
            | Self::SizeOf(_)
            | Self::AlignOf(_) => {}
        }
    }

    /// Visits every operand inside `Rvalue::Format` (stream receiver if any, plus formatted parts).
    pub fn visit_format_operands(&self, mut f: impl FnMut(&Operand)) {
        if let Self::Format { kind, parts } = self {
            match kind {
                FormatKind::Writer { receiver, .. } => f(receiver),
                FormatKind::String => {}
            }
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    f(operand);
                }
            }
        }
    }

    /// Visits every local/deref base ID whose value or buffer flows into this rvalue's result.
    pub fn visit_origin_locals(&self, mut f: impl FnMut(MirLocalId)) {
        let visit_place = |p: &Place, f: &mut dyn FnMut(MirLocalId)| {
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base {
                f(id);
            }
        };
        let visit_op = |op: &Operand, f: &mut dyn FnMut(MirLocalId)| {
            if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
                visit_place(p, f);
            }
        };
        match self {
            Self::Use(op)
            | Self::OptionSome(op)
            | Self::ResultOk(Some(op))
            | Self::ResultErr(op)
            | Self::RefNew { value: op, .. }
            | Self::RefTryNew { value: op, .. }
            | Self::LockNew { value: op, .. } => visit_op(op, &mut f),
            Self::ArrayToView { place, .. }
            | Self::ListToView { place, .. }
            | Self::ReadString(place)
            | Self::Slice { place, .. }
            | Self::ReadPayload { place, .. }
            | Self::AddrOfPayload { place, .. }
            | Self::ViewAddrOf { place, .. }
            | Self::ListPop { place, .. }
            | Self::RefClone { place, .. }
            | Self::RefGet { place, .. }
            | Self::RefMakeMut { place, .. }
            | Self::RefTryMakeMut { place, .. }
            | Self::LockGet { place, .. }
            | Self::LockReplace { place, .. }
            | Self::Replace { place, .. }
            | Self::WeakNew { place, .. }
            | Self::WeakUpgrade { place, .. }
            | Self::WeakClone { place, .. } => visit_place(place, &mut f),
            Self::StructLit { fields, .. } => {
                for (_, op) in fields {
                    visit_op(op, &mut f);
                }
            }
            Self::EnumLit { args, .. }
            | Self::ArrayLit { elems: args, .. }
            | Self::ListLit { elems: args, .. } => {
                for op in args {
                    visit_op(op, &mut f);
                }
            }
            Self::MakeClosure { captures, .. } => {
                for c in captures {
                    visit_op(&c.operand, &mut f);
                    visit_place(&c.outer_place, &mut f);
                }
            }
            _ => {}
        }
    }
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

/// Kind of proof obligation / runtime check in MIR.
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
    /// `test assert(cond)` (compiled only under `denim test`; prover NEVER assumes `cond`).
    TestAssert,
    /// Two simultaneous indexed accesses to the same container with a writer require `i != j`.
    BorrowDistinct,
    /// The stack still has room, tested on entry to a recursive function. Added after the
    /// checks are proved, so that it is never deleted.
    StackDepth,
}

/// Origin of an `Assert` check in MIR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AssertOrigin {
    /// Ordinary body `assert(...)` or `test assert(...)`.
    #[default]
    Body,
    /// Caller requirement checked at a call site (param rule, top `assert`, or inferred).
    CallerReq {
        callee: FnId,
        req_span: Span,
        inferred: bool,
    },
    /// Prover-only assumption (function entry req, ruled field/elem read); never emitted at runtime.
    EntryAssume,
    /// Callee promise checked at return/exit (return rule or top `defer assert`).
    CalleePromise { promise_span: Span },
    /// Struct field rule or struct `assert(...)` invariant.
    StructInvariant {
        struct_id: StructId,
        rule_span: Span,
    },
    /// Enum variant payload field rule (`Code(code: int in 0..=255)`).
    EnumFieldRule { enum_id: EnumId, rule_span: Span },
    /// Element rule check (`[]CodeLen`, `[..]CodeLen`).
    ElemRule { rule_span: Span },
    /// Top `assert(...)` in a loop body (loop invariant).
    LoopInvariant { header_bb: BlockId },
    /// Synthesized loop termination check under `unproved = "error"`.
    LoopTermination {
        arm_span: Option<Span>,
        recursive_call: bool,
    },
}

/// Structured safety fact that a `MirStmt::Check` requires to hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckFact {
    /// The frame just entered lies within the stack, with `below` bytes free under it beyond
    /// the runtime's reserve, see `CheckKind::StackDepth`.
    StackDepth { below: u64 },
    /// `lhs <op> rhs` fits in `kind` (for non-wrapping `+`, `-`, `*`).
    ArithNoOverflow {
        op: BinaryOp,
        kind: IntKind,
        lhs: Operand,
        rhs: Operand,
    },
    /// `-operand` fits in `kind` (`operand != MIN`).
    NegNoOverflow { kind: IntKind, operand: Operand },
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
    ShiftInRange { kind: IntKind, shift: Operand },
    /// `0 <= index && index < len`.
    InBounds { index: Operand, len: Operand },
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
    Panic { parts: Vec<MirPrintPart> },
    /// `assert(cond)`, `test assert(cond)`, or contract rule obligation.
    Assert {
        cond: Operand,
        is_test: bool,
        /// Optional custom trap message with formatted runtime values (`rule failed: hi >= lo (lo = 3, hi = 1)`).
        message: Vec<MirPrintPart>,
        /// True when this check walks a list / calls a looping predicate.
        walks_list: bool,
        /// Contract origin metadata (blame, entry assumptions, loop invariants).
        origin: AssertOrigin,
    },
    /// Two index or slice ranges on the same container must not overlap.
    /// A single element `xs[i]` is represented as `start = i, end = i, incl = true`.
    DisjointRanges {
        a_start: Operand,
        a_end: Operand,
        a_incl: bool,
        b_start: Operand,
        b_end: Operand,
        b_incl: bool,
    },
}

impl CheckFact {
    /// Builds a point-vs-point distinct-index fact (`lhs != rhs`).
    #[must_use]
    pub fn point_not_equal(lhs: Operand, rhs: Operand) -> Self {
        Self::DisjointRanges {
            a_start: lhs.clone(),
            a_end: lhs,
            a_incl: true,
            b_start: rhs.clone(),
            b_end: rhs,
            b_incl: true,
        }
    }

    /// Returns `Some((lhs, rhs))` when this fact is a single-element `lhs != rhs` check.
    #[must_use]
    pub fn as_point_pair(&self) -> Option<(&Operand, &Operand)> {
        match self {
            Self::DisjointRanges {
                a_start,
                a_end,
                a_incl: true,
                b_start,
                b_end,
                b_incl: true,
            } if a_start == a_end && b_start == b_end => Some((a_start, b_start)),
            _ => None,
        }
    }

    /// Returns the operands referenced by this check fact in canonical field order.
    #[must_use]
    pub fn operands(&self) -> Vec<&Operand> {
        match self {
            Self::InBounds { index, len } => vec![index, len],
            Self::SliceInBounds {
                start, end, len, ..
            } => vec![start, end, len],
            Self::NonZero { divisor, .. } => vec![divisor],
            Self::ArithNoOverflow { lhs, rhs, .. }
            | Self::DivNoOverflow { lhs, rhs, .. }
            | Self::ShlNoOverflow { lhs, rhs, .. } => vec![lhs, rhs],
            Self::DisjointRanges {
                a_start,
                a_end,
                b_start,
                b_end,
                ..
            } => {
                if let Some((lhs, rhs)) = self.as_point_pair() {
                    vec![lhs, rhs]
                } else {
                    vec![a_start, a_end, b_start, b_end]
                }
            }
            Self::NegNoOverflow { operand, .. } => vec![operand],
            Self::ShiftInRange { shift, .. } => vec![shift],
            Self::InIntRange { value, .. } => vec![value],
            Self::Panic { .. } | Self::StackDepth { .. } => Vec::new(),
            Self::Assert { cond, .. } => vec![cond],
        }
    }
}

/// One piece of a `Print` statement (`print(...)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirPrintPart {
    Literal(String),
    Value {
        operand: Operand,
        ty: MirType,
        /// `Some(expr_text)` for debug form `{expr=}`; `None` for plain `{expr}`.
        debug_label: Option<String>,
        /// Optional `{expr:spec}` formatting specification.
        spec: Option<denim_sema::FormatSpec>,
        /// Resolved user `fn format(self, mut w: fmt.Writer)`, if any (`None` for built-in path).
        format_fn: Option<FnId>,
    },
}

/// Origin of a scoped loan for accurate diagnostics and NLL view-loan expiry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoanKind {
    With,
    For,
    Switch,
    View,
    Closure,
    Call,
    Comparison,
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
        certified: bool,
        check_id: u32,
        /// Sequential check index shared between a generic template and its concrete copies.
        /// `None` for checks outside generics or copy-only checks (like concept entry requirements).
        template_check_idx: Option<usize>,
    },
    Call {
        dest: Option<Place>,
        callee: FnId,
        args: Vec<Operand>,
        arg_spans: Vec<Span>,
        span: Span,
        line: u32,
    },
    /// Indirect call through a `fn(...) -> R` value or closure.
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
    /// Concept method or generic call inside a generic template (checked conservatively by `denim-check`).
    ConceptCall {
        dest: Option<Place>,
        args: Vec<Operand>,
        arg_spans: Vec<Span>,
        arg_modes: Vec<ParamMode>,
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
    /// `xs.insert(index, val)` (traps on OOM).
    ListInsert {
        place: Place,
        elem_ty: MirType,
        index: Operand,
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
    /// `xs.swap(i, j)` after both bounds checks: `a` and `b` are indexed places of the
    /// same container, possibly equal, and trade their bits.
    Swap {
        a: Place,
        b: Place,
        ty: MirType,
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
    /// Ends the `clone_mut()` block whose value pointer is `value`: the `ref` it came from
    /// can be upgraded from its `weak` handles again.
    RefMakeMutEnd { value: Operand },
    /// Marks the exact LIFO end-of-lifetime point for a local (interleaved with `defer`).
    /// `denim-lower` converts this into `MirStmt::Drop` for owning types.
    LiveEnd { local: MirLocalId },
    /// Destructor inserted by `denim-lower`: frees what the slot owns and zeroes it. Zero bits
    /// own nothing, but a `drop` written in Denim would still run on them, so lowering leaves
    /// such a `Drop` only where the slot holds a value.
    Drop { place: Place, ty: MirType },
    /// Saves the current context slot for `kind` into `slot_id` and installs `value`.
    ContextPush {
        kind: CapKind,
        value: Operand,
        slot_id: u32,
        holder: Option<MirLocalId>,
        is_alloc_none: bool,
    },
    /// Restores the saved context slot `slot_id` for `kind`.
    ContextPop {
        kind: CapKind,
        slot_id: u32,
        prev_holder: Option<MirLocalId>,
        prev_alloc_none: bool,
    },
    Print {
        parts: Vec<MirPrintPart>,
        to_stderr: bool,
        span: Span,
        line: u32,
    },
    /// `p.write(own v)`: moves `value` into `*ptr` without dropping previous target.
    RawWrite {
        ptr: Operand,
        value: Operand,
        ty: MirType,
        span: Span,
        line: u32,
    },
}

impl MirStmt {
    /// Returns this statement's `(span, combined_line)`, or `(0..0, 0)` for synthetic statements.
    #[must_use]
    pub const fn loc(&self) -> (Span, u32) {
        match self {
            Self::Assign { span, line, .. }
            | Self::Check { span, line, .. }
            | Self::Call { span, line, .. }
            | Self::CallIndirect { span, line, .. }
            | Self::ConceptCall { span, line, .. }
            | Self::ListPush { span, line, .. }
            | Self::ListInsert { span, line, .. }
            | Self::ListClear { span, line, .. }
            | Self::ListTruncate { span, line, .. }
            | Self::ListReserve { span, line, .. }
            | Self::Swap { span, line, .. }
            | Self::AtomicStore { span, line, .. }
            | Self::LockSet { span, line, .. }
            | Self::LoanStart { span, line, .. }
            | Self::Print { span, line, .. }
            | Self::RawWrite { span, line, .. } => (*span, *line),
            Self::LoanEnd(_)
            | Self::RefMakeMutEnd { .. }
            | Self::LiveEnd { .. }
            | Self::Drop { .. }
            | Self::ContextPush { .. }
            | Self::ContextPop { .. } => (Span::new(0, 0), 0),
        }
    }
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
