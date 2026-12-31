//! Calls: of Denim functions, of function values, of C shims and of the runtime.

use denim_sema::IntKind;

use crate::c_ast::{CExpr, CExprKind, CType};
use crate::print::c_type_suffix;

use super::func::{Func, Val};
use super::ty::{IrTy, extension, int_bits, int_signed, scalar};

/// Every integer kind, to read one back from the name of a runtime helper.
const KINDS: [IntKind; 18] = [
    IntKind::Int,
    IntKind::I8,
    IntKind::I16,
    IntKind::I32,
    IntKind::I64,
    IntKind::U8,
    IntKind::U16,
    IntKind::U32,
    IntKind::U64,
    IntKind::W8,
    IntKind::W16,
    IntKind::W32,
    IntKind::W64,
    IntKind::CChar,
    IntKind::CLong,
    IntKind::CULong,
    IntKind::CSize,
    IntKind::CSSize,
];

impl Func<'_, '_> {
    /// A call of the function `callee`. A number comes back as the value; a struct is written
    /// at `dest`.
    pub(super) fn call(
        &mut self,
        callee: &str,
        args: &[CExpr],
        ret: &CType,
        dest: Option<&str>,
    ) -> Result<Option<Val>, String> {
        if let Some(&function) = self.module.functions.get(callee) {
            let params: Vec<CType> = function.params.iter().map(|(_, ty)| ty.clone()).collect();
            let ret = function.ret.clone();
            return self.direct_call(&format!("@{callee}"), args, &params, &ret, dest);
        }
        if let Some(&proto) = self.module.externs.get(callee) {
            let params: Vec<CType> = proto.params.iter().map(|(_, ty)| ty.clone()).collect();
            let ret = proto.ret.clone();
            self.declare_extern(callee, &params, &ret)?;
            return self.direct_call(&format!("@{callee}"), args, &params, &ret, dest);
        }
        if callee == "denim_rt_stack_low" {
            return self.stack_is_low(args).map(Some);
        }
        if let Some(op) = callee.strip_prefix("denim_rt_check_") {
            return self.checked_arith(op, args, ret).map(Some);
        }
        if let Some(kinds) = callee.strip_prefix("denim_rt_int_fits_") {
            return self.int_fits(kinds, args).map(Some);
        }
        if let Some(op) = callee.strip_prefix("__atomic_") {
            return self.atomic(op, args);
        }
        self.runtime_call(callee, args, ret, dest)
    }

    /// A call of a function value, such as a closure's `fn` or a destructor.
    pub(super) fn call_indirect(
        &mut self,
        function: &CExpr,
        args: &[CExpr],
        dest: Option<&str>,
    ) -> Result<Option<Val>, String> {
        let tree = &self.module.file.tree;
        let (params, ret) = match &function.ty {
            CType::FnPtr { ret, params } => (
                params.iter().map(|p| tree[*p].clone()).collect(),
                tree[*ret].clone(),
            ),
            CType::DropFnPtr => (vec![CType::VoidPtr], CType::Void),
            other => return Err(format!("a call of a `{other:?}`")),
        };
        let target = self.value(function)?;
        self.direct_call(&target.name, args, &params, &ret, dest)
    }

    /// A call by the backend's own convention, which for numbers and pointers is C's: a struct
    /// goes as a pointer to a copy made for the callee, and comes back through a pointer.
    fn direct_call(
        &mut self,
        target: &str,
        args: &[CExpr],
        params: &[CType],
        ret: &CType,
        dest: Option<&str>,
    ) -> Result<Option<Val>, String> {
        let mut passed = Vec::with_capacity(args.len() + 1);
        let returns_struct = scalar(ret).is_none() && *ret != CType::Void;
        if returns_struct {
            let dest = dest.ok_or("a struct result with nowhere to go")?;
            passed.push(format!("ptr {dest}"));
        }
        for (arg, param) in args.iter().zip(params) {
            if scalar(param).is_some() {
                let value = self.value_as(arg, param)?;
                passed.push(format!(
                    "{} {}{}",
                    value.ty.text(),
                    extension(param),
                    value.name
                ));
            } else {
                let copy = self.alloca(param)?;
                self.store_into(arg, &copy, param)?;
                passed.push(format!("ptr {copy}"));
            }
        }
        let passed = passed.join(", ");
        Ok(match scalar(ret) {
            Some(ir) => {
                let text = format!("call {}{} {target}({passed})", extension(ret), ir.text());
                Some(self.instruction(ir, &text))
            }
            None => {
                self.line(&format!("call void {target}({passed})"));
                None
            }
        })
    }

    /// A shim takes and returns only numbers and pointers, which are passed as C passes them.
    fn declare_extern(&mut self, name: &str, params: &[CType], ret: &CType) -> Result<(), String> {
        let mut list = Vec::with_capacity(params.len());
        for param in params {
            let ir = scalar(param).ok_or_else(|| format!("a struct passed to C `{name}`"))?;
            list.push(
                format!("{} {}", ir.text(), extension(param))
                    .trim()
                    .to_string(),
            );
        }
        let ret = match scalar(ret) {
            Some(ir) => format!("{}{}", extension(ret), ir.text()),
            None if *ret == CType::Void => "void".to_string(),
            None => return Err(format!("a struct returned by C `{name}`")),
        };
        self.module
            .declare(format!("declare {ret} @{name}({})", list.join(", ")));
        Ok(())
    }

    /// Whether this frame leaves less than `below` bytes above the lowest address a frame
    /// may start at.
    fn stack_is_low(&mut self, args: &[CExpr]) -> Result<Val, String> {
        let Some(CExprKind::IntLit(below, _)) = args.first().map(|a| &a.kind) else {
            return Err("a stack test without its size".to_string());
        };
        self.module
            .declare("declare ptr @llvm.frameaddress.p0(i32 immarg)".to_string());
        let limit = self.stack_limit();
        let frame = self.instruction(IrTy::Ptr, "call ptr @llvm.frameaddress.p0(i32 0)");
        let frame = self.instruction(IrTy::I64, &format!("ptrtoint ptr {} to i64", frame.name));
        let under = format!("icmp ult i64 {}, {}", frame.name, limit.name);
        let under = self.instruction(IrTy::I1, &under);
        if *below == 0 {
            return Ok(under);
        }
        let room = format!("sub i64 {}, {}", frame.name, limit.name);
        let room = self.instruction(IrTy::I64, &room);
        let short = format!("icmp ult i64 {}, {below}", room.name);
        let short = self.instruction(IrTy::I1, &short);
        Ok(self.instruction(IrTy::I1, &format!("or i1 {}, {}", under.name, short.name)))
    }

    /// `denim_rt_check_{add,sub,mul,neg}_<kind>(..., file, line, check_id)`: the operation and
    /// its overflow test in one.
    fn checked_arith(&mut self, op: &str, args: &[CExpr], ret: &CType) -> Result<Val, String> {
        let CType::Int(kind) = ret else {
            return Err(format!("the checked operation `{op}`"));
        };
        let op = op.split('_').next().unwrap_or(op);
        let operands = if op == "neg" { 1 } else { 2 };
        if args.len() != operands + 3 {
            return Err(format!("the checked operation `{op}`"));
        }
        let mut values = Vec::with_capacity(2);
        for arg in &args[..operands] {
            values.push(self.value_as(arg, ret)?);
        }
        let (result, overflow) = if op == "neg" {
            let zero = Val::new(values[0].ty, "0");
            self.with_overflow("sub", *kind, &zero, &values[0])
        } else {
            self.with_overflow(op, *kind, &values[0], &values[1])
        };
        let fail = format!("denim_rt_fail_{op}_{}", c_type_suffix(*kind));
        let values = values.into_iter().map(|v| (ret.clone(), v)).collect();
        self.fail_if(&overflow, &fail, values, &args[operands..])?;
        Ok(result)
    }

    /// The wrapped result of `a op b` and whether it overflowed `kind`.
    pub(super) fn with_overflow(
        &mut self,
        op: &str,
        kind: IntKind,
        a: &Val,
        b: &Val,
    ) -> (Val, Val) {
        let ty = a.ty.text();
        let sign = if int_signed(kind) { 's' } else { 'u' };
        let name = format!("@llvm.{sign}{op}.with.overflow.{ty}");
        self.module
            .declare(format!("declare {{ {ty}, i1 }} {name}({ty}, {ty})"));
        let pair = self.instruction(
            a.ty,
            &format!("call {{ {ty}, i1 }} {name}({}, {})", a.typed(), b.typed()),
        );
        let result = format!("extractvalue {{ {ty}, i1 }} {}, 0", pair.name);
        let result = self.instruction(a.ty, &result);
        let overflow = format!("extractvalue {{ {ty}, i1 }} {}, 1", pair.name);
        (result, self.instruction(IrTy::I1, &overflow))
    }

    /// `denim_rt_int_fits_<from>_<to>(v)`: whether `v` is in the range of `to`.
    fn int_fits(&mut self, kinds: &str, args: &[CExpr]) -> Result<Val, String> {
        let to = KINDS.iter().find_map(|&from| {
            let rest = kinds.strip_prefix(c_type_suffix(from))?.strip_prefix('_')?;
            let to = KINDS.iter().find(|&&to| c_type_suffix(to) == rest)?;
            Some((from, *to))
        });
        let (Some((from, to)), [arg]) = (to, args) else {
            return Err(format!("the conversion test `{kinds}`"));
        };
        // A `c_char` is tested as the byte it is read as.
        let from = if from == IntKind::CChar {
            IntKind::U8
        } else {
            from
        };
        let value = self.value_as(arg, &CType::Int(from))?;
        let outside = self.outside_range(value, from, to);
        Ok(self.instruction(IrTy::I1, &format!("xor i1 {}, true", outside.name)))
    }

    /// Whether `value`, of kind `from`, is not a value of `to`.
    pub(super) fn outside_range(&mut self, value: Val, from: IntKind, to: IntKind) -> Val {
        let (low, high) = range(from, to);
        // Wide enough that every kind, signed or not, compares as itself.
        let ext = if int_signed(from) { "sext" } else { "zext" };
        let wide = self.instruction(IrTy::I64, &format!("{ext} {} to i128", value.typed()));
        let below = self.instruction(IrTy::I1, &format!("icmp slt i128 {}, {low}", wide.name));
        let above = self.instruction(IrTy::I1, &format!("icmp sgt i128 {}, {high}", wide.name));
        self.instruction(IrTy::I1, &format!("or i1 {}, {}", below.name, above.name))
    }
}

/// The values of `to`. Of a C type whose width the target picks, a conversion from another C
/// type takes only what every target holds.
fn range(from: IntKind, to: IntKind) -> (i128, i128) {
    let (bits, sign) = match to {
        IntKind::CChar if from.is_c_type() => (8, false),
        IntKind::CLong | IntKind::CSSize if from.is_c_type() => (32, true),
        IntKind::CULong | IntKind::CSize if from.is_c_type() => (32, false),
        IntKind::CChar => (8, false),
        IntKind::CLong | IntKind::CSSize | IntKind::CULong | IntKind::CSize => {
            return (to.min_value(), to.max_value());
        }
        other => (int_bits(other), int_signed(other)),
    };
    if sign {
        (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
    } else {
        (0, (1 << bits) - 1)
    }
}
