//! The checks: the compare and the branch are IR, and the report is a call of the runtime's
//! trap through a C function that holds the place.

use denim_sema::IntKind;

use crate::c_ast::{CCheck, CExpr, CType, CWrapOp};
use crate::print::c_type_suffix;

use super::func::{Func, Val};
use super::ty::{IrTy, int_bits, int_signed};

/// What a failing check passes to the runtime's report, besides the place.
type Reported = Vec<(CType, Val)>;

impl Func<'_, '_> {
    pub(super) fn check(&mut self, check: &CCheck, check_id: u32) -> Result<(), String> {
        let (failed, fail, reported, file, line) = match check {
            CCheck::ArithOverflow {
                op,
                kind,
                lhs,
                rhs,
                file,
                line,
            } => {
                let name = match op {
                    CWrapOp::Add => "add",
                    CWrapOp::Sub => "sub",
                    CWrapOp::Mul => "mul",
                };
                let reported = self.operands(*kind, &[lhs, rhs])?;
                let (_, failed) = self.with_overflow(name, *kind, &reported[0].1, &reported[1].1);
                let fail = format!("denim_rt_fail_{name}_{}", c_type_suffix(*kind));
                (failed, fail, reported, file, line)
            }
            CCheck::NegOverflow {
                kind,
                expr,
                file,
                line,
            } => {
                let reported = self.operands(*kind, &[expr])?;
                let zero = Val::new(reported[0].1.ty, "0");
                let (_, failed) = self.with_overflow("sub", *kind, &zero, &reported[0].1);
                let fail = format!("denim_rt_fail_neg_{}", c_type_suffix(*kind));
                (failed, fail, reported, file, line)
            }
            CCheck::DivZero {
                kind,
                divisor,
                is_rem,
                file,
                line,
            } => {
                let value = self.operands(*kind, &[divisor])?;
                let failed = self.equals(&value[0].1, "0");
                let op = if *is_rem { "rem" } else { "div" };
                let fail = format!("denim_rt_fail_{op}_zero_{}", c_type_suffix(*kind));
                (failed, fail, Vec::new(), file, line)
            }
            CCheck::DivOverflow {
                kind,
                lhs,
                rhs,
                file,
                line,
            } => {
                let reported = self.operands(*kind, &[lhs, rhs])?;
                let min = -(1_i128 << (int_bits(*kind) - 1));
                let min = self.equals(&reported[0].1, &min.to_string());
                let minus = self.equals(&reported[1].1, "-1");
                let failed = self.and(&min, &minus);
                let fail = format!("denim_rt_fail_div_overflow_{}", c_type_suffix(*kind));
                (failed, fail, reported, file, line)
            }
            CCheck::ShiftRange { .. } | CCheck::ShlOverflow { .. } | CCheck::ConvRange { .. } => {
                return self.shift_or_conversion_check(check, check_id);
            }
            CCheck::Bounds { .. }
            | CCheck::SliceBounds { .. }
            | CCheck::Assert { .. }
            | CCheck::BorrowDistinct { .. } => return self.range_check(check, check_id),
        };
        self.report(&failed, &fail, reported, file, *line, check_id)
    }

    fn shift_or_conversion_check(&mut self, check: &CCheck, check_id: u32) -> Result<(), String> {
        let wide = CType::Int(IntKind::I64);
        match check {
            CCheck::ShiftRange {
                kind,
                shift,
                shift_unsigned64,
                file,
                line,
            } => {
                let count = self.shift_count(shift, *shift_unsigned64)?;
                let text = format!("icmp uge i64 {}, {}", count.name, int_bits(*kind));
                let failed = self.instruction(IrTy::I1, &text);
                let fail = format!("denim_rt_fail_shift_range_{}", c_type_suffix(*kind));
                self.report(&failed, &fail, vec![(wide, count)], file, *line, check_id)
            }
            CCheck::ShlOverflow {
                kind,
                lhs,
                rhs,
                rhs_unsigned64,
                file,
                line,
            } => {
                let mut reported = self.operands(*kind, &[lhs])?;
                let count = self.shift_count(rhs, *rhs_unsigned64)?;
                let failed = self.shl_overflows(*kind, reported[0].1.clone(), &count);
                reported.push((wide, count));
                let fail = format!("denim_rt_fail_shl_overflow_{}", c_type_suffix(*kind));
                self.report(&failed, &fail, reported, file, *line, check_id)
            }
            CCheck::ConvRange {
                expr,
                from,
                to,
                file,
                line,
            } => {
                // A `c_char` is reported as the byte it is read as.
                let byte = if *from == IntKind::CChar {
                    IntKind::U8
                } else {
                    *from
                };
                let reported = self.operands(byte, &[expr])?;
                let failed = self.outside_range(reported[0].1.clone(), byte, *to);
                let fail = format!(
                    "denim_rt_fail_conv_{}_{}",
                    c_type_suffix(*from),
                    c_type_suffix(*to)
                );
                self.report(&failed, &fail, reported, file, *line, check_id)
            }
            _ => Err("a check".to_string()),
        }
    }

    fn range_check(&mut self, check: &CCheck, check_id: u32) -> Result<(), String> {
        match check {
            CCheck::Bounds {
                index,
                len,
                file,
                line,
            } => {
                let reported = self.operands(IntKind::Int, &[index, len])?;
                // As unsigned, a negative index is past every length.
                let failed = self.compare_ints("uge", &reported[0].1, &reported[1].1);
                self.report(
                    &failed,
                    "denim_rt_fail_bounds",
                    reported,
                    file,
                    *line,
                    check_id,
                )
            }
            CCheck::SliceBounds {
                start,
                end,
                len,
                inclusive,
                file,
                line,
            } => {
                let mut reported = self.operands(IntKind::Int, &[start, end, len])?;
                let (start, end, len) = (&reported[0].1, &reported[1].1, &reported[2].1);
                let negative = self.compare_ints("slt", start, &Val::new(IrTy::I64, "0"));
                let backwards = self.compare_ints("slt", end, start);
                let past = if *inclusive { "sge" } else { "sgt" };
                let past = self.compare_ints(past, end, len);
                let failed = self.or(&negative, &backwards);
                let failed = self.or(&failed, &past);
                let flag = Val::new(IrTy::I1, inclusive.to_string());
                reported.push((CType::Bool, flag));
                self.report(
                    &failed,
                    "denim_rt_fail_slice",
                    reported,
                    file,
                    *line,
                    check_id,
                )
            }
            CCheck::Assert { cond, file, line } => {
                let holds = self.condition(cond)?;
                let failed = self.not(&holds);
                self.report(
                    &failed,
                    "denim_rt_fail_assert",
                    Vec::new(),
                    file,
                    *line,
                    check_id,
                )
            }
            CCheck::BorrowDistinct {
                a_lo,
                a_hi,
                a_incl,
                b_lo,
                b_hi,
                b_incl,
                file,
                line,
            } => {
                let ends = self.operands(IntKind::Int, &[a_lo, a_hi, b_lo, b_hi])?;
                let [a_lo, a_hi, b_lo, b_hi] = [0, 1, 2, 3].map(|i| ends[i].1.clone());
                let failed = self.overlap((&a_lo, &a_hi, *a_incl), (&b_lo, &b_hi, *b_incl));
                let flag = |f: bool| (CType::Bool, Val::new(IrTy::I1, f.to_string()));
                let mut reported = ends;
                reported.insert(2, flag(*a_incl));
                reported.push(flag(*b_incl));
                let fail = "denim_rt_fail_borrow_distinct";
                self.report(&failed, fail, reported, file, *line, check_id)
            }
            _ => Err("a check".to_string()),
        }
    }

    /// Whether two ranges, each `(low, high, inclusive)`, share an element.
    fn overlap(&mut self, a: (&Val, &Val, bool), b: (&Val, &Val, bool)) -> Val {
        // `x` ends before `y` starts; with `y` = `x`, `x` is empty.
        let mut before = |x: (&Val, &Val, bool), y_lo: &Val| {
            let pred = if x.2 { "slt" } else { "sle" };
            self.compare_ints(pred, x.1, y_lo)
        };
        let a_empty = before(a, a.0);
        let b_empty = before(b, b.0);
        let a_first = before(a, b.0);
        let b_first = before(b, a.0);
        let apart = self.or(&a_empty, &b_empty);
        let apart = self.or(&apart, &a_first);
        let apart = self.or(&apart, &b_first);
        self.not(&apart)
    }

    /// The values a check looks at, converted as C converts the arguments of its helper.
    fn operands(&mut self, kind: IntKind, exprs: &[&CExpr]) -> Result<Reported, String> {
        let ty = CType::Int(kind);
        let mut values = Vec::with_capacity(exprs.len() + 2);
        for expr in exprs {
            values.push((ty.clone(), self.value_as(expr, &ty)?));
        }
        Ok(values)
    }

    /// The count as the 64-bit number the check reports. One too large for that is reported
    /// as 64, which is out of range all the same.
    fn shift_count(&mut self, expr: &CExpr, unsigned64: bool) -> Result<Val, String> {
        let value = self.value(expr)?;
        if !unsigned64 {
            return Ok(self.convert(value, &expr.ty, &CType::Int(IntKind::I64)));
        }
        let large = self.instruction(IrTy::I1, &format!("icmp ugt {}, 64", value.typed()));
        let pick = format!("select i1 {}, i64 64, {}", large.name, value.typed());
        Ok(self.instruction(IrTy::I64, &pick))
    }

    /// Whether `a << count` loses bits of a `kind`, for a count already checked to be below
    /// its width: the shift is done in 128 bits and compared with the range.
    fn shl_overflows(&mut self, kind: IntKind, a: Val, count: &Val) -> Val {
        let bits = int_bits(kind);
        let (ext, low, high) = if int_signed(kind) {
            let top = 1_i128 << (bits - 1);
            ("sext", -top, top - 1)
        } else {
            ("zext", 0, (1_i128 << bits) - 1)
        };
        let a = self.instruction(IrTy::I64, &format!("{ext} {} to i128", a.typed()));
        let by = self.instruction(IrTy::I64, &format!("zext i64 {} to i128", count.name));
        let shifted = self.instruction(IrTy::I64, &format!("shl i128 {}, {}", a.name, by.name));
        let below = format!("icmp slt i128 {}, {low}", shifted.name);
        let below = self.instruction(IrTy::I1, &below);
        let above = format!("icmp sgt i128 {}, {high}", shifted.name);
        let above = self.instruction(IrTy::I1, &above);
        self.or(&below, &above)
    }

    fn equals(&mut self, a: &Val, constant: &str) -> Val {
        self.instruction(IrTy::I1, &format!("icmp eq {}, {constant}", a.typed()))
    }

    fn compare_ints(&mut self, pred: &str, a: &Val, b: &Val) -> Val {
        let text = format!("icmp {pred} {}, {}", a.typed(), b.name);
        self.instruction(IrTy::I1, &text)
    }

    fn and(&mut self, a: &Val, b: &Val) -> Val {
        self.instruction(IrTy::I1, &format!("and i1 {}, {}", a.name, b.name))
    }

    fn or(&mut self, a: &Val, b: &Val) -> Val {
        self.instruction(IrTy::I1, &format!("or i1 {}, {}", a.name, b.name))
    }

    fn not(&mut self, a: &Val) -> Val {
        self.instruction(IrTy::I1, &format!("xor i1 {}, true", a.name))
    }
}
