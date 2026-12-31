//! Which parts of `runtime/float.h`, `ryu.h` and `wuffs.h` a program needs.

use crate::c_ast::{CFile, StdRuntimeHelper};

use super::runtime::{FLOAT_H, RYU_H, WUFFS_H, push_parts};

pub(super) fn print_float_runtime(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    let ops = has(StdRuntimeHelper::FloatOps);
    let ryu_f64 = has(StdRuntimeHelper::FloatPrintF64);
    let ryu_f32 = has(StdRuntimeHelper::FloatPrintF32);
    let fixed = has(StdRuntimeHelper::FloatPrintFixed);
    let parse = has(StdRuntimeHelper::FloatParseF64);
    let hpd = fixed || parse;
    push_parts(
        out,
        FLOAT_H,
        &[
            ("FLOAT_BITS", ops || ryu_f64 || ryu_f32 || hpd),
            ("FLOAT_MATH", ops),
            ("UMUL128", ryu_f64 || parse),
        ],
    );
    push_parts(
        out,
        RYU_H,
        &[
            ("RYU_COMMON", ryu_f64 || ryu_f32),
            ("RYU_D2S", ryu_f64),
            ("RYU_F2S", ryu_f32),
        ],
    );
    push_parts(
        out,
        WUFFS_H,
        &[("HPD", hpd), ("HPD_FIXED", fixed), ("HPD_PARSE", parse)],
    );
}
