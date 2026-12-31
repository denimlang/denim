//! Which parts of `runtime/fmt.h` a program needs, for `{expr}` and `{expr=}`.

use crate::c_ast::{CFile, StdRuntimeHelper};

use super::runtime::{FMT_H, push_parts};

/// Emits `denim_rt_fmt_writer` and on-demand formatting helpers after `std` runtime.
pub(super) fn print_fmt_runtime(out: &mut String, file: &CFile) {
    if !file.needs_fmt_writer {
        return;
    }
    let has = |h| file.std_helpers.contains(&h);
    let fd = has(StdRuntimeHelper::FmtStdout) || has(StdRuntimeHelper::FmtStderr);
    let fixed = has(StdRuntimeHelper::FmtFixed);
    let cb = file.needs_fmt_cb;
    let int_spec = has(StdRuntimeHelper::FmtI64Spec) || has(StdRuntimeHelper::FmtU64Spec);
    let float_buf = has(StdRuntimeHelper::FmtFloatBuf);
    push_parts(
        out,
        FMT_H,
        &[
            ("IO_BUF", fd || fixed || cb),
            ("CB_TYPE", cb),
            ("WRITER", true),
            ("FMT_CB", cb),
            ("FD_FMT", fd),
            (
                "SIM_STREAM",
                has(StdRuntimeHelper::SimDiskFs) && has(StdRuntimeHelper::FsOpen),
            ),
            ("STDOUT", has(StdRuntimeHelper::FmtStdout)),
            ("STDERR_WRITER", has(StdRuntimeHelper::FmtStderr)),
            ("MEASURE", has(StdRuntimeHelper::FmtMeasure)),
            ("FIXED_FMT", fixed),
            ("PADDED", has(StdRuntimeHelper::FmtPadded)),
            ("WRITE_BYTES", true),
            ("FMT_STR", file.needs_fmt_str),
            ("OOM_TRAPS", file.needs_trap),
            ("WRITE_BYTE", has(StdRuntimeHelper::FmtWriteByte)),
            (
                "CSTR",
                has(StdRuntimeHelper::FmtCstr) || has(StdRuntimeHelper::FmtBool),
            ),
            ("STR", has(StdRuntimeHelper::FmtStr)),
            ("QUOTED", has(StdRuntimeHelper::FmtQuoted)),
            ("I64", has(StdRuntimeHelper::FmtI64)),
            ("U64", has(StdRuntimeHelper::FmtU64)),
            ("BOOL", has(StdRuntimeHelper::FmtBool)),
            ("NL_INDENT", has(StdRuntimeHelper::FmtNlIndent)),
            (
                "PAD_SPACES",
                has(StdRuntimeHelper::FmtPadded) || int_spec || float_buf,
            ),
        ],
    );
    print_fmt_padded(out, file, int_spec, float_buf);
}

/// The helpers for a width or precision, which come after the plain ones.
fn print_fmt_padded(out: &mut String, file: &CFile, int_spec: bool, float_buf: bool) {
    let has = |h| file.std_helpers.contains(&h);
    let padded = has(StdRuntimeHelper::FmtPadded) || int_spec || float_buf;
    let str_padded = has(StdRuntimeHelper::FmtStrPadded);
    let bool_padded = has(StdRuntimeHelper::FmtBoolPadded);
    push_parts(
        out,
        FMT_H,
        &[
            ("PADDED_EMIT", padded && (str_padded || bool_padded)),
            ("STR_PADDED", padded && str_padded),
            ("BOOL_PADDED", padded && bool_padded),
            ("PAD_ZEROS", int_spec || float_buf),
            ("INT_SPEC", int_spec),
            ("I64_SPEC", has(StdRuntimeHelper::FmtI64Spec)),
            ("U64_SPEC", has(StdRuntimeHelper::FmtU64Spec)),
            ("FLOAT_BUF", float_buf),
            ("F64", float_buf && has(StdRuntimeHelper::FloatPrintF64)),
            ("F32", float_buf && has(StdRuntimeHelper::FloatPrintF32)),
            (
                "F64_FIXED",
                float_buf && has(StdRuntimeHelper::FloatPrintFixed),
            ),
            ("STR_INIT_FINISH", file.needs_fmt_str),
        ],
    );
}
