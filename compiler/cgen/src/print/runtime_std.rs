//! Which parts of `runtime/cap.h` and `runtime/std.h` a program needs: capabilities, the
//! per-package context and `std.{io,os,fs,sim}`.

use crate::c_ast::{CFile, StdRuntimeHelper};

use super::runtime::{CAP_H, STD_H, push_parts};

/// Emits capability handle typedefs and the per-package context struct before user typedefs.
pub(super) fn print_cap_typedefs(out: &mut String, file: &CFile) {
    push_parts(out, CAP_H, &[("CAP_TYPEDEFS", file.needs_cap_context)]);
}

/// Emits vtables, OS capability defaults, context init/cleanup, and `std` C11 shims
/// right after `denim_rt_str` and user typedefs are declared.
pub(super) fn print_std_runtime(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    let cap = file.needs_cap_context;
    let fs_dir = has(StdRuntimeHelper::FsDir);
    let sim_fs = has(StdRuntimeHelper::SimDiskFs);
    let sim = sim_fs
        || has(StdRuntimeHelper::SimDiskNew)
        || has(StdRuntimeHelper::SimDiskAdd)
        || has(StdRuntimeHelper::SimDiskDrop);
    // `std.io` reads and writes real streams itself, so the stream calls serve simulated ones
    // alone. Without a simulated disk there is no such stream, and the call cannot be reached.
    let sim_stream = sim_fs && has(StdRuntimeHelper::FsOpen);
    let prints = has(StdRuntimeHelper::FmtStdout) || has(StdRuntimeHelper::FmtStderr);
    let exists = has(StdRuntimeHelper::FsExists);
    let is_dir = has(StdRuntimeHelper::FsIsDir);
    push_parts(
        out,
        STD_H,
        &[
            ("CAP_VTABLES", cap),
            ("FS_DIR_TYPE", cap && fs_dir),
            ("DIR_ENTRY_SORT", cap && fs_dir && sim_fs),
            ("CTX_INIT", cap),
            ("SIM_DISK", sim),
            ("SIM_DISK_RW", sim_fs || has(StdRuntimeHelper::SimDiskAdd)),
            ("SIM_DISK_NEW", has(StdRuntimeHelper::SimDiskNew)),
            ("SIM_DISK_ADD", has(StdRuntimeHelper::SimDiskAdd)),
            ("SIM_DISK_FS", sim_fs),
            ("SIM_DISK_DROP", has(StdRuntimeHelper::SimDiskDrop)),
            // `std.io` writes real streams itself, and needs no more than the signal ignored.
            (
                "IGNORE_SIGPIPE",
                prints || has(StdRuntimeHelper::StreamWrite),
            ),
            ("WRITE_ALL", prints),
            ("SIM_STREAM", sim_stream),
            (
                "SIM_STAT",
                exists || is_dir || has(StdRuntimeHelper::FsStat),
            ),
            ("STREAM_WRITE", has(StdRuntimeHelper::StreamWrite)),
            ("STREAM_READ", has(StdRuntimeHelper::StreamRead)),
            (
                "STREAM_CLOSE_ANY",
                has(StdRuntimeHelper::StreamClose) || has(StdRuntimeHelper::StreamDrop),
            ),
            ("STREAM_DROP", has(StdRuntimeHelper::StreamDrop)),
            ("ARGV", file.needs_argv),
            ("OS_EXIT", has(StdRuntimeHelper::OsExit)),
            ("FS_EXISTS", exists),
            ("FS_IS_DIR", is_dir),
            ("FS_STAT", has(StdRuntimeHelper::FsStat)),
            ("FS_READ", has(StdRuntimeHelper::FsRead)),
            ("FS_WRITE", has(StdRuntimeHelper::FsWrite)),
            ("FS_OPEN", has(StdRuntimeHelper::FsOpen)),
            ("FS_DIR", fs_dir),
            ("FS_LINK", has(StdRuntimeHelper::FsLink)),
            ("FS_READ_LINK", has(StdRuntimeHelper::FsReadLink)),
            ("FS_SET_MODE", has(StdRuntimeHelper::FsSetMode)),
            ("FS_SET_LEN", has(StdRuntimeHelper::FsSetLen)),
            ("FS_TEMP_DIR", has(StdRuntimeHelper::FsTempDir)),
        ],
    );
}
