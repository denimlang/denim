//! What a function of `std.fs` needs and allocates. Its calls into C cannot say: a `caps`
//! line has no way to tell reading a file from writing one.

use crate::hir::HirFn;
use crate::std_lib::StdPkg;

use super::authority::InferredCaps;

/// One function of `std.fs` that reaches the system itself; the others get theirs by calling
/// these.
pub(super) struct FsFn {
    reads: bool,
    writes: bool,
    /// What `with Alloc = mem.none` says it allocates.
    pub(super) allocation: Option<&'static str>,
}

impl FsFn {
    pub(super) fn caps(&self) -> InferredCaps {
        InferredCaps {
            fs_read: self.reads,
            fs_write: self.writes,
            ..InferredCaps::default()
        }
    }
}

const fn read(allocation: Option<&'static str>) -> FsFn {
    FsFn {
        reads: true,
        writes: false,
        allocation,
    }
}

const fn write(allocation: &'static str) -> FsFn {
    FsFn {
        reads: false,
        writes: true,
        allocation: Some(allocation),
    }
}

/// A folder that is already open needs no capability.
const fn open_dir(allocation: &'static str) -> FsFn {
    FsFn {
        reads: false,
        writes: false,
        allocation: Some(allocation),
    }
}

/// The entry for `f`, when it is one of the `std.fs` functions listed here.
pub(super) fn std_fs_fn(f: &HirFn) -> Option<FsFn> {
    if f.pkg.as_deref() != Some(StdPkg::Fs.c_prefix()) {
        return None;
    }
    // Methods: only those of `Dir` are public.
    if f.owner.is_some() {
        return match f.name.as_str() {
            "next" => Some(open_dir("`fs.Dir` iteration allocation")),
            "close" => Some(open_dir("`fs.Dir.close` allocation")),
            _ => None,
        };
    }
    Some(match f.name.as_str() {
        "exists" | "is_dir" => read(None),
        "stat" => read(Some("`fs.stat` allocation")),
        "read" => read(Some("`fs.read` allocation")),
        "open" => read(Some("`fs.open` allocation")),
        "dir" => read(Some("`fs.dir` allocation")),
        "read_link" => read(Some("`fs.read_link` allocation")),
        "real_path" => read(Some("`fs.real_path` allocation")),
        "temp_dir" => read(Some("`fs.temp_dir` allocation")),
        "write" => write("`fs.write` allocation"),
        "create" => write("`fs.create` allocation"),
        "open_append" => write("`fs.open_append` allocation"),
        "mkdir" => write("`fs.mkdir` allocation"),
        "remove" => write("`fs.remove` allocation"),
        "rename" => write("`fs.rename` allocation"),
        "link" => write("`fs.link` allocation"),
        "set_mode" => write("`fs.set_mode` allocation"),
        "set_len" => write("`fs.set_len` allocation"),
        "make_temp_dir" => write("`fs.make_temp_dir` allocation"),
        _ => return None,
    })
}
