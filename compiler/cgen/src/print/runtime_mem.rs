//! Which parts of `runtime/alloc.h` and `runtime/mem.h` a program needs, for `std.mem`.

use crate::c_ast::{CFile, StdRuntimeHelper};

use super::runtime::{ALLOC_H, MEM_H, push_parts};

/// Returns whether this C file needs the allocator header/dispatch helpers (`denim_rt_a_*`).
pub(super) fn needs_alloc_runtime(file: &CFile) -> bool {
    file.needs_alloc_fn
        || file.needs_realloc_fn
        || file.needs_free_fn
        || file.needs_cap_context
        || file.std_helpers.contains(&StdRuntimeHelper::AllocCurrent)
        || file.std_helpers.contains(&StdRuntimeHelper::AllocThrough)
}

/// Prints `denim_rt_alloc_hdr` and `denim_rt_alloc_vtable` forward declarations before cap structs.
pub(super) fn print_alloc_core_decls(out: &mut String, file: &CFile) {
    let alloc = needs_alloc_runtime(file);
    let cap = file.needs_cap_context;
    push_parts(
        out,
        ALLOC_H,
        &[
            ("STATIC_STR_HDR_ONLY", !alloc && file.needs_static_str_alloc),
            ("ALLOC_CORE", alloc),
            ("STATIC_STR", alloc && file.needs_static_str_alloc),
            ("A_ALLOC", alloc && (file.needs_alloc_fn || cap)),
            ("A_REALLOC", alloc && file.needs_realloc_fn),
            ("A_FREE", alloc && (file.needs_free_fn || cap)),
        ],
    );
}

/// Prints `denim_rt_cur_alloc` and on-demand `std.mem` allocator implementations after `denim_rt_ctx`.
pub(super) fn print_mem_helpers(out: &mut String, file: &CFile) {
    if !needs_alloc_runtime(file) {
        return;
    }
    let has = |h| file.std_helpers.contains(&h);
    let needs_cur = file.needs_cap_context
        || file.needs_alloc_fn
        || file.needs_realloc_fn
        || file.needs_fmt_str
        || has(StdRuntimeHelper::CurAlloc)
        || has(StdRuntimeHelper::StrClone);
    let hdr_ty = file.alloc_hdr_c_name.as_deref();
    let from = has(StdRuntimeHelper::AllocFrom);
    let mut parts = String::new();
    push_parts(
        &mut parts,
        MEM_H,
        &[
            ("CUR_ALLOC_CTX", needs_cur && file.needs_cap_context),
            ("CUR_ALLOC_HEAP", needs_cur && !file.needs_cap_context),
            ("MEM_HEAP", has(StdRuntimeHelper::MemHeap)),
            ("ALLOC_NONE", has(StdRuntimeHelper::AllocNone)),
            ("ALLOC_FROM_NOTHING", from && hdr_ty.is_none()),
            ("ALLOC_FROM", from && hdr_ty.is_some()),
            ("ALLOC_THROUGH", has(StdRuntimeHelper::AllocThrough)),
            ("ALLOC_CURRENT", has(StdRuntimeHelper::AllocCurrent)),
            ("STR_DROP", has(StdRuntimeHelper::StrDrop)),
            ("STR_CLONE", has(StdRuntimeHelper::StrClone)),
        ],
    );
    // The header writes the program's own allocator header type under this name.
    if let Some(hdr_ty) = hdr_ty {
        parts = parts.replace("denim_rt_user_alloc_header", hdr_ty);
    }
    out.push_str(&parts);
}
