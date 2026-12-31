//! What the runtime headers declare that the emitter's types depend on: the members of the
//! structs it reaches into and what the functions it calls return. It repeats `runtime/*.h`.

use denim_sema::IntKind;

use crate::c_ast::{CTree, CType, child};

fn declare_runtime_functions(tree: &mut CTree) {
    let cap_alloc = || CType::Named("denim_rt_cap_Alloc".to_string());
    let byte_ptr = CType::Ptr(child(CType::Int(IntKind::U8), tree));
    for (name, ret) in [
        ("denim_rt_alloc_current", cap_alloc()),
        ("denim_rt_alloc_from", cap_alloc()),
        ("denim_rt_alloc_none", cap_alloc()),
        ("denim_rt_alloc_through", byte_ptr),
        ("denim_rt_cur_alloc", CType::VoidPtr),
        ("denim_rt_fmt_str", CType::Void),
        ("denim_rt_fmt_write_byte", CType::Void),
        ("denim_rt_fmt_write_bytes", CType::Void),
        ("denim_rt_fs_exists_raw", CType::Bool),
        ("denim_rt_fs_is_dir_raw", CType::Bool),
        (
            "denim_rt_fs_temp_dir_raw",
            CType::Named("denim_rt_str".to_string()),
        ),
        (
            "denim_rt_fmt_writer_stderr",
            CType::Named("denim_rt_fmt_writer".to_string()),
        ),
        (
            "denim_rt_fmt_writer_stdout",
            CType::Named("denim_rt_fmt_writer".to_string()),
        ),
        ("denim_rt_fmt_i64_spec", CType::Void),
        ("denim_rt_fmt_u64_spec", CType::Void),
        ("denim_rt_fmt_f32", CType::Void),
        ("denim_rt_fmt_f64", CType::Void),
        ("denim_rt_stream_write_raw", CType::CInt),
        ("denim_rt_stream_read_raw", CType::CInt),
        ("denim_rt_stream_close_raw", CType::CInt),
        ("denim_rt_fs_read_link_raw", CType::CInt),
        ("denim_rt_mem_heap", cap_alloc()),
        ("denim_rt_os_exit", CType::Void),
        ("denim_rt_sim_disk_add", CType::Int(IntKind::Int)),
        (
            "denim_rt_sim_disk_fs",
            CType::Named("denim_rt_cap_Fs".to_string()),
        ),
        ("denim_rt_sim_disk_new", CType::Int(IntKind::Int)),
    ] {
        tree.declare_return(name, ret);
    }
}

pub(super) fn declare_runtime(tree: &mut CTree) {
    declare_runtime_functions(tree);
    let cap = |name: &str| CType::Named(format!("denim_rt_cap_{name}"));
    for (field, name) in [
        ("fs", "Fs"),
        ("net", "Net"),
        ("proc", "Proc"),
        ("vars", "Vars"),
        ("clock", "Clock"),
        ("random", "Random"),
        ("alloc", "Alloc"),
    ] {
        tree.declare_member("denim_rt_context", field, cap(name));
        let vtable = if name == "Alloc" {
            "denim_rt_alloc_vtable".to_string()
        } else {
            format!("denim_rt_{field}_vtable")
        };
        let vtable = CType::ConstPtr(child(CType::Named(vtable), tree));
        tree.declare_member(&format!("denim_rt_cap_{name}"), "ctx", CType::VoidPtr);
        tree.declare_member(&format!("denim_rt_cap_{name}"), "vt", vtable);
        let vtable = if name == "Alloc" {
            "denim_rt_alloc_vtable".to_string()
        } else {
            format!("denim_rt_{field}_vtable")
        };
        tree.declare_member(&vtable, "drop", CType::DropFnPtr);
    }
    let vtable = CType::Named("denim_rt_alloc_vtable".to_string());
    let vtable = CType::ConstPtr(child(vtable, tree));
    tree.declare_member("denim_rt_alloc_hdr", "vt", vtable);

    let io_buf = CType::Array {
        elem: child(CType::Int(IntKind::CChar), tree),
        len: 1024,
    };
    tree.declare_member("denim_rt_io_buf", "data", io_buf);

    let chars = CType::Ptr(child(CType::Int(IntKind::CChar), tree));
    for (name, ty) in [
        ("to_fd", CType::Bool),
        ("to_fixed", CType::Bool),
        ("is_print", CType::Bool),
        ("fd", CType::CInt),
        ("sim", CType::Int(IntKind::Int)),
        ("sbuf", chars.clone()),
        ("slen", CType::Size),
        ("scap", CType::Size),
        ("buf", chars),
        ("len", CType::Size),
        ("cap", CType::Size),
        ("alloc", CType::VoidPtr),
        ("err", CType::CInt),
        ("written", CType::Int(IntKind::Int)),
        ("col", CType::CInt),
        ("measure_only", CType::Bool),
        ("count_chars", CType::Bool),
        ("char_count", CType::Size),
        ("overflow", CType::Bool),
        ("fallible", CType::Bool),
        ("trap_file", CType::ConstCharPtr),
        ("trap_line", CType::Int(IntKind::I32)),
    ] {
        tree.declare_member("denim_rt_fmt_writer", name, ty);
    }

    tree.declare_member(
        "denim_rt_dir_entry",
        "name",
        CType::Named("denim_rt_str".to_string()),
    );
    tree.declare_member("denim_rt_dir_entry", "is_dir", CType::Bool);
}
