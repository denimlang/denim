//! Pretty-printing for C11 types, typedefs, globals, prototypes, and function headers.

use std::fmt::Write as _;

use denim_sema::{FloatKind, IntKind};

use crate::c_ast::{CFn, CFnProto, CGlobal, CTree, CType, CTypedef, CTypedefKind};

use super::expr::print_init;
use super::stmt::{ColdTrapSink, print_stmt};

pub(crate) fn c_int_type(k: IntKind) -> &'static str {
    match k {
        IntKind::Int => "intptr_t",
        IntKind::I32 => "int32_t",
        IntKind::I8 => "int8_t",
        IntKind::I16 => "int16_t",
        IntKind::I64 => "int64_t",
        IntKind::U8 | IntKind::W8 => "uint8_t",
        IntKind::U16 | IntKind::W16 => "uint16_t",
        IntKind::U32 | IntKind::W32 => "uint32_t",
        IntKind::U64 | IntKind::W64 => "uint64_t",
        IntKind::CChar => "char",
        IntKind::CLong => "long",
        IntKind::CULong => "unsigned long",
        IntKind::CSize => "size_t",
        IntKind::CSSize => "ptrdiff_t",
    }
}

pub(super) fn c_unsigned_for(k: IntKind) -> &'static str {
    if k == IntKind::Int {
        return "uintptr_t";
    }
    if k.is_c_type() {
        return c_int_type(k);
    }
    match k.bit_width() {
        8 => "uint8_t",
        16 => "uint16_t",
        32 => "uint32_t",
        _ => "uint64_t",
    }
}

pub(crate) fn c_type_suffix(k: IntKind) -> &'static str {
    match k {
        IntKind::Int => "int",
        IntKind::I8 => "i8",
        IntKind::I16 => "i16",
        IntKind::I32 => "i32",
        IntKind::I64 => "i64",
        IntKind::U8 => "u8",
        IntKind::U16 => "u16",
        IntKind::U32 => "u32",
        IntKind::U64 => "u64",
        IntKind::W8 => "w8",
        IntKind::W16 => "w16",
        IntKind::W32 => "w32",
        IntKind::W64 => "w64",
        IntKind::CChar | IntKind::CLong | IntKind::CULong | IntKind::CSize | IntKind::CSSize => {
            k.name()
        }
    }
}

pub(super) fn print_type(out: &mut String, tree: &CTree, ty: &CType) {
    match ty {
        CType::Void => out.push_str("void"),
        CType::CInt => out.push_str("int"),
        CType::Bool => out.push_str("bool"),
        CType::Int(k) => out.push_str(c_int_type(*k)),
        CType::Float(FloatKind::F32) => out.push_str("float"),
        CType::Float(FloatKind::F64) => out.push_str("double"),
        CType::Size => out.push_str("size_t"),
        CType::UIntPtr => out.push_str("uintptr_t"),
        CType::ConstCharPtr => out.push_str("const char *"),
        CType::CharPtrPtr => out.push_str("char **"),
        CType::VoidPtr => out.push_str("void *"),
        CType::DropFnPtr => out.push_str("void (*)(void *)"),
        CType::Named(name) => out.push_str(name),
        CType::Unnamed(_) | CType::Array { .. } | CType::FnPtr { .. } => {
            unreachable!("only the type of an expression, never written in C: {ty:?}")
        }
        CType::Ptr(inner) => {
            print_type(out, tree, &tree[*inner]);
            if !ends_with_ptr(&tree[*inner]) {
                out.push(' ');
            }
            out.push('*');
        }
        CType::ConstPtr(inner) => {
            if ends_with_ptr(&tree[*inner]) {
                print_type(out, tree, &tree[*inner]);
                out.push_str(" const *");
            } else {
                out.push_str("const ");
                print_type(out, tree, &tree[*inner]);
                out.push_str(" *");
            }
        }
    }
}

pub(super) fn ends_with_ptr(ty: &CType) -> bool {
    matches!(
        ty,
        CType::ConstCharPtr
            | CType::CharPtrPtr
            | CType::VoidPtr
            | CType::Ptr(_)
            | CType::ConstPtr(_)
    )
}

pub(super) fn print_decl(out: &mut String, tree: &CTree, name: &str, ty: &CType) {
    if matches!(ty, CType::DropFnPtr) {
        let _ = write!(out, "void (*{name})(void *)");
        return;
    }
    print_type(out, tree, ty);
    if !ends_with_ptr(ty) {
        out.push(' ');
    }
    out.push_str(name);
}

pub(super) fn print_zero_init(out: &mut String, ty: &CType) {
    match ty {
        CType::Bool => out.push_str("false"),
        CType::Int(_) | CType::CInt | CType::Void | CType::Size | CType::UIntPtr => out.push('0'),
        CType::Float(FloatKind::F32) => out.push_str("0x0p+0f"),
        CType::Float(FloatKind::F64) => out.push_str("0x0p+0"),
        CType::ConstCharPtr
        | CType::CharPtrPtr
        | CType::VoidPtr
        | CType::DropFnPtr
        | CType::Ptr(_)
        | CType::ConstPtr(_) => {
            out.push_str("NULL");
        }
        CType::Named(_) | CType::Unnamed(_) | CType::Array { .. } | CType::FnPtr { .. } => {
            out.push_str("{0}");
        }
    }
}

fn print_struct_fields(out: &mut String, tree: &CTree, fields: &[(String, CType)]) {
    for (fname, fty) in fields {
        out.push_str("    ");
        print_decl(out, tree, fname, fty);
        out.push_str(";\n");
    }
}

fn print_tagged_body(
    out: &mut String,
    tree: &CTree,
    keyword: &str,
    variants: &[(String, Vec<(String, CType)>)],
) {
    if variants.is_empty() {
        return;
    }
    let _ = writeln!(out, "    {keyword} {{");
    for (vname, fields) in variants {
        out.push_str("        struct { ");
        for (fname, fty) in fields {
            print_decl(out, tree, fname, fty);
            out.push_str("; ");
        }
        let _ = writeln!(out, "}} {vname};");
    }
    out.push_str("    } data;\n");
}

pub(super) fn print_typedef(out: &mut String, tree: &CTree, td: &CTypedef) {
    match &td.kind {
        CTypedefKind::EmptyMarker => {
            let _ = writeln!(out, "typedef struct {{ uint8_t _unused; }} {};", td.name);
        }
        CTypedefKind::ForwardEmptyMarker => {
            let _ = writeln!(out, "struct {} {{ uint8_t _unused; }};", td.name);
        }
        CTypedefKind::FixedArray { elem, len } => {
            if *len == 0 {
                let _ = writeln!(out, "typedef struct {{ uint8_t _empty; }} {};", td.name);
            } else {
                out.push_str("typedef struct { ");
                print_type(out, tree, elem);
                if !ends_with_ptr(elem) {
                    out.push(' ');
                }
                let _ = writeln!(out, "data[{len}]; }} {};", td.name);
            }
        }
        CTypedefKind::View { elem } => {
            out.push_str("typedef struct { ");
            print_type(out, tree, elem);
            if !ends_with_ptr(elem) {
                out.push(' ');
            }
            let _ = writeln!(out, "*data; intptr_t len; }} {};", td.name);
        }
        CTypedefKind::List { elem } => {
            out.push_str("typedef struct { ");
            print_type(out, tree, elem);
            if !ends_with_ptr(elem) {
                out.push(' ');
            }
            let _ = writeln!(
                out,
                "*data; intptr_t len; intptr_t cap; void *alloc; }} {};",
                td.name
            );
        }
        CTypedefKind::FnStruct { params, ret } => {
            out.push_str("typedef struct { ");
            print_type(out, tree, ret);
            if !ends_with_ptr(ret) {
                out.push(' ');
            }
            out.push_str("(*fn)(void *");
            for pty in params {
                out.push_str(", ");
                print_type(out, tree, pty);
            }
            let _ = writeln!(
                out,
                "); void *env; void (*drop)(void *); bool (*clone)(void *, void *, void **); }} {};",
                td.name
            );
        }
        CTypedefKind::Struct(fields) => {
            out.push_str("typedef struct {\n");
            print_struct_fields(out, tree, fields);
            let _ = writeln!(out, "}} {};", td.name);
        }
        CTypedefKind::ForwardStruct(fields) => {
            let _ = writeln!(out, "struct {} {{", td.name);
            print_struct_fields(out, tree, fields);
            out.push_str("};\n");
        }
        CTypedefKind::TaggedUnion { tag_kind, variants } => {
            let _ = writeln!(out, "typedef struct {{\n    {} tag;", c_int_type(*tag_kind));
            print_tagged_body(out, tree, "union", variants);
            let _ = writeln!(out, "}} {};", td.name);
        }
        CTypedefKind::TaggedStruct { tag_kind, variants } => {
            let _ = writeln!(out, "typedef struct {{\n    {} tag;", c_int_type(*tag_kind));
            print_tagged_body(out, tree, "struct", variants);
            let _ = writeln!(out, "}} {};", td.name);
        }
        CTypedefKind::ForwardTaggedUnion { tag_kind, variants } => {
            let _ = writeln!(
                out,
                "struct {} {{\n    {} tag;",
                td.name,
                c_int_type(*tag_kind)
            );
            print_tagged_body(out, tree, "union", variants);
            out.push_str("};\n");
        }
    }
}

pub(super) fn print_global(out: &mut String, tree: &CTree, g: &CGlobal) {
    if matches!(g.ty, CType::ConstCharPtr) {
        out.push_str("static const char *const ");
        out.push_str(&g.name);
    } else {
        out.push_str("static const ");
        print_decl(out, tree, &g.name, &g.ty);
    }
    out.push_str(" = ");
    print_init(out, tree, &g.init);
    out.push_str(";\n");
}

pub(super) fn print_proto(out: &mut String, tree: &CTree, p: &CFnProto) {
    if p.is_static {
        out.push_str("static ");
    }
    if p.is_inline {
        out.push_str("inline ");
    }
    print_type(out, tree, &p.ret);
    if !ends_with_ptr(&p.ret) {
        out.push(' ');
    }
    out.push_str(&p.name);
    out.push('(');
    if p.params.is_empty() {
        out.push_str("void");
    } else {
        for (i, (pname, pty)) in p.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            print_decl(out, tree, pname, pty);
        }
    }
    out.push(')');
}

pub(super) fn print_fn(out: &mut String, tree: &CTree, func: &CFn, traps: &mut ColdTrapSink) {
    print_proto(
        out,
        tree,
        &CFnProto {
            is_static: func.is_static,
            is_inline: func.is_inline,
            name: func.name.clone(),
            params: func.params.clone(),
            ret: func.ret.clone(),
        },
    );
    out.push_str(" {\n");

    for unused in &func.unused_params {
        let _ = writeln!(out, "    (void){unused};");
    }
    for (lname, lty) in &func.locals {
        out.push_str("    ");
        print_decl(out, tree, lname, lty);
        out.push_str(" = ");
        print_zero_init(out, lty);
        out.push_str(";\n");
    }
    for stmt in &func.body {
        print_stmt(out, tree, stmt, 4, traps);
    }

    out.push_str("}\n");
}
