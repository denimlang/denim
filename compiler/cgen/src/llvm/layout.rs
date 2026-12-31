//! Where each member of a struct is, by the C rules. The IR addresses members by byte offset,
//! and the companion file asserts every offset used here, so clang checks them.

use std::collections::HashMap;
use std::fmt::Write as _;

use denim_sema::IntKind;

use crate::c_ast::{CFile, CType, CTypedef, CTypedefKind, StdRuntimeHelper};

use super::ty::scalar;

#[derive(Debug, Clone)]
pub(super) struct Field {
    pub(super) name: String,
    pub(super) offset: u64,
    pub(super) ty: CType,
}

#[derive(Debug, Clone)]
pub(super) struct Layout {
    pub(super) size: u64,
    pub(super) align: u64,
    pub(super) fields: Vec<Field>,
}

/// A variant of a tagged union and its members.
type Variants = [(String, Vec<(String, CType)>)];

pub(super) struct Layouts<'f> {
    file: &'f CFile,
    /// The typedefs of the file, by name.
    typedefs: HashMap<&'f str, &'f CTypedef>,
    known: HashMap<String, Layout>,
    /// The `_Static_assert`s for the layouts worked out so far, in that order.
    pub(super) asserts: String,
}

impl<'f> Layouts<'f> {
    pub(super) fn new(file: &'f CFile) -> Self {
        let typedefs = file
            .typedefs
            .iter()
            .chain(&file.rc_typedefs)
            .map(|td| (td.name.as_str(), td))
            .collect();
        Self {
            file,
            typedefs,
            known: HashMap::new(),
            asserts: String::new(),
        }
    }

    pub(super) fn size_align(&mut self, ty: &CType) -> Result<(u64, u64), String> {
        if let Some(ir) = scalar(ty) {
            return Ok((ir.bytes(), ir.bytes()));
        }
        if let CType::Array { elem, len } = ty {
            let elem = self.file.tree[*elem].clone();
            let (size, align) = self.size_align(&elem)?;
            return Ok((size * *len as u64, align));
        }
        let layout = self.layout(ty)?;
        Ok((layout.size, layout.align))
    }

    pub(super) fn field(&mut self, owner: &CType, name: &str) -> Result<Field, String> {
        let layout = self.layout(owner)?;
        layout
            .fields
            .iter()
            .find(|f| f.name == name)
            .cloned()
            .ok_or_else(|| format!("the member `{name}` of `{owner:?}`"))
    }

    pub(super) fn layout(&mut self, ty: &CType) -> Result<Layout, String> {
        let (CType::Named(name) | CType::Unnamed(name)) = ty else {
            return Err(format!("a struct layout for `{ty:?}`"));
        };
        if let Some(layout) = self.known.get(name) {
            return Ok(layout.clone());
        }
        if let Some(&td) = self.typedefs.get(name.as_str()) {
            let layout = self.of_typedef(td)?;
            self.assert_layout(name, &layout);
            self.known.insert(name.clone(), layout.clone());
            return Ok(layout);
        }
        let layout = self.of_runtime(name)?;
        self.known.insert(name.clone(), layout.clone());
        Ok(layout)
    }

    /// Members one after another, each at the next offset its alignment allows.
    fn of_struct(&mut self, members: &[(String, CType)]) -> Result<Layout, String> {
        let mut fields = Vec::with_capacity(members.len());
        let mut end = 0;
        let mut align = 1;
        for (name, ty) in members {
            let (size, member_align) = self.size_align(ty)?;
            let offset = u64::next_multiple_of(end, member_align);
            end = offset + size;
            align = align.max(member_align);
            fields.push(Field {
                name: name.clone(),
                offset,
                ty: ty.clone(),
            });
        }
        Ok(Layout {
            size: u64::next_multiple_of(end, align),
            align,
            fields,
        })
    }

    fn of_typedef(&mut self, td: &CTypedef) -> Result<Layout, String> {
        let int = CType::Int(IntKind::Int);
        let named = |members: &[(&str, CType)]| {
            members
                .iter()
                .map(|(n, t)| ((*n).to_string(), t.clone()))
                .collect::<Vec<_>>()
        };
        match &td.kind {
            CTypedefKind::Struct(members) | CTypedefKind::ForwardStruct(members) => {
                self.of_struct(members)
            }
            CTypedefKind::TaggedUnion { tag_kind, variants }
            | CTypedefKind::ForwardTaggedUnion { tag_kind, variants } => {
                self.of_tagged(&td.name, *tag_kind, variants, true)
            }
            CTypedefKind::TaggedStruct { tag_kind, variants } => {
                self.of_tagged(&td.name, *tag_kind, variants, false)
            }
            CTypedefKind::FixedArray { elem, len } => self.of_fixed_array(elem, *len),
            CTypedefKind::View { .. } => {
                let data = self.member_type(&td.name, "data")?;
                self.of_struct(&named(&[("data", data), ("len", int)]))
            }
            CTypedefKind::List { .. } => {
                let data = self.member_type(&td.name, "data")?;
                self.of_struct(&named(&[
                    ("data", data),
                    ("len", int.clone()),
                    ("cap", int),
                    ("alloc", CType::VoidPtr),
                ]))
            }
            CTypedefKind::FnStruct { .. } => self.of_struct(&named(&[
                ("fn", self.member_type(&td.name, "fn")?),
                ("env", CType::VoidPtr),
                ("drop", CType::DropFnPtr),
                ("clone", self.member_type(&td.name, "clone")?),
            ])),
            CTypedefKind::EmptyMarker | CTypedefKind::ForwardEmptyMarker => {
                self.of_struct(&named(&[("_unused", CType::Int(IntKind::U8))]))
            }
        }
    }

    /// The type the tree gives a member of a view, list or closure.
    fn member_type(&self, owner: &str, name: &str) -> Result<CType, String> {
        let base = crate::c_ast::CExpr::ident("", CType::Named(owner.to_string()));
        self.file
            .tree
            .member_type_of(&base.ty, name)
            .ok_or_else(|| format!("the member `{name}` of `{owner}`"))
    }

    fn of_fixed_array(&mut self, elem: &CType, len: usize) -> Result<Layout, String> {
        if len == 0 {
            return self.of_struct(&[("_empty".to_string(), CType::Int(IntKind::U8))]);
        }
        let (size, align) = self.size_align(elem)?;
        let data = Field {
            name: "data".to_string(),
            offset: 0,
            ty: CType::Array {
                elem: self
                    .file
                    .tree
                    .find_type(elem)
                    .ok_or_else(|| format!("an array of `{elem:?}`"))?,
                len,
            },
        };
        Ok(Layout {
            size: size * len as u64,
            align,
            fields: vec![data],
        })
    }

    /// `tag`, then `data`: one struct per variant, on top of each other (`is_union`) or in a
    /// row.
    fn of_tagged(
        &mut self,
        name: &str,
        tag_kind: IntKind,
        variants: &Variants,
        is_union: bool,
    ) -> Result<Layout, String> {
        let tag = ("tag".to_string(), CType::Int(tag_kind));
        if variants.is_empty() {
            return self.of_struct(&[tag]);
        }
        let data_name = format!("{name}.data");
        let mut data = Layout {
            size: 0,
            align: 1,
            fields: Vec::new(),
        };
        for (variant, members) in variants {
            let inner = self.of_struct(members)?;
            let offset = if is_union {
                0
            } else {
                u64::next_multiple_of(data.size, inner.align)
            };
            data.size = data.size.max(offset + inner.size);
            data.align = data.align.max(inner.align);
            let of_variant = format!("{data_name}.{variant}");
            data.fields.push(Field {
                name: variant.clone(),
                offset,
                ty: CType::Unnamed(of_variant.clone()),
            });
            self.known.insert(of_variant, inner);
        }
        data.size = u64::next_multiple_of(data.size, data.align);
        let data_ty = CType::Unnamed(data_name.clone());
        self.known.insert(data_name, data);
        self.of_struct(&[tag, ("data".to_string(), data_ty)])
    }

    /// The structs of `runtime/*.h` that the tree reaches into.
    fn of_runtime(&mut self, name: &str) -> Result<Layout, String> {
        let pointers = |names: &[&str]| {
            names
                .iter()
                .map(|n| ((*n).to_string(), CType::VoidPtr))
                .collect::<Vec<_>>()
        };
        let members = match name {
            "denim_rt_alloc_hdr" => pointers(&["vt"]),
            "denim_rt_alloc_vtable" => pointers(&["drop", "alloc", "realloc", "free"]),
            "denim_rt_context" => ["Fs", "Net", "Proc", "Vars", "Clock", "Random", "Alloc"]
                .iter()
                .map(|cap| {
                    let ty = CType::Named(format!("denim_rt_cap_{cap}"));
                    (cap.to_lowercase(), ty)
                })
                .collect(),
            "denim_rt_dir_entry" => vec![
                ("name".to_string(), CType::Named("denim_rt_str".to_string())),
                ("is_dir".to_string(), CType::Bool),
            ],
            "denim_rt_fmt_writer" => self.fmt_writer_members(),
            "denim_rt_io_buf" => return Ok(self.io_buf()),
            _ if name.starts_with("denim_rt_cap_") => pointers(&["ctx", "vt"]),
            // Only `drop`, their first member, is reached; the rest is the runtime's own.
            _ if name.starts_with("denim_rt_") && name.ends_with("_vtable") => {
                return self.of_struct(&pointers(&["drop"]));
            }
            _ => return Err(format!("the runtime type `{name}`")),
        };
        let layout = self.of_struct(&members)?;
        self.assert_layout(name, &layout);
        Ok(layout)
    }

    fn io_buf(&mut self) -> Layout {
        let _ = writeln!(
            self.asserts,
            "_Static_assert(sizeof(denim_rt_io_buf) == 1024, \"layout\");"
        );
        // No member is read through a register, so the array needs no type of its own.
        Layout {
            size: 1024,
            align: 1,
            fields: Vec::new(),
        }
    }

    /// The members of `denim_rt_fmt_writer` that `runtime/fmt.h` compiles in for this program.
    fn fmt_writer_members(&self) -> Vec<(String, CType)> {
        let file = self.file;
        let has = |h| file.std_helpers.contains(&h);
        let int = CType::Int(IntKind::Int);
        let mut members = vec![("to_fd", CType::Bool)];
        if has(StdRuntimeHelper::FmtFixed) {
            members.push(("to_fixed", CType::Bool));
        }
        if file.needs_fmt_cb {
            members.extend([("cb", CType::VoidPtr), ("cb_ctx", CType::VoidPtr)]);
        }
        members.extend([("is_print", CType::Bool), ("fd", CType::CInt)]);
        if has(StdRuntimeHelper::SimDiskFs) && has(StdRuntimeHelper::FsOpen) {
            members.push(("sim", int.clone()));
        }
        members.extend([
            ("sbuf", CType::VoidPtr),
            ("slen", CType::Size),
            ("scap", CType::Size),
            ("buf", CType::VoidPtr),
            ("len", CType::Size),
            ("cap", CType::Size),
            ("alloc", CType::VoidPtr),
            ("err", CType::CInt),
            ("written", int),
            ("col", CType::CInt),
            ("measure_only", CType::Bool),
        ]);
        if has(StdRuntimeHelper::FmtPadded) {
            members.extend([("count_chars", CType::Bool), ("char_count", CType::Size)]);
        }
        members.extend([
            ("overflow", CType::Bool),
            ("fallible", CType::Bool),
            ("trap_file", CType::ConstCharPtr),
            ("trap_line", CType::Int(IntKind::I32)),
        ]);
        members
            .into_iter()
            .map(|(name, ty)| (name.to_string(), ty))
            .collect()
    }

    fn assert_layout(&mut self, name: &str, layout: &Layout) {
        let Layout { size, align, .. } = layout;
        let _ = writeln!(
            self.asserts,
            "_Static_assert(sizeof({name}) == {size} && _Alignof({name}) == {align}, \"layout\");"
        );
        for field in &layout.fields {
            self.assert_offset(name, &field.name, field.offset);
            // The members of a tagged union are in types that C cannot name.
            if let CType::Unnamed(path) = &field.ty
                && let Some(data) = self.known.get(path).cloned()
            {
                for variant in &data.fields {
                    let CType::Unnamed(of_variant) = &variant.ty else {
                        continue;
                    };
                    let Some(inner) = self.known.get(of_variant).cloned() else {
                        continue;
                    };
                    for member in &inner.fields {
                        let path = format!("data.{}.{}", variant.name, member.name);
                        self.assert_offset(
                            name,
                            &path,
                            field.offset + variant.offset + member.offset,
                        );
                    }
                }
            }
        }
    }

    fn assert_offset(&mut self, owner: &str, member: &str, offset: u64) {
        let _ = writeln!(
            self.asserts,
            "_Static_assert(offsetof({owner}, {member}) == {offset}, \"layout\");"
        );
    }
}
