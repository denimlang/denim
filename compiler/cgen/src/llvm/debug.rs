//! Debug information: the `.den` line of each instruction and the variables of each function,
//! as LLVM metadata, so that a debugger shows the source and not the IR.

use std::collections::HashMap;
use std::fmt::Write as _;

use crate::c_ast::{CType, CTypedefKind};
use crate::print::c_type_text;

use super::Module;
use super::func::Func;
use super::ty::{IrTy, scalar, signed};

/// The metadata of one module. A node's number is its place in `nodes`.
#[derive(Default)]
pub(super) struct Debug {
    nodes: Vec<String>,
    files: HashMap<String, usize>,
    types: HashMap<CType, usize>,
    unit: Option<usize>,
}

/// Where the function being written is in the source.
pub(super) struct Scope {
    subprogram: usize,
    file: String,
    start: u32,
    /// The location of the instructions being written.
    pub(super) location: usize,
    lines: HashMap<u32, usize>,
}

impl Debug {
    fn add(&mut self, node: String) -> usize {
        self.nodes.push(node);
        self.nodes.len() - 1
    }

    fn file(&mut self, path: &str) -> usize {
        if let Some(&id) = self.files.get(path) {
            return id;
        }
        // Relative, as in the C build: the folder of the build must not be in the program.
        let id = self.add(format!(
            "!DIFile(filename: {}, directory: \".\")",
            quoted(path)
        ));
        self.files.insert(path.to_string(), id);
        id
    }

    fn unit(&mut self, path: &str) -> usize {
        if let Some(id) = self.unit {
            return id;
        }
        let file = self.file(path);
        let id = self.add(format!(
            "distinct !DICompileUnit(language: DW_LANG_C11, file: !{file}, \
             producer: \"denim\", isOptimized: false, runtimeVersion: 0, \
             emissionKind: FullDebug)"
        ));
        self.unit = Some(id);
        id
    }

    fn location(&mut self, scope: &mut Scope, line: u32) -> usize {
        if let Some(&id) = scope.lines.get(&line) {
            return id;
        }
        let subprogram = scope.subprogram;
        let id = self.add(format!(
            "!DILocation(line: {line}, column: 0, scope: !{subprogram})"
        ));
        scope.lines.insert(line, id);
        id
    }

    /// The metadata at the end of the module; nothing when no function has a source line.
    pub(super) fn finish(mut self) -> String {
        let Some(unit) = self.unit else {
            return String::new();
        };
        let version = self.add("!{i32 2, !\"Debug Info Version\", i32 3}".to_string());
        let dwarf = self.add("!{i32 7, !\"Dwarf Version\", i32 4}".to_string());
        let mut out = format!(
            "\n!llvm.dbg.cu = !{{!{unit}}}\n!llvm.module.flags = !{{!{version}, !{dwarf}}}\n"
        );
        for (id, node) in self.nodes.iter().enumerate() {
            let _ = writeln!(out, "!{id} = {node}");
        }
        out
    }
}

/// A metadata string.
fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for byte in text.bytes() {
        if byte == b'"' || byte == b'\\' || !(0x20..0x7f).contains(&byte) {
            let _ = write!(out, "\\{byte:02X}");
        } else {
            out.push(char::from(byte));
        }
    }
    out.push('"');
    out
}

/// The name the source gives a variable, or `None` for one the compiler made. Parameters are
/// `p_<name>` and locals `v_<name>_<number>`.
fn source_name(c_name: &str) -> Option<&str> {
    if let Some(name) = c_name.strip_prefix("p_") {
        return (!name.starts_with('_')).then_some(name);
    }
    let (name, number) = c_name.strip_prefix("v_")?.rsplit_once('_')?;
    number.bytes().all(|b| b.is_ascii_digit()).then_some(name)
}

/// A C type name as the source writes it, where the C name is made from the Denim one.
fn type_name(c_name: &str) -> String {
    if c_name == "denim_rt_str" {
        return "string".to_string();
    }
    if let Some(name) = c_name.strip_prefix("denim_ty_") {
        return name.to_string();
    }
    for (prefix, open) in [("denim_rt_view_", "[]"), ("denim_rt_list_", "[..]")] {
        if let Some(element) = c_name.strip_prefix(prefix) {
            return format!("{open}{}", element.trim_start_matches("denim_ty_"));
        }
    }
    c_name.to_string()
}

impl Module<'_> {
    /// The debug type of `ty`, or `None` when the debugger is told nothing about it.
    fn debug_type(&mut self, ty: &CType) -> Option<usize> {
        if let Some(&id) = self.debug.types.get(ty) {
            return Some(id);
        }
        if let Some(ir) = scalar(ty) {
            return Some(self.scalar_type(ty, ir));
        }
        match ty {
            CType::Array { elem, len } => {
                let elem = self.file.tree[*elem].clone();
                let base = self.debug_type(&elem)?;
                let (size, _) = self.layouts.size_align(ty).ok()?;
                let range = self.debug.add(format!("!DISubrange(count: {len})"));
                let ranges = self.debug.add(format!("!{{!{range}}}"));
                let id = self.debug.add(format!(
                    "!DICompositeType(tag: DW_TAG_array_type, baseType: !{base}, \
                     size: {}, elements: !{ranges})",
                    size * 8
                ));
                self.debug.types.insert(ty.clone(), id);
                Some(id)
            }
            CType::Named(name) | CType::Unnamed(name) => {
                let name = name.clone();
                self.struct_type(ty, &name)
            }
            _ => None,
        }
    }

    fn scalar_type(&mut self, ty: &CType, ir: IrTy) -> usize {
        let node = if ir == IrTy::Ptr {
            let base = match ty {
                CType::Ptr(to) | CType::ConstPtr(to) => {
                    let to = self.file.tree[*to].clone();
                    // The pointer is told first, so that a struct may point to itself.
                    let id = self.debug.add(String::new());
                    self.debug.types.insert(ty.clone(), id);
                    let base = self
                        .debug_type(&to)
                        .map_or_else(|| "null".to_string(), |b| format!("!{b}"));
                    self.debug.nodes[id] = format!(
                        "!DIDerivedType(tag: DW_TAG_pointer_type, baseType: {base}, size: 64)"
                    );
                    return id;
                }
                _ => "null",
            };
            format!("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: {base}, size: 64)")
        } else {
            let (name, encoding) = match ty {
                CType::Bool => ("bool".to_string(), "DW_ATE_boolean"),
                CType::Float(kind) => (kind.name().to_string(), "DW_ATE_float"),
                CType::Int(kind) => (
                    kind.name().to_string(),
                    if signed(ty) {
                        "DW_ATE_signed"
                    } else {
                        "DW_ATE_unsigned"
                    },
                ),
                _ => (c_type_text(ty), "DW_ATE_unsigned"),
            };
            format!(
                "!DIBasicType(name: {}, size: {}, encoding: {encoding})",
                quoted(&name),
                ir.bytes() * 8
            )
        };
        let id = self.debug.add(node);
        self.debug.types.insert(ty.clone(), id);
        id
    }

    fn struct_type(&mut self, ty: &CType, name: &str) -> Option<usize> {
        let layout = self.layouts.layout(ty).ok()?;
        let id = self.debug.add(String::new());
        self.debug.types.insert(ty.clone(), id);
        let mut members = Vec::with_capacity(layout.fields.len());
        for field in &layout.fields {
            let Some(base) = self.debug_type(&field.ty) else {
                continue;
            };
            let (size, _) = self.layouts.size_align(&field.ty).ok()?;
            let shown = field.name.strip_prefix("f_").unwrap_or(&field.name);
            let member = self.debug.add(format!(
                "!DIDerivedType(tag: DW_TAG_member, name: {}, baseType: !{base}, \
                 size: {}, offset: {})",
                quoted(shown),
                size * 8,
                field.offset * 8
            ));
            members.push(format!("!{member}"));
        }
        let elements = self.debug.add(format!("!{{{}}}", members.join(", ")));
        let tag = if self.is_union(name) {
            "DW_TAG_union_type"
        } else {
            "DW_TAG_structure_type"
        };
        self.debug.nodes[id] = format!(
            "distinct !DICompositeType(tag: {tag}, name: {}, size: {}, elements: !{elements})",
            quoted(&type_name(name)),
            layout.size * 8
        );
        Some(id)
    }

    /// Whether `name` is the `data` member of a tagged union, whose variants share their place.
    fn is_union(&self, name: &str) -> bool {
        let Some(owner) = name.strip_suffix(".data") else {
            return false;
        };
        self.file
            .typedefs
            .iter()
            .chain(&self.file.rc_typedefs)
            .any(|td| {
                td.name == owner
                    && matches!(
                        td.kind,
                        CTypedefKind::TaggedUnion { .. } | CTypedefKind::ForwardTaggedUnion { .. }
                    )
            })
    }
}

impl Func<'_, '_> {
    /// Starts the source scope of a function of the program. The functions the compiler
    /// writes itself have no source line and no scope.
    pub(super) fn open_scope(&mut self, function: &str) {
        let Some((file, line)) = self.module.file.fn_starts.get(function).cloned() else {
            return;
        };
        let debug = &mut self.module.debug;
        let unit = debug.unit(&file);
        let in_file = debug.file(&file);
        let types = debug.add("!{null}".to_string());
        let signature = debug.add(format!("!DISubroutineType(types: !{types})"));
        let name = crate::without_fn_prefix(function);
        let subprogram = debug.add(format!(
            "distinct !DISubprogram(name: {}, scope: !{in_file}, file: !{in_file}, \
             line: {line}, type: !{signature}, scopeLine: {line}, \
             spFlags: DISPFlagDefinition, unit: !{unit})",
            quoted(name)
        ));
        let mut scope = Scope {
            subprogram,
            file,
            start: line,
            location: 0,
            lines: HashMap::new(),
        };
        scope.location = debug.location(&mut scope, line);
        self.scope = Some(scope);
    }

    /// The reference the function's `define` line carries.
    pub(super) fn subprogram(&self) -> String {
        self.scope
            .as_ref()
            .map_or_else(String::new, |s| format!(" !dbg !{}", s.subprogram))
    }

    /// The instructions that follow come from `line` of `file`.
    pub(super) fn at_line(&mut self, file: &str, line: u32) {
        let Some(scope) = &mut self.scope else {
            return;
        };
        // A statement copied in from another file keeps the line before it.
        if scope.file == file {
            scope.location = self.module.debug.location(scope, line);
        }
    }

    /// Tells the debugger that the variable `c_name` of the source is at `address`.
    pub(super) fn describe(&mut self, c_name: &str, address: &str, ty: &CType) {
        let Some(name) = source_name(c_name) else {
            return;
        };
        let Some(scope) = &self.scope else {
            return;
        };
        let (subprogram, line) = (scope.subprogram, scope.start);
        let file = self.module.debug.file(&scope.file.clone());
        let Some(ty) = self.module.debug_type(ty) else {
            return;
        };
        let variable = self.module.debug.add(format!(
            "!DILocalVariable(name: {}, scope: !{subprogram}, file: !{file}, \
             line: {line}, type: !{ty})",
            quoted(name)
        ));
        self.module
            .declare("declare void @llvm.dbg.declare(metadata, metadata, metadata)".to_string());
        self.line(&format!(
            "call void @llvm.dbg.declare(metadata ptr {address}, metadata !{variable}, \
             metadata !DIExpression())"
        ));
    }
}
