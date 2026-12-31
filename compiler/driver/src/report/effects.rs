//! `denim report --effects`: what each function of the program allocates, touches and may
//! trap on, in words. The facts come from `denim_mir::function_effects`.

use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;

use denim_mir::{
    Allocation, Effect, FnEffects, FnId, MirFn, MirModule, MirStmt, Trap, TypeOwner, Unknown,
};
use denim_syntax::SourceMap;

/// How wide a row of a function's list may grow before it goes on in the next line.
const ROW_WIDTH: usize = 92;

/// The functions written at one place in the source: a generic function and its instances
/// are one.
#[derive(Default)]
struct Written<'a> {
    functions: Vec<&'a MirFn>,
}

/// What the section is written from.
struct Source<'a> {
    mir: &'a MirModule,
    source_map: &'a SourceMap,
    std_start: usize,
    /// The functions made from `extern fn` lines, which bear the C functions' names.
    c_wrappers: HashSet<FnId>,
}

/// `std_start` is where the sources of std begin in `source_map`, after the program's own.
pub(crate) fn effects_section(mir: &MirModule, source_map: &SourceMap, std_start: usize) -> String {
    let source = Source {
        mir,
        source_map,
        std_start,
        c_wrappers: super::c_wrapper_fns(mir),
    };
    let all = denim_mir::function_effects(mir);
    let mut out = String::new();
    for written in program_functions(&source).into_values() {
        write_function(&mut out, &source, &all, &written);
    }
    out
}

/// The functions of the program and its packages, in source order. std is left out, and so
/// is what the compiler wrote itself: C functions, their wrappers and rule checks.
fn program_functions<'a>(source: &Source<'a>) -> BTreeMap<(usize, usize), Written<'a>> {
    let Source {
        mir,
        std_start,
        ref c_wrappers,
        ..
    } = *source;
    let mut written: BTreeMap<(usize, usize), Written<'_>> = BTreeMap::new();
    for f in &mir.functions {
        let compiler_made = f.is_rule_check_fn()
            || c_wrappers.contains(&f.id)
            || mir.c_bindings.externs.iter().any(|e| e.fn_id == f.id);
        // By place and not `is_std`, which a closure inside std does not have.
        if !compiler_made && f.span.start < std_start {
            let key = (f.span.start, f.span.end);
            written.entry(key).or_default().functions.push(f);
        }
    }
    written
}

fn write_function(out: &mut String, source: &Source<'_>, all: &[FnEffects], written: &Written<'_>) {
    let generic = written.functions.iter().any(|f| f.is_generic_template);
    // A template that has instances says nothing they do not say better.
    let instances: Vec<&&MirFn> = written
        .functions
        .iter()
        .filter(|f| !f.is_generic_template)
        .collect();
    let shown = if instances.is_empty() {
        written.functions.iter().collect()
    } else {
        instances
    };
    let mut merged = FnEffects::default();
    for f in &shown {
        for (effect, via) in &all[f.id.0].effects {
            merged.effects.entry(effect.clone()).or_insert(*via);
        }
        for (cap, via) in &all[f.id.0].caps {
            merged.caps.entry(cap).or_insert(*via);
        }
    }
    let first = written.functions[0];
    if first.is_generic_template && shown.iter().all(|f| f.is_generic_template) {
        merged
            .effects
            .insert(Effect::Unknown(Unknown::Generic), None);
    }
    let (line, _) = crate::source_map_line_col(source.source_map, first.span.start);
    let file = &source.source_map.file_for_offset(first.span.start).name;
    let name = function_name(source, first);
    let keyword = if first.is_closure || first.is_global_init {
        ""
    } else {
        "fn "
    };
    let _ = writeln!(out, "\n  {keyword}{name}  {file}:{line}");
    write_rows(out, source, &merged);
    if generic && !shown.iter().all(|f| f.is_generic_template) {
        out.push_str("    generic    for the types this program uses; others may do more\n");
    }
}

fn write_rows(out: &mut String, source: &Source<'_>, effects: &FnEffects) {
    let item = |text: String, via: Option<FnId>| match via {
        Some(id) => {
            let name = via_name(source, id);
            // `fs.remove` needs no "via `fs.remove`", nor C `m.f` a way through `f`.
            if text == name || source.c_wrappers.contains(&id) {
                text
            } else {
                format!("{text} (via {name})")
            }
        }
        None => text,
    };
    let mut allocates = Vec::new();
    let mut traps = Vec::new();
    let mut unknown = Vec::new();
    for (effect, via) in &effects.effects {
        match effect {
            Effect::Allocates(a) => allocates.push(item(allocation_words(a), *via)),
            Effect::Traps(t) => traps.push(item(trap_words(t), *via)),
            Effect::Unknown(u) => unknown.push(item(unknown_words(u).to_string(), *via)),
        }
    }
    let touches: Vec<String> = effects
        .caps
        .iter()
        .map(|(cap, via)| item((*cap).to_string(), *via))
        .collect();
    // Never "nothing" for a function that cannot be followed to its end.
    let none = if unknown.is_empty() {
        "nothing"
    } else {
        "nothing seen"
    };
    write_row(out, "allocates", &allocates, none);
    write_row(out, "touches", &touches, none);
    write_row(out, "may trap", &traps, none);
    if !unknown.is_empty() {
        unknown.push("so it may do more than is listed".to_string());
        write_row(out, "unknown", &unknown, none);
    }
}

fn write_row(out: &mut String, label: &str, items: &[String], none: &str) {
    let mut line = format!("    {label:<9}  ");
    let indent = " ".repeat(line.len());
    if items.is_empty() {
        line.push_str(none);
    }
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            line.push(',');
            if line.len() + 1 + item.len() > ROW_WIDTH {
                let _ = writeln!(out, "{line}");
                line.clone_from(&indent);
            } else {
                line.push(' ');
            }
        }
        line.push_str(item);
    }
    let _ = writeln!(out, "{line}");
}

fn function_name(source: &Source<'_>, f: &MirFn) -> String {
    let Source {
        mir, source_map, ..
    } = *source;
    if f.is_global_init {
        let name = f.name.strip_prefix("__global_init_").unwrap_or(&f.name);
        return format!("global {name}");
    }
    if f.is_closure {
        let (line, _) = crate::source_map_line_col(source_map, f.span.start);
        return format!("the closure on line {line}");
    }
    let owner = match f.owner {
        Some(TypeOwner::Struct(id)) => mir.structs.get(id.0).map(|s| s.name.as_str()),
        Some(TypeOwner::Enum(id)) => mir.enums.get(id.0).map(|e| e.name.as_str()),
        Some(TypeOwner::Distinct(id)) => mir.distincts.get(id.0).map(|d| d.name.as_str()),
        _ => None,
    };
    match owner {
        Some(owner) => format!("{owner}.{}", f.name),
        None => f.name.clone(),
    }
}

/// The function a wrapper stands in front of. The compiler makes one where a function with a
/// requirement is used as a value, so that the value checks it. The wrapper bears the span of
/// the function it calls.
fn wrapped<'a>(mir: &'a MirModule, f: &MirFn) -> Option<&'a MirFn> {
    if !f.name.starts_with("__req_wrap_") {
        return None;
    }
    let statements = f.blocks.iter().flat_map(|b| &b.stmts);
    statements
        .filter_map(|stmt| match stmt {
            MirStmt::Call { callee, .. } => mir.functions.get(callee.0),
            _ => None,
        })
        .find(|callee| callee.span == f.span)
}

/// The name of a function an effect comes through: always one the program's author knows.
fn via_name(source: &Source<'_>, id: FnId) -> String {
    let mir = source.mir;
    let found = &mir.functions[id.0];
    let f = wrapped(mir, found).unwrap_or(found);
    let id = f.id;
    if let Some(sid) = f.rule_check_struct {
        return format!("the rules of `{}`", mir.structs[sid.0].name);
    }
    if f.is_rule_check_fn() {
        return "a rule on elements".to_string();
    }
    if let Some(external) = mir.c_bindings.externs.iter().find(|e| e.fn_id == id) {
        return format!("C `{}.{}`", external.shown, external.c_name);
    }
    if f.is_closure && f.span.start >= source.std_start {
        // std's closures have no name a reader knows; those of `std.mem` run allocators.
        let file = &source.source_map.file_for_offset(f.span.start).name;
        return match file.starts_with("std/mem/") {
            true => "an allocator".to_string(),
            false => "a closure in std".to_string(),
        };
    }
    let name = function_name(source, f);
    if f.is_closure {
        return name;
    }
    if f.pkg.as_deref() == Some("std_mem") && f.name.starts_with("call_") {
        return "an allocator".to_string();
    }
    match f.pkg.as_deref().and_then(|p| p.strip_prefix("std_")) {
        Some("core") | None => format!("`{name}`"),
        Some(package) => format!("`{package}.{name}`"),
    }
}

fn allocation_words(allocation: &Allocation) -> String {
    match allocation {
        Allocation::ListGrowth => "list growth".to_string(),
        Allocation::ListLiteral => "a list literal".to_string(),
        Allocation::Ref => "a `ref`".to_string(),
        Allocation::Clone => "a copy (`clone`)".to_string(),
        Allocation::OwnClosure => "an `own` closure".to_string(),
        Allocation::StringFormat => "string formatting".to_string(),
        Allocation::Writer => "text written to a `fmt.Writer`".to_string(),
        Allocation::Raw => "memory from an `Alloc`".to_string(),
        Allocation::Std(label) => label.trim_end_matches(" allocation").to_string(),
        Allocation::C(name) => format!("whatever C `{name}` does"),
    }
}

fn trap_words(trap: &Trap) -> String {
    let words = match trap {
        Trap::Overflow => "overflow",
        Trap::Bounds => "index out of bounds",
        Trap::DivisionByZero => "division by zero",
        Trap::ShiftCount => "shift count",
        Trap::Conversion => "conversion out of range",
        Trap::Panic => "panic",
        Trap::Assert => "assert or rule",
        Trap::Overlap => "overlapping borrows",
        Trap::NegativeLength => "negative length",
        Trap::OutOfMemory => "out of memory",
        Trap::Stack => "stack overflow (recursion)",
        Trap::AllocatorReentry => "allocator entered again",
        Trap::Abort => "abort in std",
        Trap::RawMemory => "crash from `unsafe` memory",
        Trap::C(name) => return format!("crash in C `{name}`"),
    };
    words.to_string()
}

fn unknown_words(unknown: &Unknown) -> &'static str {
    match unknown {
        Unknown::FunctionValue => "calls a function value",
        Unknown::Generic => "calls methods of its type parameter",
        Unknown::NoBody => "calls a function that has no body here",
    }
}
