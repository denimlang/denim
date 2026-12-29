//! Trap call-stack symbolization and `known`/`missing` rendering (`spec/checks.md`).
//!
//! Under `denim run` and `denim test`, the compiled binary receives `DENIM_TRAP_FRAMES=1`.
//! On a trap, `denim_rt_trap` prints one marked `denim-trap-frames:` line with the image load
//! address and `backtrace()` return addresses. This module symbolizes each `addr - 1` (with
//! inlined frames via the bundled `llvm-symbolizer`, else `atos` on macOS, else
//! `llvm-symbolizer` or `addr2line`), maps `denim_fn_*`
//! back to Denim function and package names, marks `← called from your code`, and appends
//! `known`/`missing` lines from `report`. If no symbolizer is available, it prints the first
//! trap line only.

use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

use denim_mir::{CheckKind, MirFn, MirModule, TypeOwner};
use denim_prove::CheckReportEntry;

use crate::ProvedModule;
use crate::report;
use crate::target::LoadedTarget;
use crate::toolchain::{Symbolizer, Toolchain};

/// Env var enabling raw frame address output to stderr in `denim_rt_trap` (used by `denim test`).
pub(crate) const TRAP_FRAMES_ENV: &str = "DENIM_TRAP_FRAMES";

/// Env var giving a side-channel file path for trap metadata in `denim_rt_trap` (used by `denim run`).
pub(crate) const TRAP_FILE_ENV: &str = "DENIM_TRAP_FILE";

const TRAP_FRAMES_PREFIX: &str = "denim-trap-frames: ";
const TRAP_CHECK_PREFIX: &str = "denim-trap-check: ";

struct RawFrame {
    c_symbol: String,
    file: Option<String>,
    line: Option<u32>,
}

struct FnMeta {
    denim_name: String,
    file: String,
    pkg: Option<String>,
    pkg_version: Option<String>,
}

struct DisplayFrame {
    denim_name: String,
    file: String,
    line: u32,
    pkg: Option<String>,
    pkg_version: Option<String>,
}

/// Processes child `stderr` from `denim test`.
///
/// Strips any `denim-trap-frames:` marker line. If a trap occurred and a symbolizer is
/// available, appends the formatted Denim call stack and prover `known`/`missing` lines.
pub(crate) fn format_trap_stderr(
    tools: &Toolchain,
    bin_path: &Path,
    target: &LoadedTarget,
    proved: Option<&ProvedModule>,
    raw_stderr: &str,
) -> String {
    format_trap_output(tools, bin_path, target, proved, raw_stderr, true)
}

/// Formats only the symbolized call stack and `known`/`missing` lines from a `DENIM_TRAP_FILE`
/// side-channel payload written by `denim_rt_trap` (the trap line itself already went to stderr).
pub(crate) fn format_trap_suffix(
    tools: &Toolchain,
    bin_path: &Path,
    target: &LoadedTarget,
    proved: Option<&ProvedModule>,
    raw_trap_file: &str,
) -> String {
    format_trap_output(tools, bin_path, target, proved, raw_trap_file, false)
}

fn format_trap_output(
    tools: &Toolchain,
    bin_path: &Path,
    target: &LoadedTarget,
    proved: Option<&ProvedModule>,
    raw: &str,
    include_visible: bool,
) -> String {
    let mut visible_lines: Vec<&str> = Vec::new();
    let mut frames_line: Option<&str> = None;
    let mut trap_check_id: Option<usize> = None;
    for line in raw.lines() {
        if let Some(rest) = line.strip_prefix(TRAP_FRAMES_PREFIX) {
            frames_line = Some(rest.trim());
        } else if let Some(rest) = line.strip_prefix(TRAP_CHECK_PREFIX) {
            trap_check_id = rest.trim().parse::<usize>().ok().filter(|&id| id > 0);
        } else {
            visible_lines.push(line);
        }
    }

    let mut out = String::new();
    if include_visible {
        for line in &visible_lines {
            out.push_str(line);
            out.push('\n');
        }
    }

    let Some(raw_addrs) = frames_line else {
        return out;
    };
    let Some((base, pcs)) = parse_frames_line(raw_addrs) else {
        return out;
    };
    let addrs: Vec<u64> = pcs.into_iter().map(|pc| pc.saturating_sub(1)).collect();
    let Some(raw_frames) = symbolize_addresses(tools, bin_path, base, &addrs) else {
        return out;
    };

    let fn_index = build_fn_index(target, proved.map(|p| &p.mir));
    let mut frames = resolve_denim_frames(&raw_frames, &fn_index);
    if frames.is_empty() {
        return out;
    }

    // Align the innermost frame's location with the exact trap line if DWARF reported 0.
    let trap_loc = visible_lines.iter().rev().find_map(|l| parse_trap_line(l));
    if let Some((trap_file, trap_line, _)) = &trap_loc
        && frames[0].line == 0
    {
        frames[0].file = (*trap_file).to_string();
        frames[0].line = *trap_line;
    }

    append_formatted_frames(&mut out, &frames);
    if let (Some(pm), Some((trap_file, trap_line, trap_msg))) = (proved, trap_loc) {
        let pkg_label = frames[0]
            .pkg
            .as_deref()
            .map(|p| format_pkg_label(p, frames[0].pkg_version.as_deref()));
        append_known_missing(
            &mut out,
            pm,
            trap_file,
            trap_line,
            trap_msg,
            trap_check_id,
            pkg_label.as_deref(),
        );
    }
    out
}

fn parse_frames_line(rest: &str) -> Option<(u64, Vec<u64>)> {
    let mut parts = rest.split_whitespace();
    let base = parse_hex_u64(parts.next()?)?;
    let mut pcs = Vec::new();
    for tok in parts {
        if let Some(v) = parse_hex_u64(tok) {
            pcs.push(v);
        }
    }
    (!pcs.is_empty()).then_some((base, pcs))
}

fn parse_hex_u64(s: &str) -> Option<u64> {
    let hex = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X"))?;
    u64::from_str_radix(hex, 16).ok()
}

fn parse_trap_line(line: &str) -> Option<(&str, u32, &str)> {
    let (loc, msg) = line.split_once(": trap: ")?;
    let (file, line_str) = loc.rsplit_once(':')?;
    let line_num = line_str.parse::<u32>().ok()?;
    Some((file, line_num, msg))
}

/// Where a program is linked to be loaded: `ld64.lld` puts a 64-bit macOS program at
/// 4 GiB, and a Linux program that can be moved starts at 0.
const LINKED_AT: u64 = if cfg!(target_os = "macos") {
    0x1_0000_0000
} else {
    0
};

/// A Windows program is linked far from 0 too, and there the symbolizer can be told so.
const WINDOWS_FLAG: &str = if cfg!(windows) {
    "--relative-address"
} else {
    "--inlining=true"
};

fn symbolize_addresses(
    tools: &Toolchain,
    bin_path: &Path,
    base: u64,
    addrs: &[u64],
) -> Option<Vec<RawFrame>> {
    match tools.symbolizer() {
        Symbolizer::Bundled(tool) => {
            // It takes addresses as the program was linked, so the distance moved in
            // loading is what has to come off.
            let moved = base.wrapping_sub(LINKED_AT);
            let flags = ["--no-demangle", WINDOWS_FLAG];
            symbolize_with_llvm_symbolizer(&tool?, &flags, bin_path, moved, addrs)
        }
        Symbolizer::System => symbolize_with_system(bin_path, base, addrs),
    }
}

#[cfg(target_os = "macos")]
fn symbolize_with_system(bin_path: &Path, base: u64, addrs: &[u64]) -> Option<Vec<RawFrame>> {
    symbolize_with_atos(bin_path, base, addrs)
}

#[cfg(not(target_os = "macos"))]
fn symbolize_with_system(bin_path: &Path, base: u64, addrs: &[u64]) -> Option<Vec<RawFrame>> {
    let tool = Path::new("llvm-symbolizer");
    let flags: &[&str] = if cfg!(windows) {
        &["--demangle=false", WINDOWS_FLAG]
    } else {
        &["--demangle=false"]
    };
    symbolize_with_llvm_symbolizer(tool, flags, bin_path, base, addrs)
        .or_else(|| symbolize_with_addr2line(bin_path, base, addrs))
}

#[cfg(target_os = "macos")]
fn symbolize_with_atos(bin_path: &Path, base: u64, addrs: &[u64]) -> Option<Vec<RawFrame>> {
    let mut cmd = Command::new("atos");
    cmd.arg("-o")
        .arg(bin_path)
        .arg("-l")
        .arg(format!("0x{base:x}"))
        .arg("-inlineFrames");
    for &addr in addrs {
        cmd.arg(format!("0x{addr:x}"));
    }
    let output = cmd.output().ok()?;
    if !output.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut frames = Vec::new();
    let mut group: Vec<RawFrame> = Vec::new();
    let flush = |group: &mut Vec<RawFrame>, frames: &mut Vec<RawFrame>| {
        let is_cold_split = group.last().is_some_and(|f| f.c_symbol.contains(".cold."));
        if !is_cold_split {
            frames.append(group);
        } else {
            group.clear();
        }
    };
    for line in stdout.lines() {
        if line.trim().is_empty() {
            flush(&mut group, &mut frames);
            continue;
        }
        if let Some(frame) = parse_atos_line(line) {
            group.push(frame);
        }
    }
    flush(&mut group, &mut frames);
    Some(frames)
}

#[cfg(target_os = "macos")]
fn parse_atos_line(line: &str) -> Option<RawFrame> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with("0x") {
        return None;
    }
    let (sym_part, rest) = trimmed.split_once(" (in ")?;
    let c_symbol = sym_part
        .split(" + ")
        .next()
        .unwrap_or(sym_part)
        .trim()
        .trim_start_matches('_')
        .to_string();
    let (file, line_num) = parse_trailing_file_line(rest);
    Some(RawFrame {
        c_symbol,
        file,
        line: line_num,
    })
}

#[cfg(target_os = "macos")]
fn parse_trailing_file_line(rest: &str) -> (Option<String>, Option<u32>) {
    let Some(open) = rest.rfind('(') else {
        return (None, None);
    };
    let Some(close) = rest[open..].find(')') else {
        return (None, None);
    };
    let inner = &rest[open + 1..open + close];
    let Some((file, line_s)) = inner.rsplit_once(':') else {
        return (None, None);
    };
    let Ok(line_num) = line_s.parse::<u32>() else {
        return (None, None);
    };
    (Some(file.to_string()), Some(line_num))
}

fn symbolize_with_llvm_symbolizer(
    tool: &Path,
    extra_args: &[&str],
    bin_path: &Path,
    base: u64,
    addrs: &[u64],
) -> Option<Vec<RawFrame>> {
    let mut cmd = Command::new(tool);
    cmd.args(extra_args);
    cmd.args(["--inlining=true", "--output-style=LLVM", "-e"])
        .arg(bin_path);
    for &addr in addrs {
        let rel = if base > 0 && addr >= base {
            addr - base
        } else {
            addr
        };
        cmd.arg(format!("0x{rel:x}"));
    }
    let output = cmd.output().ok()?;
    if !output.status.success() {
        return None;
    }
    Some(parse_pair_symbolizer_output(&String::from_utf8_lossy(
        &output.stdout,
    )))
}

#[cfg(not(target_os = "macos"))]
fn symbolize_with_addr2line(bin_path: &Path, base: u64, addrs: &[u64]) -> Option<Vec<RawFrame>> {
    let mut cmd = Command::new("addr2line");
    cmd.args(["-f", "-i", "-e"]).arg(bin_path);
    for &addr in addrs {
        let rel = if base > 0 && addr >= base {
            addr - base
        } else {
            addr
        };
        cmd.arg(format!("0x{rel:x}"));
    }
    let output = cmd.output().ok()?;
    if !output.status.success() {
        return None;
    }
    Some(parse_pair_symbolizer_output(&String::from_utf8_lossy(
        &output.stdout,
    )))
}

fn parse_pair_symbolizer_output(stdout: &str) -> Vec<RawFrame> {
    let mut frames = Vec::new();
    let mut group: Vec<RawFrame> = Vec::new();
    let flush = |group: &mut Vec<RawFrame>, frames: &mut Vec<RawFrame>| {
        // LLVM's HotColdSplit outlines cold trap paths into `<fn>.cold.<N>` chunks that repeat
        // the caller's inlined DWARF stack; skip the split chunk so the caller's frame is not doubled.
        let is_cold_split = group.last().is_some_and(|f| f.c_symbol.contains(".cold."));
        if !is_cold_split {
            frames.append(group);
        } else {
            group.clear();
        }
    };
    let mut lines = stdout.lines().peekable();
    while let Some(line) = lines.next() {
        if line.trim().is_empty() {
            flush(&mut group, &mut frames);
            continue;
        }
        let Some(loc_line) = lines.next() else {
            break;
        };
        let c_symbol = line.trim().trim_start_matches('_').to_string();
        if c_symbol == "??" {
            continue;
        }
        let (file, line) = parse_location(loc_line);
        group.push(RawFrame {
            c_symbol,
            file,
            line,
        });
    }
    flush(&mut group, &mut frames);
    frames
}

/// `file:line` or `file:line:column`, read from the end: a Windows path has a `:` of its
/// own, and any path may hold a space.
fn parse_location(text: &str) -> (Option<String>, Option<u32>) {
    let text = text
        .split_once(" (discriminator")
        .map_or(text, |(before, _)| before)
        .trim();
    let Some((head, last)) = text.rsplit_once(':') else {
        return (None, None);
    };
    let Ok(last) = last.parse::<u32>() else {
        return (None, None);
    };
    let (file, line) = match head.rsplit_once(':') {
        Some((file, line)) => line
            .parse::<u32>()
            .map_or((head, last), |line| (file, line)),
        None => (head, last),
    };
    if file == "??" {
        (None, None)
    } else {
        (Some(file.to_string()), Some(line))
    }
}

fn build_fn_index(target: &LoadedTarget, mir: Option<&MirModule>) -> HashMap<String, FnMeta> {
    let mut map = HashMap::new();
    let Some(mir) = mir else {
        return map;
    };
    let root_pkg = target
        .packages
        .iter()
        .find(|p| p.is_root)
        .and_then(|p| p.name.as_deref());
    let versions: HashMap<&str, Option<&str>> = target
        .lock_meta
        .iter()
        .map(|m| (m.name.as_str(), m.version.as_deref()))
        .collect();
    let test_names: HashMap<denim_sema::FnId, &str> = mir
        .tests
        .iter()
        .map(|t| (t.fn_id, t.name.as_str()))
        .collect();

    for f in &mir.functions {
        let c_name = c_fn_name(mir, f);
        let (file_name, decl_line) = mir.resolve_loc(f.span, f.decl_line, f.span);
        let file = file_name.to_string();
        let dep_pkg = f.pkg.as_deref().filter(|p| root_pkg != Some(*p));
        let denim_name = if let Some(tname) = test_names.get(&f.id) {
            format!("test \"{tname}\"")
        } else {
            let base = if f.is_closure {
                format!("the closure on line {decl_line}")
            } else {
                f.display_name_with_distincts(&mir.structs, &mir.enums, &mir.distincts)
            };
            match dep_pkg {
                Some(pkg) => format!("{pkg}.{base}"),
                None => base,
            }
        };
        let pkg_version = dep_pkg
            .and_then(|p| versions.get(p).copied().flatten())
            .map(ToString::to_string);
        map.insert(
            c_name,
            FnMeta {
                denim_name,
                file,
                pkg: dep_pkg.map(ToString::to_string),
                pkg_version,
            },
        );
    }
    map
}

fn c_fn_name(mir: &MirModule, f: &MirFn) -> String {
    let pkg_pfx = f
        .pkg
        .as_deref()
        .map_or_else(String::new, |p| format!("{p}_"));
    match f.owner {
        Some(TypeOwner::Struct(sid)) => {
            let tname = &mir.structs[sid.0].name;
            format!(
                "denim_fn_{pkg_pfx}{}{tname}_{}{}",
                tname.len(),
                f.name.len(),
                f.name
            )
        }
        Some(TypeOwner::Enum(eid)) => {
            let tname = &mir.enums[eid.0].name;
            format!(
                "denim_fn_{pkg_pfx}{}{tname}_{}{}",
                tname.len(),
                f.name.len(),
                f.name
            )
        }
        Some(TypeOwner::Distinct(did)) => {
            let tname = &mir.distincts[did.0].name;
            format!(
                "denim_fn_{pkg_pfx}{}{tname}_{}{}",
                tname.len(),
                f.name.len(),
                f.name
            )
        }
        Some(TypeOwner::BuiltinAlloc) => {
            format!("denim_fn_{pkg_pfx}5Alloc_{}{}", f.name.len(), f.name)
        }
        Some(TypeOwner::BuiltinString) => {
            format!("denim_fn_{pkg_pfx}6string_{}{}", f.name.len(), f.name)
        }
        Some(TypeOwner::BuiltinBytes) => {
            format!("denim_fn_{pkg_pfx}5bytes_{}{}", f.name.len(), f.name)
        }
        Some(TypeOwner::BuiltinInt(k)) => {
            let tname = k.name();
            format!(
                "denim_fn_{pkg_pfx}{}{tname}_{}{}",
                tname.len(),
                f.name.len(),
                f.name
            )
        }
        None => format!("denim_fn_{pkg_pfx}{}", f.name),
    }
}

fn resolve_denim_frames(raw: &[RawFrame], fn_index: &HashMap<String, FnMeta>) -> Vec<DisplayFrame> {
    let mut out: Vec<DisplayFrame> = Vec::new();
    for rf in raw {
        if !rf.c_symbol.starts_with("denim_fn_") {
            continue;
        }
        let (denim_name, file, pkg, pkg_version) = if let Some(meta) = fn_index.get(&rf.c_symbol) {
            (
                meta.denim_name.clone(),
                meta.file.clone(),
                meta.pkg.clone(),
                meta.pkg_version.clone(),
            )
        } else {
            let name = rf
                .c_symbol
                .strip_prefix("denim_fn_")
                .unwrap_or(&rf.c_symbol)
                .to_string();
            let file = rf.file.clone().unwrap_or_default();
            (name, file, None, None)
        };
        let line = rf.line.unwrap_or(0);
        if out.last().is_some_and(|prev| {
            prev.denim_name == denim_name && prev.file == file && prev.line == line
        }) {
            continue;
        }
        out.push(DisplayFrame {
            denim_name,
            file,
            line,
            pkg,
            pkg_version,
        });
    }
    out
}

fn format_pkg_label(pkg: &str, version: Option<&str>) -> String {
    match version {
        Some(v) if !v.is_empty() => format!("{pkg} {v}"),
        _ => pkg.to_string(),
    }
}

fn append_formatted_frames(out: &mut String, frames: &[DisplayFrame]) {
    let in_dep = frames.first().is_some_and(|f| f.pkg.is_some());
    let locs: Vec<String> = frames
        .iter()
        .map(|f| format!("{}:{}", f.file, f.line))
        .collect();
    let max_fn_w = frames.iter().map(|f| f.denim_name.len()).max().unwrap_or(0);
    let max_loc_w = locs.iter().map(String::len).max().unwrap_or(0);

    let mut marked_caller = false;
    for (frame, loc) in frames.iter().zip(locs.iter()) {
        let suffix = if let Some(pkg) = frame.pkg.as_deref() {
            format!(
                "package {}",
                format_pkg_label(pkg, frame.pkg_version.as_deref())
            )
        } else if in_dep && !marked_caller {
            marked_caller = true;
            "← called from your code".to_string()
        } else {
            String::new()
        };
        if suffix.is_empty() {
            out.push_str(&format!(
                "  in {:<fn_w$}  {loc}\n",
                frame.denim_name,
                fn_w = max_fn_w
            ));
        } else {
            out.push_str(&format!(
                "  in {:<fn_w$}  {loc:<loc_w$}  {suffix}\n",
                frame.denim_name,
                fn_w = max_fn_w,
                loc_w = max_loc_w
            ));
        }
    }
}

fn append_known_missing(
    out: &mut String,
    proved: &ProvedModule,
    trap_file: &str,
    trap_line: u32,
    trap_msg: &str,
    trap_check_id: Option<usize>,
    dep_pkg_label: Option<&str>,
) {
    let exact = trap_check_id.and_then(|id| proved.summary.entries.get(id - 1));
    let Some(entry) = exact.or_else(|| find_trapping_entry(proved, trap_file, trap_line, trap_msg))
    else {
        return;
    };
    let rep = report::format_entry(&proved.mir, entry);
    for known in report::format_known_facts(&proved.mir, entry, &rep.known) {
        out.push_str(&format!("  known    {known}\n"));
    }
    if let Some(missing) = rep.missing {
        if let Some(pkg_label) = dep_pkg_label {
            out.push_str(&format!(
                "  missing  {missing}   (unproved in {pkg_label})\n"
            ));
        } else {
            out.push_str(&format!("  missing  {missing}\n"));
        }
    }
}

fn find_trapping_entry<'a>(
    proved: &'a ProvedModule,
    trap_file: &str,
    trap_line: u32,
    trap_msg: &str,
) -> Option<&'a CheckReportEntry> {
    let expected_kind = trap_msg_kind(trap_msg);
    let mut kind_match = None;
    let mut fallback = None;
    for entry in &proved.summary.entries {
        if entry.proved {
            continue;
        }
        let fn_span = proved.mir.functions[entry.fn_id.0].span;
        let (file, line) = proved.mir.resolve_loc(entry.span, entry.line, fn_span);
        if line != trap_line || file != trap_file {
            continue;
        }
        if expected_kind.is_none_or(|k| k == entry.kind) {
            if assert_entry_matches_trap_msg(entry, trap_msg) {
                return Some(entry);
            }
            if kind_match.is_none() {
                kind_match = Some(entry);
            }
        }
        if fallback.is_none() {
            fallback = Some(entry);
        }
    }
    kind_match.or(fallback)
}

fn assert_entry_matches_trap_msg(entry: &CheckReportEntry, trap_msg: &str) -> bool {
    let denim_mir::CheckFact::Assert { message, .. } = &entry.fact else {
        return false;
    };
    let Some(denim_mir::MirPrintPart::Literal(lit)) = message.first() else {
        return false;
    };
    if message.len() == 1 {
        trap_msg == lit
    } else {
        trap_msg.starts_with(lit.as_str())
    }
}

fn trap_msg_kind(msg: &str) -> Option<CheckKind> {
    if msg.contains("is out of bounds for length") || msg.starts_with("slice bounds ") {
        Some(CheckKind::Bounds)
    } else if msg.contains(" overflows ") {
        Some(CheckKind::Overflow)
    } else if msg == "division by zero" || msg == "remainder by zero" {
        Some(CheckKind::DivZero)
    } else if msg.starts_with("shift count ") {
        Some(CheckKind::ShiftRange)
    } else if msg.starts_with("integer conversion ") {
        Some(CheckKind::ConvRange)
    } else if msg.starts_with("aliasing mutable borrow:") {
        Some(CheckKind::BorrowDistinct)
    } else if msg.starts_with("rule failed:")
        || msg.starts_with("requirement failed:")
        || msg.starts_with("promise failed:")
        || msg.starts_with("assertion failed")
    {
        Some(CheckKind::Assert)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::parse_location;

    #[test]
    fn a_location_is_read_from_its_end() {
        let found = |file: &str, line| (Some(file.to_string()), Some(line));
        assert_eq!(parse_location("a.den:6:5"), found("a.den", 6));
        assert_eq!(
            parse_location(r"C:\Users\Jo Smith\a.den:6:5"),
            found(r"C:\Users\Jo Smith\a.den", 6)
        );
        assert_eq!(parse_location(r"C:\a.den:6"), found(r"C:\a.den", 6));
        assert_eq!(
            parse_location("/tmp/a.den:6 (discriminator 3)"),
            found("/tmp/a.den", 6)
        );
        assert_eq!(parse_location("??:0:0"), (None, None));
        assert_eq!(parse_location("??:?"), (None, None));
    }
}
