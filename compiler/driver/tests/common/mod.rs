//! Shared helpers for `proto-driver` end-to-end tests: spec-tag panic reporting, temp dirs,
//! clang detection, and the sanitizer build/run helpers.
//!
//! Each test binary that does `mod common;` compiles its own copy, so unused helpers are allowed.

#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Once;
use std::sync::atomic::{AtomicUsize, Ordering};

static PANIC_HOOK_INSTALLED: Once = Once::new();

/// Where the `e2e` test binary keeps its topic modules, relative to the workspace root.
const E2E_MODULE_DIR: &str = "compiler/driver/tests/e2e";

/// Installs a one-time panic hook that prints `fails <ID1, ID2>` to stderr when a tagged
/// `#[test]` function in `rel_test_file` panics.
pub fn install_spec_tag_panic_hook(rel_test_file: &'static str) {
    PANIC_HOOK_INSTALLED.call_once(|| {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if let Some(thread_name) = std::thread::current().name() {
                let test_fn = thread_name.rsplit("::").next().unwrap_or(thread_name);
                print_spec_tags_of_failed_test(rel_test_file, test_fn);
            }
            prev(info);
        }));
    });
}

/// Like `install_spec_tag_panic_hook`, for the `e2e` binary: a test named `topic::some_test`
/// is looked up in `compiler/driver/tests/e2e/topic.rs`.
pub fn install_e2e_spec_tag_panic_hook() {
    PANIC_HOOK_INSTALLED.call_once(|| {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if let Some(thread_name) = std::thread::current().name()
                && let Some((topic, test_fn)) = thread_name.split_once("::")
            {
                let test_fn = test_fn.rsplit("::").next().unwrap_or(test_fn);
                let rel_test_file = format!("{E2E_MODULE_DIR}/{topic}.rs");
                print_spec_tags_of_failed_test(&rel_test_file, test_fn);
            }
            prev(info);
        }));
    });
}

fn print_spec_tags_of_failed_test(rel_test_file: &str, test_fn: &str) {
    if let Some(path) = resolve_test_file(rel_test_file)
        && let Ok(source) = fs::read_to_string(&path)
    {
        let tags = spec_tags_for_test(&source, test_fn);
        if let Some(line) = format_spec_tag_failure(&tags) {
            eprintln!("{line}");
        }
    }
}

fn resolve_test_file(rel_test_file: &str) -> Option<PathBuf> {
    let direct = Path::new(rel_test_file);
    if direct.is_file() {
        return Some(direct.to_path_buf());
    }
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(workspace_root) = manifest_dir.parent().and_then(Path::parent) {
        let candidate = workspace_root.join(rel_test_file);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    let from_manifest = manifest_dir.join(rel_test_file);
    if from_manifest.is_file() {
        return Some(from_manifest);
    }
    None
}

/// Parses comma-separated spec IDs from a `// spec: ...` comment line.
pub fn parse_spec_tag_line(line: &str) -> Option<Vec<String>> {
    let rest = line.trim_start().strip_prefix("// spec:")?;
    let tags = rest
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToString::to_string)
        .collect();
    Some(tags)
}

fn line_defines_fn(line: &str, fn_name: &str) -> bool {
    let trimmed = line.trim_start();
    let rest = trimmed
        .strip_prefix("pub fn ")
        .or_else(|| trimmed.strip_prefix("fn "));
    let Some(after_fn) = rest else {
        return false;
    };
    let Some(after_name) = after_fn.strip_prefix(fn_name) else {
        return false;
    };
    after_name
        .chars()
        .next()
        .is_some_and(|c| c == '(' || c == '<' || c.is_ascii_whitespace())
}

/// Finds the `// spec: ...` tags attached above `#[test]` for `test_fn_name` in Rust source.
pub fn spec_tags_for_test(source: &str, test_fn_name: &str) -> Vec<String> {
    let lines: Vec<&str> = source.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        if !line_defines_fn(line, test_fn_name) {
            continue;
        }
        let mut saw_test_attr = false;
        let mut tags: Option<Vec<String>> = None;
        let mut i = idx;
        while i > 0 {
            i -= 1;
            let trimmed = lines[i].trim();
            if trimmed == "#[test]" {
                saw_test_attr = true;
            } else if trimmed.starts_with("#[") {
                // Other attributes such as `#[cfg(...)]`, `#[ignore]`, `#[allow(...)]`.
            } else if let Some(parsed) = parse_spec_tag_line(trimmed) {
                tags = Some(parsed);
            } else if trimmed.starts_with("//") {
                // Doc or explanatory comment between tag and `#[test]`.
            } else {
                break;
            }
        }
        if saw_test_attr {
            return tags.unwrap_or_default();
        }
    }
    Vec::new()
}

/// Formats spec tags for failure output: `fails CNT-06, CHK-09`.
pub fn format_spec_tag_failure(tags: &[String]) -> Option<String> {
    if tags.is_empty() {
        return None;
    }
    Some(format!("fails {}", tags.join(", ")))
}

static TEMP_SEQ: AtomicUsize = AtomicUsize::new(0);

/// Creates an empty, unique temp dir named `proto-<prefix>-<tag>-<pid>-<seq>`.
/// The caller removes it when done (tests do `let _ = fs::remove_dir_all(&dir)`).
pub fn temp_dir_with_prefix(prefix: &str, tag: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("proto-{prefix}-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

/// Temp dir for the `e2e` binary. Also installs the spec-tag panic hook for it.
pub fn temp_dir(tag: &str) -> PathBuf {
    install_e2e_spec_tag_panic_hook();
    temp_dir_with_prefix("e2e", tag)
}

/// A unique temp dir that is removed when it goes out of scope, even if the test panics.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> Self {
        install_e2e_spec_tag_panic_hook();
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("proto-e2e-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// True when `clang` runs. Also installs the spec-tag panic hook for the `e2e` binary.
pub fn clang_available() -> bool {
    install_e2e_spec_tag_panic_hook();
    clang_runs()
}

/// True when `clang --version` succeeds (no hook side effect, for the other test binaries).
pub fn clang_runs() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Path of the built `proto` binary. Also installs the spec-tag panic hook for the `e2e` binary.
pub fn proto_bin() -> PathBuf {
    install_e2e_spec_tag_panic_hook();
    PathBuf::from(env!("CARGO_BIN_EXE_proto"))
}

/// Command for the built `proto` binary with the per-user proof store disabled (`PROTO_PROOF_STORE_DIR=off`)
/// and strict certificate verification enabled (`PROTO_STRICT_CERTIFY=1`).
pub fn proto_cmd() -> Command {
    let mut cmd = Command::new(proto_bin());
    cmd.env("PROTO_PROOF_STORE_DIR", "off");
    cmd.env("PROTO_STRICT_CERTIFY", "1");
    cmd
}

/// clang flags for compiling emitted C with AddressSanitizer, UBSan, and runtime leak checks.
pub const CLANG_SAN_FLAGS: &[&str] = &[
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-pedantic",
    "-fno-strict-aliasing",
    "-fsanitize=undefined,address",
    "-fno-omit-frame-pointer",
    "-DPROTO_CHECK_LEAKS",
];

/// Builds `src` with `proto build --emit-c`, compiles the emitted C with sanitizers, and runs
/// both binaries. Returns `(emitted C text, plain run output, sanitized run output)`.
pub fn build_emit_and_run_san(src: &Path, dir: &Path, stem: &str) -> (String, Output, Output) {
    let c_out = dir.join(format!("{stem}.c"));
    let bin = dir.join(stem);
    let san_bin = dir.join(format!("{stem}_san"));
    let build = proto_cmd()
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_out.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .expect("proto build");
    assert!(
        build.status.success(),
        "proto build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let c_text = fs::read_to_string(&c_out).expect("read emitted C");
    let run = Command::new(&bin).output().expect("run built binary");
    let san = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .arg(&c_out)
        .arg("-o")
        .arg(&san_bin)
        .output()
        .expect("clang san");
    assert!(
        san.status.success(),
        "clang san failed:\n{}\nC:\n{c_text}",
        String::from_utf8_lossy(&san.stderr)
    );
    let san_run = Command::new(&san_bin).output().expect("run san binary");
    (c_text, run, san_run)
}

/// Compiles `src` to C with the prover on, builds it under sanitizers, runs it and returns stdout.
pub fn compile_and_run_sanitized(dir: &std::path::Path, src: &str, is_test: bool) -> String {
    let checked = proto_sema::check_workspace_with_options(
        src,
        &[proto_sema::PackageInput {
            name: None,
            is_root: true,
            allowed: proto_sema::AllowedCaps::all(),
            dep_alias: None,
            dep_path: None,
            manifest_path: None,
            dep_line: None,
            deps: std::collections::HashMap::new(),
            test_deps: std::collections::HashMap::new(),
            files: vec![proto_syntax::parse(src).file],
        }],
        proto_sema::WorkspaceOptions {
            oom_error: false,
            is_test_build: is_test,
            std_offsets: Vec::new(),
        },
    );
    assert!(
        checked.errors.is_empty(),
        "sema errors: {:?}",
        checked.errors
    );
    let mut mir = proto_mir::lower("m4d_errors_and_tests.pk", src, &checked.module);
    let check_errs = proto_check::check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");
    let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0, "{:?}", report.rejections);
    proto_lower::lower_module(
        &mut mir,
        proto_lower::LowerOptions {
            is_test_build: is_test,
        },
    );
    mir.test_harness = is_test;
    let c_code = proto_cgen::emit_c(&mir);

    let tag = if is_test { "test" } else { "main" };
    let c_path = dir.join(format!("m4d_{tag}.c"));
    let bin_path = dir.join(format!("m4d_{tag}"));
    fs::write(&c_path, &c_code).expect("write c");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            "-DPROTO_CHECK_LEAKS",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("clang");
    assert!(
        cc.status.success(),
        "clang ({tag}) failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let mut exec = Command::new(&bin_path);
    if is_test {
        exec.arg("0");
    }
    let out = exec.output().expect("exec");
    assert!(
        out.status.success(),
        "sanitized run ({tag}) failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}
