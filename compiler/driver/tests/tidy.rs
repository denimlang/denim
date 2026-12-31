//! Workspace hygiene checks: formatting (`cargo fmt --check`), pending snapshots and stray binaries, and trusted core report.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::Command;

use denim_sema::StdPkg;

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("Denim workspace root")
        .to_path_buf()
}

fn collect_source_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|d| d.path())).collect();
    paths.sort();
    for path in paths {
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name == "target" || name == ".git" {
            continue;
        }
        if path.is_dir() {
            collect_source_files(&path, out);
        } else if matches!(
            path.extension().and_then(|s| s.to_str()),
            Some("rs" | "den")
        ) {
            out.push(path);
        }
    }
}

#[test]
fn tidy_cargo_fmt_check() {
    let root = workspace_root();
    let out = Command::new("cargo")
        .current_dir(&root)
        .args(["fmt", "--all", "--", "--check"])
        .output()
        .expect("run `cargo fmt --all -- --check`");
    assert!(
        out.status.success(),
        "tidy failed: `cargo fmt --all -- --check` reported unformatted files:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn tidy_denim_fmt_check() {
    let root = workspace_root();
    let mut args = vec![
        "fmt",
        "--check",
        "std",
        "tests/run",
        "tests/ports",
        "tests/packages",
    ];
    if root.join("../editor/lsp").is_dir() {
        args.push("../editor/lsp");
    }
    let out = common::denim_cmd()
        .current_dir(&root)
        .args(&args)
        .output()
        .expect("run `denim fmt --check`");
    assert!(
        out.status.success(),
        "tidy failed: `denim fmt --check` reported unformatted files:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn walk_repo_files(dir: &Path, visit: &mut impl FnMut(&Path)) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<(PathBuf, fs::FileType)> = entries
        .filter_map(|e| {
            let entry = e.ok()?;
            let ft = entry.file_type().ok()?;
            Some((entry.path(), ft))
        })
        .collect();
    paths.sort_by(|a, b| a.0.cmp(&b.0));
    for (path, ft) in paths {
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name == "target" || name == ".git" {
            continue;
        }
        if ft.is_dir() {
            walk_repo_files(&path, visit);
        } else if ft.is_file() {
            visit(&path);
        }
    }
}

fn is_pending_snapshot(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    name.ends_with(".pending-snap") || name.ends_with(".snap.new")
}

fn find_pending_snapshots(root: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    walk_repo_files(root, &mut |path| {
        if is_pending_snapshot(path) {
            let rel = path.strip_prefix(root).unwrap_or(path);
            found.push(rel.to_path_buf());
        }
    });
    found.sort();
    found
}

fn read_prefix(file: &mut fs::File, buf: &mut [u8]) -> usize {
    let mut total = 0;
    while total < buf.len() {
        match file.read(&mut buf[total..]) {
            Ok(0) => break,
            Ok(n) => total += n,
            Err(_) => return total,
        }
    }
    total
}

fn compiled_binary_kind(path: &Path) -> Option<&'static str> {
    let mut file = fs::File::open(path).ok()?;
    let mut head = [0u8; 64];
    let n = read_prefix(&mut file, &mut head);
    if n < 4 {
        return None;
    }
    if &head[..4] == b"\x7fELF" {
        return Some("ELF");
    }
    if matches!(
        &head[..4],
        [0xfe, 0xed, 0xfa, 0xce]
            | [0xce, 0xfa, 0xed, 0xfe]
            | [0xfe, 0xed, 0xfa, 0xcf]
            | [0xcf, 0xfa, 0xed, 0xfe]
            | [0xca, 0xfe, 0xba, 0xbe]
            | [0xbe, 0xba, 0xfe, 0xca]
            | [0xca, 0xfe, 0xba, 0xbf]
            | [0xbf, 0xba, 0xfe, 0xca]
    ) {
        return Some("Mach-O");
    }
    if &head[..2] == b"MZ" && n >= 64 {
        let pe_offset = u32::from_le_bytes([head[60], head[61], head[62], head[63]]) as u64;
        if file.seek(SeekFrom::Start(pe_offset)).is_ok() {
            let mut sig = [0u8; 4];
            if file.read_exact(&mut sig).is_ok() && &sig == b"PE\0\0" {
                return Some("PE");
            }
        }
    }
    None
}

fn find_compiled_binaries(root: &Path) -> Vec<(PathBuf, &'static str)> {
    let mut found = Vec::new();
    walk_repo_files(root, &mut |path| {
        if let Some(kind) = compiled_binary_kind(path) {
            let rel = path.strip_prefix(root).unwrap_or(path);
            found.push((rel.to_path_buf(), kind));
        }
    });
    found.sort_by(|a, b| a.0.cmp(&b.0));
    found
}

#[test]
fn tidy_no_pending_snapshots() {
    let root = workspace_root();
    let pending = find_pending_snapshots(&root);
    assert!(
        pending.is_empty(),
        "tidy failed: found {} leftover pending snapshot file(s) (review with `cargo insta` or delete them):\n{}",
        pending.len(),
        pending
            .iter()
            .map(|p| format!("  - {}", p.display()))
            .collect::<Vec<_>>()
            .join("\n")
    );
}

#[test]
fn tidy_no_compiled_binaries() {
    let root = workspace_root();
    let binaries = find_compiled_binaries(&root);
    assert!(
        binaries.is_empty(),
        "tidy failed: found {} compiled executable(s) outside `target/`:\n{}",
        binaries.len(),
        binaries
            .iter()
            .map(|(p, kind)| format!("  - {} ({kind})", p.display()))
            .collect::<Vec<_>>()
            .join("\n")
    );
}

#[test]
fn tidy_pending_snapshots_and_binaries_unit() {
    let dir = common::TestDir::new("tidy", "stray_artifacts");
    fs::write(
        dir.join(".gitignore"),
        "target/\n*.pending-snap\n*.snap.new\nstray_*\n",
    )
    .expect("write .gitignore");

    let snaps_dir = dir.join("compiler/syntax/src/snapshots");
    fs::create_dir_all(&snaps_dir).expect("create snapshots dir");
    fs::write(snaps_dir.join("committed.snap"), "ok\n").expect("write .snap");
    fs::write(snaps_dir.join("foo.snap.pending-snap"), "pending\n").expect("write .pending-snap");
    fs::write(snaps_dir.join("bar.snap.new"), "new\n").expect("write .snap.new");

    let run_dir = dir.join("tests/run");
    fs::create_dir_all(&run_dir).expect("create tests/run");
    fs::write(
        run_dir.join("stray_macho"),
        [0xcf, 0xfa, 0xed, 0xfe, 0, 0, 0, 0],
    )
    .expect("write macho");
    fs::write(run_dir.join("stray_elf"), b"\x7fELF\x02\x01\x01\x00").expect("write elf");
    let mut pe = vec![0u8; 68];
    pe[0] = b'M';
    pe[1] = b'Z';
    pe[60..64].copy_from_slice(&64u32.to_le_bytes());
    pe[64..68].copy_from_slice(b"PE\0\0");
    fs::write(run_dir.join("stray_pe.exe"), &pe).expect("write pe");
    fs::write(run_dir.join("plain_mz.txt"), "MZ is just text, not a PE\n").expect("write txt");

    let ignored_target = dir.join("target/debug");
    fs::create_dir_all(&ignored_target).expect("create target dir");
    fs::write(ignored_target.join("ok.pending-snap"), "ignored\n").expect("write target snap");
    fs::write(
        ignored_target.join("ok_bin"),
        [0xcf, 0xfa, 0xed, 0xfe, 0, 0, 0, 0],
    )
    .expect("write target bin");

    assert_eq!(
        find_pending_snapshots(&dir),
        vec![
            PathBuf::from("compiler/syntax/src/snapshots/bar.snap.new"),
            PathBuf::from("compiler/syntax/src/snapshots/foo.snap.pending-snap"),
        ]
    );
    assert_eq!(
        find_compiled_binaries(&dir),
        vec![
            (PathBuf::from("tests/run/stray_elf"), "ELF"),
            (PathBuf::from("tests/run/stray_macho"), "Mach-O"),
            (PathBuf::from("tests/run/stray_pe.exe"), "PE"),
        ]
    );
}

#[test]
fn tidy_test_dir_cleans_on_pass_and_keeps_on_fail() {
    let pass_path = {
        let dir = common::TestDir::new("tidy", "cleanup_pass");
        let p = dir.path().to_path_buf();
        fs::write(dir.join("marker.txt"), "ok").expect("write marker");
        assert!(p.is_dir());
        p
    };
    assert!(
        !pass_path.exists(),
        "passing test dir should be removed on drop: {}",
        pass_path.display()
    );

    let fail_path = std::sync::Arc::new(std::sync::Mutex::new(PathBuf::new()));
    let fail_path_clone = std::sync::Arc::clone(&fail_path);
    let panicked = std::panic::catch_unwind(move || {
        let dir = common::TestDir::new("tidy", "cleanup_fail");
        *fail_path_clone.lock().unwrap() = dir.path().to_path_buf();
        fs::write(dir.join("marker.txt"), "keep").expect("write marker");
        panic!("intentional panic to verify TestDir retention");
    });
    assert!(panicked.is_err());
    let kept = fail_path.lock().unwrap().clone();
    assert!(
        kept.join("marker.txt").is_file(),
        "failing test dir should be kept on panic: {}",
        kept.display()
    );
    let _ = fs::remove_dir_all(&kept);
}

fn is_non_test_rust_file(path: &Path) -> bool {
    if path.extension().and_then(|s| s.to_str()) != Some("rs") {
        return false;
    }
    let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if name == "tests.rs" || name.starts_with("tests_") {
        return false;
    }
    !path.components().any(|c| c.as_os_str() == "tests")
}

fn count_non_test_rust_lines(path: &Path) -> usize {
    if path.is_file() {
        return fs::read_to_string(path)
            .expect("read source file")
            .lines()
            .count();
    }
    let mut files = Vec::new();
    collect_source_files(path, &mut files);
    files
        .into_iter()
        .filter(|p| is_non_test_rust_file(p))
        .map(|p| {
            fs::read_to_string(&p)
                .expect("read source file")
                .lines()
                .count()
        })
        .sum()
}

fn count_rust_fn_lines(path: &Path, fn_name: &str) -> usize {
    let content = fs::read_to_string(path).expect("read source file");
    let needle = format!("fn {fn_name}(");
    let mut lines = content.lines();
    let Some(first_line) = lines.find(|line| line.contains(&needle)) else {
        return 0;
    };
    let indent = first_line.len() - first_line.trim_start().len();
    let mut count = 1;
    for line in lines {
        count += 1;
        let cur_indent = line.len() - line.trim_start().len();
        if cur_indent == indent && line.trim() == "}" {
            return count;
        }
    }
    0
}

#[test]
fn tidy_trusted_core_report() {
    let root = workspace_root();
    let check_lines = count_non_test_rust_lines(&root.join("compiler/check/src"));
    let certify_lines = count_non_test_rust_lines(&root.join("compiler/certify/src"));
    let lower_del_path = root.join("compiler/lower/src/delete_checks.rs");
    let lower_del_lines = count_non_test_rust_lines(&lower_del_path);
    let forall_path = root.join("compiler/mir/src/lower/contracts/forall.rs");
    let elems_path = root.join("compiler/mir/src/lower/contracts/elems.rs");
    let specialize_path = root.join("compiler/mir/src/ir/specialize.rs");
    let lower_lib_path = root.join("compiler/lower/src/lib.rs");
    let const_eval_path = root.join("compiler/sema/src/checker/const_eval.rs");
    let forall_lines = count_non_test_rust_lines(&forall_path);
    let elems_lines = count_non_test_rust_lines(&elems_path);
    let specialize_lines = count_non_test_rust_lines(&specialize_path);
    let lower_lib_lines = count_non_test_rust_lines(&lower_lib_path);
    let const_array_rule_lines =
        count_rust_fn_lines(&const_eval_path, "infer_const_int_array_elem_rule");
    let assume_total =
        forall_lines + elems_lines + specialize_lines + lower_lib_lines + const_array_rule_lines;
    let prove_lines = count_non_test_rust_lines(&root.join("compiler/prove/src"));
    let core_total = check_lines + certify_lines + lower_del_lines;

    eprintln!(
        "tidy: trusted core = {core_total} lines (check: {check_lines}, certify: {certify_lines}, lower/delete_checks.rs: {lower_del_lines}); assumption sources = {assume_total} lines (mir/lower/contracts/forall.rs: {forall_lines}, mir/lower/contracts/elems.rs: {elems_lines}, mir/src/ir/specialize.rs: {specialize_lines}, lower/src/lib.rs: {lower_lib_lines}, sema/checker/const_eval.rs::infer_const_int_array_elem_rule: {const_array_rule_lines}); prove (untrusted): {prove_lines} lines"
    );

    assert!(check_lines > 0, "expected non-empty compiler/check/src");
    assert!(certify_lines > 0, "expected non-empty compiler/certify/src");
    assert!(
        lower_del_lines > 0,
        "expected non-empty compiler/lower/src/delete_checks.rs"
    );
    assert!(
        forall_lines > 0,
        "expected non-empty compiler/mir/src/lower/contracts/forall.rs"
    );
    assert!(
        elems_lines > 0,
        "expected non-empty compiler/mir/src/lower/contracts/elems.rs"
    );
    assert!(
        specialize_lines > 0,
        "expected non-empty compiler/mir/src/ir/specialize.rs"
    );
    assert!(
        lower_lib_lines > 0,
        "expected non-empty compiler/lower/src/lib.rs"
    );
    assert!(
        const_array_rule_lines > 0,
        "expected non-empty infer_const_int_array_elem_rule in compiler/sema/src/checker/const_eval.rs"
    );
    assert!(prove_lines > 0, "expected non-empty compiler/prove/src");

    for crate_name in ["check", "certify", "lower", "mir", "sema"] {
        let manifest = fs::read_to_string(root.join(format!("compiler/{crate_name}/Cargo.toml")))
            .expect("read trusted-core Cargo.toml");
        let deps_section = manifest
            .split("[dependencies]")
            .nth(1)
            .and_then(|rest| rest.split("\n[").next())
            .unwrap_or("");
        assert!(
            !deps_section.contains("denim-prove"),
            "trusted-core / assumption-source crate `compiler/{crate_name}` must not depend on `denim-prove` in [dependencies]"
        );
    }

    let del_src = fs::read_to_string(&lower_del_path).expect("read delete_checks.rs");
    assert!(
        del_src.contains("certified: true") && !del_src.contains("proved: true"),
        "compiler/lower/src/delete_checks.rs must delete only `certified: true` checks"
    );
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StdOs {
    Windows,
    Linux,
    Macos,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StdArch {
    X86_64,
    Arm64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct StdTarget {
    os: StdOs,
    arch: StdArch,
}

impl StdTarget {
    const ALL: [Self; 6] = [
        Self {
            os: StdOs::Windows,
            arch: StdArch::X86_64,
        },
        Self {
            os: StdOs::Windows,
            arch: StdArch::Arm64,
        },
        Self {
            os: StdOs::Linux,
            arch: StdArch::X86_64,
        },
        Self {
            os: StdOs::Linux,
            arch: StdArch::Arm64,
        },
        Self {
            os: StdOs::Macos,
            arch: StdArch::X86_64,
        },
        Self {
            os: StdOs::Macos,
            arch: StdArch::Arm64,
        },
    ];

    fn label(self) -> &'static str {
        match (self.os, self.arch) {
            (StdOs::Windows, StdArch::X86_64) => "windows/x86_64",
            (StdOs::Windows, StdArch::Arm64) => "windows/arm64",
            (StdOs::Linux, StdArch::X86_64) => "linux/x86_64",
            (StdOs::Linux, StdArch::Arm64) => "linux/arm64",
            (StdOs::Macos, StdArch::X86_64) => "macos/x86_64",
            (StdOs::Macos, StdArch::Arm64) => "macos/arm64",
        }
    }
}

fn parse_target_suffix(stem: &str) -> (Option<&'static str>, Option<StdArch>) {
    let (rest, arch) = if let Some(prefix) = stem.strip_suffix("_x86_64") {
        (prefix, Some(StdArch::X86_64))
    } else if let Some(prefix) = stem.strip_suffix("_arm64") {
        (prefix, Some(StdArch::Arm64))
    } else {
        (stem, None)
    };
    let os = if rest.ends_with("_windows") {
        Some("windows")
    } else if rest.ends_with("_posix") {
        Some("posix")
    } else if rest.ends_with("_linux") {
        Some("linux")
    } else if rest.ends_with("_macos") {
        Some("macos")
    } else {
        None
    };
    (os, arch)
}

#[test]
fn tidy_build_modes_match() {
    if !common::clang_runs() {
        eprintln!("skipping tidy_build_modes_match: clang not available");
        return;
    }

    let run_dir = workspace_root().join("tests").join("run");
    let mut files: Vec<PathBuf> = fs::read_dir(&run_dir)
        .expect("read tests/run")
        .filter_map(|entry| {
            let path = entry.expect("dir entry").path();
            (path.extension().and_then(|s| s.to_str()) == Some("den")).then_some(path)
        })
        .collect();
    files.sort();
    assert!(
        !files.is_empty(),
        "expected tests/run/*.den files under {}",
        run_dir.display()
    );

    let cache = common::TestDir::new("tidy", "build-modes");
    let cache_dir = cache.path().to_path_buf();

    let failures = common::run_in_parallel(&files, |path, failures| {
        let debug = common::denim_cmd()
            .env("DENIM_CACHE_DIR", &cache_dir)
            .args(["run", "--debug"])
            .arg(path)
            .output()
            .expect("denim run --debug");
        let release = common::denim_cmd()
            .env("DENIM_CACHE_DIR", &cache_dir)
            .args(["run", "--release"])
            .arg(path)
            .output()
            .expect("denim run --release");

        if status_key(&debug.status) != status_key(&release.status)
            || debug.stdout != release.stdout
            || debug.stderr != release.stderr
        {
            let name = path
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("<unknown>");
            failures.push(format!(
                "{name}:\n  debug   exit={:?} stdout={:?} stderr={:?}\n  release exit={:?} stdout={:?} stderr={:?}",
                status_key(&debug.status),
                String::from_utf8_lossy(&debug.stdout),
                String::from_utf8_lossy(&debug.stderr),
                status_key(&release.status),
                String::from_utf8_lossy(&release.stdout),
                String::from_utf8_lossy(&release.stderr),
            ));
        }
    });

    assert!(
        failures.is_empty(),
        "debug and release modes diverged on {} e2e test(s):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[cfg(unix)]
fn status_key(status: &std::process::ExitStatus) -> (Option<i32>, Option<i32>) {
    use std::os::unix::process::ExitStatusExt;
    (status.code(), status.signal())
}

#[cfg(not(unix))]
fn status_key(status: &std::process::ExitStatus) -> (Option<i32>, Option<i32>) {
    (status.code(), None)
}

fn file_matches_target(path: &Path, target: StdTarget) -> bool {
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    let (os_tag, arch_tag) = parse_target_suffix(stem);
    let os_ok = match os_tag {
        None => true,
        Some("windows") => target.os == StdOs::Windows,
        Some("posix") => matches!(target.os, StdOs::Linux | StdOs::Macos),
        Some("linux") => target.os == StdOs::Linux,
        Some("macos") => target.os == StdOs::Macos,
        Some(_) => false,
    };
    let arch_ok = arch_tag.is_none_or(|a| a == target.arch);
    os_ok && arch_ok
}

fn collect_pkg_pk_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(dir) else {
        return out;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("den") {
            out.push(path);
        }
    }
    out.sort();
    out
}

/// The files a package shares with others, which live beside the package folders.
fn shared_std_files(std_root: &Path, pkg: StdPkg) -> Vec<PathBuf> {
    pkg.sources()
        .iter()
        .filter_map(|(name, _)| name.strip_prefix("std/"))
        .filter(|name| !name.contains('/'))
        .map(|name| std_root.join(name))
        .collect()
}

type StdFileSet = Vec<(StdPkg, Vec<PathBuf>)>;

fn discover_std_target_sets(std_root: &Path) -> Result<Vec<(Vec<StdTarget>, StdFileSet)>, String> {
    let entries =
        fs::read_dir(std_root).map_err(|e| format!("read {}: {e}", std_root.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name != "core" && StdPkg::from_name(name).is_none() {
            return Err(format!("unregistered std directory: {}", path.display()));
        }
    }

    let mut all_pkg_files: Vec<(StdPkg, Vec<PathBuf>)> = Vec::new();
    for pkg in StdPkg::ALL {
        let dir = std_root.join(pkg.name());
        let mut files = collect_pkg_pk_files(&dir);
        files.extend(shared_std_files(std_root, pkg));
        if files.is_empty() {
            return Err(format!("no .den files found in {}", dir.display()));
        }
        for file in &files {
            if !StdTarget::ALL.iter().any(|&t| file_matches_target(file, t)) {
                return Err(format!(
                    "std file matches no known target: {}",
                    file.display()
                ));
            }
        }
        all_pkg_files.push((pkg, files));
    }

    let mut grouped: Vec<(Vec<StdTarget>, StdFileSet)> = Vec::new();
    for target in StdTarget::ALL {
        let mut selected: StdFileSet = Vec::new();
        for (pkg, files) in &all_pkg_files {
            let matching: Vec<PathBuf> = files
                .iter()
                .filter(|p| file_matches_target(p, target))
                .cloned()
                .collect();
            if matching.is_empty() {
                return Err(format!(
                    "std.{} has no files for target {}",
                    pkg.name(),
                    target.label()
                ));
            }
            selected.push((*pkg, matching));
        }
        if let Some((targets, _)) = grouped.iter_mut().find(|(_, fs)| *fs == selected) {
            targets.push(target);
        } else {
            grouped.push((vec![target], selected));
        }
    }
    Ok(grouped)
}

#[derive(Debug, Default)]
struct StdPkgStats {
    total: usize,
    proved: usize,
    unproved: Vec<String>,
}

fn line_col_of(src: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(src.len());
    let prefix = &src[..clamped];
    let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let col = prefix.rsplit('\n').next().map_or(1, |s| s.len() + 1);
    (line, col)
}

fn build_std_unit_root_source() -> String {
    let mut src = String::new();
    for pkg in StdPkg::ALL {
        if pkg != StdPkg::Core {
            src.push_str(&format!("use std.{}\n", pkg.name()));
        }
    }
    src.push_str("\nfn _std_unit_anchor() -> bool {\n    return \"\".is_empty()\n}\n");
    src
}

fn check_std_unit(
    display_root: &Path,
    pkg_files: &[(StdPkg, Vec<PathBuf>)],
) -> Result<BTreeMap<String, StdPkgStats>, String> {
    let root_src = build_std_unit_root_source();
    let mut source_map = denim_syntax::SourceMap::single("<std-unit>", &root_src);
    let mut std_sources: Vec<(StdPkg, Vec<(usize, String)>)> = Vec::new();

    for (pkg, paths) in pkg_files {
        let mut parts = Vec::with_capacity(paths.len());
        for path in paths {
            let content =
                fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
            let rel = path
                .strip_prefix(display_root)
                .unwrap_or(path)
                .to_string_lossy()
                .replace('\\', "/");
            let offset = source_map.push_file(rel, &content);
            parts.push((offset, content));
        }
        std_sources.push((*pkg, parts));
    }

    let root_parsed = denim_syntax::parse(&root_src);
    assert!(root_parsed.errors.is_empty(), "{:?}", root_parsed.errors);
    let combined = source_map.combined();
    let checked = denim_sema::check_workspace_with_options(
        combined,
        &[denim_sema::PackageInput {
            name: None,
            is_root: true,
            int_width: denim_sema::IntWidth::Portable32Or64,
            listed_os: denim_sema::ListedOs::ALL,
            allowed: denim_sema::AllowedCaps::all(),
            dep_alias: None,
            dep_path: None,
            manifest_path: None,
            dep_line: None,
            deps: std::collections::HashMap::new(),
            test_deps: std::collections::HashMap::new(),
            files: vec![root_parsed.file],
        }],
        denim_sema::WorkspaceOptions {
            oom_error: false,
            is_test_build: false,
            std_offsets: Vec::new(),
            std_sources,
        },
    );
    if !checked.errors.is_empty() {
        let diags: Vec<_> = checked
            .errors
            .iter()
            .map(denim_sema::SemaError::to_syntax_error)
            .collect();
        return Err(format!(
            "sema errors in std:\n{}",
            source_map.render_errors(&diags, true)
        ));
    }

    let mut mir = denim_mir::lower_with_options(
        "<std-unit>",
        combined,
        &checked.module,
        denim_mir::LowerOptions {
            check_termination: true,
            check_std_termination: true,
        },
    );
    let combined_bytes = combined.as_bytes();
    mir.source_files = source_map
        .entries()
        .iter()
        .map(|e| denim_mir::MirSourceFile {
            name: e.name.clone(),
            start: e.start,
            end: e.end,
            start_line: combined_bytes[..e.start]
                .iter()
                .filter(|&&b| b == b'\n')
                .count() as u32
                + 1,
        })
        .collect();

    denim_lower::insert_drops(&mut mir);
    let check_errs = denim_check::check_module(combined, &mut mir);
    if !check_errs.is_empty() {
        return Err(format!("denim-check errors in std: {check_errs:?}"));
    }

    let (mut summary, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let cert_report = denim_certify::certify_module(&mut mir, &cert);
    if cert_report.rejected_checks != 0 {
        return Err(format!(
            "denim-certify rejected {} std check(s): {:?}",
            cert_report.rejected_checks, cert_report.rejections
        ));
    }
    summary.sync_certified(&mir);
    Ok(collect_std_unproved_by_pkg(&mir, &summary, &source_map))
}

/// Explicit `(pkg, fn_name)` pairs in `std/` permitted to contain intentional `panic(...)` traps.
/// Non-panic checks inside these functions (and any panic elsewhere in `std/`) must still prove.
const ALLOWED_STD_PANIC_FNS: &[(&str, &str)] = &[
    ("std.core", "Pool.add"),
    ("std.core", "Pool.at"),
    ("std.core", "AddPool.add"),
    ("std.core", "Map.set"),
    ("std.core", "Map.reserve"),
];

fn collect_std_unproved_by_pkg(
    mir: &denim_mir::MirModule,
    summary: &denim_prove::ProofSummary,
    source_map: &denim_syntax::SourceMap,
) -> BTreeMap<String, StdPkgStats> {
    let mut by_pkg: BTreeMap<String, StdPkgStats> = BTreeMap::new();
    for pkg in StdPkg::ALL {
        by_pkg.insert(format!("std.{}", pkg.name()), StdPkgStats::default());
    }

    for entry in &summary.entries {
        let Some(func) = mir.functions.get(entry.fn_id.0) else {
            continue;
        };
        if !func.is_std || entry.kind == denim_mir::CheckKind::TestAssert {
            continue;
        }
        let pkg_key = func
            .pkg
            .as_deref()
            .and_then(|p| p.strip_prefix("std_"))
            .map_or_else(|| "std.unknown".to_string(), |n| format!("std.{n}"));
        if entry.kind == denim_mir::CheckKind::Panic
            && ALLOWED_STD_PANIC_FNS.contains(&(pkg_key.as_str(), entry.fn_name.as_str()))
        {
            continue;
        }
        let stats = by_pkg.entry(pkg_key).or_default();
        stats.total += 1;
        if entry.proved && !entry.statically_refuted {
            stats.proved += 1;
            continue;
        }
        let file_entry = source_map.file_for_offset(entry.span.start);
        let local_src = source_map.slice_entry(file_entry);
        let local_off = entry.span.start.saturating_sub(file_entry.start);
        let (line, col) = line_col_of(local_src, local_off);
        let src_line = local_src
            .lines()
            .nth(line.saturating_sub(1))
            .unwrap_or("")
            .trim();
        let fact_desc = entry.fact.describe(func);
        stats.unproved.push(format!(
            "{}:{line}:{col} [{}] {:?}: {fact_desc} | {src_line}",
            file_entry.name, entry.fn_name, entry.kind
        ));
    }
    by_pkg
}

fn format_std_unproved_report(
    targets: &[StdTarget],
    by_pkg: &BTreeMap<String, StdPkgStats>,
) -> Option<String> {
    let total_unproved: usize = by_pkg.values().map(|s| s.unproved.len()).sum();
    if total_unproved == 0 {
        return None;
    }
    let target_labels: Vec<&str> = targets.iter().map(|t| t.label()).collect();
    let mut out = format!(
        "tidy std (`unproved = \"error\"`) failed for targets [{}]: {total_unproved} unproved check(s)\n",
        target_labels.join(", ")
    );
    for (pkg, stats) in by_pkg {
        if stats.unproved.is_empty() {
            continue;
        }
        out.push_str(&format!(
            "\n{pkg} ({} unproved / {} total):\n",
            stats.unproved.len(),
            stats.total
        ));
        for item in &stats.unproved {
            out.push_str(&format!("  {item}\n"));
        }
    }
    Some(out)
}

#[test]
fn tidy_std_unproved_error() {
    let root = workspace_root();
    let target_sets =
        discover_std_target_sets(&root.join("std")).expect("discover std target file sets");
    let mut failures = Vec::new();
    for (targets, pkg_files) in &target_sets {
        let by_pkg = check_std_unit(&root, pkg_files).expect("check std unit");
        if let Some(report) = format_std_unproved_report(targets, &by_pkg) {
            failures.push(report);
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn tidy_std_target_files_unit() {
    let dir = common::TestDir::new("tidy", "std_target_files");
    let src_std = workspace_root().join("std");
    let tmp_std = dir.join("std");
    for pkg in StdPkg::ALL {
        let dst_dir = tmp_std.join(pkg.name());
        fs::create_dir_all(&dst_dir).expect("create std pkg dir");
        for file in collect_pkg_pk_files(&src_std.join(pkg.name())) {
            let name = file.file_name().expect("file name");
            fs::copy(&file, dst_dir.join(name)).expect("copy std file");
        }
    }
    for pkg in StdPkg::ALL {
        for file in shared_std_files(&src_std, pkg) {
            let name = file.file_name().expect("file name");
            fs::copy(&file, tmp_std.join(name)).expect("copy shared std file");
        }
    }
    // Add target-specific files: Windows-only (with an unproved check), POSIX-only (clean),
    // and Linux arm64-only (with an unproved check).
    fs::write(
        tmp_std.join("rand/rand_windows.den"),
        "fn win_only_bad(x: int) -> int {\n    return x + 1\n}\n",
    )
    .expect("write rand_windows.den");
    fs::write(
        tmp_std.join("rand/rand_posix.den"),
        "fn posix_only_ok() -> int {\n    return 1\n}\n",
    )
    .expect("write rand_posix.den");
    fs::write(
        tmp_std.join("rand/rand_linux_arm64.den"),
        "fn linux_arm64_bad(x: int) -> int {\n    return x + 2\n}\n",
    )
    .expect("write rand_linux_arm64.den");

    let target_sets = discover_std_target_sets(&tmp_std).expect("discover target sets");
    assert!(
        target_sets.len() >= 3,
        "expected at least 3 distinct target sets (windows, linux/arm64, other posix), got {}",
        target_sets.len()
    );

    let mut saw_win = false;
    let mut saw_linux_arm64 = false;
    let mut saw_other_posix = false;
    for (targets, pkg_files) in &target_sets {
        let by_pkg = check_std_unit(&dir, pkg_files).expect("check target set");
        let rand_unproved = &by_pkg["std.rand"].unproved;
        if targets.iter().all(|t| t.os == StdOs::Windows) {
            saw_win = true;
            assert!(
                rand_unproved
                    .iter()
                    .any(|s| s.contains("std/rand/rand_windows.den:2:")),
                "expected unproved check in rand_windows.den, got: {rand_unproved:?}"
            );
            assert!(
                !rand_unproved
                    .iter()
                    .any(|s| s.contains("rand_linux_arm64.den")),
                "windows set must not include linux_arm64 file"
            );
        } else if targets
            == &[StdTarget {
                os: StdOs::Linux,
                arch: StdArch::Arm64,
            }]
        {
            saw_linux_arm64 = true;
            assert!(
                rand_unproved
                    .iter()
                    .any(|s| s.contains("std/rand/rand_linux_arm64.den:2:")),
                "expected unproved check in rand_linux_arm64.den, got: {rand_unproved:?}"
            );
        } else {
            saw_other_posix = true;
            assert!(
                !rand_unproved
                    .iter()
                    .any(|s| s.contains("rand_windows.den") || s.contains("rand_linux_arm64.den")),
                "other posix targets must not include windows or linux_arm64 files: {rand_unproved:?}"
            );
        }
    }
    assert!(saw_win && saw_linux_arm64 && saw_other_posix);
}

const FROZEN_ENUMS: [(&str, &str); 7] = [
    ("Type", "compiler/sema/src/types.rs"),
    ("HirMethod", "compiler/sema/src/hir.rs"),
    ("HirExprKind", "compiler/sema/src/hir.rs"),
    ("HirForKind", "compiler/sema/src/hir.rs"),
    ("StdIntrinsic", "compiler/sema/src/types.rs"),
    ("MirStmt", "compiler/mir/src/ir/stmt.rs"),
    ("Rvalue", "compiler/mir/src/ir/stmt.rs"),
];

fn skip_rust_trivia_or_literal(bytes: &[u8], i: usize) -> Option<usize> {
    let n = bytes.len();
    if bytes[i] == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
        let mut j = i + 2;
        while j < n && bytes[j] != b'\n' {
            j += 1;
        }
        return Some(j);
    }
    if bytes[i] == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
        let mut j = i + 2;
        let mut depth = 1usize;
        while j + 1 < n && depth > 0 {
            if bytes[j] == b'/' && bytes[j + 1] == b'*' {
                depth += 1;
                j += 2;
            } else if bytes[j] == b'*' && bytes[j + 1] == b'/' {
                depth -= 1;
                j += 2;
            } else {
                j += 1;
            }
        }
        return Some(j);
    }
    if bytes[i] == b'"' {
        let mut j = i + 1;
        while j < n {
            if bytes[j] == b'\\' {
                j += 2;
            } else if bytes[j] == b'"' {
                return Some(j + 1);
            } else {
                j += 1;
            }
        }
        return Some(n);
    }
    if bytes[i] == b'\'' && i + 2 < n && (bytes[i + 2] == b'\'' || bytes[i + 1] == b'\\') {
        let mut j = i + 1;
        while j < n {
            if bytes[j] == b'\\' {
                j += 2;
            } else if bytes[j] == b'\'' {
                return Some(j + 1);
            } else {
                j += 1;
            }
        }
        return Some(n);
    }
    if bytes[i] == b'#' && i + 1 < n && bytes[i + 1] == b'[' {
        let mut j = i + 2;
        let mut depth = 1usize;
        while j < n && depth > 0 {
            if let Some(next) = skip_rust_trivia_or_literal(bytes, j) {
                j = next;
                continue;
            }
            if bytes[j] == b'[' {
                depth += 1;
            } else if bytes[j] == b']' {
                depth -= 1;
            }
            j += 1;
        }
        return Some(j);
    }
    None
}

fn find_pub_enum_open_brace(src: &str, enum_name: &str) -> Result<usize, String> {
    let needle = format!("pub enum {enum_name}");
    let bytes = src.as_bytes();
    let mut search_from = 0usize;
    while let Some(rel) = src[search_from..].find(&needle) {
        let start = search_from + rel;
        let after = start + needle.len();
        let at_line_start = start == 0 || bytes[start - 1] == b'\n';
        let boundary_ok =
            after == bytes.len() || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_');
        if at_line_start && boundary_ok {
            let Some(brace_rel) = src[after..].find('{') else {
                return Err(format!("`pub enum {enum_name}` has no opening brace"));
            };
            return Ok(after + brace_rel + 1);
        }
        search_from = after;
    }
    Err(format!("could not find `pub enum {enum_name}`"))
}

fn extract_rust_enum_variants(src: &str, enum_name: &str) -> Result<Vec<String>, String> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = find_pub_enum_open_brace(src, enum_name)?;
    let mut brace = 1usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut expect_variant = true;
    let mut variants = Vec::new();

    while i < n && brace > 0 {
        if let Some(next) = skip_rust_trivia_or_literal(bytes, i) {
            i = next;
            continue;
        }
        match bytes[i] {
            b'{' => brace += 1,
            b'}' => brace -= 1,
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b',' if brace == 1 && paren == 0 && bracket == 0 => {
                expect_variant = true;
            }
            b if brace == 1
                && paren == 0
                && bracket == 0
                && expect_variant
                && (b.is_ascii_alphabetic() || b == b'_') =>
            {
                let start = i;
                while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                variants.push(src[start..i].to_string());
                expect_variant = false;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if brace != 0 {
        return Err(format!("unclosed `pub enum {enum_name}`"));
    }
    variants.sort();
    Ok(variants)
}

fn parse_frozen_variants_list(text: &str) -> Result<BTreeMap<String, Vec<String>>, String> {
    let mut map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut current: Option<String> = None;
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(rest) = line.strip_prefix('[')
            && let Some(name) = rest.strip_suffix(']')
        {
            if map.contains_key(name) {
                return Err(format!("duplicate section `[{name}]` on line {}", idx + 1));
            }
            map.insert(name.to_string(), Vec::new());
            current = Some(name.to_string());
            continue;
        }
        let Some(ref section) = current else {
            return Err(format!(
                "variant `{line}` on line {} appears before any `[Enum]` section",
                idx + 1
            ));
        };
        let list = map.get_mut(section).unwrap();
        if list.iter().any(|v| v == line) {
            return Err(format!(
                "duplicate variant `{section}::{line}` on line {}",
                idx + 1
            ));
        }
        list.push(line.to_string());
    }
    for list in map.values_mut() {
        list.sort();
    }
    Ok(map)
}

fn check_frozen_variants(
    actual: &BTreeMap<String, Vec<String>>,
    expected: &BTreeMap<String, Vec<String>>,
) -> Result<(), String> {
    let mut added = Vec::new();
    let mut removed = Vec::new();
    let mut section_errors = Vec::new();

    for (name, actual_list) in actual {
        let Some(expected_list) = expected.get(name) else {
            section_errors.push(format!("missing `[{name}]` section in frozen_variants.txt"));
            continue;
        };
        for v in actual_list {
            if !expected_list.contains(v) {
                added.push(format!("{name}::{v}"));
            }
        }
        for v in expected_list {
            if !actual_list.contains(v) {
                removed.push(format!("{name}::{v}"));
            }
        }
    }
    for name in expected.keys() {
        if !actual.contains_key(name) {
            section_errors.push(format!(
                "unexpected `[{name}]` section in frozen_variants.txt"
            ));
        }
    }

    if added.is_empty() && removed.is_empty() && section_errors.is_empty() {
        return Ok(());
    }

    let mut msg = String::new();
    if !added.is_empty() {
        msg.push_str(
            "new compiler enum variant(s) violate principles.md, Constitution 15 (the language stays bare bones; do not add variants without a maintainer's approval):\n",
        );
        for v in &added {
            msg.push_str(&format!("  + {v}\n"));
        }
    }
    if !removed.is_empty() {
        msg.push_str(
            "removed compiler enum variant(s) must also be deleted from compiler/driver/tests/frozen_variants.txt so the freeze list only shrinks:\n",
        );
        for v in &removed {
            msg.push_str(&format!("  - {v}\n"));
        }
    }
    for err in &section_errors {
        msg.push_str(&format!("  ! {err}\n"));
    }
    Err(msg)
}

#[test]
fn tidy_bare_bones_enum_freeze() {
    let root = workspace_root();
    let list_path = root.join("compiler/driver/tests/frozen_variants.txt");
    let list_text = fs::read_to_string(&list_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", list_path.display()));
    let expected = parse_frozen_variants_list(&list_text)
        .unwrap_or_else(|e| panic!("invalid {}: {e}", list_path.display()));

    let mut actual = BTreeMap::new();
    for (enum_name, rel_path) in FROZEN_ENUMS {
        let full = root.join(rel_path);
        let src = fs::read_to_string(&full)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", full.display()));
        let variants = extract_rust_enum_variants(&src, enum_name)
            .unwrap_or_else(|e| panic!("failed to parse {enum_name} in {rel_path}: {e}"));
        actual.insert(enum_name.to_string(), variants);
    }

    if let Err(err) = check_frozen_variants(&actual, &expected) {
        panic!("bare-bones enum freeze failed:\n{err}");
    }
}

#[test]
fn tidy_bare_bones_enum_freeze_unit() {
    let sample = r#"
// pub enum Fake { Ignored }
pub enum Demo {
    /// Doc comment mentioning Fake, Other
    Unit,
    #[allow(dead_code)]
    Tuple(Option<Vec<u8>>, &'static str),
    /* nested /* block */ comment */
    Struct {
        a: usize,
        b: (i32, i32),
        c: char,
    },
    WithChar(char),
}
"#;
    let parsed = extract_rust_enum_variants(sample, "Demo").expect("parse Demo");
    assert_eq!(parsed, vec!["Struct", "Tuple", "Unit", "WithChar"]);

    let expected =
        parse_frozen_variants_list("[Demo]\nStruct\nTuple\nUnit\nWithChar\n").expect("parse list");
    let mut actual = BTreeMap::new();
    actual.insert("Demo".to_string(), parsed);
    assert!(check_frozen_variants(&actual, &expected).is_ok());

    let mut with_new = actual.clone();
    with_new
        .get_mut("Demo")
        .unwrap()
        .push("MapBuiltIn".to_string());
    let add_err = check_frozen_variants(&with_new, &expected).unwrap_err();
    assert!(
        add_err.contains("principles.md, Constitution 15") && add_err.contains("Demo::MapBuiltIn"),
        "expected Constitution 15 error for added variant, got:\n{add_err}"
    );

    let mut with_removed = actual.clone();
    with_removed
        .get_mut("Demo")
        .unwrap()
        .retain(|v| v != "Tuple");
    let rem_err = check_frozen_variants(&with_removed, &expected).unwrap_err();
    assert!(
        rem_err.contains("frozen_variants.txt") && rem_err.contains("Demo::Tuple"),
        "expected shrink-list error for removed variant, got:\n{rem_err}"
    );
}

/// The C runtime headers, in the order a program gets their parts.
const RUNTIME_HEADERS: &[&str] = &[
    "win_console.h",
    "base.h",
    "preamble.h",
    "trap.h",
    "stack.h",
    "alloc.h",
    "cap.h",
    "mem.h",
    "std.h",
    "float.h",
    "ryu.h",
    "wuffs.h",
    "fmt.h",
];

/// What the runtime expects the generated C to declare before `mem.h`.
const RUNTIME_STUBS: &str = "\
typedef struct { const char *data; intptr_t len; void *alloc; } denim_rt_str;
typedef struct denim_rt_user_alloc_header denim_rt_user_alloc_header;
typedef struct { uint8_t *(*fn)(void *, uint8_t *, intptr_t, intptr_t); void *env; } denim_rt_stub_alloc_fn;
typedef struct { uint8_t *(*fn)(void *, uint8_t *, uint8_t *, intptr_t, intptr_t, intptr_t); void *env; } denim_rt_stub_resize_fn;
typedef struct { void (*fn)(void *, uint8_t *, uint8_t *, intptr_t, intptr_t); void *env; } denim_rt_stub_free_fn;
struct denim_rt_user_alloc_header {
    const denim_rt_alloc_vtable *f_vt;
    bool f_busy;
    denim_rt_stub_alloc_fn f_alloc_fn;
    denim_rt_stub_resize_fn f_resize_fn;
    denim_rt_stub_free_fn f_free_fn;
};
";

/// Every part of the C runtime compiles as strict C11. Parts that are alternatives of each
/// other cannot be in one translation unit, so there are two, and each leaves one set out.
#[test]
fn tidy_c_runtime() {
    if !common::clang_runs() {
        eprintln!("skipping tidy_c_runtime: clang not found");
        return;
    }
    let dir = workspace_root().join("compiler/cgen/runtime");
    let mut names: Vec<String> = Vec::new();
    for header in RUNTIME_HEADERS {
        let text = fs::read_to_string(dir.join(header)).expect("read runtime header");
        for line in text.lines() {
            if let Some(name) = line.trim().strip_prefix("#ifdef DENIM_USE_") {
                names.push(name.to_string());
            }
        }
    }
    let count = fs::read_dir(&dir).expect("runtime folder").count();
    assert_eq!(count, RUNTIME_HEADERS.len(), "add new headers to the list");

    let mut unit = String::from("#include <stdarg.h>\n#include <stdbool.h>\n");
    unit.push_str("#include <stddef.h>\n#include <stdint.h>\n");
    for header in RUNTIME_HEADERS {
        if *header == "mem.h" {
            unit.push_str(RUNTIME_STUBS);
        }
        unit.push_str(&format!("#include \"{header}\"\n"));
    }
    let tmp = common::temp_dir("tidy_c_runtime");
    let tmp = tmp.path();
    let source = tmp.join("runtime.c");
    fs::write(&source, unit).expect("write the translation unit");

    let first = [
        "STATIC_STR_HDR_ONLY",
        "CUR_ALLOC_HEAP",
        "ALLOC_FROM_NOTHING",
    ];
    let second = [
        "STATIC_STR",
        "CUR_ALLOC_CTX",
        "ALLOC_FROM",
        "SIM_STREAM",
        "OOM_TRAPS",
    ];
    for left_out in [&first[..], &second[..]] {
        for platform in ["-DDENIM_CHECK_LEAKS", "-DDENIM_LINUX_SYSCALLS"] {
            let out = Command::new("clang")
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"])
                // Here no program calls them. The corpus compiles the parts a program does
                // get with this warning on.
                .arg("-Wno-unused-function")
                .args(["-c", "-o"])
                .arg(tmp.join("runtime.o"))
                .arg(format!("-I{}", dir.display()))
                .arg(platform)
                .args(
                    names
                        .iter()
                        .filter(|n| !left_out.contains(&n.as_str()))
                        .map(|n| format!("-DDENIM_USE_{n}")),
                )
                .arg(&source)
                .output()
                .expect("run clang");
            assert!(
                out.status.success(),
                "tidy failed: the C runtime does not compile cleanly ({platform}):\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}
