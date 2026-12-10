//! Workspace hygiene checks: formatting (`cargo fmt --check`), pending snapshots and stray binaries, and trusted core report.

mod common;

use std::fs;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::Command;

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("proto-lang workspace root")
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
        } else if matches!(path.extension().and_then(|s| s.to_str()), Some("rs" | "pk")) {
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
fn tidy_proto_fmt_check() {
    let root = workspace_root();
    let mut args = vec!["fmt", "--check", "std", "tests/run", "tests/ports"];
    if root.join("../editor/lsp").is_dir() {
        args.push("../editor/lsp");
    }
    let out = common::proto_cmd()
        .current_dir(&root)
        .args(&args)
        .output()
        .expect("run `proto fmt --check`");
    assert!(
        out.status.success(),
        "tidy failed: `proto fmt --check` reported unformatted files:\n{}{}",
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
    let lower_lib_path = root.join("compiler/lower/src/lib.rs");
    let const_eval_path = root.join("compiler/sema/src/checker/const_eval.rs");
    let forall_lines = count_non_test_rust_lines(&forall_path);
    let elems_lines = count_non_test_rust_lines(&elems_path);
    let lower_lib_lines = count_non_test_rust_lines(&lower_lib_path);
    let const_array_rule_lines =
        count_rust_fn_lines(&const_eval_path, "infer_const_int_array_elem_rule");
    let assume_total = forall_lines + elems_lines + lower_lib_lines + const_array_rule_lines;
    let prove_lines = count_non_test_rust_lines(&root.join("compiler/prove/src"));
    let core_total = check_lines + certify_lines + lower_del_lines;

    eprintln!(
        "tidy: trusted core = {core_total} lines (check: {check_lines}, certify: {certify_lines}, lower/delete_checks.rs: {lower_del_lines}); assumption sources = {assume_total} lines (mir/lower/contracts/forall.rs: {forall_lines}, mir/lower/contracts/elems.rs: {elems_lines}, lower/src/lib.rs: {lower_lib_lines}, sema/checker/const_eval.rs::infer_const_int_array_elem_rule: {const_array_rule_lines}); prove (untrusted): {prove_lines} lines"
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
            !deps_section.contains("proto-prove"),
            "trusted-core / assumption-source crate `compiler/{crate_name}` must not depend on `proto-prove` in [dependencies]"
        );
    }

    let del_src = fs::read_to_string(&lower_del_path).expect("read delete_checks.rs");
    assert!(
        del_src.contains("certified: true") && !del_src.contains("proved: true"),
        "compiler/lower/src/delete_checks.rs must delete only `certified: true` checks"
    );
}
