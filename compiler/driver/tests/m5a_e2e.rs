//! Regression tests for M5a: multi-file arena escape line numbers, CLI honesty, and `--emit-c`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-m5a-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn m5a_arena_escape_in_two_package_m4_tour_names_local_alloc_line() {
    let dir = temp_dir("m4-tour-escape");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(&helper_dir).expect("mkdir helper");
    fs::create_dir_all(&app_dir).expect("mkdir app");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("lib.pk"),
        "\
use std.fs

pub fn load(path: string) -> Result[string, fs.Error] {
    return fs.read(path)
}
",
    )
    .expect("write helper/lib.pk");

    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
helper = { path = \"../helper\", allow = [\"fs\"] }
",
    )
    .expect("write app manifest");
    // Exact `archive/tours/m4.md` "The escape" program:
    // L20: with Alloc(arena) {
    // L21:     msg := "config has {n} bytes"
    // L23:     last = msg
    // L27: print(last)
    fs::write(
        app_dir.join("main.pk"),
        "\
use std.fake
use std.mem
use helper

enum ConfigErr { Empty }

fn read_config() -> Result[int, _] {
    text := helper.load(\"cfg.txt\")?
    if text.len == 0 { return Err(ConfigErr.Empty) }
    return Ok(text.len)
}

fn main() -> Result[void, _] {
    mut disk := fake.Disk.new()
    disk.add(\"cfg.txt\", \"port=80\")
    mut last := \"\"
    with Fs(disk.fs()) {
        n := read_config()?
        with arena := mem.Arena.new(4096) {
            with Alloc(arena) {
                msg := \"config has {n} bytes\"
                print(msg)
                last = msg
            }
        }
    }
    print(last)
    return Ok()
}
",
    )
    .expect("write app/main.pk");

    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("proto check .");
    let _ = fs::remove_dir_all(&dir);
    assert!(!out.status.success(), "expected arena escape error");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let expected = "\
main.pk:23:24: value cannot leave the arena block
    23 │                 last = msg
       │                        ^^^ allocated in the arena on line 21; arena block starts on line 20
   fix │                 last = msg.clone_in(mem.heap)
";
    assert_eq!(stderr, expected, "exact diagnostic mismatch:\n{stderr}");
}

#[test]
fn m5a_help_lists_only_built_commands_and_unknown_rejects_unbuilt() {
    let proto = env!("CARGO_BIN_EXE_proto");
    let out = Command::new(proto)
        .arg("--help")
        .output()
        .expect("proto --help");
    assert!(out.status.success(), "expected --help to succeed");
    let help = String::from_utf8_lossy(&out.stdout);
    for cmd in ["build", "run", "test", "check", "report", "fmt", "fix"] {
        assert!(
            help.contains(&format!("  {cmd} ")),
            "expected built command `{cmd}` in --help:\n{help}"
        );
    }
    assert!(
        help.contains("--emit-c"),
        "expected `--emit-c` in --help:\n{help}"
    );
    for unbuilt in ["  new ", "  add ", "--sim"] {
        assert!(
            !help.contains(unbuilt),
            "unexpected unbuilt item `{unbuilt}` in --help:\n{help}"
        );
    }

    for removed in ["new", "add"] {
        let bad = Command::new(proto)
            .arg(removed)
            .output()
            .expect("run removed command");
        assert_eq!(bad.status.code(), Some(2));
        let stderr = String::from_utf8_lossy(&bad.stderr);
        assert!(
            stderr.contains(&format!("unknown command `{removed}`")),
            "expected unknown command for `{removed}`, got:\n{stderr}"
        );
    }
}

#[test]
fn m5a_build_emit_c_writes_c_file_and_builds_runnable_binary() {
    let dir = temp_dir("emit-c");
    let src = dir.join("hello.pk");
    let c_out = dir.join("hello.c");
    let bin_out = dir.join("hello");
    fs::write(
        &src,
        "fn add(a: int, b: int) -> int {\n    return a + b\n}\nfn main() {\n    print(\"{add(20, 22)}\")\n}\n",
    )
    .expect("write hello.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let build = Command::new(proto)
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_out.to_str().unwrap(),
            "-o",
            bin_out.to_str().unwrap(),
        ])
        .output()
        .expect("proto build --emit-c");
    assert!(
        build.status.success(),
        "build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(c_out.exists(), "expected emitted C file at {}", c_out.display());
    let c_text = fs::read_to_string(&c_out).expect("read emitted C");
    assert!(
        c_text.contains("proto_fn_add") && c_text.contains("int main("),
        "unexpected emitted C contents:\n{c_text}"
    );

    let run = Command::new(&bin_out).output().expect("run built binary");
    assert!(run.status.success(), "built binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n");

    let missing_arg = Command::new(proto)
        .args(["build", src.to_str().unwrap(), "--emit-c"])
        .output()
        .expect("proto build --emit-c missing arg");
    assert_eq!(missing_arg.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&missing_arg.stderr)
            .contains("missing output path after `--emit-c`")
    );

    let _ = fs::remove_dir_all(&dir);
}
