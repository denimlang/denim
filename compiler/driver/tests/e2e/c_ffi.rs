//! End-to-end tests for calling C: `[c.name]` sections, `facts/` files, the generated
//! shims, a package's own `c/` folder, `caps [..]` and what `denim report` lists.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use crate::common::{TestDir, clang_available, denim_cmd, temp_dir};

fn write_tree(name: &str, files: &[(&str, &str)]) -> TestDir {
    let dir = temp_dir(name);
    for (path, content) in files {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create dir");
        fs::write(path, content).expect("write file");
    }
    dir
}

fn denim(dir: &Path, args: &[&str]) -> Output {
    denim_cmd()
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run denim")
}

fn text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn assert_ok(dir: &Path, args: &[&str]) -> String {
    let out = denim(dir, args);
    assert!(
        out.status.success(),
        "`denim {}` failed:\n{}",
        args.join(" "),
        text(&out)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn assert_fails(dir: &Path, args: &[&str], expected: &[&str]) {
    let out = denim(dir, args);
    let all = text(&out);
    assert!(
        !out.status.success(),
        "`denim {}` succeeded:\n{all}",
        args.join(" ")
    );
    for part in expected {
        assert!(all.contains(part), "expected `{part}` in:\n{all}");
    }
}

/// Builds the C the driver emits, shims and `c/` files with `AddressSanitizer`, and runs it.
fn run_sanitized(dir: &Path, c_files: &[&str], libs: &[&str]) -> String {
    let run = sanitized_output(dir, c_files, libs);
    assert!(
        run.status.success(),
        "sanitized run failed:\n{}",
        text(&run)
    );
    String::from_utf8_lossy(&run.stdout).into_owned()
}

fn sanitized_output(dir: &Path, c_files: &[&str], libs: &[&str]) -> Output {
    assert_ok(dir, &["build", "--emit-c", "san.c"]);
    let mut cc = Command::new("clang");
    cc.current_dir(dir).args([
        "-std=c11",
        "-g",
        "-fno-strict-aliasing",
        "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all",
        "-DDENIM_CHECK_LEAKS",
        "-Ic",
        "san.c",
    ]);
    for entry in fs::read_dir(dir).expect("read dir") {
        let name = entry
            .expect("entry")
            .file_name()
            .to_string_lossy()
            .into_owned();
        if name.starts_with("san.ext_") {
            cc.arg(name);
        }
    }
    cc.args(c_files).args(libs.iter().map(|l| format!("-l{l}")));
    let out = cc.args(["-o", "san_bin"]).output().expect("clang");
    assert!(out.status.success(), "clang failed:\n{}", text(&out));
    Command::new(dir.join("san_bin"))
        .current_dir(dir)
        .env("DENIM_C_TEST_VAR", "7")
        .output()
        .expect("run")
}

const ROOT_TOML: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\n";

const ZLIB_TOML: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n\
    [c.zlib]\nheaders = [\"zlib.h\"]\nlibs = [\"z\"]\n\n\
    [c.sys]\nheaders = [\"fcntl.h\", \"unistd.h\", \"stdlib.h\", \"local.h\"]\n";

const ZLIB_FACTS: &str = "\
extern fn crc32(crc: c_ulong, buf: RawPtr[u8], len: c_uint) -> c_ulong {
    caps []
}
extern fn compress2(dest: RawMutPtr[u8], size: RawMutPtr[c_ulong], src: RawPtr[u8], n: c_ulong, level: c_int) -> c_int {
    caps []
}
extern fn uncompress(dest: RawMutPtr[u8], size: RawMutPtr[c_ulong], src: RawPtr[u8], n: c_ulong) -> c_int {
    caps []
}
";

const SYS_FACTS: &str = "\
extern fn open(path: RawPtr[c_char], flags: c_int) -> c_int {
    caps [fs]
}
extern fn close(fd: c_int) -> c_int {
    caps [fs]
}
extern fn malloc(n: c_size) -> Option[RawMutPtr[void]] {
    caps []
}
extern fn free(p: RawMutPtr[void]) {
    caps []
}
extern fn getenv(name: RawPtr[c_char]) -> Option[RawPtr[c_char]] {
    caps [vars]
}
extern fn atoi(s: RawPtr[c_char]) -> c_int {
    caps []
}
extern fn is_positive(x: c_int) -> c_int {
    caps []
}
extern fn is_null(p: Option[RawPtr[c_int]]) -> bool {
    caps []
}
extern fn store(out: RawMutPtr[c_long], v: c_long) {
    caps []
}
extern fn half(x: f64) -> f32 {
    caps []
}
";

const LOCAL_H: &str = "\
#include <stdbool.h>
#include <stddef.h>
#define is_positive(x) ((x) > 0)
static inline bool is_null(const int *p) { return p == NULL; }
void store(long *out, long v);
static inline float half(double x) { return (float)(x / 2); }
";

const LOCAL_C: &str = "#include \"local.h\"\nvoid store(long *out, long v) { *out = v; }\n";

const ZLIB_MAIN: &str = r#"
use zlib
use sys

fn main() {
    data := [..]u8{104, 101, 108, 108, 111}
    sum := unsafe { zlib.crc32(0, data.as_ptr(), c_uint(data.len)) }
    print("crc={u64(sum)}")

    mut packed := [128]u8{}
    mut packed_len := c_ulong(128)
    rc := unsafe {
        zlib.compress2(packed.as_mut_ptr(), RawMutPtr(packed_len), data.as_ptr(), c_ulong(data.len), 9)
    }
    mut plain := [128]u8{}
    mut plain_len := c_ulong(128)
    rc2 := unsafe {
        zlib.uncompress(plain.as_mut_ptr(), RawMutPtr(plain_len), packed.as_ptr(), packed_len)
    }
    print("rc={rc} {rc2} len={plain_len} last={plain[4]}")

    path := "package.toml"
    fd := unsafe { sys.open(path.as_ptr().cast[c_char](), 0) }
    print("opened={fd >= 0}")
    if fd >= 0 {
        _ := unsafe { sys.close(fd) }
    }

    p := unsafe { sys.malloc(16) } or { return }
    unsafe {
        q := p.cast[u8]()
        q.write(42)
        print("byte={q.read()}")
        sys.free(p)
    }

    name := "DENIM_C_TEST_VAR"
    value := unsafe { sys.getenv(name.as_ptr().cast[c_char]()) }
    switch value {
        case Some(s): print("var={unsafe { sys.atoi(s) }}")
        case None: print("unset")
    }

    mut slot := c_long(1)
    unsafe {
        sys.store(RawMutPtr(slot), 9)
        print("macro={sys.is_positive(3)} null={sys.is_null(None)} half={sys.half(3.0)}")
    }
    print("slot={slot}")
}
"#;

const ZLIB_OUTPUT: &str = "crc=907060870\nrc=0 0 len=5 last=111\nopened=true\nbyte=42\n\
    var=7\nmacro=1 null=true half=1.5\nslot=9\n";

#[test]
fn c_calls_run_in_debug_release_and_sanitized_builds() {
    if !clang_available() {
        return;
    }
    let dir = write_tree(
        "c_round_trip",
        &[
            ("package.toml", ZLIB_TOML),
            ("facts/zlib.facts", ZLIB_FACTS),
            ("facts/sys.facts", SYS_FACTS),
            ("c/local.h", LOCAL_H),
            ("c/local.c", LOCAL_C),
            ("src/main.den", ZLIB_MAIN),
        ],
    );
    for mode in ["--debug", "--release"] {
        let out = denim_cmd()
            .args(["run", mode])
            .env("DENIM_C_TEST_VAR", "7")
            .current_dir(dir.path())
            .output()
            .expect("run denim");
        assert!(out.status.success(), "{mode} failed:\n{}", text(&out));
        assert_eq!(String::from_utf8_lossy(&out.stdout), ZLIB_OUTPUT, "{mode}");
    }
    assert_eq!(
        run_sanitized(dir.path(), &["c/local.c"], &["z"]),
        ZLIB_OUTPUT
    );
    let report = assert_ok(dir.path(), &["report", "--short"]);
    for part in [
        "13 C calls",
        "C calls",
        "zlib.crc32",
        "assumed about C",
        "`sys.open` uses only `fs`",
        "`zlib.crc32` uses no capability",
        "hand-written C, compiled but not checked",
    ] {
        assert!(report.contains(part), "expected `{part}` in:\n{report}");
    }
}

const SIZE_FACTS: &str = "\
extern fn file_size(path: RawPtr[c_char]) -> i64 {
    caps [fs]
}
";
const SIZE_C: &str = "\
#include <sys/stat.h>
#include \"size.h\"
int64_t file_size(const char *path) {
    struct stat st;
    return stat(path, &st) == 0 ? (int64_t)st.st_size : -1;
}
";
const SIZE_H: &str = "#include <stdint.h>\nint64_t file_size(const char *path);\n";
const SIZE_LIB: &str = "\
use sys

pub fn size_of_file(path: string) -> i64 {
    return unsafe { sys.file_size(path.as_ptr().cast[c_char]()) }
}
";
const SIZE_MAIN: &str = "\
use fsz

fn main() {
    size := fsz.size_of_file(\"data\")
    print(\"size={size}\")
}
";

fn size_tree(name: &str, allow: &str) -> TestDir {
    let app = format!("{ROOT_TOML}\n[deps]\nfsz = {{ path = \"../fsz\"{allow} }}\n");
    write_tree(
        name,
        &[
            ("app/package.toml", app.as_str()),
            ("app/src/main.den", SIZE_MAIN),
            ("app/data", "12345"),
            (
                "fsz/package.toml",
                "[package]\nname = \"fsz\"\nversion = \"0.1.0\"\n\n[c.sys]\nheaders = [\"size.h\"]\n",
            ),
            ("fsz/facts/sys.facts", SIZE_FACTS),
            ("fsz/c/size.h", SIZE_H),
            ("fsz/c/size.c", SIZE_C),
            ("fsz/src/lib.den", SIZE_LIB),
        ],
    )
}

#[test]
fn c_dependency_with_hand_written_c_needs_only_its_declared_caps() {
    if !clang_available() {
        return;
    }
    let dir = size_tree("c_dep_fs", ", allow = [\"fs\"]");
    let app = dir.path().join("app");
    assert_eq!(assert_ok(&app, &["run"]), "size=5\n");
    let lock = fs::read_to_string(app.join("package.lock")).expect("lockfile");
    assert!(
        lock.contains("caps = [\"fs:read\", \"fs:write\"]"),
        "{lock}"
    );
    let report = assert_ok(&app, &["report", "--short"]);
    assert!(
        report.contains("`sys.file_size` uses only `fs`"),
        "{report}"
    );

    // A changed `c/` file is rebuilt, once the lockfile accepts it.
    fs::write(
        dir.path().join("fsz/c/size.c"),
        SIZE_C.replace("-1;", "-1 + 0;").replace("? (", "? 1 + ("),
    )
    .expect("write c");
    fs::remove_file(app.join("package.lock")).expect("remove lock");
    assert_eq!(assert_ok(&app, &["run"]), "size=6\n");
}

#[test]
fn c_dependency_without_allow_is_refused() {
    let dir = size_tree("c_dep_none", "");
    assert_fails(
        &dir.path().join("app"),
        &["check"],
        &["package `fsz` uses `fs`", "not allowed by `package.toml`"],
    );
}

#[test]
fn c_two_libraries_may_declare_the_same_function_name() {
    if !clang_available() {
        return;
    }
    let dep = |name: &str, value: u32| {
        (
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[c.lib]\nheaders = [\"{name}.h\"]\n"
            ),
            format!("static inline int f(void) {{ return {value}; }}\n"),
            "use lib\n\npub fn get() -> int {\n    return unsafe { int(lib.f()) }\n}\n".to_string(),
        )
    };
    let (one_toml, one_h, one_lib) = dep("one", 1);
    let (two_toml, two_h, two_lib) = dep("two", 2);
    let facts = "extern fn f() -> c_int {\n    caps []\n}\n";
    let app = format!(
        "{ROOT_TOML}\n[deps]\none = {{ path = \"../one\" }}\ntwo = {{ path = \"../two\" }}\n"
    );
    let dir = write_tree(
        "c_same_name",
        &[
            ("app/package.toml", &app),
            (
                "app/src/main.den",
                "use one\nuse two\n\nfn main() {\n    a := one.get()\n    b := two.get()\n    print(\"{a} {b}\")\n}\n",
            ),
            ("one/package.toml", &one_toml),
            ("one/c/one.h", &one_h),
            ("one/facts/lib.facts", facts),
            ("one/src/lib.den", &one_lib),
            ("two/package.toml", &two_toml),
            ("two/c/two.h", &two_h),
            ("two/facts/lib.facts", facts),
            ("two/src/lib.den", &two_lib),
        ],
    );
    assert_eq!(assert_ok(&dir.path().join("app"), &["run"]), "1 2\n");
}

#[test]
fn c_calls_work_in_test_blocks() {
    if !clang_available() {
        return;
    }
    let dir = write_tree(
        "c_test_blocks",
        &[
            (
                "package.toml",
                &format!("{ROOT_TOML}\n[c.lib]\nheaders = [\"h.h\"]\n"),
            ),
            (
                "c/h.h",
                "static inline int twice(int x) { return 2 * x; }\n",
            ),
            (
                "facts/lib.facts",
                "extern fn twice(x: c_int) -> c_int {\n    caps []\n}\n",
            ),
            (
                "src/main.den",
                "use lib\n\nfn main() {}\n\ntest \"twice\" {\n    four := unsafe { lib.twice(2) }\n    assert(four == 4)\n}\n",
            ),
        ],
    );
    let out = assert_ok(dir.path(), &["test"]);
    assert!(out.contains("1 passed"), "{out}");
}

/// A package binding one function `f` from its own header.
fn one_function(name: &str, header: &str, facts: &str, body: &str) -> TestDir {
    let toml = format!("{ROOT_TOML}\n[c.lib]\nheaders = [\"h.h\"]\n");
    let header = format!("#include <stddef.h>\n#include <stdint.h>\n{header}\n");
    let main = format!("use lib\n\nfn main() {{\n    {body}\n}}\n");
    write_tree(
        name,
        &[
            ("package.toml", &toml),
            ("c/h.h", &header),
            ("facts/lib.facts", facts),
            ("src/main.den", &main),
        ],
    )
}

#[test]
fn c_declarations_that_do_not_match_the_header_are_rejected() {
    if !clang_available() {
        return;
    }
    let call = "_ := unsafe { lib.f(1) }";
    let cases: &[(&str, &str, &str, &[&str])] = &[
        (
            "narrowed_parameter",
            "static inline int64_t f(int32_t x) { return x; }",
            "extern fn f(x: i64) -> i64",
            &["does not match its header", "loses integer precision"],
        ),
        (
            "wrong_sign",
            "static inline int f(uint32_t x) { return (int)x; }",
            "extern fn f(x: c_int) -> c_int",
            &["does not match its header", "signedness"],
        ),
        (
            "widened_result",
            "static inline int f(int x) { return x; }",
            "extern fn f(x: c_int) -> i64",
            &["C `f` does not return `i64`"],
        ),
        (
            "bool_for_int",
            "static inline int f(int x) { return x; }",
            "extern fn f(x: c_int) -> bool",
            &["C `f` does not return `bool`"],
        ),
        (
            "typed_pointer_for_void",
            "static inline void *f(int x) { (void)x; return NULL; }",
            "extern fn f(x: c_int) -> Option[RawMutPtr[u8]]",
            &["C `f` returns `void *`", "RawMutPtr[void]"],
        ),
        (
            "dropped_const",
            "static inline const char *f(int x) { (void)x; return \"\"; }",
            "extern fn f(x: c_int) -> RawMutPtr[c_char]",
            &["C `f` does not return `RawMutPtr[c_char]`"],
        ),
    ];
    for (name, header, facts, expected) in cases {
        let dir = one_function(&format!("c_{name}"), header, facts, call);
        let mut wanted = vec!["facts/lib.facts:1:"];
        wanted.extend_from_slice(expected);
        assert_fails(dir.path(), &["build"], &wanted);
    }
    let dir = one_function(
        "c_no_result",
        "static inline int f(int x) { return x; }",
        "extern fn f(x: c_int)",
        "unsafe { lib.f(1) }",
    );
    assert_fails(
        dir.path(),
        &["build"],
        &[
            "C `f` returns a value, but its `extern fn` declares none",
            "declare the result, and discard it at the call",
        ],
    );
}

#[test]
fn c_wrong_zlib_declarations_are_rejected() {
    if !clang_available() {
        return;
    }
    for (name, facts, expected) in [
        (
            "c_zlib_length",
            "extern fn crc32(crc: c_ulong, buf: RawPtr[u8], len: c_ulong) -> c_ulong",
            "loses integer precision",
        ),
        (
            "c_zlib_result",
            "extern fn crc32(crc: c_ulong, buf: RawPtr[u8], len: c_uint) -> c_uint",
            "C `crc32` does not return `u32`",
        ),
    ] {
        let dir = write_tree(
            name,
            &[
                (
                    "package.toml",
                    &format!("{ROOT_TOML}\n[c.zlib]\nheaders = [\"zlib.h\"]\nlibs = [\"z\"]\n"),
                ),
                ("facts/zlib.facts", facts),
                (
                    "src/main.den",
                    "use zlib\n\nfn main() {\n    data := [2]u8{}\n    _ := unsafe { zlib.crc32(0, data.as_ptr(), 2) }\n}\n",
                ),
            ],
        );
        assert_fails(dir.path(), &["build"], &["facts/zlib.facts:1:", expected]);
    }
}

#[test]
fn c_checks_reject_bad_calls_types_and_facts() {
    let header = "static inline int f(int x) { return x; }";
    let good = "extern fn f(x: c_int) -> c_int";
    let cases: &[(&str, &str, &str, &[&str])] = &[
        (
            "outside_unsafe",
            good,
            "_ := lib.f(1)",
            &["calling the C function `lib.f` requires an `unsafe` block"],
        ),
        (
            "argument_type",
            good,
            "x := i64(1)\n    _ := unsafe { lib.f(x) }",
            &["expected `i32`"],
        ),
        (
            "unsupported_type",
            "extern fn f(x: string) -> int",
            "",
            &[
                "`string` cannot be passed to or from C",
                "`int` cannot be passed to or from C",
            ],
        ),
        (
            "c_arithmetic",
            "extern fn f(x: c_long) -> c_long",
            "_ := unsafe { lib.f(1) } + 1",
            &["arithmetic is not allowed on `c_long`"],
        ),
        (
            "requirement",
            "extern fn f(x: c_int) -> c_int {\n    assert(x > 1)\n}",
            "_ := unsafe { lib.f(1) }",
            &["call violates requirement of `f`: `x > 1`"],
        ),
        (
            "release_fn",
            "extern fn f(x: c_int) -> c_int {\n    release free\n}",
            "",
            &["`release fn` is not built yet"],
        ),
        (
            "unknown_capability",
            "extern fn f(x: c_int) -> c_int {\n    caps [disk]\n}",
            "",
            &["unknown capability `disk`"],
        ),
    ];
    for (name, facts, body, expected) in cases {
        let dir = one_function(&format!("c_{name}"), header, facts, body);
        assert_fails(dir.path(), &["check"], expected);
    }
}

#[test]
fn c_false_promises_trap() {
    if !clang_available() {
        return;
    }
    let header = "static inline int f(int x) { return -x; }";
    for (name, facts, expected) in [
        (
            "c_false_defer",
            "extern fn f(x: c_int) -> c_int {\n    defer assert(x == 0)\n}",
            "promise failed: x == 0",
        ),
        (
            "c_false_return_rule",
            "extern fn f(x: c_int) -> c_int in 0..=10",
            "rule failed: result in 0..=10",
        ),
    ] {
        let dir = one_function(name, header, facts, "_ := unsafe { lib.f(1) }");
        assert_fails(dir.path(), &["run"], &[expected]);
    }
}

#[test]
fn c_package_setup_errors() {
    let facts = "extern fn f() -> c_int\n";
    let main = "fn main() {}\n";
    let toml = |section: &str| format!("{ROOT_TOML}\n{section}\n");
    let good = toml("[c.lib]\nheaders = [\"h.h\"]");
    for (name, manifest, has_facts, expected) in [
        (
            "c_facts_without_section",
            ROOT_TOML.to_string(),
            true,
            "has no `[c.lib]` section",
        ),
        (
            "c_section_without_facts",
            good.clone(),
            false,
            "`[c.lib]` has no facts file",
        ),
        (
            "c_bad_header",
            toml("[c.lib]\nheaders = [\"h.h>\\n#define x\"]"),
            true,
            "is not a header name",
        ),
        (
            "c_bad_library",
            toml("[c.lib]\nheaders = [\"h.h\"]\nlibs = [\"z -o /tmp/x\"]"),
            true,
            "is not a library name",
        ),
    ] {
        let mut files = vec![("package.toml", manifest.as_str()), ("src/main.den", main)];
        if has_facts {
            files.push(("facts/lib.facts", facts));
        }
        let dir = write_tree(name, &files);
        assert_fails(dir.path(), &["check"], &[expected]);
    }

    let clash = format!("{good}\n[deps]\nlib = {{ path = \"lib\" }}\n");
    let dir = write_tree(
        "c_name_clash",
        &[
            ("package.toml", &clash),
            ("src/main.den", main),
            ("facts/lib.facts", facts),
            (
                "lib/package.toml",
                "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
            ),
            ("lib/src/lib.den", "pub fn g() {}\n"),
        ],
    );
    assert_fails(
        dir.path(),
        &["check"],
        &["the Denim package `lib`", "the C package `[c.lib]`"],
    );
}

#[test]
fn c_missing_header_is_reported() {
    if !clang_available() {
        return;
    }
    let dir = write_tree(
        "c_missing_header",
        &[
            (
                "package.toml",
                &format!("{ROOT_TOML}\n[c.lib]\nheaders = [\"no_such_header.h\"]\n"),
            ),
            ("facts/lib.facts", "extern fn f() -> c_int\n"),
            (
                "src/main.den",
                "use lib\n\nfn main() {\n    _ := unsafe { lib.f() }\n}\n",
            ),
        ],
    );
    assert_fails(
        dir.path(),
        &["build"],
        &["'no_such_header.h' file not found", "`[c.lib]`"],
    );
}

/// What C returns or writes is unknown: nothing about it may be proved away.
#[test]
fn c_results_and_writes_are_not_assumed() {
    if !clang_available() {
        return;
    }
    let header = "static inline long f(int *p) { if (p) *p = 5; return 1L << 40; }\n\
        static inline char g(void) { return (char)-56; }";
    let facts = "extern fn f(p: Option[RawMutPtr[c_int]]) -> c_long\nextern fn g() -> c_char";
    for (name, body, expected) in [
        (
            "c_written_local",
            "mut x := c_int(1)\n    _ := unsafe { lib.f(Some(RawMutPtr(x))) }\n    assert(x == 1)",
            "assertion failed: x == 1 (x = 5)",
        ),
        (
            "c_wide_long",
            "y := i64(unsafe { lib.f(None) })\n    assert(y <= 2147483647)",
            "assertion failed: y <= 2147483647",
        ),
        (
            "c_char_converted_to_unsigned",
            "c := unsafe { lib.g() }\n    print(u8(c))",
            "out of range for u8",
        ),
    ] {
        // A `char` of -56 is 200 where `char` is unsigned, which fits in `u8`.
        if name == "c_char_converted_to_unsigned"
            && cfg!(not(any(target_arch = "x86_64", target_vendor = "apple")))
        {
            continue;
        }
        let dir = one_function(name, header, facts, body);
        assert_fails(dir.path(), &["run"], &[expected]);
    }
}

/// C that keeps a pointer it is given and writes through it in a later call.
const KEEP_H: &str = "\
#include <stdint.h>
void keep(int32_t *p);
void keep_const(const int32_t *p);
void keep_addr(uint64_t a);
void poke(void);
";
const KEEP_C: &str = "\
#include \"keep.h\"
static int32_t *kept;
void keep(int32_t *p) { kept = p; }
void keep_const(const int32_t *p) { kept = (int32_t *)p; }
void keep_addr(uint64_t a) { kept = (int32_t *)(uintptr_t)a; }
void poke(void) { if (kept) *kept = 1000000; }
";
const KEEP_FACTS: &str = "\
extern fn keep(p: RawMutPtr[i32]) {
    caps []
}
extern fn keep_const(p: RawPtr[i32]) {
    caps []
}
extern fn keep_addr(a: u64) {
    caps []
}
extern fn poke() {
    caps []
}
";

fn keep_tree(name: &str, program: &str) -> TestDir {
    let toml = format!("{ROOT_TOML}\n[c.keep]\nheaders = [\"keep.h\"]\n");
    let main = format!("use keep\n\n{program}");
    write_tree(
        name,
        &[
            ("package.toml", &toml),
            ("c/keep.h", KEEP_H),
            ("c/keep.c", KEEP_C),
            ("facts/keep.facts", KEEP_FACTS),
            ("src/main.den", &main),
        ],
    )
}

/// Each program indexes a list of 4 with a number C changed behind its back.
const KEPT_POINTERS: &[(&str, &str)] = &[
    (
        "direct",
        r#"
fn main() {
    xs := [10, 20, 30, 40]
    mut i := i32(0)
    unsafe { keep.keep(RawMutPtr(i)) }
    i = 2
    unsafe { keep.poke() }
    print(xs[int(i)])
}
"#,
    ),
    (
        "const_pointer",
        r#"
fn main() {
    xs := [10, 20, 30, 40]
    mut i := i32(0)
    unsafe { keep.keep_const(RawPtr(i)) }
    i = 2
    unsafe { keep.poke() }
    print(xs[int(i)])
}
"#,
    ),
    (
        "integer_address",
        r#"
fn main() {
    xs := [10, 20, 30, 40]
    mut i := i32(0)
    unsafe { keep.keep_addr(RawMutPtr(i).addr()) }
    i = 2
    unsafe { keep.poke() }
    print(xs[int(i)])
}
"#,
    ),
    (
        "through_functions",
        r#"
fn hold(mut v: i32) {
    unsafe { keep.keep(RawMutPtr(v)) }
}

fn later() {
    unsafe { keep.poke() }
}

fn main() {
    xs := [10, 20, 30, 40]
    mut i := i32(0)
    hold(mut i)
    i = 2
    later()
    print(xs[int(i)])
}
"#,
    ),
    (
        "reference_parameter",
        r#"
fn check(mut v: i32) {
    xs := [10, 20, 30, 40]
    v = 2
    unsafe { keep.poke() }
    print(xs[int(v)])
}

fn main() {
    mut i := i32(0)
    unsafe { keep.keep(RawMutPtr(i)) }
    check(mut i)
}
"#,
    ),
    (
        "struct_holding_pointer",
        r#"
struct Holder {
    p: RawMutPtr[i32]
}

struct Count {
    n: i32
}

fn hold(h: Holder) {
    unsafe { keep.keep(h.p) }
}

fn main() {
    xs := [10, 20, 30, 40]
    mut c := Count{n: 0}
    h := unsafe { Holder{p: RawMutPtr(c.n)} }
    hold(h)
    c.n = 2
    unsafe { keep.poke() }
    print(xs[int(c.n)])
}
"#,
    ),
    (
        "list_buffer",
        r#"
fn main() {
    xs := [10, 20, 30, 40]
    mut at := [..]i32{0}
    unsafe { keep.keep(at.as_mut_ptr()) }
    at[0] = 2
    unsafe { keep.poke() }
    print(xs[int(at[0])])
}
"#,
    ),
    (
        "array",
        r#"
fn main() {
    xs := [10, 20, 30, 40]
    mut at := [i32(0)]
    unsafe { keep.keep(at.as_mut_ptr()) }
    at[0] = 2
    unsafe { keep.poke() }
    print(xs[int(at[0])])
}
"#,
    ),
    (
        "loop",
        r#"
fn main() {
    xs := [10, 20, 30, 40]
    mut i := i32(0)
    unsafe { keep.keep(RawMutPtr(i)) }
    for n in 0..3 {
        i = 2
        if n == 2 {
            unsafe { keep.poke() }
        }
        print(xs[int(i)])
    }
}
"#,
    ),
    (
        "stored_fn",
        r#"
fn run(f: fn()) {
    f()
}

fn main() {
    xs := [10, 20, 30, 40]
    mut i := i32(0)
    unsafe { keep.keep(RawMutPtr(i)) }
    later := () => unsafe { keep.poke() }
    i = 2
    run(later)
    print(xs[int(i)])
}
"#,
    ),
    (
        "drop_function",
        r#"
struct Guard {
    n: int

    fn drop(mut self) {
        unsafe { keep.poke() }
    }
}

fn scoped() {
    _ := Guard{n: 1}
}

fn main() {
    xs := [10, 20, 30, 40]
    mut i := i32(0)
    unsafe { keep.keep(RawMutPtr(i)) }
    i = 2
    scoped()
    print(xs[int(i)])
}
"#,
    ),
];

#[test]
fn c_writes_through_a_kept_pointer_are_checked_at_runtime() {
    if !clang_available() {
        return;
    }
    let trap = "index 1000000 is out of bounds for length 4";
    for (name, program) in KEPT_POINTERS {
        let dir = keep_tree(&format!("c_kept_{name}"), program);
        for mode in ["--debug", "--release"] {
            let out = denim(dir.path(), &["run", mode]);
            assert!(
                text(&out).contains(trap),
                "{name} {mode} did not trap:\n{}",
                text(&out)
            );
        }
        let san = sanitized_output(dir.path(), &["c/keep.c"], &[]);
        assert!(
            text(&san).contains(trap) && !text(&san).contains("AddressSanitizer"),
            "{name} sanitized:\n{}",
            text(&san)
        );
        let report = assert_ok(dir.path(), &["report", "--short"]);
        let summary = report.lines().next().unwrap_or_default();
        assert!(
            summary.contains("at runtime") && !summary.contains(" 0 run at runtime"),
            "{name}: {report}"
        );
        assert!(report.contains("index could be"), "{name}: {report}");
    }
}

#[test]
fn c_calls_keep_what_is_known_about_unexposed_locals() {
    if !clang_available() {
        return;
    }
    let dir = keep_tree(
        "c_unexposed",
        r#"
fn main() {
    xs := [10, 20, 30, 40]
    mut kept := i32(0)
    unsafe { keep.keep(RawMutPtr(kept)) }
    mut i := 0
    i = 2
    unsafe { keep.poke() }
    print(xs[i])
}
"#,
    );
    assert_eq!(assert_ok(dir.path(), &["run"]), "30\n");
    let report = assert_ok(dir.path(), &["report", "--short"]);
    assert!(report.contains(" 0 run at runtime"), "{report}");
    assert!(report.contains("keep.poke"), "{report}");
    assert!(!report.contains("keep_keep"), "{report}");
}
