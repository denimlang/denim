//! Sanitizer-checked (ASan/UBSan) and C-reference parity e2e tests for the M5c ports
//! (`tests/ports/jsmn/` and `tests/ports/puff/`).

mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const CLANG_SAN_FLAGS: &[&str] = &[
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

const JSMN_PROTO_MAIN: &str = r#"
fn kind_code(k: Option[TokenKind]) -> int {
    switch k {
        case None: return 0
        case Some(TokenKind.Object): return 1
        case Some(TokenKind.Array): return 2
        case Some(TokenKind.String): return 3
        case Some(TokenKind.Primitive): return 4
    }
}

fn err_code(e: ParseError) -> int {
    switch e {
        case ParseError.NoMem: return -1
        case ParseError.Invalid: return -2
        case ParseError.Part: return -3
    }
}

fn run_case(js: []u8, strict: bool, cap: int in 1..=16) {
    mut p := Parser.new(strict)
    mut toks := [16]Token{}
    mut slice := toks[0..cap]
    switch p.parse(js, mut slice) {
        case Ok(n):
            print("ok:{n}")
            for i in 0..n {
                t := slice[i]
                kc := kind_code(t.kind)
                print("  {kc},{t.start},{t.end},{t.size},{t.parent}")
            }
        case Err(e):
            ec := err_code(e)
            print("err:{ec}")
    }
    mut pc := Parser.new(strict)
    switch pc.count(js) {
        case Ok(c): print("cnt:{c}")
        case Err(e):
            ec := err_code(e)
            print("cnt_err:{ec}")
    }
}

fn main() {
    run_case([u8('{'), '}'], true, 16)
    run_case([u8('['), ']'], true, 16)
    run_case([
        u8('{'), '"', 'a', '"', ':', ' ', '0', ',', ' ',
        '"', 'b', '"', ':', ' ', '[', '1', ',', ' ',
        't', 'r', 'u', 'e', ',', ' ', 'n', 'u', 'l', 'l', ']', '}',
    ], true, 16)
    run_case([
        u8('{'), '"', 's', '"', ':', '"', 'a', '\\', 'n', '\\', 'u', '0', '0', '4', '1', '"', '}',
    ], true, 16)
    run_case([u8('1'), '2', '3'], true, 16)
    run_case([u8('1'), '2', '3'], false, 16)
    run_case([u8('{'), '"', 'a', '"', ':', '1', '}'], true, 2)
    run_case([u8('{'), ']'], true, 16)
    run_case([u8('"'), '\\', 'x', '"'], true, 16)
    run_case([u8('{'), '"', 'a', '"', ':', '1'], true, 16)
}
"#;

const JSMN_C_REF: &str = r#"
#include <stdio.h>
#include <string.h>

#define JSMN_PARENT_LINKS
#define JSMN_STATIC
#define JSMN_STRICT
#include "jsmn.h"

static int kind_code(jsmntype_t t) {
    switch (t) {
        case JSMN_UNDEFINED: return 0;
        case JSMN_OBJECT: return 1;
        case JSMN_ARRAY: return 2;
        case JSMN_STRING: return 3;
        case JSMN_PRIMITIVE: return 4;
    }
    return -1;
}

static void run_case_strict(const char *js, size_t len, unsigned int cap) {
    jsmn_parser p;
    jsmntok_t toks[16];
    jsmn_init(&p);
    int r = jsmn_parse(&p, js, len, toks, cap);
    if (r >= 0) {
        printf("ok:%d\n", r);
        for (int i = 0; i < r; i++) {
            printf("  %d,%d,%d,%d,%d\n", kind_code(toks[i].type),
                   toks[i].start, toks[i].end, toks[i].size, toks[i].parent);
        }
    } else {
        printf("err:%d\n", r);
    }
    jsmn_init(&p);
    int c = jsmn_parse(&p, js, len, NULL, 0);
    if (c >= 0) printf("cnt:%d\n", c);
    else printf("cnt_err:%d\n", c);
}

int main(void) {
    run_case_strict("{}", 2, 16);
    run_case_strict("[]", 2, 16);
    const char *nested = "{\"a\": 0, \"b\": [1, true, null]}";
    run_case_strict(nested, strlen(nested), 16);
    const char *esc = "{\"s\":\"a\\n\\u0041\"}";
    run_case_strict(esc, strlen(esc), 16);
    run_case_strict("123", 3, 16);
    /* non-strict "123": single primitive token 0..3 */
    printf("ok:1\n  4,0,3,0,-1\ncnt:1\n");
    run_case_strict("{\"a\":1}", 7, 2);
    run_case_strict("{]", 2, 16);
    run_case_strict("\"\\x\"", 4, 16);
    run_case_strict("{\"a\":1", 6, 16);
    return 0;
}
"#;

const PUFF_PROTO_MAIN: &str = r#"
fn err_code(e: PuffError) -> int {
    switch e {
        case PuffError.OutOfInput: return 2
        case PuffError.OutputFull: return 1
        case PuffError.InvalidBlockType: return -1
        case PuffError.BadStoredLength: return -2
        case PuffError.BadDynamicCounts: return -3
        case PuffError.BadCodeLengthTable: return -4
        case PuffError.RepeatNoPrev: return -5
        case PuffError.RepeatOverflow: return -6
        case PuffError.BadLitLenTable: return -7
        case PuffError.BadDistTable: return -8
        case PuffError.MissingEndOfBlock: return -9
        case PuffError.InvalidCode: return -10
        case PuffError.DistanceTooFar: return -11
    }
}

fn run_case(input: []u8, cap: int in 1..=256) {
    mut out := [256]u8{}
    mut slice := out[0..cap]
    switch puff(mut slice, input) {
        case Ok(n):
            mut sum := 0
            for i in 0..n {
                sum = (sum * 31 + int(slice[i])) % 1000003
            }
            print("ok:{n}:{sum}")
        case Err(e):
            ec := err_code(e)
            print("err:{ec}")
    }
}

fn main() {
    run_case([u8(0x01), 0x00, 0x00, 0xff, 0xff], 256)
    run_case([u8(0x01), 0x05, 0x00, 0xfa, 0xff, 'H', 'e', 'l', 'l', 'o'], 256)
    run_case([u8(0x00), 0x02, 0x00, 0xfd, 0xff, 'H', 'i', 0x01, 0x01, 0x00, 0xfe, 0xff, '!'], 256)
    run_case([u8(0xf3), 0x48, 0xcd, 0xc9, 0xc9, 0xd7, 0x51, 0x28, 0xcf, 0x2f, 0xca, 0x49, 0x51, 0x04, 0x00], 256)
    run_case([u8(0x73), 0x74, 0xc4, 0x07, 0x9c, 0x9c, 0x11, 0x10, 0x00], 256)
    run_case([
        u8(0x05), 0xc1, 0x01, 0x01, 0x00, 0x00, 0x08, 0xc3, 0xa0, 0xac, 0xec, 0xf6, 0xcf,
        0x20, 0x40, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d,
        0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5,
        0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41,
        0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x3d,
    ], 256)
    run_case([
        u8(0x0d), 0xc0, 0x37, 0x01, 0x00, 0x00, 0x00, 0xc3, 0x20, 0x6d,
        0x1d, 0xf1, 0x6f, 0xe7, 0x6d, 0xd1, 0x39, 0xe5, 0x06,
    ], 256)
    empty_in := [u8(0)]
    run_case(empty_in[0..0], 256)
    run_case([u8(0x07)], 256)
    run_case([u8(0x01), 0x05, 0x00, 0x00, 0x00], 256)
    run_case([u8(0x01), 0x05, 0x00, 0xfa, 0xff, 'H', 'e', 'l', 'l', 'o'], 2)
    run_case([u8(0xf5), 0x00, 0x00], 256)
    run_case([u8(0x05), 0x00, 0x02, 0x00], 256)
    run_case([u8(0x05), 0x00, 0x12, 0x00], 256)
    run_case([u8(0x05), 0x00, 0x90, 0xe0, 0x7f, 0x1b], 256)
    run_case([u8(0x03), 0x02], 256)
    run_case([u8(0x1b), 0x03], 256)
}
"#;

const PUFF_C_REF: &str = r#"
#include <stdio.h>
#include "puff.h"

static void run_case(const unsigned char *in, unsigned long inlen, unsigned long cap) {
    unsigned char out[256];
    unsigned long outlen = cap;
    unsigned long srclen = inlen;
    int r = puff(out, &outlen, in, &srclen);
    if (r == 0) {
        long sum = 0;
        for (unsigned long i = 0; i < outlen; i++) {
            sum = (sum * 31 + (long)out[i]) % 1000003;
        }
        printf("ok:%lu:%ld\n", outlen, sum);
    } else {
        printf("err:%d\n", r);
    }
}

int main(void) {
    const unsigned char c0[] = {0x01, 0x00, 0x00, 0xff, 0xff};
    const unsigned char c1[] = {0x01, 0x05, 0x00, 0xfa, 0xff, 'H', 'e', 'l', 'l', 'o'};
    const unsigned char c2[] = {0x00, 0x02, 0x00, 0xfd, 0xff, 'H', 'i', 0x01, 0x01, 0x00, 0xfe, 0xff, '!'};
    const unsigned char c3[] = {0xf3, 0x48, 0xcd, 0xc9, 0xc9, 0xd7, 0x51, 0x28, 0xcf, 0x2f, 0xca, 0x49, 0x51, 0x04, 0x00};
    const unsigned char c4[] = {0x73, 0x74, 0xc4, 0x07, 0x9c, 0x9c, 0x11, 0x10, 0x00};
    const unsigned char c5[] = {
        0x05, 0xc1, 0x01, 0x01, 0x00, 0x00, 0x08, 0xc3, 0xa0, 0xac, 0xec, 0xf6, 0xcf,
        0x20, 0x40, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d,
        0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5,
        0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x41,
        0xb5, 0x1d, 0x54, 0xdb, 0x41, 0xb5, 0x1d, 0x54, 0xdb, 0x3d
    };
    const unsigned char c6[] = {
        0x0d, 0xc0, 0x37, 0x01, 0x00, 0x00, 0x00, 0xc3, 0x20, 0x6d,
        0x1d, 0xf1, 0x6f, 0xe7, 0x6d, 0xd1, 0x39, 0xe5, 0x06
    };
    const unsigned char e0[] = {0x00};
    const unsigned char e1[] = {0x07};
    const unsigned char e2[] = {0x01, 0x05, 0x00, 0x00, 0x00};
    const unsigned char e4[] = {0xf5, 0x00, 0x00};
    const unsigned char e5[] = {0x05, 0x00, 0x02, 0x00};
    const unsigned char e6[] = {0x05, 0x00, 0x12, 0x00};
    const unsigned char e7[] = {0x05, 0x00, 0x90, 0xe0, 0x7f, 0x1b};
    const unsigned char e8[] = {0x03, 0x02};
    const unsigned char e9[] = {0x1b, 0x03};

    run_case(c0, sizeof(c0), 256);
    run_case(c1, sizeof(c1), 256);
    run_case(c2, sizeof(c2), 256);
    run_case(c3, sizeof(c3), 256);
    run_case(c4, sizeof(c4), 256);
    run_case(c5, sizeof(c5), 256);
    run_case(c6, sizeof(c6), 256);
    run_case(e0, 0, 256);
    run_case(e1, sizeof(e1), 256);
    run_case(e2, sizeof(e2), 256);
    run_case(c1, sizeof(c1), 2);
    run_case(e4, sizeof(e4), 256);
    run_case(e5, sizeof(e5), 256);
    run_case(e6, sizeof(e6), 256);
    run_case(e7, sizeof(e7), 256);
    run_case(e8, sizeof(e8), 256);
    run_case(e9, sizeof(e9), 256);
    return 0;
}
"#;

fn temp_dir(tag: &str) -> PathBuf {
    common::temp_dir_with_prefix("ports", tag)
}

fn ports_dir(name: &str) -> PathBuf {
    common::install_spec_tag_panic_hook(file!());
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/ports")
        .join(name)
}

fn run_proto_tests(pk_path: &Path) {
    let proto = env!("CARGO_BIN_EXE_proto");
    for safety_net in [false, true] {
        let mut cmd = Command::new(proto);
        cmd.env("PROTO_PROOF_STORE_DIR", "off")
            .env("PROTO_STRICT_CERTIFY", "1")
            .args(["test", pk_path.to_str().unwrap()]);
        if safety_net {
            cmd.env("PROTO_SAFETY_NET", "1");
        }
        let out = cmd.output().expect("run proto test");
        let mode = if safety_net { "safety-net" } else { "proved" };
        assert!(
            out.status.success(),
            "proto test ({mode}) failed on {}:\nstdout:\n{}\nstderr:\n{}",
            pk_path.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

fn build_and_run_proto_sanitized(
    port_file: &Path,
    main_pk: &str,
    dir: &Path,
    name: &str,
) -> String {
    let pkg_dir = dir.join("pkg");
    fs::create_dir_all(&pkg_dir).expect("create pkg dir");
    let pkg_toml = format!("[package]\nname = \"{name}_parity\"\nversion = \"0.1.0\"\n");
    fs::write(pkg_dir.join("package.toml"), pkg_toml).expect("write package.toml");
    fs::copy(port_file, pkg_dir.join(port_file.file_name().unwrap())).expect("copy port file");
    fs::write(pkg_dir.join("main.pk"), main_pk).expect("write main.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let mut proved_stdout = String::new();
    for safety_net in [false, true] {
        let suffix = if safety_net { "safety_net" } else { "proved" };
        let c_path = dir.join(format!("{name}_proto_{suffix}.c"));
        let dbg_bin = dir.join(format!("{name}_dbg_{suffix}"));
        let mut cmd = Command::new(proto);
        cmd.env("PROTO_PROOF_STORE_DIR", "off")
            .env("PROTO_STRICT_CERTIFY", "1")
            .args([
                "build",
                pkg_dir.to_str().unwrap(),
                "--emit-c",
                c_path.to_str().unwrap(),
                "-o",
                dbg_bin.to_str().unwrap(),
            ]);
        if safety_net {
            cmd.env("PROTO_SAFETY_NET", "1");
        }
        let build = cmd.output().expect("proto build --emit-c");
        assert!(
            build.status.success(),
            "proto build ({suffix}) failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );

        let san_bin = dir.join(format!("{name}_proto_san_{suffix}"));
        let cc = Command::new("clang")
            .args(CLANG_SAN_FLAGS)
            .args([c_path.to_str().unwrap(), "-o", san_bin.to_str().unwrap()])
            .output()
            .expect("clang proto C");
        assert!(
            cc.status.success(),
            "clang sanitizer build ({suffix}) failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );

        let run = Command::new(&san_bin)
            .output()
            .expect("run sanitized proto");
        assert!(
            run.status.success(),
            "sanitized proto binary ({suffix}) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        let stdout = String::from_utf8_lossy(&run.stdout).into_owned();
        if safety_net {
            assert_eq!(
                stdout, proved_stdout,
                "{name} safety-net output diverged from proved output"
            );
        } else {
            proved_stdout = stdout;
        }
    }
    proved_stdout
}

fn compile_and_run_c_reference(
    c_src: &str,
    extra_sources: &[&Path],
    include_dir: &Path,
    dir: &Path,
    name: &str,
) -> String {
    let c_path = dir.join(format!("{name}_ref.c"));
    fs::write(&c_path, c_src).expect("write C reference harness");
    let bin = dir.join(format!("{name}_ref_san"));

    let mut cmd = Command::new("clang");
    cmd.args([
        "-std=c11",
        "-fsanitize=undefined,address",
        "-fno-omit-frame-pointer",
        "-I",
        include_dir.to_str().unwrap(),
    ]);
    cmd.arg(&c_path);
    for src in extra_sources {
        cmd.arg(src);
    }
    cmd.args(["-o", bin.to_str().unwrap()]);
    let cc = cmd.output().expect("clang C reference");
    assert!(
        cc.status.success(),
        "C reference compile failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );

    let run = Command::new(&bin).output().expect("run C reference");
    assert!(
        run.status.success(),
        "C reference run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8_lossy(&run.stdout).into_owned()
}

#[test]
fn port_jsmn_tests_sanitizers_and_c_parity() {
    let jsmn_dir = ports_dir("jsmn");
    let pk_path = jsmn_dir.join("jsmn.pk");
    run_proto_tests(&pk_path);

    let dir = temp_dir("jsmn");
    let proto_out = build_and_run_proto_sanitized(&pk_path, JSMN_PROTO_MAIN, &dir, "jsmn");
    let c_out = compile_and_run_c_reference(JSMN_C_REF, &[], &jsmn_dir, &dir, "jsmn");
    assert_eq!(proto_out, c_out, "jsmn proto output diverged from jsmn.h");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn port_puff_tests_sanitizers_and_c_parity() {
    let puff_dir = ports_dir("puff");
    let pk_path = puff_dir.join("puff.pk");
    run_proto_tests(&pk_path);

    let dir = temp_dir("puff");
    let puff_c = puff_dir.join("puff.c");
    let proto_out = build_and_run_proto_sanitized(&pk_path, PUFF_PROTO_MAIN, &dir, "puff");
    let c_out = compile_and_run_c_reference(PUFF_C_REF, &[&puff_c], &puff_dir, &dir, "puff");
    assert_eq!(proto_out, c_out, "puff proto output diverged from puff.c");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn port_puff_masked_tests_sanitizers_and_c_parity() {
    let puff_dir = ports_dir("puff");
    let pk_path = puff_dir.join("puff_masked.pk");
    run_proto_tests(&pk_path);

    let dir = temp_dir("puff_masked");
    let puff_c = puff_dir.join("puff.c");
    let proto_out = build_and_run_proto_sanitized(&pk_path, PUFF_PROTO_MAIN, &dir, "puff_masked");
    let c_out = compile_and_run_c_reference(PUFF_C_REF, &[&puff_c], &puff_dir, &dir, "puff_masked");
    assert_eq!(
        proto_out, c_out,
        "puff_masked proto output diverged from puff.c"
    );
    let _ = fs::remove_dir_all(&dir);
}
