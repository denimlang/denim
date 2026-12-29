#!/usr/bin/env python3
"""Unpacks a release archive and checks that its `denim` works with nothing else.

    python3 smoke_test.py denim-<version>-<host>.tar.xz

It runs on the archive's own host, unpacks into a temporary folder, and runs `denim`
with an empty `PATH`, a new home and a new cache: `build`, `run`, `test`, a trap
with its call stack, a program that calls C, `denim cc`, and `--target` cross-builds,
whose programs are checked by their file format only. Python is needed for this script,
not by `denim`.
"""

import argparse
import os
import platform
import struct
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path

HELLO = """fn main() {
    xs := [1, 2, 3]
    print("hello {xs=}")
    print(1.5 / 3.0)
}
"""

HELLO_OUTPUT = "hello xs = [1, 2, 3]\n0.5\n"

TESTS = """fn four() -> int {
    return 4
}

test "four is four" {
    assert(four() == 4)
}

fn main() {
    print(four())
}
"""

TRAP = """fn inner(n: int) {
    panic("boom {n}")
}

fn main() {
    inner(3)
}
"""

C_PACKAGE = {
    "package.toml": '[package]\nname = "app"\nversion = "0.1.0"\n\n'
    '[c.lib]\nheaders = ["lib.h"]\n',
    "c/lib.h": "int roots(int x);\n",
    "c/lib.c": """#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "lib.h"

int roots(int x) {
    char *text = malloc(32);
    if (text == NULL) { return -1; }
    snprintf(text, 32, "%d", (int)sqrt((double)x));
    int length = (int)strlen(text);
    printf("from C: %s\\n", text);
    fflush(stdout);
    free(text);
    return length;
}
""",
    "facts/lib.facts": "extern fn roots(x: c_int) -> c_int {\n    caps []\n}\n",
    "src/main.den": """use lib

fn main() {
    n := unsafe { lib.roots(144) }
    print("digits={n}")
}
""",
}

C_OUTPUT = "from C: 12\ndigits=2\n"

CC_ONE_C = """#include <math.h>
#include <stdio.h>

int main(void) {
    printf("cc_one=%d\\n", (int)sqrt(81.0));
    return 0;
}
"""

CC_A_C = """int cc_mul(int a, int b) {
    return a * b;
}
"""

CC_B_C = """#include <stdio.h>
int cc_mul(int a, int b);

int main(void) {
    printf("cc_ab=%d\\n", cc_mul(6, 7));
    return 0;
}
"""

# Target: (the first bytes of a program, the CPU the header names).
TARGETS = {
    "linux-x86_64": (b"\x7fELF", 62),
    "linux-arm64": (b"\x7fELF", 183),
    "macos-x86_64": (b"\xcf\xfa\xed\xfe", 0x01000007),
    "macos-arm64": (b"\xcf\xfa\xed\xfe", 0x0100000C),
    "windows-x86_64": (b"MZ", 0x8664),
    "windows-arm64": (b"MZ", 0xAA64),
}

failures = []


def check(what, ok, detail=""):
    print(f"{'ok  ' if ok else 'FAIL'} {what}")
    if not ok:
        failures.append(what)
        print("     " + detail.strip().replace("\n", "\n     ")[-3000:])


def unpack(archive, to):
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as zip_file:
            zip_file.extractall(to)
    else:
        with tarfile.open(archive) as tar:
            # The archive is the one under test; its links stay inside it.
            if sys.version_info >= (3, 12):
                tar.extractall(to, filter="tar")
            else:
                tar.extractall(to)
    return to / "denim" / ("denim.exe" if os.name == "nt" else "denim")


def clean_environment(folder):
    env = {
        "PATH": "",
        "HOME": str(folder),
        "DENIM_CACHE_DIR": str(folder / "cache"),
        "DEVELOPER_DIR": "/nonexistent",
    }
    # What Windows itself needs to start programs.
    for name in ("SYSTEMROOT", "SYSTEMDRIVE", "WINDIR", "COMSPEC"):
        if name in os.environ:
            env[name] = os.environ[name]
    env["TEMP"] = env["TMP"] = env["TMPDIR"] = str(folder / "temp")
    (folder / "temp").mkdir()
    return env


def machine_of(program):
    data = program.read_bytes()[:4096]
    if data.startswith(b"\x7fELF"):
        return data[:4], struct.unpack_from("<H", data, 18)[0]
    if data.startswith(b"\xcf\xfa\xed\xfe"):
        return data[:4], struct.unpack_from("<I", data, 4)[0]
    header = struct.unpack_from("<I", data, 0x3C)[0]
    return data[:2], struct.unpack_from("<H", data, header + 4)[0]


def write_files(folder, files):
    for name, text in files.items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, newline="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    exe = ".exe" if os.name == "nt" else ""

    with tempfile.TemporaryDirectory(prefix="denim-smoke-") as scratch:
        root = Path(scratch).resolve()
        denim = unpack(args.archive.resolve(), root / "unpacked")
        env = clean_environment(root)
        work = root / "work"
        write_files(
            work,
            {
                "hello.den": HELLO,
                "tests.den": TESTS,
                "trap.den": TRAP,
                "cc_one.c": CC_ONE_C,
                "cc_a.c": CC_A_C,
                "cc_b.c": CC_B_C,
            },
        )
        write_files(work / "app", C_PACKAGE)

        def denim_runs(*command, cwd=work):
            done = subprocess.run(
                [str(denim), *command], cwd=cwd, env=env, capture_output=True, text=True, timeout=900
            )
            return done.returncode, done.stdout, done.stderr

        def program_runs(path):
            done = subprocess.run([str(path)], env=env, capture_output=True, text=True, timeout=60)
            return done.returncode, done.stdout, done.stderr

        def call_stack_details(mode):
            """The addresses the program itself gives, and what the symbolizer makes of them."""
            code, out, err = denim_runs("build", f"--{mode}", "trap.den")
            programs = [p for p in work.glob(f"out/**/{mode}/trap{exe}") if p.is_file()]
            if code != 0 or not programs:
                return f"\nno program to look into:\n{out}{err}"
            done = subprocess.run([str(programs[0])], env={**env, "DENIM_TRAP_FRAMES": "1"},
                                  capture_output=True, text=True, timeout=60)
            text = f"\nthe program alone, exit code {done.returncode}:\n{done.stderr}"
            line = next((l for l in done.stderr.splitlines() if l.startswith("denim-trap-frames: ")), None)
            if line is None:
                return text
            base, *frames = [int(word, 16) for word in line.split()[1:]]
            tool = denim.parent / "libexec" / f"llvm-symbolizer{exe}"
            flags = ["--relative-address"] if os.name == "nt" else []
            asked = subprocess.run(
                [str(tool), *flags, "--no-demangle", "--inlining=true", "--output-style=LLVM", "-e",
                 str(programs[0]), *[hex(f - base - 1) for f in frames if f > base]],
                env=env, capture_output=True, text=True, timeout=120)
            return text + f"\n{tool.name}, exit code {asked.returncode}:\n{asked.stdout}{asked.stderr}"

        code, out, err = denim_runs("--version")
        check(f"denim --version: {out.strip()}", code == 0, err)
        for mode in ("debug", "release"):
            code, out, err = denim_runs("build", f"--{mode}", "hello.den")
            check(f"build --{mode}", code == 0, out + err)
            programs = [p for p in work.glob(f"out/**/{mode}/hello{exe}") if p.is_file()]
            if code == 0 and programs:
                code, out, err = program_runs(programs[0])
                check(f"the {mode} program runs", (code, out) == (0, HELLO_OUTPUT), out + err)
        for attempt in ("run", "run again, from the cache"):
            code, out, err = denim_runs("run", "hello.den")
            check(attempt, code == 0 and out == HELLO_OUTPUT, out + err)
        code, out, err = denim_runs("test", "tests.den")
        check("test", code == 0, out + err)
        has_dsymutil = (denim.parent / "libexec" / f"dsymutil{exe}").is_file()
        for mode in ("debug", "release"):
            code, out, err = denim_runs("run", f"--{mode}", "trap.den")
            text = out + err
            check(f"a trap names file and line ({mode})", code == 70 and "trap.den:2: trap: boom 3" in text, text)
            if mode == "release" and platform.system() == "Darwin" and not has_dsymutil:
                print("skip a trap has a call stack (release, no bundled dsymutil on Intel Mac)")
                continue
            # The call of `inner` can only come from the call stack.
            found = "trap.den:6" in text
            detail = "" if found else text + call_stack_details(mode)
            check(f"a trap has a call stack ({mode})", found, detail)
        for mode in ("debug", "release"):
            code, out, err = denim_runs("run", f"--{mode}", cwd=work / "app")
            check(f"a program that calls C ({mode})", code == 0 and out == C_OUTPUT, out + err)

        # `denim cc`: one-step compile+link, two-step `-c` then link, and `-shared` error.
        cc_one = work / f"cc_one{exe}"
        code, out, err = denim_runs("cc", "cc_one.c", "-lm", "-o", str(cc_one))
        ok_one = code == 0 and cc_one.is_file()
        if ok_one:
            rc, r_out, r_err = program_runs(cc_one)
            ok_one = (rc, r_out) == (0, "cc_one=9\n")
            out, err = r_out, r_err
        check("denim cc compile and link in one step", ok_one, out + err)

        code_a, out_a, err_a = denim_runs("cc", "-c", "cc_a.c", "-o", "cc_a.o")
        code_b, out_b, err_b = denim_runs("cc", "-c", "cc_b.c", "-o", "cc_b.o")
        cc_ab = work / f"cc_ab{exe}"
        libs = ["-lpthread", "-lm"] if os.name == "nt" else ["-lpthread", "-ldl", "-lm"]
        code_l, out_l, err_l = denim_runs("cc", "cc_a.o", "cc_b.o", *libs, "-o", str(cc_ab))
        ok_ab = code_a == 0 and code_b == 0 and code_l == 0 and cc_ab.is_file()
        detail_ab = out_a + err_a + out_b + err_b + out_l + err_l
        if ok_ab:
            rc, r_out, r_err = program_runs(cc_ab)
            ok_ab = (rc, r_out) == (0, "cc_ab=42\n")
            detail_ab = r_out + r_err
        check("denim cc compile with -c then link", ok_ab, detail_ab)

        code_s, out_s, err_s = denim_runs("cc", "-shared", "cc_one.c", "-o", "libbad.so")
        check("denim cc rejects -shared cleanly", code_s != 0 and "-shared" in (out_s + err_s), out_s + err_s)

        system = {"Darwin": "macos", "Linux": "linux", "Windows": "windows"}[platform.system()]
        for target, expected in TARGETS.items():
            for name, folder, stem in (("hello", work, "hello"), ("C", work / "app", "app")):
                source = ["hello.den"] if name == "hello" else []
                code, out, err = denim_runs("build", "--release", "--target", target, *source, cwd=folder)
                built = folder / "out" / target / "release" / (stem + (".exe" if target.startswith("windows") else ""))
                ok = code == 0 and built.is_file() and machine_of(built) == expected
                check(f"--target {target}: {name} program built (not run here, on {system})", ok, out + err)

            cc_out = work / f"cc_{target}{'.exe' if target.startswith('windows') else ''}"
            code, out, err = denim_runs("cc", "--target", target, "cc_one.c", "-lm", "-o", str(cc_out))
            ok = code == 0 and cc_out.is_file() and machine_of(cc_out) == expected
            check(f"denim cc --target {target}: built (not run here, on {system})", ok, out + err)

    print(f"{len(failures)} failed" if failures else "all passed")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
