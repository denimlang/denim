#!/usr/bin/env python3
"""Downloads pinned zlib and sqlite3 sources, checks SHA-256, builds them with `denim cc`,
and runs a small test program for each.

Examples:
    # Build and run for this machine (plus zlib's own Makefile on macOS/Linux):
    python3 scripts/test_cc_projects.py --archive target/release-archives/denim-*.tar.xz

    # Cross-build for all four Windows and Linux targets into `cross-bins/`:
    python3 scripts/test_cc_projects.py --denim /path/to/denim \
        --targets linux-x86_64,linux-arm64,windows-x86_64,windows-arm64 \
        --out-dir cross-bins

    # Run binaries that were cross-built on another OS:
    python3 scripts/test_cc_projects.py --run-dir cross-bins/linux-x86_64
"""

import argparse
import hashlib
import os
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile
from pathlib import Path

PINS = {
    "zlib": (
        "https://github.com/madler/zlib/releases/download/v1.3.1/zlib-1.3.1.tar.gz",
        "zlib-1.3.1.tar.gz",
        "9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23",
    ),
    "sqlite": (
        "https://www.sqlite.org/2025/sqlite-amalgamation-3490100.zip",
        "sqlite-amalgamation-3490100.zip",
        "6cebd1d8403fc58c30e93939b246f3e6e58d0765a5cd50546f16c00fd805d2c3",
    ),
}

ZLIB_SOURCES = [
    "adler32.c",
    "compress.c",
    "crc32.c",
    "deflate.c",
    "gzclose.c",
    "gzlib.c",
    "gzread.c",
    "gzwrite.c",
    "infback.c",
    "inffast.c",
    "inflate.c",
    "inftrees.c",
    "trees.c",
    "uncompr.c",
    "zutil.c",
]

ZLIB_TEST_C = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

int main(void) {
    const char *unit = "denim cc zlib round-trip payload 0123456789! ";
    size_t ulen = strlen(unit);
    size_t total = ulen * 16;
    unsigned char *src = (unsigned char *)malloc(total);
    if (!src) { fprintf(stderr, "oom\n"); return 1; }
    for (int i = 0; i < 16; i++) {
        memcpy(src + (size_t)i * ulen, unit, ulen);
    }

    uLongf comp_len = compressBound((uLong)total);
    unsigned char *comp = (unsigned char *)malloc(comp_len);
    unsigned char *out = (unsigned char *)malloc(total);
    if (!comp || !out) { fprintf(stderr, "oom\n"); return 1; }

    int rc = compress2(comp, &comp_len, src, (uLong)total, Z_BEST_COMPRESSION);
    if (rc != Z_OK || comp_len >= total) {
        fprintf(stderr, "compress2 failed: rc=%d comp=%lu total=%zu\n", rc, comp_len, total);
        return 1;
    }

    uLongf out_len = (uLongf)total;
    rc = uncompress(out, &out_len, comp, comp_len);
    if (rc != Z_OK || out_len != total || memcmp(src, out, total) != 0) {
        fprintf(stderr, "uncompress mismatch: rc=%d out=%lu\n", rc, out_len);
        return 1;
    }

    free(src);
    free(comp);
    free(out);
    printf("zlib=ok\n");
    return 0;
}
"""

SQLITE_TEST_C = r"""#include <stdio.h>
#include <string.h>
#include "sqlite3.h"

int main(void) {
    sqlite3 *db = NULL;
    if (sqlite3_open(":memory:", &db) != SQLITE_OK) {
        fprintf(stderr, "open failed: %s\n", sqlite3_errmsg(db));
        return 1;
    }
    char *err = NULL;
    const char *setup =
        "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT, val INTEGER);"
        "INSERT INTO items (name, val) VALUES ('alpha', 10), ('beta', 20), ('gamma', 30);";
    if (sqlite3_exec(db, setup, NULL, NULL, &err) != SQLITE_OK) {
        fprintf(stderr, "exec failed: %s\n", err ? err : "?");
        sqlite3_free(err);
        sqlite3_close(db);
        return 1;
    }

    sqlite3_stmt *stmt = NULL;
    const char *query = "SELECT name, val FROM items WHERE val >= 20 ORDER BY id;";
    if (sqlite3_prepare_v2(db, query, -1, &stmt, NULL) != SQLITE_OK) {
        fprintf(stderr, "prepare failed: %s\n", sqlite3_errmsg(db));
        sqlite3_close(db);
        return 1;
    }

    const char *want_names[2] = {"beta", "gamma"};
    int want_vals[2] = {20, 30};
    int count = 0;
    while (sqlite3_step(stmt) == SQLITE_ROW) {
        const char *name = (const char *)sqlite3_column_text(stmt, 0);
        int val = sqlite3_column_int(stmt, 1);
        if (count >= 2 || !name || strcmp(name, want_names[count]) != 0 || val != want_vals[count]) {
            fprintf(stderr, "row %d mismatch: %s=%d\n", count, name ? name : "NULL", val);
            sqlite3_finalize(stmt);
            sqlite3_close(db);
            return 1;
        }
        count++;
    }
    sqlite3_finalize(stmt);
    sqlite3_close(db);
    if (count != 2) {
        fprintf(stderr, "expected 2 rows, got %d\n", count);
        return 1;
    }
    printf("sqlite=ok\n");
    return 0;
}
"""


def host_target() -> str:
    sys_name = {"Darwin": "macos", "Linux": "linux", "Windows": "windows"}[platform.system()]
    mach = platform.machine().lower()
    arch = "arm64" if mach in ("arm64", "aarch64") else "x86_64"
    return f"{sys_name}-{arch}"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def download_pinned(name: str, cache_dir: Path) -> Path:
    url, filename, expected_sha = PINS[name]
    cache_dir.mkdir(parents=True, exist_ok=True)
    dest = cache_dir / filename
    if dest.is_file():
        actual = sha256_file(dest)
        if actual == expected_sha:
            return dest
        dest.unlink()
    tmp = dest.with_suffix(dest.suffix + ".part")
    print(f"downloading {url} ...")
    req = urllib.request.Request(url, headers={"User-Agent": "denim-test-cc-projects/1"})
    with urllib.request.urlopen(req, timeout=120) as resp, tmp.open("wb") as out:
        shutil.copyfileobj(resp, out)
    actual = sha256_file(tmp)
    if actual != expected_sha:
        tmp.unlink(missing_ok=True)
        raise SystemExit(
            f"SHA-256 mismatch for {filename}: expected {expected_sha}, got {actual}"
        )
    tmp.replace(dest)
    return dest


def extract_archive(archive: Path, dest: Path) -> Path:
    dest.mkdir(parents=True, exist_ok=True)
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as zf:
            zf.extractall(dest)
    else:
        with tarfile.open(archive) as tf:
            if sys.version_info >= (3, 12):
                tf.extractall(dest, filter="tar")
            else:
                tf.extractall(dest)
    children = [p for p in dest.iterdir() if p.is_dir()]
    return children[0] if len(children) == 1 else dest


def unpack_denim(archive: Path, to: Path) -> Path:
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as zf:
            zf.extractall(to)
    else:
        with tarfile.open(archive) as tf:
            if sys.version_info >= (3, 12):
                tf.extractall(to, filter="tar")
            else:
                tf.extractall(to)
    return to / "denim" / ("denim.exe" if os.name == "nt" else "denim")


def clean_cc_env(folder: Path) -> dict:
    env = {
        "PATH": "",
        "HOME": str(folder),
        "DENIM_CACHE_DIR": str(folder / "cache"),
        "DEVELOPER_DIR": "/nonexistent",
    }
    for name in ("SYSTEMROOT", "SYSTEMDRIVE", "WINDIR", "COMSPEC"):
        if name in os.environ:
            env[name] = os.environ[name]
    tmp = folder / "temp"
    tmp.mkdir(exist_ok=True)
    env["TEMP"] = env["TMP"] = env["TMPDIR"] = str(tmp)
    return env


def run_checked(cmd, cwd=None, env=None, label=""):
    done = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        raise SystemExit(
            f"FAILED {label or cmd}:\nexit={done.returncode}\n"
            f"stdout:\n{done.stdout[-2000:]}\nstderr:\n{done.stderr[-2000:]}"
        )
    return done


def verify_binary(binary: Path, expected_stdout: str, label: str):
    done = run_checked([str(binary)], label=f"run {label}")
    if done.stdout != expected_stdout:
        raise SystemExit(
            f"FAILED {label}: expected {expected_stdout!r}, got {done.stdout!r}"
        )
    print(f"ok   run {label}")


def build_target(
    denim: Path,
    cc_env: dict,
    zlib_src: Path,
    sqlite_src: Path,
    work: Path,
    target: str,
    is_host: bool,
    out_dir: Path | None,
):
    exe = ".exe" if target.startswith("windows") else ""
    tdir = work / target
    tdir.mkdir(parents=True, exist_ok=True)
    target_flags = [] if is_host else ["--target", target]

    # 1. Build zlib + test program with `denim cc`.
    zlib_test_c = tdir / "zlib_test.c"
    zlib_test_c.write_text(ZLIB_TEST_C, newline="\n")
    zlib_objs = []
    zlib_defs = [] if target.startswith("windows") else ["-DZ_HAVE_UNISTD_H"]
    for src_name in ZLIB_SOURCES:
        obj = tdir / (Path(src_name).stem + ".o")
        run_checked(
            [
                str(denim),
                "cc",
                *target_flags,
                "-O2",
                *zlib_defs,
                "-c",
                f"-I{zlib_src}",
                str(zlib_src / src_name),
                "-o",
                str(obj),
            ],
            env=cc_env,
            label=f"zlib compile {src_name} ({target})",
        )
        zlib_objs.append(str(obj))
    zlib_bin = tdir / f"zlib_test{exe}"
    run_checked(
        [
            str(denim),
            "cc",
            *target_flags,
            "-O2",
            f"-I{zlib_src}",
            str(zlib_test_c),
            *zlib_objs,
            "-o",
            str(zlib_bin),
        ],
        env=cc_env,
        label=f"zlib link ({target})",
    )
    print(f"ok   build zlib ({target})")

    # 2. Build sqlite3 + test program with `denim cc`.
    sqlite_test_c = tdir / "sqlite_test.c"
    sqlite_test_c.write_text(SQLITE_TEST_C, newline="\n")
    sqlite_obj = tdir / "sqlite3.o"
    run_checked(
        [
            str(denim),
            "cc",
            *target_flags,
            "-O2",
            "-DSQLITE_THREADSAFE=1",
            "-c",
            f"-I{sqlite_src}",
            str(sqlite_src / "sqlite3.c"),
            "-o",
            str(sqlite_obj),
        ],
        env=cc_env,
        label=f"sqlite3 compile ({target})",
    )
    sqlite_libs = ["-lpthread", "-lm"] if target.startswith("windows") else ["-lpthread", "-ldl", "-lm"]
    sqlite_bin = tdir / f"sqlite_test{exe}"
    run_checked(
        [
            str(denim),
            "cc",
            *target_flags,
            "-O2",
            f"-I{sqlite_src}",
            str(sqlite_test_c),
            str(sqlite_obj),
            *sqlite_libs,
            "-o",
            str(sqlite_bin),
        ],
        env=cc_env,
        label=f"sqlite3 link ({target})",
    )
    print(f"ok   build sqlite3 ({target})")

    if out_dir is not None:
        dest = out_dir / target
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copy2(zlib_bin, dest / zlib_bin.name)
        shutil.copy2(sqlite_bin, dest / sqlite_bin.name)

    if is_host:
        verify_binary(zlib_bin, "zlib=ok\n", f"zlib ({target})")
        verify_binary(sqlite_bin, "sqlite=ok\n", f"sqlite3 ({target})")


def build_zlib_via_makefile(denim: Path, cc_env: dict, zlib_src: Path, work: Path):
    build_dir = work / "zlib-makefile"
    shutil.copytree(zlib_src, build_dir)
    env = dict(os.environ)
    env.pop("SDKROOT", None)
    make_bin = "make"
    if platform.system() == "Darwin":
        gmake = shutil.which("gmake")
        if gmake:
            make_bin = gmake
            env["DEVELOPER_DIR"] = "/nonexistent"
        else:
            # `/usr/bin/make` on macOS is an xcrun shim that fails when DEVELOPER_DIR is invalid.
            env.pop("DEVELOPER_DIR", None)
    else:
        env["DEVELOPER_DIR"] = "/nonexistent"
    env["DENIM_CACHE_DIR"] = cc_env["DENIM_CACHE_DIR"]
    env["CC"] = f"{denim} cc"
    bundled_ar = denim.parent / "libexec" / "llvm-ar"
    if bundled_ar.is_file():
        env["AR"] = str(bundled_ar)
        env["ARFLAGS"] = "rc"

    run_checked(["./configure", "--static"], cwd=build_dir, env=env, label="zlib ./configure")
    make_cmd = [make_bin]
    if bundled_ar.is_file():
        make_cmd.extend([f"AR={bundled_ar}", "ARFLAGS=rc"])
    make_cmd.append("libz.a")
    run_checked(make_cmd, cwd=build_dir, env=env, label="zlib make libz.a")

    test_c = build_dir / "zlib_test.c"
    test_c.write_text(ZLIB_TEST_C, newline="\n")
    test_bin = build_dir / "zlib_makefile_test"
    run_checked(
        [str(denim), "cc", "-O2", f"-I{build_dir}", str(test_c), str(build_dir / "libz.a"), "-o", str(test_bin)],
        env=cc_env,
        label="zlib Makefile link",
    )
    verify_binary(test_bin, "zlib=ok\n", "zlib (Makefile with CC='denim cc')")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--denim", type=Path, help="Path to an unpacked denim executable")
    parser.add_argument("--archive", type=Path, help="Path to a release archive to unpack")
    parser.add_argument(
        "--targets",
        default="host",
        help="Comma-separated targets (or `host`, default: host)",
    )
    parser.add_argument("--out-dir", type=Path, help="Directory to copy built binaries into")
    parser.add_argument(
        "--run-dir",
        type=Path,
        help="Run prebuilt zlib_test and sqlite_test binaries in this directory",
    )
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=Path(tempfile.gettempdir()) / "denim-cc-projects-cache",
        help="Cache directory for downloaded zlib/sqlite3 archives",
    )
    parser.add_argument(
        "--no-makefile",
        action="store_true",
        help="Skip the zlib Makefile build on macOS/Linux",
    )
    args = parser.parse_args()

    if args.run_dir is not None:
        exe = ".exe" if os.name == "nt" else ""
        verify_binary(args.run_dir / f"zlib_test{exe}", "zlib=ok\n", f"prebuilt zlib ({args.run_dir.name})")
        verify_binary(args.run_dir / f"sqlite_test{exe}", "sqlite=ok\n", f"prebuilt sqlite3 ({args.run_dir.name})")
        print("all passed")
        return

    if not args.denim and not args.archive:
        parser.error("pass either --denim, --archive, or --run-dir")

    zlib_tar = download_pinned("zlib", args.cache_dir)
    sqlite_zip = download_pinned("sqlite", args.cache_dir)
    host = host_target()
    # `host` and its own name are one target, built once, without `--target`.
    targets = list(dict.fromkeys(host if t == "host" else t for t in args.targets.split(",") if t))

    with tempfile.TemporaryDirectory(prefix="denim-cc-projects-") as scratch:
        root = Path(scratch).resolve()
        denim = (
            unpack_denim(args.archive.resolve(), root / "unpacked")
            if args.archive
            else args.denim.resolve()
        )
        cc_env = clean_cc_env(root)
        zlib_src = extract_archive(zlib_tar, root / "src-zlib")
        sqlite_src = extract_archive(sqlite_zip, root / "src-sqlite")
        work = root / "work"

        for target in targets:
            build_target(
                denim,
                cc_env,
                zlib_src,
                sqlite_src,
                work,
                target,
                is_host=(target == host),
                out_dir=args.out_dir.resolve() if args.out_dir else None,
            )

        if not args.no_makefile and host in targets and os.name != "nt" and shutil.which("make"):
            build_zlib_via_makefile(denim, cc_env, zlib_src, work)

    print("all passed")


if __name__ == "__main__":
    main()
