#!/usr/bin/env python3
"""Packs `denim` and its C toolchain into one release archive.

    python3 scripts/build_toolchain.py --host macos-arm64
    cargo build --release -p denim-driver
    python3 scripts/package_release.py --host macos-arm64 --denim target/release/denim

The archive holds one folder, `denim/`: the `denim` program built for that host,
the toolchain's `libexec/`, `lib/` and `licenses/`, and Denim's own licence files.
It is a `.zip` for Windows hosts and a `.tar.xz` for the others, written to
`target/release-archives/`. The same commit and inputs give the same bytes.
"""

import argparse
import lzma
import re
import subprocess
import sys
import tarfile
import time
import zipfile
from pathlib import Path

# Importing the other script must not leave a cache folder in `scripts/`.
sys.dont_write_bytecode = True
from build_toolchain import FILE_TIME, HOSTS, ROOT  # noqa: E402

LICENSES = ("LICENSE-APACHE", "LICENSE-MIT")


def fail(message):
    sys.exit(f"package_release: {message}")


def version():
    text = (ROOT / "Cargo.toml").read_text()
    found = re.search(r'^version = "([^"]+)"', text, re.MULTILINE)
    if not found:
        fail("Cargo.toml names no version")
    return found[1]


def commit_time():
    """The time `denim` gets in the archive. `denim --version` prints it, and `denim run`
    tells one `denim` from another by it, so it must change with each release."""
    git = ["git", "-C", str(ROOT), "log", "-1", "--format=%ct"]
    return int(subprocess.run(git, capture_output=True, text=True, check=True).stdout)


def contents(host, denim, toolchain):
    """Returns (name in the archive, file on disk, mode), sorted by name."""
    if not (toolchain / "toolchain.txt").is_file():
        fail(f"{toolchain} is not a toolchain folder; run build_toolchain.py --host {host}")
    made_for = (toolchain / "toolchain.txt").read_text().splitlines()[0]
    if made_for != f"Denim C toolchain for {host}":
        fail(f"{toolchain} is for another host: {made_for}")
    if not denim.is_file():
        fail(f"there is no `denim` program at {denim}")

    program = "denim.exe" if HOSTS[host][0] == "windows" else "denim"
    entries = [(f"denim/{program}", denim, 0o755)]
    entries += [(f"denim/{name}", ROOT / name, 0o644) for name in LICENSES]
    for path in toolchain.rglob("*"):
        mode = path.lstat().st_mode & 0o777
        entries.append((f"denim/{path.relative_to(toolchain).as_posix()}", path, mode))
    entries.append(("denim", toolchain, 0o755))
    return sorted(entries)


def write_tar(archive, entries, program_time):
    with lzma.open(archive, "wb", preset=9) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as tar:
            for name, path, mode in entries:
                # A link to `denim` is followed; the links in the toolchain are kept.
                follow = name == "denim/denim"
                info = tarfile.TarInfo(name)
                info.mtime = program_time if follow else FILE_TIME
                info.mode = mode
                if path.is_symlink() and not follow:
                    info.type = tarfile.SYMTYPE
                    info.linkname = str(path.readlink())
                    info.mode = 0o755
                    tar.addfile(info)
                elif path.is_dir():
                    info.type = tarfile.DIRTYPE
                    tar.addfile(info)
                else:
                    info.size = path.stat().st_size
                    with open(path, "rb") as file:
                        tar.addfile(info, file)


def write_zip(archive, entries, program_time):
    with zipfile.ZipFile(archive, "w") as zip_file:
        for name, path, mode in entries:
            if path.is_dir():
                continue
            if path.is_symlink() and name != "denim/denim.exe":
                fail(f"{path} is a link, which a zip cannot carry to Windows")
            when = program_time if name == "denim/denim.exe" else FILE_TIME
            info = zipfile.ZipInfo(name, time.gmtime(when)[:6])
            info.create_system = 3
            info.external_attr = (0o100000 | mode) << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            zip_file.writestr(info, path.read_bytes(), compresslevel=9)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--host", choices=HOSTS, required=True)
    parser.add_argument("--denim", type=Path, required=True, help="the program built for the host")
    parser.add_argument("--toolchain", type=Path, help="default: target/toolchain/<host>")
    parser.add_argument("--out", type=Path, default=ROOT / "target/release-archives")
    args = parser.parse_args()
    toolchain = args.toolchain or ROOT / "target/toolchain" / args.host
    entries = contents(args.host, args.denim, toolchain)

    windows = HOSTS[args.host][0] == "windows"
    args.out.mkdir(parents=True, exist_ok=True)
    name = f"denim-{version()}-{args.host}.{'zip' if windows else 'tar.xz'}"
    archive = args.out / name
    part = args.out / f"{name}.part"
    (write_zip if windows else write_tar)(part, entries, commit_time())
    part.replace(archive)
    print(f"{archive}: {archive.stat().st_size / 1e6:.0f} MB")


if __name__ == "__main__":
    main()
