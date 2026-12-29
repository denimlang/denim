#!/usr/bin/env python3
"""Builds the C toolchain that ships with Denim, for one host.

    python3 scripts/build_toolchain.py --host macos-arm64

It downloads pinned official archives, checks their size and SHA-256, keeps only
the files named below, and writes `target/toolchain/<host>/`:

    libexec/             denim-cc (clang), the lld names, llvm-ar, llvm-dlltool,
                         llvm-symbolizer, dsymutil (macOS hosts), config files
    lib/                 the LLVM shared libraries (Windows keeps its DLLs in libexec/)
    lib/clang/           clang's own headers and the builtins for Windows targets
    lib/targets/windows/ mingw-w64 headers and the libraries a program links with
    lib/targets/linux/   musl and compiler-rt as source, which `denim` compiles
                         into the user's cache; see linux_runtime.py
    licenses/

Nothing is compiled here. Apple's SDK is not copied: on macOS clang still needs
the machine's SDK (`-isysroot`) for the C headers and `libSystem`.

macOS hosts can only be assembled on macOS, which has `lipo`, `strip` and
`codesign`. The other hosts' binaries are already stripped upstream.
"""

import argparse
import hashlib
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile
from pathlib import Path

# Importing the other script must not leave a cache folder in `scripts/`.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import linux_runtime  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent

LLVM_MINGW = "https://github.com/mstorsjo/llvm-mingw/releases/download/20261215/"
LLVM = "https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.5/"

MUSL = "https://musl.libc.org/releases/"
LLVM_SOURCE = "https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.8/"
ZIG = "https://ziglang.org/download/0.17.1/"

# Name: (base URL, file, size, SHA-256). The sizes and checksums are the asset
# digests GitHub publishes for each release; musl publishes a PGP signature, which
# was checked against its key (836489290BB6B70F99FFDA0556BCDB593020450F) when the pin
# was made. 23.1.8, the version llvm-mingw
# carries, has no macOS archive; 23.1.5 is the newest 23.x release with one.
PINS = {
    "mingw-macos": (
        LLVM_MINGW,
        "llvm-mingw-20261215-ucrt-macos-universal.tar.xz",
        125039136,
        "b4351e7d29b9b0a706802a29e9006b0c617e06608d8d781d521d463c783bf46c",
    ),
    "mingw-linux-x86_64": (
        LLVM_MINGW,
        "llvm-mingw-20261215-ucrt-ubuntu-22.04-x86_64.tar.xz",
        84086044,
        "7f4e94c4c3a22644d55d161c15c3c0cb4aae2373a83af87e460bb8c0af7058be",
    ),
    "mingw-linux-arm64": (
        LLVM_MINGW,
        "llvm-mingw-20261215-ucrt-ubuntu-22.04-aarch64.tar.xz",
        78065192,
        "8285046ceb5fb848bcdb8db2bdaef075725453b128ab339f8d4498140dd62eb5",
    ),
    "mingw-windows-x86_64": (
        LLVM_MINGW,
        "llvm-mingw-20261215-ucrt-x86_64.zip",
        190743735,
        "3a8a99a53ba23f48e8f9c41214e3170a97aeb1b0b7d9dd2eb4e2c514669a2797",
    ),
    "mingw-windows-arm64": (
        LLVM_MINGW,
        "llvm-mingw-20261215-ucrt-aarch64.zip",
        185840583,
        "229e7ee3a76c1a8a1814691508bbd1671976262f7b63b9c260aeac3bad047bc6",
    ),
    "musl": (
        MUSL,
        "musl-1.2.6.tar.gz",
        1082499,
        "d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a",
    ),
    # For compiler-rt's builtins, the same version as the clang of llvm-mingw.
    "llvm-source": (
        LLVM_SOURCE,
        "llvm-project-23.1.8.src.tar.xz",
        179149036,
        "3c29e3e3f31b01df916fabbbf3590bb1901e6e88f96daa1891f9722a33916433",
    ),
    "llvm-macos-arm64": (
        LLVM,
        "LLVM-23.1.5-macOS-ARM64.tar.xz",
        1569733272,
        "aba592b4a15e8f90c634c5367b51ec8418b8bcd2829865db331a17dc9418dcff",
    ),
    # For macOS C headers (`any-darwin-any/`), `libSystem.tbd`, and mingw-w64 CRT/def sources.
    "zig-source": (
        ZIG,
        "zig-0.17.1.tar.xz",
        23183076,
        "1e89bf06610b769a8c77676c6c8d54b093a0db60f4891f2f91014829012f0e24",
    ),
}

# Host: (system, CPU name in Mach-O files, llvm-mingw archive, dsymutil archive).
# No LLVM 23.x release has an Intel Mac build, so that host has no dsymutil.
HOSTS = {
    "macos-arm64": ("macos", "arm64", "mingw-macos", "llvm-macos-arm64"),
    "macos-x86_64": ("macos", "x86_64", "mingw-macos", None),
    "linux-x86_64": ("linux", None, "mingw-linux-x86_64", None),
    "linux-arm64": ("linux", None, "mingw-linux-arm64", None),
    "windows-x86_64": ("windows", None, "mingw-windows-x86_64", None),
    "windows-arm64": ("windows", None, "mingw-windows-arm64", None),
}

# The Windows targets every host can build for.
TARGET_ARCHES = ("x86_64", "aarch64")

# What linking a Windows program takes: the startup objects, clang's default
# mingw libraries, and what `std` asks for (`shell32`, `bcrypt`, `ntdll`).
# `libm.a` is empty, and is here because C packages ask for `-lm`.
WINDOWS_RUNTIME_LIBS = (
    "crt2.o",
    "crtbegin.o",
    "crtend.o",
    "libadvapi32.a",
    "libbcrypt.a",
    "libkernel32.a",
    "libm.a",
    "libmingw32.a",
    "libmingwex.a",
    "libmoldname.a",
    "libmsvcrt.a",
    "libntdll.a",
    "libshell32.a",
    "libuser32.a",
)

# The system DLLs that C packages commonly ask for, and winpthreads, whose
# headers come with the others. Only its static library ships, so a program
# needs no DLL of ours; `-lpthread` and `-lwinpthread` name the same one.
WINDOWS_PACKAGE_LIBS = (
    "libcomctl32.a",
    "libcomdlg32.a",
    "libcrypt32.a",
    "libdbghelp.a",
    "libdwmapi.a",
    "libgdi32.a",
    "libimm32.a",
    "libiphlpapi.a",
    "libole32.a",
    "liboleaut32.a",
    "libopengl32.a",
    "libpthread.a",
    "libsecur32.a",
    "libsetupapi.a",
    "libshlwapi.a",
    "libuserenv.a",
    "libuuid.a",
    "libversion.a",
    "libwinmm.a",
    "libwinpthread.a",
    "libws2_32.a",
)

# clang's own headers: the C ones, and the x86 and Arm intrinsics. The rest are
# for GPUs, other CPUs, C++ and sanitizers.
CLANG_HEADERS = re.compile(
    r"(std[a-z]+|__std\w+|__float_\w+|float|limits|inttypes|iso646|tgmath|varargs|vadefs"
    r"|builtins|unwind|intrin0?|x86intrin|x86gprintrin|\w*intrin|__wmmintrin_\w+"
    r"|mm_malloc|mm3dnow|cpuid|cet|ptrauth|arm\w*|__arm\w*)\.h"
)

# mingw-w64's headers, without the C++ library and the files only resource and
# IDL compilers read.
MINGW_HEADERS = re.compile(r"(?!c\+\+/|mach-o/).*\.(h|inl|c)")

# Read by clang from the folder it runs in, chosen by the target triple.
WINDOWS_CONFIG = """\
--sysroot=<CFGDIR>/../lib/targets/windows
-rtlib=compiler-rt
-unwindlib=none
-fuse-ld=lld
"""

LLD_NAMES = ("ld64.lld", "ld.lld", "lld-link")

# Every file and link gets this time, so two runs give the same folder.
FILE_TIME = 1765756800


def fail(message):
    sys.exit(f"build_toolchain: {message}")


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as file:
        while block := file.read(1 << 20):
            digest.update(block)
    return digest.hexdigest()


def fetch(name, cache):
    """Returns the pinned archive, downloading it if the cache has none."""
    base, file_name, size, digest = PINS[name]
    path = cache / file_name
    if not path.exists():
        print(f"downloading {file_name} ({size >> 20} MiB)", flush=True)
        part = cache / f"{file_name}.part"
        request = urllib.request.Request(base + file_name, headers={"User-Agent": "denim-build"})
        with urllib.request.urlopen(request) as response, open(part, "wb") as out:
            shutil.copyfileobj(response, out, 1 << 20)
        part.rename(path)
    found = (path.stat().st_size, sha256(path))
    if found != (size, digest):
        fail(f"{path} does not match its pin: {found[0]} bytes, SHA-256 {found[1]}")
    return path


def members(archive):
    """Yields (path inside the archive's top folder, function reading it) for each file."""
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as zip_file:
            for info in zip_file.infolist():
                if not info.is_dir():
                    yield info.filename.split("/", 1)[-1], lambda i=info: zip_file.read(i)
        return
    with tarfile.open(archive, "r|xz") as tar_file:
        for member in tar_file:
            if member.isreg():
                name = member.name.split("/", 1)[-1]
                yield name, lambda m=member: tar_file.extractfile(m).read()


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def mingw_files(system):
    """The llvm-mingw files to keep: {path in the archive: paths in the toolchain}."""
    exe = ".exe" if system == "windows" else ""
    tools = {f"bin/clang-23{exe}": f"libexec/denim-cc{exe}"}
    for tool in ("llvm-ar", "llvm-symbolizer"):
        tools[f"bin/{tool}{exe}"] = f"libexec/{tool}{exe}"
    if system == "windows":
        tools["bin/llvm-dlltool.exe"] = "libexec/llvm-dlltool.exe"
        for library in ("libLLVM-23", "libclang-cpp", "libc++", "libunwind"):
            tools[f"bin/{library}.dll"] = f"libexec/{library}.dll"
    else:
        tools["bin/lld"] = "libexec/lld"
        suffix = "23.1.dylib" if system == "macos" else "so.23.1"
        for library in ("libLLVM", "libclang-cpp"):
            name = f"{library}.{suffix}"
            tools[f"lib/{name}"] = f"lib/{name}"
    files = {source: [destination] for source, destination in tools.items()}
    if system == "windows":
        # lld picks what it links for from the name it was started by. Windows
        # archives cannot count on links, so each name is a copy.
        files["bin/ld.lld.exe"] = [f"libexec/{name}.exe" for name in LLD_NAMES]
    files["LICENSE.TXT"] = ["licenses/LLVM.txt"]
    # The winpthreads headers come with the others, so its licence does too.
    for name in (
        "COPYING",
        "COPYING.MinGW-w64.txt",
        "COPYING.MinGW-w64-runtime.txt",
        "COPYING.winpthreads.txt",
    ):
        files[f"x86_64-w64-mingw32/share/mingw32/{name}"] = [f"licenses/mingw-w64/{name}"]
    for arch in TARGET_ARCHES:
        builtins = f"lib/clang/23/lib/windows/libclang_rt.builtins-{arch}.a"
        files[builtins] = [builtins]
        for library in WINDOWS_RUNTIME_LIBS + WINDOWS_PACKAGE_LIBS:
            source = f"{arch}-w64-mingw32/lib/{library}"
            files[source] = [f"lib/targets/windows/{source}"]
    return files


def header_destination(name, system):
    """Where a header of the llvm-mingw archive goes, if it is kept."""
    clang = name.removeprefix("lib/clang/23/include/")
    if clang != name:
        return name if CLANG_HEADERS.fullmatch(clang) else None
    # The Windows archives keep one `include/`; the others name it "generic".
    folder = "include/" if system == "windows" else "generic-w64-mingw32/include/"
    header = name.removeprefix(folder)
    if header != name and MINGW_HEADERS.fullmatch(header):
        return f"lib/targets/windows/include/{header}"
    return None


def take_mingw(archive, system, out):
    files = mingw_files(system)
    headers = 0
    for name, read in members(archive):
        if ".." in name.split("/") or "\\" in name:
            fail(f"unsafe path in {archive.name}: {name}")
        destinations = files.pop(name, None)
        if destinations is None:
            header = header_destination(name, system)
            if header is None:
                continue
            headers += 1
            destinations = [header]
        data = read()
        for destination in destinations:
            write(out / destination, data)
    if files:
        fail(f"{archive.name} has no {', '.join(sorted(files))}")
    if headers < 1000:
        fail(f"{archive.name} gave only {headers} headers: its layout changed")


def take_dsymutil(name, cache, out):
    """Copies `dsymutil` out of an LLVM release. Unpacking that takes minutes, so
    the file is kept in the cache under the archive's checksum."""
    archive = fetch(name, cache)
    kept = cache / f"dsymutil-{PINS[name][3][:16]}"
    if not kept.exists():
        print(f"unpacking dsymutil from {archive.name}", flush=True)
        for member, read in members(archive):
            if member == "bin/dsymutil":
                part = cache / f"{kept.name}.part"
                part.write_bytes(read())
                part.rename(kept)
                break
        else:
            fail(f"{archive.name} has no bin/dsymutil")
    write(out / "libexec/dsymutil", kept.read_bytes())


def take_compiler_rt(cache, out):
    """Writes shared `lib/compiler_rt/` builtins sources and returns (builtins_dict, digest)."""
    archive = fetch("llvm-source", cache)
    kept = cache / f"builtins-{PINS['llvm-source'][3][:16]}.tar"
    if not kept.exists():
        print(f"unpacking compiler-rt from {archive.name}", flush=True)

        def keep(name):
            if name == "compiler-rt/LICENSE.TXT":
                return "LICENSE.TXT"
            path = linux_runtime.builtins_member(name)
            return path and f"builtins/{path}"

        linux_runtime.pack(linux_runtime.read_tree(archive, keep), kept)
    unpacked = linux_runtime.read_tree(kept, lambda name: name)
    builtins = {
        name.removeprefix("builtins/"): data
        for name, data in unpacked.items()
        if name.startswith("builtins/")
    }
    files = linux_runtime.builtins_files_for_toolchain(builtins)
    for name, data in files.items():
        write(out / "lib/compiler_rt" / name, data)
    write(out / "licenses/compiler-rt.txt", unpacked["LICENSE.TXT"])
    return builtins, linux_runtime.digest(files)


def take_linux(cache, builtins, out):
    """Writes `lib/targets/linux/` and returns the digest of what it wrote."""
    musl = linux_runtime.read_tree(
        fetch("musl", cache), lambda name: name if linux_runtime.musl_member(name) else None
    )
    own = {p.name: p.read_bytes() for p in sorted((ROOT / "lib/targets/linux").iterdir())}
    rt_dir = ROOT / "lib/compiler_rt"
    if rt_dir.is_dir():
        for p in sorted(rt_dir.glob("*.c")):
            own[p.name] = p.read_bytes()
    files = linux_runtime.files_for_toolchain(musl, builtins, own)
    for name, data in files.items():
        write(out / "lib/targets/linux" / name, data)
    write(out / "licenses/musl.txt", musl["COPYRIGHT"])
    return linux_runtime.digest(files)


def take_macos(cache, out):
    """Writes `lib/targets/macos/` (our pure-Denim stub + Zig's C headers and `.tbd`)."""
    archive = fetch("zig-source", cache)
    kept = cache / f"zig-darwin-{PINS['zig-source'][3][:16]}.tar"
    if not kept.exists():
        print(f"unpacking macOS headers and stub from {archive.name}", flush=True)

        def keep(name):
            if name == "LICENSE":
                return "LICENSE"
            if name == "lib/libc/darwin/libSystem.tbd":
                return "c/libSystem.tbd"
            rel = name.removeprefix("lib/libc/include/any-darwin-any/")
            if rel != name:
                return f"include/{rel}"
            return None

        linux_runtime.pack(linux_runtime.read_tree(archive, keep), kept)
    unpacked = linux_runtime.read_tree(kept, lambda name: name)
    files = {
        name: data for name, data in unpacked.items() if name != "LICENSE"
    }
    files["libSystem.tbd"] = (ROOT / "lib/targets/macos/libSystem.tbd").read_bytes()
    for name, data in files.items():
        write(out / "lib/targets/macos" / name, data)
    write(out / "licenses/APSL-2.0.txt", (ROOT / "lib/licenses/APSL-2.0.txt").read_bytes())
    if "LICENSE" in unpacked:
        write(out / "licenses/zig.txt", unpacked["LICENSE"])
    return linux_runtime.digest(files)


def run(*command):
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode:
        fail(f"{' '.join(command)}\n{result.stderr}")
    return result.stdout


def shrink_macho(path, arch):
    """Keeps one CPU, drops debug and local symbols, and signs again: macOS will
    not run a changed binary without a signature."""
    if run("lipo", "-archs", str(path)).split() != [arch]:
        thin = path.with_name(path.name + ".thin")
        run("lipo", str(path), "-thin", arch, "-output", str(thin))
        thin.replace(path)
    path.chmod(0o755)
    run("strip", "-S", "-x", str(path))
    run("codesign", "--force", "--sign", "-", str(path))
    needed = run("otool", "-L", str(path)).splitlines()[1:]
    for line in needed:
        library = line.split()[0]
        if library.startswith(("/usr/lib/", "/System/")):
            continue
        if not (path.parent.parent / "lib" / library.removeprefix("@rpath/")).exists():
            fail(f"{path.name} needs {library}, which is not in the toolchain")


def is_program(relative, system):
    if relative.suffix == ".cfg":
        return False
    if system == "windows":
        return relative.suffix in (".exe", ".dll")
    top = relative.parts[0]
    return top == "libexec" or (top == "lib" and len(relative.parts) == 2)


def assemble(host, cache, out):
    system, arch, mingw, dsymutil = HOSTS[host]
    take_mingw(fetch(mingw, cache), system, out)
    if dsymutil:
        take_dsymutil(dsymutil, cache, out)

    if system == "macos":
        for path in sorted(out.glob("libexec/*")) + sorted(out.glob("lib/*.dylib")):
            shrink_macho(path, arch)
    if system != "windows":
        for name in LLD_NAMES:
            os.symlink("lld", out / "libexec" / name)
        os.symlink("llvm-ar", out / "libexec/llvm-dlltool")

    for target in TARGET_ARCHES:
        # clang looks for the file under the triple as it was spelled or normalized.
        for vendor in ("w64", "pc"):
            write(out / f"libexec/{target}-{vendor}-windows-gnu.cfg", WINDOWS_CONFIG.encode())

    builtins, compiler_rt = take_compiler_rt(cache, out)
    linux = take_linux(cache, builtins, out)
    macos = take_macos(cache, out)

    sources = [PINS[name] for name in (mingw, "musl", "llvm-source", "zig-source", dsymutil) if name]
    notes = [f"Denim C toolchain for {host}", ""]
    notes += [f"{base}{file}\nsha256 {digest}" for base, file, _, digest in sources]
    notes.append(f"compiler-rt sources\nsha256 {compiler_rt}")
    notes.append(f"linux runtime sources\nsha256 {linux}")
    notes.append(f"macos runtime sources\nsha256 {macos}")
    if system == "macos" and not dsymutil:
        notes.append("\ndsymutil is missing: LLVM 23.x has no build of it for this host.")
    write(out / "toolchain.txt", ("\n".join(notes) + "\n").encode())

    set_modes_and_times(out, system)


def set_modes_and_times(out, system):
    """Gives every entry the same mode and time on each run. The top folder too:
    the temporary folder it was built as was private."""
    for path in [out, *sorted(out.rglob("*"))]:
        if path.is_symlink():
            # Windows cannot set the time of a link itself.
            if os.utime in os.supports_follow_symlinks:
                os.utime(path, (FILE_TIME, FILE_TIME), follow_symlinks=False)
            continue
        executable = path.is_dir() or is_program(path.relative_to(out), system)
        path.chmod(0o755 if executable else 0o644)
        os.utime(path, (FILE_TIME, FILE_TIME))


def size_of(folder):
    return sum(p.lstat().st_size for p in folder.rglob("*") if not p.is_dir())


def current_host():
    system = {"Darwin": "macos", "Linux": "linux", "Windows": "windows"}.get(platform.system())
    arch = {"arm64": "arm64", "aarch64": "arm64", "x86_64": "x86_64", "AMD64": "x86_64"}
    return f"{system}-{arch.get(platform.machine())}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--host", choices=HOSTS, default=current_host())
    parser.add_argument("--out", type=Path, help="default: target/toolchain/<host>")
    parser.add_argument("--cache", type=Path, default=ROOT / "target/toolchain/downloads")
    args = parser.parse_args()
    if args.host not in HOSTS:
        fail("name a host with --host")
    if HOSTS[args.host][0] == "macos" and platform.system() != "Darwin":
        fail("a macOS toolchain can only be assembled on macOS")
    out = (args.out or ROOT / "target/toolchain" / args.host).resolve()
    # Only replace a folder this script made.
    if out.exists() and any(out.iterdir()) and not (out / "toolchain.txt").is_file():
        fail(f"{out} is not empty and is not a toolchain folder")
    if HOSTS[args.host][0] == "macos" and not HOSTS[args.host][3]:
        print("warning: LLVM 23.x has no dsymutil for this host, so none is included")

    args.cache.mkdir(parents=True, exist_ok=True)
    out.parent.mkdir(parents=True, exist_ok=True)
    staging = Path(tempfile.mkdtemp(prefix=f"{out.name}.", dir=out.parent))
    try:
        assemble(args.host, args.cache, staging)
        if out.exists():
            shutil.rmtree(out)
        staging.rename(out)
    finally:
        if staging.exists():
            shutil.rmtree(staging)
    print(f"{out}: {size_of(out) / 1e6:.0f} MB")


if __name__ == "__main__":
    main()
