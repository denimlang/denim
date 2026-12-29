//! On-demand target runtimes and import libraries of the bundled toolchain.
//!
//! No prebuilt `.a`, `.lib`, or `.o` ships in the release archive. On the first
//! build for `(denim_version, toolchain_stamp, target, build_mode)`, each target
//! builds its runtime into `<user_cache>/denim/rt/<key>/` via a per-process
//! staging folder and atomic rename, then reuses it on subsequent builds.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::UNIX_EPOCH;

use crate::BuildMode;
use crate::run_cache::{self, fnv1a_128_hex};

/// Monotonic counter so even two threads in the same process never share a staging dir.
static STAGING_SEQ: AtomicUsize = AtomicUsize::new(0);

/// Sentinel file written as the last step before renaming a staging dir into place.
const READY_FILE: &str = ".ready";

/// What musl is compiled with: the flags of its own Makefile.
const MUSL_FLAGS: &[&str] = &[
    "-std=c99",
    "-nostdinc",
    "-ffreestanding",
    "-fno-builtin",
    "-fexcess-precision=standard",
    "-frounding-math",
    "-Os",
    "-D_XOPEN_SOURCE=700",
];

/// Both Linux libraries keep frame pointers, so that a crash report can walk through them.
const COMMON_FLAGS: &[&str] = &[
    "-fno-omit-frame-pointer",
    "-fno-stack-protector",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-pie",
    "-w",
];

/// musl ships these as parts of `libc.a`, and C packages still ask for them by name.
const EMPTY_LIBS: &[&str] = &[
    "libm.a",
    "libpthread.a",
    "libdl.a",
    "librt.a",
    "libutil.a",
    "libresolv.a",
    "libcrypt.a",
    "libxnet.a",
];

/// Computes the cache directory key from `(denim_version, toolchain_stamp, target, build_mode)`.
fn cache_key(root: &Path, cc: &Path, target: &str, mode: BuildMode, extra: &[&[u8]]) -> String {
    let made_from = fs::read_to_string(root.join("toolchain.txt")).unwrap_or_default();
    let cc_stamp = file_stamp(cc);
    let mut chunks: Vec<&[u8]> = vec![
        env!("CARGO_PKG_VERSION").as_bytes(),
        made_from.as_bytes(),
        cc_stamp.as_bytes(),
        target.as_bytes(),
        mode.dir_name().as_bytes(),
    ];
    chunks.extend_from_slice(extra);
    fnv1a_128_hex(&chunks)
}

fn file_stamp(path: &Path) -> String {
    let Ok(meta) = fs::metadata(path) else {
        return String::new();
    };
    let len = meta.len();
    let mtime = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos());
    format!("{len}:{mtime}")
}

/// Ensures `built` is populated via a private staging folder and atomic rename.
/// Two concurrent builds targeting the same cold key never corrupt each other.
fn ensure_cached_dir(
    built: &Path,
    on_cold: impl FnOnce(),
    build_into: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<(), String> {
    if is_ready(built) {
        return Ok(());
    }
    on_cold();
    let seq = STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
    let staging = built.with_extension(format!("tmp-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&staging);
    let made = build_into(&staging)
        .and_then(|()| {
            fs::write(staging.join(READY_FILE), b"ok\n")
                .map_err(|e| format!("cannot finalize the runtime cache: {e}"))
        })
        .and_then(|()| {
            fs::rename(&staging, built)
                .or_else(|e| {
                    // Another process or thread finished first.
                    if is_ready(built) { Ok(()) } else { Err(e) }
                })
                .map_err(|e| format!("cannot store the runtime: {e}"))
        });
    let _ = fs::remove_dir_all(&staging);
    made
}

fn is_ready(dir: &Path) -> bool {
    dir.join(READY_FILE).is_file()
}

/// One CPU's Linux runtime: the sources that ship and the folder they are built into.
#[derive(Debug)]
pub(crate) struct LinuxRuntime {
    /// `lib/targets/linux` of the bundled toolchain.
    sources: PathBuf,
    /// `lib/compiler_rt` of the bundled toolchain (shared across OSes).
    compiler_rt: PathBuf,
    /// Where the objects and libraries are.
    built: PathBuf,
    arch: &'static str,
}

impl LinuxRuntime {
    /// The runtime for `arch`, built now if the cache does not have it. `root` is the
    /// folder of the bundled toolchain and `cc` and `ar` are its programs.
    pub(crate) fn ensure(
        root: &Path,
        cc: &Path,
        ar: &Path,
        arch: &'static str,
        mode: BuildMode,
    ) -> Result<Self, String> {
        let sources = root.join("lib/targets/linux");
        let list = sources.join(format!("sources-{arch}.txt"));
        let list = fs::read_to_string(&list).map_err(|_| {
            format!(
                "the bundled Linux runtime is missing: there is no `{}`",
                list.display()
            )
        })?;
        let compiler_rt = root.join("lib/compiler_rt");
        let key = cache_key(
            root,
            cc,
            &format!("linux-{arch}"),
            mode,
            &[
                MUSL_FLAGS.concat().as_bytes(),
                COMMON_FLAGS.concat().as_bytes(),
            ],
        );
        let cache = run_cache::runtime_cache_dir()
            .map_err(|e| format!("cannot make the runtime cache folder: {e}"))?;
        let runtime = Self {
            sources,
            compiler_rt,
            built: cache.join(key),
            arch,
        };
        ensure_cached_dir(
            &runtime.built,
            || eprintln!("denim: building the C runtime for {arch} Linux (first build only)"),
            |staging| runtime.build_into(cc, ar, &list, staging),
        )?;
        Ok(runtime)
    }

    fn build_into(&self, cc: &Path, ar: &Path, list: &str, out: &Path) -> Result<(), String> {
        fs::create_dir_all(out.join("o")).map_err(|e| format!("cannot write the runtime: {e}"))?;
        // (what the object is for, the source file, the object's name)
        let units: Vec<(&str, &str, String)> = list
            .lines()
            .filter_map(|line| line.split_once(' '))
            .enumerate()
            .map(|(i, (kind, path))| {
                let object = match kind {
                    "libc" | "builtins" => format!("o/{i}.o"),
                    start_file => format!("{start_file}.o"),
                };
                (kind, path, object)
            })
            .collect();
        self.compile_all(cc, &units, out)?;
        for (kind, library) in [("libc", "libc.a"), ("builtins", "libbuiltins.a")] {
            let mut command = Command::new(ar);
            // Run in the folder, so that the names stay short: Windows limits a command.
            command.current_dir(out).arg("rcsD").arg(library);
            command.args(units.iter().filter(|u| u.0 == kind).map(|u| &u.2));
            run("Linux C runtime", command)?;
        }
        for library in EMPTY_LIBS {
            let mut command = Command::new(ar);
            command.current_dir(out).arg("rcsD").arg(library);
            run("Linux C runtime", command)?;
        }
        let _ = fs::remove_dir_all(out.join("o"));
        Ok(())
    }

    fn compile_all(
        &self,
        cc: &Path,
        units: &[(&str, &str, String)],
        out: &Path,
    ) -> Result<(), String> {
        let next = AtomicUsize::new(0);
        let jobs = thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        thread::scope(|scope| {
            let workers: Vec<_> = (0..jobs)
                .map(|_| {
                    scope.spawn(|| {
                        while let Some((kind, source, object)) =
                            units.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            run(
                                "Linux C runtime",
                                self.compile_command(cc, kind, source, &out.join(object)),
                            )?;
                        }
                        Ok(())
                    })
                })
                .collect();
            workers.into_iter().try_for_each(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a runtime build thread failed".to_string()))
            })
        })
    }

    fn compile_command(&self, cc: &Path, kind: &str, source: &str, object: &Path) -> Command {
        let mut command = hermetic_command(cc.as_os_str());
        command.args(self.target_flags()).args(COMMON_FLAGS);
        let source_path = if let Some(rel) = source.strip_prefix("builtins/") {
            if self.compiler_rt.join(rel).is_file() {
                self.compiler_rt.join(rel)
            } else {
                self.sources.join(source)
            }
        } else {
            self.sources.join(source)
        };
        if kind == "builtins" {
            command.args(["-std=c11", "-O2", "-fno-builtin"]);
            command.args(self.include_flags());
            let builtins_inc = if self.compiler_rt.is_dir() {
                self.compiler_rt.clone()
            } else {
                self.sources.join("builtins")
            };
            command.arg("-I").arg(builtins_inc);
        } else {
            command.args(MUSL_FLAGS);
            if kind != "libc" {
                command.arg("-DCRT");
            }
            let musl = self.sources.join("musl");
            let folders = [
                musl.join(format!("arch/{}", self.arch)),
                musl.join("arch/generic"),
                self.sources.join("generated"),
                musl.join("src/include"),
                musl.join("src/internal"),
                self.sources.join(format!("include/{}", self.arch)),
                musl.join("include"),
                self.sources.join("denim"),
            ];
            for folder in folders {
                command.arg("-I").arg(folder);
            }
        }
        command.arg("-c").arg(source_path).arg("-o").arg(object);
        command
    }

    /// The target, for every compile and link.
    fn target_flags(&self) -> Vec<String> {
        let mut flags = vec![format!("--target={}-unknown-linux-musl", self.arch)];
        // Otherwise AArch64 atomics call helpers that only a configured compiler-rt has.
        if self.arch == "aarch64" {
            flags.push("-mno-outline-atomics".to_string());
        }
        flags
    }

    /// The headers a program sees: musl's, and clang's own. None of the machine's.
    fn include_flags(&self) -> Vec<String> {
        let mut flags = vec!["-nostdlibinc".to_string()];
        for folder in [
            format!("include/{}", self.arch),
            "musl/include".to_string(),
            "denim".to_string(),
        ] {
            flags.push("-isystem".to_string());
            flags.push(self.sources.join(folder).display().to_string());
        }
        flags
    }

    /// What compiling Denim's own freestanding C needs: no musl or host headers.
    pub(crate) fn compile_denim_args(&self) -> Vec<String> {
        let mut args = self.target_flags();
        args.push("-nostdlibinc".to_string());
        // A crash report follows frame pointers, and programs are linked at a fixed
        // address. A command that only links has no use for the headers.
        args.extend(
            [
                "-DDENIM_LINUX_SYSCALLS=1",
                "-fno-omit-frame-pointer",
                "-fno-pie",
                "-Qunused-arguments",
            ]
            .map(String::from),
        );
        args
    }

    /// What compiling user C packages and std shims needs: bundled musl headers, never host.
    pub(crate) fn compile_c_args(&self) -> Vec<String> {
        let mut args = self.target_flags();
        args.extend(self.include_flags());
        args.extend(
            ["-fno-omit-frame-pointer", "-fno-pie", "-Qunused-arguments"].map(String::from),
        );
        args
    }

    /// What a link needs before the program's objects.
    pub(crate) fn link_start(&self) -> Vec<String> {
        let mut args: Vec<String> = ["-nostdlib", "-static", "-no-pie"].map(String::from).into();
        args.push(format!("-L{}", self.built.display()));
        args.push(self.file("crt1.o"));
        args.push(self.file("crti.o"));
        args
    }

    /// What a link needs after them and after the libraries they ask for.
    pub(crate) fn link_end(&self) -> Vec<String> {
        ["libc.a", "libbuiltins.a", "crtn.o"]
            .map(|name| self.file(name))
            .into()
    }

    fn file(&self, name: &str) -> String {
        self.built.join(name).display().to_string()
    }
}

/// One CPU's macOS runtime: our own `libSystem.tbd` for pure Denim, Zig's headers
/// and `.tbd` for C code, and `compiler-rt` builtins compiled on first use.
#[derive(Debug)]
pub(crate) struct MacOsRuntime {
    /// `lib/targets/macos` of the bundled toolchain.
    sources: PathBuf,
    /// `lib/compiler_rt` of the bundled toolchain.
    compiler_rt: PathBuf,
    /// `<root>/lib/clang/<ver>` resource dir for freestanding headers.
    resource_dir: Option<PathBuf>,
    /// Where `libbuiltins.a` is built.
    built: PathBuf,
    arch: &'static str,
}

impl MacOsRuntime {
    pub(crate) fn ensure(
        root: &Path,
        cc: &Path,
        ar: &Path,
        resource_dir: Option<PathBuf>,
        arch: &'static str,
        mode: BuildMode,
    ) -> Result<Self, String> {
        let sources = root.join("lib/targets/macos");
        let pure_tbd = sources.join("libSystem.tbd");
        if !pure_tbd.is_file() {
            return Err(format!(
                "the bundled macOS runtime is missing: there is no `{}`",
                pure_tbd.display()
            ));
        }
        let compiler_rt = root.join("lib/compiler_rt");
        let list_path = compiler_rt.join(format!("sources-{arch}.txt"));
        let list = fs::read_to_string(&list_path).map_err(|_| {
            format!(
                "the bundled compiler-rt sources are missing: there is no `{}`",
                list_path.display()
            )
        })?;
        let key = cache_key(
            root,
            cc,
            &format!("macos-{arch}"),
            mode,
            &[b"empty-libs-v1"],
        );
        let cache = run_cache::runtime_cache_dir()
            .map_err(|e| format!("cannot make the runtime cache folder: {e}"))?;
        let runtime = Self {
            sources,
            compiler_rt,
            resource_dir,
            built: cache.join(key),
            arch,
        };
        ensure_cached_dir(
            &runtime.built,
            || eprintln!("denim: building compiler-rt for {arch} macOS (first build only)"),
            |staging| runtime.build_into(cc, ar, &list, staging),
        )?;
        Ok(runtime)
    }

    fn triple(&self) -> &'static str {
        if self.arch == "aarch64" {
            "arm64-apple-macos11"
        } else {
            "x86_64-apple-macos11"
        }
    }

    fn build_into(&self, cc: &Path, ar: &Path, list: &str, out: &Path) -> Result<(), String> {
        fs::create_dir_all(out.join("o")).map_err(|e| format!("cannot write the runtime: {e}"))?;
        let units: Vec<(&str, String)> = list
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .enumerate()
            .map(|(i, path)| (path, format!("o/{i}.o")))
            .collect();
        let next = AtomicUsize::new(0);
        let jobs = thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        thread::scope(|scope| {
            let workers: Vec<_> = (0..jobs)
                .map(|_| {
                    scope.spawn(|| {
                        while let Some((source, object)) =
                            units.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            run(
                                "macOS compiler-rt",
                                self.compile_builtin(cc, source, &out.join(object)),
                            )?;
                        }
                        Ok(())
                    })
                })
                .collect();
            workers.into_iter().try_for_each(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a runtime build thread failed".to_string()))
            })
        })?;
        let mut command = Command::new(ar);
        command.current_dir(out).arg("rcsD").arg("libbuiltins.a");
        command.args(units.iter().map(|u| &u.1));
        run("macOS compiler-rt", command)?;
        // macOS folds libm, libpthread and libdl into libSystem.B.dylib, but C Makefiles
        // still pass `-lm`, `-lpthread` and `-ldl`. Write standard empty `ar` archives.
        for library in ["libm.a", "libpthread.a", "libdl.a"] {
            fs::write(out.join(library), b"!<arch>\n")
                .map_err(|e| format!("cannot write {library}: {e}"))?;
        }
        let _ = fs::remove_dir_all(out.join("o"));
        Ok(())
    }

    fn compile_builtin(&self, cc: &Path, source: &str, object: &Path) -> Command {
        let mut command = hermetic_command(cc.as_os_str());
        command.arg(format!("--target={}", self.triple()));
        if let Some(res) = &self.resource_dir {
            command.arg("-resource-dir").arg(res);
        }
        command.args([
            "-std=c11",
            "-O2",
            "-fno-builtin",
            "-fno-omit-frame-pointer",
            "-fno-stack-protector",
            "-nostdlibinc",
            "-w",
        ]);
        if self.arch == "aarch64" {
            command.arg("-mno-outline-atomics");
        }
        let c_inc = self.sources.join("include");
        if c_inc.is_dir() {
            command.arg("-isystem").arg(c_inc);
        }
        command
            .arg("-I")
            .arg(&self.compiler_rt)
            .arg("-c")
            .arg(self.compiler_rt.join(source))
            .arg("-o")
            .arg(object);
        command
    }

    pub(crate) fn compile_denim_args(&self) -> Vec<String> {
        vec![
            format!("--target={}", self.triple()),
            "-nostdlibinc".to_string(),
        ]
    }

    pub(crate) fn compile_c_args(&self) -> Result<Vec<String>, String> {
        let inc = self.sources.join("include");
        if !inc.is_dir() {
            return Err(format!(
                "the bundled macOS C headers are missing: there is no `{}`",
                inc.display()
            ));
        }
        Ok(vec![
            format!("--target={}", self.triple()),
            "-nostdlibinc".to_string(),
            "-isystem".to_string(),
            inc.display().to_string(),
        ])
    }

    pub(crate) fn link_start(&self, has_c: bool) -> Vec<String> {
        let sdk_ver = if has_c { "26.3" } else { "11.0" };
        let mut args = vec![
            format!("--target={}", self.triple()),
            "-nostdlib".to_string(),
            format!("-Wl,-platform_version,macos,11.0,{sdk_ver}"),
        ];
        if has_c {
            args.push(format!("-L{}", self.built.display()));
        }
        args
    }

    pub(crate) fn link_end(&self, has_c: bool) -> Result<Vec<String>, String> {
        let tbd = if has_c {
            self.sources.join("c/libSystem.tbd")
        } else {
            self.sources.join("libSystem.tbd")
        };
        if !tbd.is_file() {
            return Err(format!(
                "the bundled macOS stub is missing: there is no `{}`",
                tbd.display()
            ));
        }
        Ok(vec![
            tbd.display().to_string(),
            self.built.join("libbuiltins.a").display().to_string(),
        ])
    }
}

/// Compiler flags used to build mingw-w64 CRT/mingw32/mingwex sources (from Zig's `mingw.zig`).
const MINGW_CRT_FLAGS: &[&str] = &[
    "-w",
    "-std=gnu11",
    "-O2",
    "-fno-omit-frame-pointer",
    "-D__USE_MINGW_ANSI_STDIO=0",
    "-D_UCRT",
    "-D__MSVCRT_VERSION__=0xE00",
    "-D_CRTBLD",
    "-D_SYSCRT=1",
    "-D_WIN32_WINNT=0x0f00",
    "-DCRTDLL=1",
    "-DHAVE_CONFIG_H",
];

/// Compiler flags used to build mingw-w64 winpthreads sources.
const WINPTHREAD_FLAGS: &[&str] = &[
    "-w",
    "-std=gnu11",
    "-O2",
    "-fno-omit-frame-pointer",
    "-D__USE_MINGW_ANSI_STDIO=0",
    "-DIN_WINPTHREAD",
];

/// One CPU's Windows runtime: pure-Denim entry + builtins + core import libraries,
/// plus on-demand mingw-w64 CRT/runtime/winpthreads and extra DLL import libraries for C packages.
#[derive(Debug)]
pub(crate) struct WindowsRuntime {
    /// `lib/targets/windows` of the bundled toolchain.
    sources: PathBuf,
    /// `lib/compiler_rt` of the bundled toolchain.
    compiler_rt: PathBuf,
    /// `<root>/lib/clang/<ver>` resource dir for freestanding headers.
    resource_dir: Option<PathBuf>,
    /// Cache dir for pure Denim (`denim_entry.o`, `libbuiltins.a`, core DLL import libs).
    pure_dir: PathBuf,
    /// Cache dir for C packages (`crt2.o`, `crtbegin.o`, `libmingw32.a`, `libmingwex.a`,
    /// `libwinpthread.a`, extra DLL import libs).
    c_dir: Option<PathBuf>,
    arch: &'static str,
}

impl WindowsRuntime {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn ensure(
        root: &Path,
        cc: &Path,
        ar: &Path,
        dlltool: &Path,
        resource_dir: Option<PathBuf>,
        arch: &'static str,
        mode: BuildMode,
        needs_c: bool,
    ) -> Result<Self, String> {
        let sources = root.join("lib/targets/windows");
        let list_path = sources.join(format!("sources-{arch}.txt"));
        let list = fs::read_to_string(&list_path).map_err(|_| {
            format!(
                "the bundled Windows runtime is missing: there is no `{}`",
                list_path.display()
            )
        })?;
        let compiler_rt = root.join("lib/compiler_rt");
        let builtins_path = compiler_rt.join(format!("sources-windows-{arch}.txt"));
        let builtins_list = fs::read_to_string(&builtins_path).map_err(|_| {
            format!(
                "the bundled compiler-rt sources are missing: there is no `{}`",
                builtins_path.display()
            )
        })?;
        if !dlltool.is_file() {
            return Err(format!(
                "the bundled `llvm-dlltool` is missing: there is no `{}`",
                dlltool.display()
            ));
        }
        let cache = run_cache::runtime_cache_dir()
            .map_err(|e| format!("cannot make the runtime cache folder: {e}"))?;
        let pure_key = cache_key(root, cc, &format!("windows-pure-{arch}"), mode, &[]);
        let pure_dir = cache.join(pure_key);
        let c_dir = if needs_c {
            let c_key = cache_key(
                root,
                cc,
                &format!("windows-c-{arch}"),
                mode,
                &[MINGW_CRT_FLAGS.concat().as_bytes()],
            );
            Some(cache.join(c_key))
        } else {
            None
        };
        let runtime = Self {
            sources,
            compiler_rt,
            resource_dir,
            pure_dir,
            c_dir,
            arch,
        };
        ensure_cached_dir(
            &runtime.pure_dir,
            || eprintln!("denim: building the Windows runtime for {arch} (first build only)"),
            |staging| runtime.build_pure(cc, ar, dlltool, &list, &builtins_list, staging),
        )?;
        if let Some(ref c_dir) = runtime.c_dir {
            ensure_cached_dir(
                c_dir,
                || eprintln!("denim: building the Windows C runtime for {arch} (first build only)"),
                |staging| runtime.build_c(cc, ar, dlltool, &list, staging),
            )?;
        }
        Ok(runtime)
    }

    fn triple(&self) -> String {
        format!("{}-w64-mingw32", self.arch)
    }

    fn dlltool_machine(&self) -> &'static str {
        if self.arch == "aarch64" {
            "arm64"
        } else {
            "i386:x86-64"
        }
    }

    fn def_macro(&self) -> &'static str {
        if self.arch == "aarch64" {
            "-DDEF_ARM64=1"
        } else {
            "-DDEF_X64=1"
        }
    }

    fn build_pure(
        &self,
        cc: &Path,
        ar: &Path,
        dlltool: &Path,
        list: &str,
        builtins_list: &str,
        out: &Path,
    ) -> Result<(), String> {
        fs::create_dir_all(out.join("o")).map_err(|e| format!("cannot write the runtime: {e}"))?;
        fs::create_dir_all(out.join("def"))
            .map_err(|e| format!("cannot write the runtime: {e}"))?;

        // 1. Small pure-Denim PE entry object.
        let mut entry = hermetic_command(cc.as_os_str());
        entry.arg(format!("--target={}", self.triple()));
        if let Some(res) = &self.resource_dir {
            entry.arg("-resource-dir").arg(res);
        }
        entry
            .args([
                "-std=c11",
                "-O2",
                "-fno-omit-frame-pointer",
                "-nostdlibinc",
                "-w",
                "-c",
            ])
            .arg(self.sources.join("denim_entry.c"))
            .arg("-o")
            .arg(out.join("denim_entry.o"));
        run("Windows entry object", entry)?;

        // 2. compiler-rt builtins (including chkstk.S).
        let units: Vec<(&str, String)> = builtins_list
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .enumerate()
            .map(|(i, path)| (path, format!("o/{i}.o")))
            .collect();
        self.compile_builtins(cc, &units, out)?;
        let mut ar_cmd = Command::new(ar);
        ar_cmd.current_dir(out).arg("rcsD").arg("libbuiltins.a");
        ar_cmd.args(units.iter().map(|u| &u.1));
        run("Windows compiler-rt", ar_cmd)?;

        // 3. Core DLL import libraries from `.def` / `.def.in`.
        let defs: Vec<(&str, &str)> = list
            .lines()
            .filter_map(|line| {
                let mut parts = line.split_whitespace();
                (parts.next()? == "def_core").then_some((parts.next()?, parts.next()?))
            })
            .collect();
        self.build_import_libs(cc, dlltool, &defs, out)?;
        fs::copy(out.join("libucrtbase.a"), out.join("libmsvcrt.a"))
            .map_err(|e| format!("cannot copy libucrtbase.a to libmsvcrt.a: {e}"))?;

        let _ = fs::remove_dir_all(out.join("o"));
        let _ = fs::remove_dir_all(out.join("def"));
        Ok(())
    }

    fn build_c(
        &self,
        cc: &Path,
        ar: &Path,
        dlltool: &Path,
        list: &str,
        out: &Path,
    ) -> Result<(), String> {
        fs::create_dir_all(out.join("o")).map_err(|e| format!("cannot write the runtime: {e}"))?;
        fs::create_dir_all(out.join("def"))
            .map_err(|e| format!("cannot write the runtime: {e}"))?;

        let mut units: Vec<(&str, &str, String)> = Vec::new();
        let mut defs: Vec<(&str, &str)> = Vec::new();
        for (i, line) in list.lines().enumerate() {
            let mut parts = line.split_whitespace();
            let Some(kind) = parts.next() else {
                continue;
            };
            match kind {
                "def_extra" => {
                    if let (Some(lib), Some(path)) = (parts.next(), parts.next()) {
                        defs.push((lib, path));
                    }
                }
                "crt2" | "crtbegin" => {
                    if let Some(path) = parts.next() {
                        units.push((kind, path, format!("{kind}.o")));
                    }
                }
                "mingw32" | "mingwex" | "winpthread" => {
                    if let Some(path) = parts.next() {
                        units.push((kind, path, format!("o/{i}.o")));
                    }
                }
                _ => {}
            }
        }

        // Compile all CRT, mingw32, mingwex and winpthreads units in parallel.
        let next = AtomicUsize::new(0);
        let jobs = thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        thread::scope(|scope| {
            let workers: Vec<_> = (0..jobs)
                .map(|_| {
                    scope.spawn(|| {
                        while let Some((kind, source, object)) =
                            units.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            run(
                                "Windows C runtime",
                                self.compile_mingw_unit(cc, kind, source, &out.join(object)),
                            )?;
                        }
                        Ok(())
                    })
                })
                .collect();
            workers.into_iter().try_for_each(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a runtime build thread failed".to_string()))
            })
        })?;

        for (kind, library) in [
            ("mingw32", "libmingw32.a"),
            ("mingwex", "libmingwex.a"),
            ("winpthread", "libwinpthread.a"),
        ] {
            let mut cmd = Command::new(ar);
            cmd.current_dir(out).arg("rcsD").arg(library);
            cmd.args(units.iter().filter(|u| u.0 == kind).map(|u| &u.2));
            run("Windows C runtime", cmd)?;
        }
        fs::copy(out.join("libwinpthread.a"), out.join("libpthread.a"))
            .map_err(|e| format!("cannot copy libwinpthread.a to libpthread.a: {e}"))?;
        for empty in ["libm.a", "libmoldname.a"] {
            let mut cmd = Command::new(ar);
            cmd.current_dir(out).arg("rcsD").arg(empty);
            run("Windows C runtime", cmd)?;
        }

        self.build_import_libs(cc, dlltool, &defs, out)?;
        let _ = fs::remove_dir_all(out.join("o"));
        let _ = fs::remove_dir_all(out.join("def"));
        Ok(())
    }

    fn compile_builtins(
        &self,
        cc: &Path,
        units: &[(&str, String)],
        out: &Path,
    ) -> Result<(), String> {
        let next = AtomicUsize::new(0);
        let jobs = thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        thread::scope(|scope| {
            let workers: Vec<_> = (0..jobs)
                .map(|_| {
                    scope.spawn(|| {
                        while let Some((source, object)) =
                            units.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            let mut cmd = hermetic_command(cc.as_os_str());
                            cmd.arg(format!("--target={}", self.triple()));
                            if let Some(res) = &self.resource_dir {
                                cmd.arg("-resource-dir").arg(res);
                            }
                            cmd.args([
                                "-std=c11",
                                "-O2",
                                "-fno-builtin",
                                "-fno-omit-frame-pointer",
                                "-fno-stack-protector",
                                "-nostdlibinc",
                                "-w",
                            ]);
                            if self.arch == "aarch64" {
                                cmd.arg("-mno-outline-atomics");
                            }
                            cmd.arg("-isystem")
                                .arg(self.sources.join("include"))
                                .arg("-I")
                                .arg(&self.compiler_rt)
                                .arg("-c")
                                .arg(self.compiler_rt.join(source))
                                .arg("-o")
                                .arg(out.join(object));
                            run("Windows compiler-rt", cmd)?;
                        }
                        Ok(())
                    })
                })
                .collect();
            workers.into_iter().try_for_each(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a runtime build thread failed".to_string()))
            })
        })
    }

    fn compile_mingw_unit(&self, cc: &Path, kind: &str, source: &str, object: &Path) -> Command {
        let mut cmd = hermetic_command(cc.as_os_str());
        cmd.arg(format!("--target={}", self.triple()));
        if let Some(res) = &self.resource_dir {
            cmd.arg("-resource-dir").arg(res);
        }
        cmd.arg("-nostdlibinc");
        if self.arch == "aarch64" {
            cmd.arg("-mno-outline-atomics");
        }
        if kind == "winpthread" {
            cmd.args(WINPTHREAD_FLAGS);
            cmd.arg("-I").arg(self.sources.join("src/winpthreads"));
        } else {
            cmd.args(MINGW_CRT_FLAGS);
            cmd.arg("-I").arg(self.sources.join("src/include"));
        }
        cmd.arg("-isystem")
            .arg(self.sources.join("include"))
            .arg("-c")
            .arg(self.sources.join(source))
            .arg("-o")
            .arg(object);
        cmd
    }

    fn build_import_libs(
        &self,
        cc: &Path,
        dlltool: &Path,
        defs: &[(&str, &str)],
        out: &Path,
    ) -> Result<(), String> {
        let next = AtomicUsize::new(0);
        let jobs = thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        thread::scope(|scope| {
            let workers: Vec<_> = (0..jobs)
                .map(|_| {
                    scope.spawn(|| {
                        while let Some((lib, rel_path)) =
                            defs.get(next.fetch_add(1, Ordering::Relaxed))
                        {
                            let src_path = self.sources.join(rel_path);
                            let def_path = if rel_path.ends_with(".def.in") {
                                let pp = out.join(format!("def/{lib}.def"));
                                let mut pre = hermetic_command(cc.as_os_str());
                                pre.arg(format!("--target={}", self.triple()))
                                    .args(["-E", "-P", "-x", "c", self.def_macro(), "-w"])
                                    .arg("-I")
                                    .arg(self.sources.join("src/def-include"))
                                    .arg(&src_path)
                                    .arg("-o")
                                    .arg(&pp);
                                run("Windows import library", pre)?;
                                pp
                            } else {
                                src_path
                            };
                            let mut dt = Command::new(dlltool);
                            dt.arg("-m")
                                .arg(self.dlltool_machine())
                                .arg("-d")
                                .arg(&def_path)
                                .arg("-l")
                                .arg(out.join(format!("lib{lib}.a")));
                            run("Windows import library", dt)?;
                        }
                        Ok(())
                    })
                })
                .collect();
            workers.into_iter().try_for_each(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a runtime build thread failed".to_string()))
            })
        })
    }

    pub(crate) fn link_start(&self, has_c: bool) -> Vec<String> {
        let mut args = vec![
            format!("--target={}", self.triple()),
            "-nostdlib".to_string(),
            "-Wl,--subsystem,console".to_string(),
        ];
        if has_c {
            if let Some(ref c_dir) = self.c_dir {
                args.push(format!("-L{}", c_dir.display()));
                args.push(format!("-L{}", self.pure_dir.display()));
                args.push(c_dir.join("crt2.o").display().to_string());
                args.push(c_dir.join("crtbegin.o").display().to_string());
            }
        } else {
            args.push("-Wl,-e,mainCRTStartup".to_string());
            args.push(format!("-L{}", self.pure_dir.display()));
            args.push(self.pure_dir.join("denim_entry.o").display().to_string());
        }
        args
    }

    pub(crate) fn link_end(&self, has_c: bool) -> Vec<String> {
        let pure = |name: &str| self.pure_dir.join(name).display().to_string();
        if has_c && let Some(ref c_dir) = self.c_dir {
            let c_lib = |name: &str| c_dir.join(name).display().to_string();
            return vec![
                "-Wl,--start-group".to_string(),
                c_lib("libmingw32.a"),
                c_lib("libmingwex.a"),
                pure("libmsvcrt.a"),
                pure("libkernel32.a"),
                pure("libntdll.a"),
                pure("libbcrypt.a"),
                pure("libshell32.a"),
                pure("libadvapi32.a"),
                pure("libuser32.a"),
                pure("libbuiltins.a"),
                "-Wl,--end-group".to_string(),
            ];
        }
        vec![
            "-Wl,--start-group".to_string(),
            pure("libucrtbase.a"),
            pure("libkernel32.a"),
            pure("libntdll.a"),
            pure("libbcrypt.a"),
            pure("libshell32.a"),
            pure("libbuiltins.a"),
            "-Wl,--end-group".to_string(),
        ]
    }
}

/// The variables that make clang or lld look in folders of the machine's own.
const HOST_SEARCH_VARIABLES: &[&str] = &[
    "CPATH",
    "C_INCLUDE_PATH",
    "LIBRARY_PATH",
    "COMPILER_PATH",
    "GCC_EXEC_PREFIX",
    "CCC_OVERRIDE_OPTIONS",
];

/// A command for a bundled tool, which the machine's search variables do not reach.
pub(crate) fn hermetic_command(program: &std::ffi::OsStr) -> Command {
    let mut command = Command::new(program);
    for variable in HOST_SEARCH_VARIABLES {
        command.env_remove(variable);
    }
    command
}

fn run(label: &str, mut command: Command) -> Result<(), String> {
    let program = PathBuf::from(command.get_program());
    let output = command
        .output()
        .map_err(|e| format!("cannot start `{}`: {e}", program.display()))?;
    if output.status.success() {
        return Ok(());
    }
    let args: Vec<_> = command.get_args().map(|a| a.to_string_lossy()).collect();
    let errors = String::from_utf8_lossy(&output.stderr);
    let first: Vec<&str> = errors.lines().take(10).collect();
    Err(format!(
        "building the {label} failed:\n{} {}\n{}",
        program.display(),
        args.join(" "),
        first.join("\n")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Barrier};

    #[test]
    fn concurrent_cold_cache_builds_do_not_race_or_corrupt() {
        let dir = std::env::temp_dir().join(format!("denim-rt-race-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let target = dir.join("entry");
        let barrier = Arc::new(Barrier::new(2));

        let mut handles = Vec::new();
        for id in 0..2 {
            let b = Arc::clone(&barrier);
            let t = target.clone();
            handles.push(thread::spawn(move || {
                b.wait();
                ensure_cached_dir(
                    &t,
                    || {},
                    |staging| {
                        fs::create_dir_all(staging).map_err(|e| e.to_string())?;
                        fs::write(staging.join("libbuiltins.a"), format!("built-by-{id}"))
                            .map_err(|e| e.to_string())?;
                        Ok(())
                    },
                )
            }));
        }
        for h in handles {
            h.join().unwrap().unwrap();
        }
        assert!(is_ready(&target));
        let data = fs::read_to_string(target.join("libbuiltins.a")).unwrap();
        assert!(data == "built-by-0" || data == "built-by-1", "{data}");
        let leftover: Vec<_> = fs::read_dir(&dir)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp-"))
            .collect();
        assert!(leftover.is_empty(), "leftover temp dirs: {leftover:?}");
        let _ = fs::remove_dir_all(&dir);
    }
}
