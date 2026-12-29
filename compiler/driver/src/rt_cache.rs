//! The Linux C runtime of the bundled toolchain: musl and compiler-rt's builtins,
//! compiled from the sources in `lib/targets/linux/` into the user's cache at the
//! first build that needs them, so that no compiled library ships.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use crate::run_cache::{self, fnv1a_128_hex};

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

/// Both libraries keep frame pointers, so that a crash report can walk through them.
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

/// One CPU's Linux runtime: the sources that ship and the folder they are built into.
#[derive(Debug)]
pub(crate) struct LinuxRuntime {
    /// `lib/targets/linux` of the bundled toolchain.
    sources: PathBuf,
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
    ) -> Result<Self, String> {
        let sources = root.join("lib/targets/linux");
        let list = sources.join(format!("sources-{arch}.txt"));
        let list = fs::read_to_string(&list).map_err(|_| {
            format!(
                "the bundled Linux runtime is missing: there is no `{}`",
                list.display()
            )
        })?;
        // `toolchain.txt` names the compiler and holds a digest of the sources.
        let made_from = fs::read_to_string(root.join("toolchain.txt")).unwrap_or_default();
        let key = fnv1a_128_hex(&[
            made_from.as_bytes(),
            arch.as_bytes(),
            MUSL_FLAGS.concat().as_bytes(),
            COMMON_FLAGS.concat().as_bytes(),
            env!("CARGO_PKG_VERSION").as_bytes(),
        ]);
        let cache = run_cache::runtime_cache_dir()
            .map_err(|e| format!("cannot make the runtime cache folder: {e}"))?;
        let runtime = Self {
            sources,
            built: cache.join(key),
            arch,
        };
        if !runtime.built.is_dir() {
            eprintln!("denim: building the C runtime for {arch} Linux (first build only)");
            runtime.build(cc, ar, &list)?;
        }
        Ok(runtime)
    }

    /// Compiles into a folder of its own and renames it into place, so that a build
    /// that is interrupted, or another one running beside it, never leaves half a
    /// runtime to be used.
    fn build(&self, cc: &Path, ar: &Path, list: &str) -> Result<(), String> {
        let staging = self
            .built
            .with_extension(format!("tmp-{}", std::process::id()));
        let _ = fs::remove_dir_all(&staging);
        let made = self.build_into(cc, ar, list, &staging).and_then(|()| {
            fs::rename(&staging, &self.built)
                .or_else(|e| {
                    // Someone else finished first.
                    if self.built.is_dir() { Ok(()) } else { Err(e) }
                })
                .map_err(|e| format!("cannot store the runtime: {e}"))
        });
        let _ = fs::remove_dir_all(&staging);
        made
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
            run(command)?;
        }
        for library in EMPTY_LIBS {
            let mut command = Command::new(ar);
            command.current_dir(out).arg("rcsD").arg(library);
            run(command)?;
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
                            run(self.compile_command(cc, kind, source, &out.join(object)))?;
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
        if kind == "builtins" {
            command.args(["-std=c11", "-O2", "-fno-builtin"]);
            command.args(self.include_flags());
            command.arg("-I").arg(self.sources.join("builtins"));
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
        command
            .arg("-c")
            .arg(self.sources.join(source))
            .arg("-o")
            .arg(object);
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

fn run(mut command: Command) -> Result<(), String> {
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
        "building the Linux C runtime failed:\n{} {}\n{}",
        program.display(),
        args.join(" "),
        first.join("\n")
    ))
}
