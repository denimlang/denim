//! `[package].targets`: the operating systems and CPUs a package says it supports.

/// The operating systems `targets` can list.
pub const OS_NAMES: [&str; 3] = ["windows", "macos", "linux"];
/// The CPUs `targets` can list. All of them are 64-bit.
pub const CPU_NAMES: [&str; 2] = ["x86_64", "arm64"];
/// Every system and CPU that is 64-bit.
pub const WIDTH_NAME: &str = "64-bit";

/// The names listed in `targets`; empty when the package has none, which means every target.
///
/// Systems and CPUs narrow separately: a list that names no system supports every system,
/// and a list that names no CPU supports every CPU.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Targets {
    names: Vec<String>,
}

impl Targets {
    /// `names` must each be one of [`OS_NAMES`], [`CPU_NAMES`] or [`WIDTH_NAME`].
    #[must_use]
    pub fn new(names: Vec<String>) -> Self {
        Self { names }
    }

    #[must_use]
    pub fn supports_os(&self, os: &str) -> bool {
        self.supports(os, &OS_NAMES)
    }

    #[must_use]
    pub fn supports_cpu(&self, cpu: &str) -> bool {
        self.supports(cpu, &CPU_NAMES)
    }

    fn supports(&self, name: &str, kind: &[&str]) -> bool {
        let lists = |wanted: &str| self.names.iter().any(|n| n == wanted);
        lists(name) || !kind.iter().any(|other| lists(other))
    }

    /// Whether every target listed is 64-bit, so that `int` is proved at 64 bits.
    #[must_use]
    pub fn pins_64_bit(&self) -> bool {
        self.names
            .iter()
            .any(|n| n == WIDTH_NAME || CPU_NAMES.contains(&n.as_str()))
    }

    /// A system or CPU that `parent` supports and this package does not.
    #[must_use]
    pub fn missing_for(&self, parent: &Self) -> Option<&'static str> {
        let os = OS_NAMES
            .into_iter()
            .find(|os| parent.supports_os(os) && !self.supports_os(os));
        os.or_else(|| {
            CPU_NAMES
                .into_iter()
                .find(|cpu| parent.supports_cpu(cpu) && !self.supports_cpu(cpu))
        })
    }

    /// The list as an error message writes it.
    #[must_use]
    pub fn listed(&self) -> String {
        let quoted: Vec<String> = self.names.iter().map(|n| format!("\"{n}\"")).collect();
        format!("[{}]", quoted.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::Targets;

    fn targets(names: &[&str]) -> Targets {
        Targets::new(names.iter().map(ToString::to_string).collect())
    }

    #[test]
    fn systems_and_cpus_narrow_separately() {
        let none = targets(&[]);
        assert!(none.supports_os("windows") && none.supports_cpu("arm64"));
        assert!(!none.pins_64_bit());

        let linux = targets(&["linux"]);
        assert!(linux.supports_os("linux") && !linux.supports_os("macos"));
        assert!(linux.supports_cpu("x86_64") && linux.supports_cpu("arm64"));
        assert!(!linux.pins_64_bit());

        let arm = targets(&["arm64"]);
        assert!(arm.supports_os("windows") && !arm.supports_cpu("x86_64"));
        assert!(arm.pins_64_bit());

        let both = targets(&["linux", "macos", "x86_64"]);
        assert!(both.supports_os("macos") && !both.supports_os("windows"));
        assert!(both.supports_cpu("x86_64") && !both.supports_cpu("arm64"));

        let wide = targets(&["64-bit"]);
        assert!(wide.supports_os("linux") && wide.supports_cpu("arm64"));
        assert!(wide.pins_64_bit());
    }

    #[test]
    fn a_dependency_must_support_what_its_parent_does() {
        let linux = targets(&["linux"]);
        let unix = targets(&["linux", "macos"]);
        assert_eq!(unix.missing_for(&linux), None);
        assert_eq!(linux.missing_for(&unix), Some("macos"));
        assert_eq!(linux.missing_for(&targets(&[])), Some("windows"));
        assert_eq!(targets(&["x86_64"]).missing_for(&linux), Some("arm64"));
        assert_eq!(targets(&[]).missing_for(&unix), None);
    }
}
