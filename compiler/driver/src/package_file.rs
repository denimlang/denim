//! The file that speaks for a package: `<pkg>.den`, whose header is the package's documentation.

use std::path::Path;

use denim_sema::{PackageInput, StdPkg};
use denim_syntax::ast::{Item, UseDecl};
use denim_syntax::{SourceEntry, Span};

use crate::hover::doc_comment_above;
use crate::target::LoadedTarget;

/// A `use` line and the package whose file it stands in.
pub(crate) struct PackageUse<'a> {
    pub decl: &'a UseDecl,
    user: &'a PackageInput,
}

/// Finds the `use` whose package name is at `name_span`.
pub(crate) fn find_package_use(target: &LoadedTarget, name_span: Span) -> Option<PackageUse<'_>> {
    for user in &target.packages {
        for file in &user.files {
            for item in &file.items {
                if let Item::Use(decl) = item
                    && decl.path.last().is_some_and(|id| id.span == name_span)
                {
                    return Some(PackageUse { decl, user });
                }
            }
        }
    }
    None
}

/// The imported package's `<pkg>.den`, named after the package itself and not its `[deps]` alias.
/// `None` when the package has no such file: no other file stands in for it.
pub(crate) fn package_file<'a>(
    target: &'a LoadedTarget,
    package_use: &PackageUse<'_>,
) -> Option<&'a SourceEntry> {
    let path = &package_use.decl.path;
    if path.len() == 2 && path[0].name == "std" {
        let file_name = StdPkg::from_name(&path[1].name)?.file_name();
        return target
            .source_map
            .entries()
            .iter()
            .find(|entry| entry.name == file_name);
    }

    let alias = &path.last()?.name;
    let user = package_use.user;
    let name = user.deps.get(alias).or_else(|| user.test_deps.get(alias))?;
    let package = target
        .packages
        .iter()
        .find(|p| p.name.as_ref() == Some(name))?;
    package
        .files
        .iter()
        .map(|file| target.source_map.file_for_offset(file.span.start))
        .find(|entry| Path::new(&entry.name).file_stem() == Some(name.as_ref()))
}

/// The `//` block that starts on line 1, when a blank line or the end of the file follows it.
/// Without the blank line it documents the declaration below it, not the package.
pub(crate) fn package_doc(file_src: &str) -> Option<String> {
    let mut block_end = 0;
    for line in file_src.split_inclusive('\n') {
        let text = line.trim();
        if !text.starts_with("//") {
            if !text.is_empty() {
                return None;
            }
            break;
        }
        block_end += line.len();
    }
    doc_comment_above(file_src, block_end)
}

#[cfg(test)]
mod tests {
    use denim_sema::StdPkg;

    use super::package_doc;

    #[test]
    fn package_doc_needs_a_blank_line_after_the_header() {
        let doc = |src| package_doc(src);
        assert_eq!(
            doc("// One.\n//\n// Two.\n\nfn f() {}\n").as_deref(),
            Some("One.\n\nTwo.")
        );
        assert_eq!(
            doc("// One.\r\n// Two.\r\n\r\nfn f() {}\r\n").as_deref(),
            Some("One.\nTwo.")
        );
        assert_eq!(
            doc("// Only a header.\n").as_deref(),
            Some("Only a header.")
        );
        assert_eq!(doc("// About f.\nfn f() {}\n"), None);
        assert_eq!(doc("\n// Not on line 1.\n\nfn f() {}\n"), None);
        assert_eq!(doc("fn f() {}\n"), None);
        assert_eq!(doc(""), None);
    }

    #[test]
    fn every_std_package_has_a_doc() {
        for pkg in StdPkg::ALL {
            assert!(
                package_doc(pkg.source()).is_some(),
                "{} needs a header: a `//` block on line 1, then a blank line",
                pkg.file_name()
            );
        }
    }
}
