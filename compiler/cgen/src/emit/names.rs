//! The C names of Denim functions, for the emitter and for whoever reads them back from a
//! binary (the crash report).

use denim_mir::MirModule;
use denim_sema::TypeOwner;

use super::shims;

const FN_PREFIX: &str = "denim_fn_";

/// The C name of each function of `mir`, in the order of `mir.functions`.
#[must_use]
pub fn fn_c_names(mir: &MirModule) -> Vec<String> {
    let mut names = Vec::with_capacity(mir.functions.len());
    for f in &mir.functions {
        let pkg_pfx = f
            .pkg
            .as_deref()
            .map_or_else(String::new, |p| format!("{p}_"));
        let owner_name = match f.owner {
            Some(TypeOwner::Struct(sid)) => Some(
                mir.structs[sid.0]
                    .c_name
                    .as_deref()
                    .unwrap_or(mir.structs[sid.0].name.as_str()),
            ),
            Some(TypeOwner::Enum(eid)) => Some(
                mir.enums[eid.0]
                    .c_name
                    .as_deref()
                    .unwrap_or(mir.enums[eid.0].name.as_str()),
            ),
            Some(TypeOwner::Distinct(did)) => Some(mir.distincts[did.0].name.as_str()),
            Some(TypeOwner::BuiltinString) => Some("string"),
            Some(TypeOwner::BuiltinAlloc) => Some("Alloc"),
            Some(TypeOwner::BuiltinBytes) => Some("bytes"),
            Some(TypeOwner::BuiltinInt(k)) => Some(k.name()),
            None => None,
        };
        let fn_base = f.c_name.as_deref().unwrap_or(f.name.as_str());
        names.push(match owner_name {
            Some(tname) => format!(
                "{FN_PREFIX}{pkg_pfx}{}{tname}_{}{fn_base}",
                tname.len(),
                fn_base.len(),
            ),
            None => format!("{FN_PREFIX}{pkg_pfx}{fn_base}"),
        });
    }
    // A C function is reached through its shim, which has a name of its own.
    for (fid, name) in &shims::shim_names(mir) {
        names[fid.0].clone_from(name);
    }
    names
}

/// Whether a symbol of a built program is a Denim function.
#[must_use]
pub fn is_fn_symbol(symbol: &str) -> bool {
    symbol.starts_with(FN_PREFIX)
}

/// The readable rest of a Denim function's symbol, for one that is not in the module.
#[must_use]
pub fn without_fn_prefix(symbol: &str) -> &str {
    symbol.strip_prefix(FN_PREFIX).unwrap_or(symbol)
}
