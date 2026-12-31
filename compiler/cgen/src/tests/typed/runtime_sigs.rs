//! The signatures of the functions that the runtime headers define, read from their text.

use std::collections::HashMap;
use std::fs;

/// The return type and the parameter types of a function, as C text.
pub(super) type Signatures = HashMap<String, (String, Vec<String>)>;

pub(super) fn runtime_signatures() -> Signatures {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/runtime");
    let mut found = Signatures::new();
    for entry in fs::read_dir(dir).expect("runtime headers") {
        let text = fs::read_to_string(entry.expect("entry").path()).expect("read header");
        let lines: Vec<&str> = text.lines().collect();
        for at in 0..lines.len() {
            // A long parameter list goes on over the next lines.
            let head = lines[at..].iter().take(4).copied().collect::<Vec<_>>();
            read_definition(&head.join(" "), &mut found);
        }
    }
    found
}

/// Reads `static [inline] ret name(params)` when the text starts with one.
fn read_definition(line: &str, found: &mut Signatures) {
    let line = line
        .trim_start_matches("__attribute__((unused)) ")
        .trim_start_matches("DENIM_RT_MAYBE_UNUSED ");
    let Some(rest) = line.strip_prefix("static ") else {
        return;
    };
    let Some(open) = rest.find('(') else { return };
    let head = &rest[..open];
    if head.contains([';', '=', '{']) {
        return;
    }
    let Some(at) = head.rfind([' ', '*']) else {
        return;
    };
    let name = head[at + 1..].to_string();
    let ret = head[..=at]
        .replace("inline ", "")
        .replace("DENIM_COLD ", "")
        .replace("DENIM_UNUSED ", "")
        .replace("_Noreturn ", "");
    let mut depth = 0;
    let mut params = Vec::new();
    let mut start = open + 1;
    for (i, c) in rest.char_indices().skip(open) {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if (c == ',' && depth == 1) || (c == ')' && depth == 0) {
            params.push(param_type(&rest[start..i]));
            start = i + 1;
        }
        if depth == 0 {
            break;
        }
    }
    if depth != 0 {
        return;
    }
    if params == ["void"] {
        params.clear();
    }
    found.insert(name, (ret.trim().to_string(), params));
}

/// A parameter without its name.
fn param_type(param: &str) -> String {
    let param = param.trim();
    if param == "void" || param == "..." || param.contains("(*") {
        return param.to_string();
    }
    let at = param.rfind([' ', '*']).map_or(param.len(), |at| at + 1);
    param[..at].trim().to_string()
}
