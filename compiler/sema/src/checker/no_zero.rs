//! Zero-value eligibility analysis and diagnostic formatting for types without an empty value.

use std::collections::HashSet;

use crate::types::{EnumId, StructId, Type};

use super::Checker;

enum NoZeroStep {
    Field(String, String),
    Array(usize),
}

pub(super) struct NoZeroReason {
    leaf: NoZeroLeaf,
    /// Wrapping steps from outer type down to the leaf type.
    steps: Vec<NoZeroStep>,
}

enum NoZeroLeaf {
    Enum(EnumId),
    Result {
        ok: Type,
        ok_reason: Option<Box<NoZeroReason>>,
        err: Type,
        err_reason: Option<Box<NoZeroReason>>,
    },
    NonZeroable(String),
}

impl<'a> Checker<'a> {
    /// Checks whether `ty` lacks an empty/zero value (enum, `Result`, `ref`, `weak`, `fn`, or a
    /// struct/array containing one). Returns the offending leaf type and field path.
    pub(super) fn find_no_zero_value(&self, ty: &Type) -> Option<NoZeroReason> {
        let mut visited = HashSet::new();
        self.find_no_zero_value_inner(ty, &mut visited)
    }

    fn find_no_zero_value_inner(
        &self,
        ty: &Type,
        visited: &mut HashSet<StructId>,
    ) -> Option<NoZeroReason> {
        match ty.peel_alias() {
            Type::Enum(eid) => Some(NoZeroReason {
                leaf: NoZeroLeaf::Enum(*eid),
                steps: Vec::new(),
            }),
            // `Option[T]` has empty value `None` (even when `T` is an enum or `Result`).
            Type::Option(_) => None,
            Type::Result { ok, err } => {
                let mut ok_visited = visited.clone();
                let ok_reason = self
                    .find_no_zero_value_inner(ok, &mut ok_visited)
                    .map(Box::new);
                let mut err_visited = visited.clone();
                let err_reason = self
                    .find_no_zero_value_inner(err, &mut err_visited)
                    .map(Box::new);
                Some(NoZeroReason {
                    leaf: NoZeroLeaf::Result {
                        ok: (**ok).clone(),
                        ok_reason,
                        err: (**err).clone(),
                        err_reason,
                    },
                    steps: Vec::new(),
                })
            }
            Type::Array { len, elem } => {
                let mut sub = self.find_no_zero_value_inner(elem, visited)?;
                sub.steps.insert(0, NoZeroStep::Array(*len));
                Some(sub)
            }
            Type::Struct(sid) => {
                if !visited.insert(*sid) {
                    return None;
                }
                let sdef = self.struct_defs.get(sid.0)?;
                if sdef.is_resource {
                    return Some(NoZeroReason {
                        leaf: NoZeroLeaf::NonZeroable(self.type_name(ty)),
                        steps: Vec::new(),
                    });
                }
                for f in &sdef.fields {
                    if let Some(mut sub) = self.find_no_zero_value_inner(&f.ty, visited) {
                        sub.steps
                            .insert(0, NoZeroStep::Field(sdef.name.clone(), f.name.clone()));
                        return Some(sub);
                    }
                }
                None
            }
            Type::Int(_)
            | Type::Float(_)
            | Type::Bool
            | Type::String
            | Type::View(_)
            | Type::List(_)
            | Type::Void
            | Type::Never
            | Type::Error
            | Type::Cap(_) => None,
            Type::Ref(_)
            | Type::Weak(_)
            | Type::Ptr(_)
            | Type::MutPtr(_)
            | Type::RawPtr(_)
            | Type::RawMutPtr(_)
            | Type::Fn { .. }
            | Type::TypeParam { .. } => Some(NoZeroReason {
                leaf: NoZeroLeaf::NonZeroable(self.type_name(ty)),
                steps: Vec::new(),
            }),
            Type::Atomic(inner) | Type::Lock(inner) => {
                self.find_no_zero_value_inner(inner, visited)
            }
            Type::Distinct(did) => {
                let ddef = self.distinct_defs.get(did.0)?;
                if let Some(rule) = &ddef.rule
                    && self.eval_const_rule_violation(rule, 0)
                {
                    return Some(NoZeroReason {
                        leaf: NoZeroLeaf::NonZeroable(self.type_name(ty)),
                        steps: Vec::new(),
                    });
                }
                self.find_no_zero_value_inner(&ddef.repr_ty, visited)
            }
            Type::Alias { .. } => unreachable!("peeled above"),
        }
    }

    fn format_enum_cases(&self, eid: EnumId) -> Vec<String> {
        let Some(edef) = self.enum_defs.get(eid.0) else {
            return Vec::new();
        };
        edef.variants
            .iter()
            .map(|v| {
                if v.fields.is_empty() {
                    format!("{}.{}", edef.name, v.name)
                } else {
                    let placeholders = vec!["_"; v.fields.len()].join(", ");
                    format!("{}.{}({placeholders})", edef.name, v.name)
                }
            })
            .collect()
    }

    fn format_no_zero_cases(&self, reason: &NoZeroReason) -> Vec<String> {
        let leaf_cases: Vec<String> = match &reason.leaf {
            NoZeroLeaf::Enum(eid) => self.format_enum_cases(*eid),
            NoZeroLeaf::Result {
                ok,
                ok_reason,
                err_reason,
                ..
            } => {
                let mut cases = Vec::new();
                if *ok == Type::Void {
                    cases.push("Ok()".to_string());
                } else if let Some(sub) = ok_reason {
                    for c in self.format_no_zero_cases(sub) {
                        cases.push(format!("Ok({c})"));
                    }
                } else {
                    cases.push("Ok(_)".to_string());
                }
                if let Some(sub) = err_reason {
                    for c in self.format_no_zero_cases(sub) {
                        cases.push(format!("Err({c})"));
                    }
                } else {
                    cases.push("Err(_)".to_string());
                }
                cases
            }
            NoZeroLeaf::NonZeroable(_) => Vec::new(),
        };

        // Wrap nested struct literals and arrays from innermost to outermost.
        let mut wrapped = leaf_cases;
        for step in reason.steps.iter().rev() {
            wrapped = match step {
                NoZeroStep::Field(sname, fname) => wrapped
                    .into_iter()
                    .map(|v| format!("{sname}{{ {fname}: {v} }}"))
                    .collect(),
                NoZeroStep::Array(len) => wrapped
                    .into_iter()
                    .map(|v| {
                        if *len == 0 {
                            "[]".to_string()
                        } else if *len <= 3 {
                            format!("[{}]", vec![v; *len].join(", "))
                        } else {
                            format!("[{v}, ...]")
                        }
                    })
                    .collect(),
            };
        }
        wrapped
    }

    fn no_zero_leaf_name(&self, leaf: &NoZeroLeaf) -> String {
        match leaf {
            NoZeroLeaf::Enum(eid) => self.enum_names[eid.0].clone(),
            NoZeroLeaf::Result { ok, err, .. } => {
                format!("Result[{}, {}]", self.type_name(ok), self.type_name(err))
            }
            NoZeroLeaf::NonZeroable(name) => name.clone(),
        }
    }

    pub(super) fn describe_no_zero_field(
        &self,
        field_name: &str,
        _field_ty: &Type,
        reason: &NoZeroReason,
    ) -> (String, Vec<String>) {
        let leaf_name = self.no_zero_leaf_name(&reason.leaf);
        let art = article_for(&leaf_name);
        let field_chain: Vec<&str> = reason
            .steps
            .iter()
            .filter_map(|s| match s {
                NoZeroStep::Field(_, f) => Some(f.as_str()),
                NoZeroStep::Array(_) => None,
            })
            .collect();
        let label = if reason.steps.is_empty() {
            format!(
                "`{field_name}` is {art} `{leaf_name}`, and {art} `{leaf_name}` has no empty value"
            )
        } else if !field_chain.is_empty() {
            let chain: Vec<&str> = std::iter::once(field_name).chain(field_chain).collect();
            format!(
                "`{field_name}` contains `{leaf_name}` (at `{}`), and {art} `{leaf_name}` has no empty value",
                chain.join(".")
            )
        } else {
            format!(
                "`{field_name}` contains `{leaf_name}`, and {art} `{leaf_name}` has no empty value"
            )
        };
        let cases = self.format_no_zero_cases(reason);
        (label, cases)
    }

    pub(super) fn describe_no_zero_type(
        &self,
        elem_ty: &Type,
        reason: &NoZeroReason,
    ) -> (String, Vec<String>) {
        let elem_name = self.type_name(elem_ty);
        let leaf_name = self.no_zero_leaf_name(&reason.leaf);
        let art = article_for(&leaf_name);
        let field_chain: Vec<&str> = reason
            .steps
            .iter()
            .filter_map(|s| match s {
                NoZeroStep::Field(_, f) => Some(f.as_str()),
                NoZeroStep::Array(_) => None,
            })
            .collect();
        let label = if reason.steps.is_empty() {
            format!("`{leaf_name}` has no empty value")
        } else if !field_chain.is_empty() {
            format!(
                "`{elem_name}` contains `{leaf_name}` (at `{}`), and {art} `{leaf_name}` has no empty value",
                field_chain.join(".")
            )
        } else {
            format!(
                "`{elem_name}` contains `{leaf_name}`, and {art} `{leaf_name}` has no empty value"
            )
        };
        let cases = self.format_no_zero_cases(reason);
        (label, cases)
    }
}

fn article_for(word: &str) -> &'static str {
    match word.bytes().next() {
        Some(b'A' | b'E' | b'I' | b'O' | b'U' | b'a' | b'e' | b'i' | b'o' | b'u') => "an",
        _ => "a",
    }
}
