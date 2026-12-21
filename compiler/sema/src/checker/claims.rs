//! Concept claims on a type's first line, and which concepts each declared type meets.

use std::collections::{HashMap, HashSet};

use denim_syntax::ast::Claim;

use super::Checker;
use super::decls::CollectedDecls;
use super::std_pkgs::PkgExports;
use crate::diagnostic::SemaError;
use crate::hir::HirTypeConcept;
use crate::types::{ConceptBound, Type, TypeOwner};

impl Checker<'_> {
    pub(super) fn check_claims(
        &mut self,
        decls: &CollectedDecls<'_>,
        file_imports: &[HashMap<String, PkgExports>],
    ) {
        let mut types: Vec<(usize, TypeOwner, Type, &[Claim])> = Vec::new();
        for &(file, sid, d) in &decls.structs {
            types.push((file, TypeOwner::Struct(sid), Type::Struct(sid), &d.claims));
        }
        for &(file, eid, d) in &decls.enums {
            types.push((file, TypeOwner::Enum(eid), Type::Enum(eid), &d.claims));
        }
        for &(file, d) in &decls.types {
            if let Some(did) = self.type_map.get(&d.name.name).and_then(|t| t.distinct_id) {
                let owner = TypeOwner::Distinct(did);
                types.push((file, owner, Type::Distinct(did), &d.claims));
            }
        }
        for (file, owner, ty, claims) in types {
            if !file_imports.is_empty() {
                self.activate_file(file_imports, file);
            }
            let claimed = self.check_type_claims(&ty, claims);
            self.record_met_concepts(owner, &ty, &claimed);
        }
    }

    fn check_type_claims(&mut self, ty: &Type, claims: &[Claim]) -> HashSet<ConceptBound> {
        let mut claimed = HashSet::new();
        for claim in claims {
            let Some(concept) = self.resolve_concept_bound(claim.pkg.as_ref(), &claim.name) else {
                continue;
            };
            if claimed.insert(concept) {
                self.check_concept_bound(concept, ty, claim.span);
            } else {
                let name = self.concept_bound_name(concept);
                self.errors.push(
                    SemaError::new(format!("`{name}` is claimed twice"), claim.span)
                        .with_fix("remove one of the two"),
                );
            }
        }
        claimed
    }

    fn record_met_concepts(
        &mut self,
        owner: TypeOwner,
        ty: &Type,
        claimed: &HashSet<ConceptBound>,
    ) {
        let mut concepts = vec![
            ("Key".to_string(), ConceptBound::Key),
            ("Ordered".to_string(), ConceptBound::Ordered),
            ("Int".to_string(), ConceptBound::Int),
        ];
        let mut named: Vec<_> = self
            .concept_map
            .iter()
            .map(|(name, &cid)| (name.clone(), ConceptBound::User(cid)))
            .collect();
        for (pkg, exports) in &self.pkg_exports {
            for (name, &cid) in &exports.concepts {
                named.push((format!("{pkg}.{name}"), ConceptBound::User(cid)));
            }
        }
        named.sort_by(|a, b| a.0.cmp(&b.0));
        concepts.extend(named);

        // Only asking: errors and uses found on the way are dropped.
        let errors = self.errors.len();
        let used_fns = self.concept_used_fns.clone();
        for (name, concept) in concepts {
            let met = self.check_concept_bound(concept, ty, denim_syntax::Span::new(0, 0));
            self.errors.truncate(errors);
            if met {
                let methods = match concept {
                    ConceptBound::Key => vec!["eq".to_string(), "hash".to_string()],
                    ConceptBound::Ordered | ConceptBound::Int => Vec::new(),
                    ConceptBound::User(cid) => self.concept_defs[cid.0]
                        .methods
                        .iter()
                        .map(|m| m.name.clone())
                        .collect(),
                };
                self.type_concepts.push(HirTypeConcept {
                    owner,
                    name,
                    claimed: claimed.contains(&concept),
                    methods,
                });
            }
        }
        self.concept_used_fns = used_fns;
    }
}
