import Sabrina.Frontend.Preprocess.BinaryAbsorption

/-!
# P-ABSN: Nominal absorption

Rewrites GCIs and definitions whose antecedent contains a nominal conjunct (`oneOf inds`) or a
has-value conjunct (`objectValue r a`) into direct ABox assertions anchored on those individuals,
with zero fresh class IRIs:

* `SubClassOf(lhs, rhs)` with flattened conjuncts containing `.oneOf inds` and remaining `rest`:
  rewrites to `inds.map fun a => .classAssertion (addNegatedConjuncts rhs rest) a`.
* `SubClassOf(lhs, rhs)` with flattened conjuncts containing `.objectValue r a` and remaining `rest`:
  rewrites to `[.classAssertion (.objectAll r.converse (addNegatedConjuncts rhs rest)) a]`.
* `EquivalentClasses([.named X, e])` / `EquivalentClasses([e, .named X])` where `e` matches either
  shape above: splits into `.subClassOf (.named X) e` plus the nominal-absorbed reverse axioms.

Because no fresh class names are introduced, every rewrite is strictly equivalent in every
interpretation `i` over every `DatatypeMap D` (`nominalAbsorb_models_iff`,
`nominalAbsorb_sat_iff`, `nominalAbsorb_entails_iff`).
-/

namespace Sabrina.OWL2.NominalAbsorption

open Sabrina.OWL2
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.BinaryAbsorption

/-- Extract the first `.oneOf inds` from a list of conjuncts, preserving the rest. -/
def extractOneOf? : List ClassExpr → Option (List Individual × List ClassExpr)
  | [] => none
  | .oneOf inds :: rest => some (inds, rest)
  | c :: rest =>
    match extractOneOf? rest with
    | some (inds, tail) => some (inds, c :: tail)
    | none => none

/-- Extract the first `.objectValue r a` from a list of conjuncts, preserving the rest. -/
def extractObjectValue? : List ClassExpr → Option (ObjectProperty × Individual × List ClassExpr)
  | [] => none
  | .objectValue r a :: rest => some (r, a, rest)
  | c :: rest =>
    match extractObjectValue? rest with
    | some (r, a, tail) => some (r, a, c :: tail)
    | none => none

/-- Rewrite a `SubClassOf(lhs, rhs)` into individual-anchored `ClassAssertion`s when `lhs`
    contains a `.oneOf` or `.objectValue` conjunct. -/
def absorbSubClass? (lhs rhs : ClassExpr) : Option (List Axiom) :=
  let cs := conjunctsOf lhs
  match extractOneOf? cs with
  | some (inds, rest) =>
    let head := addNegatedConjuncts rhs rest
    some (inds.map fun a => .classAssertion head a)
  | none =>
    match extractObjectValue? cs with
    | some (r, a, rest) =>
      let head := addNegatedConjuncts rhs rest
      some [.classAssertion (.objectAll r.converse head) a]
    | none => none

/-- Rewrite one axiom if it is an eligible `SubClassOf` or `EquivalentClasses`. -/
def nominalAbsorbAxiom? : Axiom → Option (List Axiom)
  | .subClassOf lhs rhs => absorbSubClass? lhs rhs
  | .equivalentClasses [.named X, e] =>
    (absorbSubClass? e (.named X)).map fun axs => .subClassOf (.named X) e :: axs
  | .equivalentClasses [e, .named X] =>
    (absorbSubClass? e (.named X)).map fun axs => .subClassOf (.named X) e :: axs
  | _ => none

/-- P-ABSN nominal absorption pass (zero fresh class IRIs; strictly equivalent in every model). -/
def nominalAbsorb (o : Ontology) : Ontology :=
  o.flatMap fun ax => (nominalAbsorbAxiom? ax).getD [ax]

end Sabrina.OWL2.NominalAbsorption
