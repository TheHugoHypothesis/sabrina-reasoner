import Sabrina.Semantics.Rules.RealTransfer
import Sabrina.Semantics.OWL2.RealTransferFull

/-! # Rules without data variables under the official semantics

A rule is *data-ground* (`SWRLRule.dataGround`) when it has no data variable and no built-in.
Its variables range over named individuals, so it holds in an interpretation exactly when an
implication between finitely many axioms does (`satisfiesDLSafeRule_iff_groundAxiom`): every atom
under a choice of names is an assertion, a (dis)equality or a data range membership. The model
equivalences of `Sabrina.Semantics.OWL2.RealTransferFull` preserve every finite set of axioms, so
with data-ground rules `datatypeMap` and `realDatatypeMap` agree for **every** ontology and query,
including `owl:real`, `owl:topDataProperty` and datatype definitions, and for any built-in
semantics (`satisfiableWithRules_real_iff_ground`, `entailsWithRules_real_iff_ground`).

`realRulesOk o rules` is the runtime condition for the rule bridge: data-ground rules, or a
real-free ontology with real-safe rules. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.RealTransferFull

/-- No data variable and no built-in. -/
def SWRLAtom.dataGround : SWRLAtom → Bool
  | .classAtom .. | .objectPropertyAtom .. | .sameIndividualAtom ..
  | .differentIndividualsAtom .. => true
  | .dataRangeAtom _ a | .dataPropertyAtom _ _ a => a.isLit
  | .builtinAtom _ _ => false

def SWRLRule.dataGround (r : SWRLRule) : Bool :=
  r.body.all SWRLAtom.dataGround && r.head.all SWRLAtom.dataGround

def rulesDataGround (rules : List SWRLRule) : Bool := rules.all SWRLRule.dataGround

/-! ## Atoms as axioms -/

/-- The individual of an argument when each variable `v` is the name `ν v`. -/
def IArg.nameOf (ν : IRI → IRI) : IArg → Individual
  | .var v => .named (ν v)
  | .ind a => a

/-- The individuals an argument can be when variables range over `N`. -/
def IArg.choices (N : List IRI) : IArg → List Individual
  | .var _ => N.map .named
  | .ind a => [a]

/-- The literal `l` belongs to `d`, as an axiom: every object has `l` as an `owl:topDataProperty`
    value in `d`. -/
def literalInRange (l : Literal) (d : DataRange) : Axiom :=
  .subClassOf (.named thing) (.dataSome topDataProperty (.intersection (.oneOf [l]) d))

/-- A data-ground atom under the names `ν`, as an axiom. -/
def SWRLAtom.groundAxiom (ν : IRI → IRI) : SWRLAtom → Axiom
  | .classAtom c a => .classAssertion c (a.nameOf ν)
  | .dataRangeAtom d (.lit l) => literalInRange l d
  | .objectPropertyAtom r a b => .objectAssertion r (a.nameOf ν) (b.nameOf ν)
  | .dataPropertyAtom p a (.lit l) => .dataAssertion p (a.nameOf ν) l
  | .sameIndividualAtom a b => .sameIndividuals [a.nameOf ν, b.nameOf ν]
  | .differentIndividualsAtom a b => .differentIndividuals [a.nameOf ν, b.nameOf ν]
  | _ => .sameIndividuals []

/-- Every axiom an atom can be under names from `N`. -/
def SWRLAtom.groundAxioms (N : List IRI) : SWRLAtom → List Axiom
  | .classAtom c a => (a.choices N).map (.classAssertion c)
  | .dataRangeAtom d (.lit l) => [literalInRange l d]
  | .objectPropertyAtom r a b =>
    (a.choices N).flatMap fun x => (b.choices N).map (.objectAssertion r x)
  | .dataPropertyAtom p a (.lit l) => (a.choices N).map fun x => .dataAssertion p x l
  | .sameIndividualAtom a b =>
    (a.choices N).flatMap fun x => (b.choices N).map fun y => .sameIndividuals [x, y]
  | .differentIndividualsAtom a b =>
    (a.choices N).flatMap fun x => (b.choices N).map fun y => .differentIndividuals [x, y]
  | _ => [.sameIndividuals []]

/-- The axioms a rule set reads under names from `N`. -/
def rulesGroundAxioms (N : List IRI) (rules : List SWRLRule) : List Axiom :=
  rules.flatMap fun r => (r.body ++ r.head).flatMap (SWRLAtom.groundAxioms N)

/-- **The runtime condition for the rule bridge**: data-ground rules (any ontology), or a
    real-free ontology with real-safe rules. -/
def realRulesOk (o : Ontology) (rules : List SWRLRule) : Bool :=
  rulesDataGround rules || (o.realFree && rulesRealSafeBuiltins rules)

end Sabrina.OWL2.SWRL
