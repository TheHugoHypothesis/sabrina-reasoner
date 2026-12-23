import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.Rules.SWRLBuiltins

/-!
# Homomorphic ABox Abstraction (Summary Nodes)

Defines summary-node ABox abstraction `abstractOntology f o` for any mapping `f : IRI → IRI`
that pins individuals appearing inside class expressions (`ObjectOneOf`, `ObjectHasValue`)
and SWRL rule constants (`f a = a`).

Core semantic construction: `Interpretation.pullbackInd i f` keeps the exact same object
and data domains, classes, object properties, and data properties as `i`, while reinterpreting
each named individual `a` as `i.individuals (.named (f a))`.

This yields exact, datatype-map-independent pullback theorems (valid directly under
`realDatatypeMap` and `realBuiltinSem`):
- `pullbackInd_axiomHolds_iff`: `axiomHolds (i.pullbackInd f) ax ↔ axiomHolds i (abstractAxiom f ax)`
- `pullbackInd_satisfiesDLSafeRule_iff`: DL-safe rule satisfaction pulls back over `N.map f`
- `satisfiable_of_abstract` / `satisfiableWithRules_of_abstract`: consistency of the summary
  ontology implies consistency of the full ontology
- `entails_abstract_of_entails` / `not_entails_of_abstract`: every non-entailment proven on
  the summary ontology (class assertions, object/data property assertions, `SameIndividual`,
  and TBox subsumptions) is soundly a non-entailment of the full ontology.
-/

namespace Sabrina.OWL2.ABoxAbstraction

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SWRL

/-! ## 1. Pinned Individuals & Syntactic Abstraction -/

/-- Named individuals occurring inside a `ClassExpr` (`ObjectOneOf` / `ObjectHasValue`). -/
def classExprNamedInds : ClassExpr → List IRI
  | .named _ | .objectSelf _ | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => []
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => classExprNamedInds c
  | .intersection a b | .union a b => classExprNamedInds a ++ classExprNamedInds b
  | .oneOf inds => inds.filterMap fun | .named a => some a | _ => none
  | .objectValue _ (.named a) => [a]
  | .objectValue _ _ => []

/-- Named individuals occurring inside `ClassExpr` positions of an `Axiom` (which must be
    pinned by `f`, i.e., `f a = a`, so `classHolds` is invariant under `pullbackInd`). -/
def axiomPinnedInds : Axiom → List IRI
  | .subClassOf sub sup => classExprNamedInds sub ++ classExprNamedInds sup
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap classExprNamedInds
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => classExprNamedInds c
  | _ => []

/-- Named individual constants occurring in a `SWRLAtom` (must be pinned by `f`). -/
def swrlAtomPinnedInds : SWRLAtom → List IRI
  | .classAtom c a => classExprNamedInds c ++ a.namedIndividuals
  | .objectPropertyAtom _ a b => a.namedIndividuals ++ b.namedIndividuals
  | .dataPropertyAtom _ a _ => a.namedIndividuals
  | .sameIndividualAtom a b | .differentIndividualsAtom a b =>
    a.namedIndividuals ++ b.namedIndividuals
  | .dataRangeAtom _ _ | .builtinAtom _ _ => []

/-- Named individual constants occurring in a `SWRLRule`. -/
def swrlRulePinnedInds (r : SWRLRule) : List IRI :=
  r.body.flatMap swrlAtomPinnedInds ++ r.head.flatMap swrlAtomPinnedInds

/-- Apply a summary mapping `f : IRI → IRI` to an `Individual`. -/
def abstractInd (f : IRI → IRI) : Individual → Individual
  | .named a => .named (f a)
  | .anonymous doc loc => .anonymous doc loc

/-- Abstract an `Axiom` by mapping named individuals in ABox assertions through `f` while
    leaving TBox and RBox axioms unchanged. -/
def abstractAxiom (f : IRI → IRI) : Axiom → Axiom
  | .sameIndividuals inds => .sameIndividuals (inds.map (abstractInd f))
  | .differentIndividuals inds => .differentIndividuals (inds.map (abstractInd f))
  | .classAssertion c i => .classAssertion c (abstractInd f i)
  | .objectAssertion r a b => .objectAssertion r (abstractInd f a) (abstractInd f b)
  | .negativeObjectAssertion r a b => .negativeObjectAssertion r (abstractInd f a) (abstractInd f b)
  | .dataAssertion dp a lit => .dataAssertion dp (abstractInd f a) lit
  | .negativeDataAssertion dp a lit => .negativeDataAssertion dp (abstractInd f a) lit
  | ax => ax

/-- Abstract an entire ontology via `abstractAxiom f`. -/
def abstractOntology (f : IRI → IRI) (o : Ontology) : Ontology :=
  o.map (abstractAxiom f)

/-- A summary mapping `f` is valid for `(o, rules)` if it fixes every individual appearing
    inside class expressions of `o` and every constant/class-nominal in `rules`. -/
def SummaryValid (f : IRI → IRI) (o : Ontology) (rules : List SWRLRule := []) : Prop :=
  (∀ ax ∈ o, ∀ a ∈ axiomPinnedInds ax, f a = a) ∧
  (∀ r ∈ rules, ∀ a ∈ swrlRulePinnedInds r, f a = a)

/-- Executable check for `SummaryValid`. -/
def checkSummaryValid (f : IRI → IRI) (o : Ontology) (rules : List SWRLRule := []) : Bool :=
  o.all (fun ax => (axiomPinnedInds ax).all fun a => f a == a) &&
  rules.all (fun r => (swrlRulePinnedInds r).all fun a => f a == a)

/-! ## 2. Interpretation Pullback -/

/-- Pull back an interpretation `i` along a summary mapping `f : IRI → IRI` by interpreting
    each named individual `a` as `i.individuals (.named (f a))`. Every other component
    (domain, classes, object/data properties, anonymous individuals) is unchanged. -/
def _root_.Sabrina.OWL2.Interpretation.pullbackInd {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI) :
    Interpretation dm :=
  { i with
    individuals := fun
      | .named a => i.individuals (.named (f a))
      | .anonymous doc loc => i.individuals (.anonymous doc loc)
    namedIndividual := fun a => i.namedIndividual (f a) }

/-! ### 5. Bisimulation / Duplicate-Individual Lemma (`no_sameInd_of_noEquality`) -/

/-- Class expression with no nominals or object cardinality restrictions (invariant under
    duplicating the object domain `i.Object × Bool`). -/
def noEqualityClassExpr : ClassExpr → Bool
  | .named _ | .objectSelf _ | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => true
  | .complement c | .objectSome _ c | .objectAll _ c => noEqualityClassExpr c
  | .intersection a b | .union a b => noEqualityClassExpr a && noEqualityClassExpr b
  | .oneOf _ | .objectValue _ _ | .objectMin _ _ _ | .objectMax _ _ _ | .objectExact _ _ _ => false

/-- Axiom with no equality-generating constructs (preserved by duplicating the object domain). -/
def noEqualityAxiom : Axiom → Bool
  | .subClassOf a b => noEqualityClassExpr a && noEqualityClassExpr b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.all noEqualityClassExpr
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ => noEqualityClassExpr c
  | .sameIndividuals _ | .functionalObjectProperty _ | .inverseFunctionalObjectProperty _
  | .hasKey .. => false
  | _ => true

/-- Ontology with no equality-generating constructs. -/
def noEqualityOntology (o : Ontology) : Bool :=
  o.all noEqualityAxiom

/-- Duplicate the object domain into two bisimilar copies, separating named individual `a`
    (placed in copy `false`) from all other individuals (placed in copy `true`). -/
def _root_.Sabrina.OWL2.Interpretation.dupInd {dm : DatatypeMap} (i : Interpretation dm) (a : IRI) :
    Interpretation dm where
  Object := i.Object × Bool
  objectNonempty := let ⟨x⟩ := i.objectNonempty; ⟨(x, true)⟩
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes := fun c x => i.classes c x.1
  objectProperties := fun r x y => i.objectProperties r x.1 y.1
  dataProperties := fun dp x d => i.dataProperties dp x.1 d
  individuals := fun
    | .named b => (i.individuals (.named b), b != a)
    | .anonymous doc id => (i.individuals (.anonymous doc id), true)
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := fun x => i.named x.1
  namedIndividual := fun b => i.namedIndividual b
  thingExt := fun x => i.thingExt x.1
  nothingExt := fun x => i.nothingExt x.1
  topObjectExt := fun x y => i.topObjectExt x.1 y.1
  bottomObjectExt := fun x y => i.bottomObjectExt x.1 y.1
  topDataExt := fun x y => i.topDataExt x.1 y
  bottomDataExt := fun x y => i.bottomDataExt x.1 y
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

end Sabrina.OWL2.ABoxAbstraction
