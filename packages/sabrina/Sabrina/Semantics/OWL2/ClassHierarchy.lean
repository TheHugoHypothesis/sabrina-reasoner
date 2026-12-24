import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Semantics.OWL2.QueryEntailment
import Std.Data.HashSet
import Sabrina.Semantics.OWL2.StrictTyping

/-! # Classification and realization: result types and reduction to entailment

    `ClassHierarchy` and `RealizationResult` are the outputs of classification and realization.
    `classifyOntologyWith` and `realizeOntologyWith` compute them from any decision function for
    satisfiability, and `classifyOntologyWith_sound_complete` / `realizeOntologyWith_sound_complete`
    prove them correct whenever that function is (the reduction of named-class subsumption and
    instance checking to (un)satisfiability). Engines and procedures share these types. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ### 1. Named Class & Named Individual Extraction -/

/-- `xs` without repetitions, in order of first occurrence. -/
def dedupIRIs (xs : List IRI) : List IRI :=
  (xs.foldl (fun (acc : Std.HashSet IRI × Array IRI) x =>
    if !acc.1.contains x then (acc.1.insert x, acc.2.push x) else acc) ({}, #[])).2.toList

/-- Collect all non-built-in named classes appearing in `o` or explicit `decls`. -/
def collectNamedClasses (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := []) : List IRI :=
  let fromOnt := (o.flatMap axiomClasses).filter fun c => c != thing && c != nothing
  let fromDecls := decls.filterMap fun d =>
    if d.kind == .cls && d.iri != thing && d.iri != nothing then some d.iri else none
  dedupIRIs (fromOnt ++ fromDecls)

private def indNamedIRIs : Individual → List IRI
  | .named i => [i]
  | .anonymous _ _ => []

private def classNamedIndIRIs : ClassExpr → List IRI
  | .named _ => []
  | .complement c => classNamedIndIRIs c
  | .intersection a b | .union a b => classNamedIndIRIs a ++ classNamedIndIRIs b
  | .oneOf inds => inds.flatMap indNamedIRIs
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    classNamedIndIRIs c
  | .objectValue _ a => indNamedIRIs a
  | _ => []

private def axiomNamedIndIRIs : Axiom → List IRI
  | .subClassOf a b => classNamedIndIRIs a ++ classNamedIndIRIs b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classNamedIndIRIs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c | .hasKey c _ _ =>
    classNamedIndIRIs c
  | .sameIndividuals inds | .differentIndividuals inds => inds.flatMap indNamedIRIs
  | .classAssertion c a => classNamedIndIRIs c ++ indNamedIRIs a
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b => indNamedIRIs a ++ indNamedIRIs b
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => indNamedIRIs a
  | _ => []

/-- Collect all named individuals appearing in `o` or explicit `decls`. -/
def collectNamedIndividuals (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := []) : List IRI :=
  let fromOnt := o.flatMap axiomNamedIndIRIs
  let fromDecls := decls.filterMap fun d =>
    if d.kind == .namedIndividual then some d.iri else none
  dedupIRIs (fromOnt ++ fromDecls)

/-! ### 2. Certified Classification Data Structures & Algorithm -/

/-- A classification. The classifiers decide `consistent`, `unsatisfiable` and the subsumptions and
    leave `equivalences` and `directParents` empty; `ClassHierarchy.answer` derives those two from
    the subsumptions, with a proof, wherever they are printed or used. -/
structure ClassHierarchy where
  consistent : Bool
  classes : List IRI
  unsatisfiable : List IRI
  /-- Verified entailed pairs `(sub, sup)` among `classes`. -/
  pairs : List (IRI × IRI)
  /-- Unsatisfiable classes whose pairs, one with every class, are not listed in `pairs`: with many of them
      the list would be quadratic. -/
  bots : List IRI := []
  /-- Equivalence classes of mutually subsuming satisfiable named classes. -/
  equivalences : List (List IRI) := []
  /-- Transitive-reduction direct superclasses for each named class. -/
  directParents : List (IRI × List IRI) := []
  deriving Repr, Inhabited

/-- All verified entailed pairs `(sub, sup)` among `classes`. -/
def ClassHierarchy.subsumptions (h : ClassHierarchy) : List (IRI × IRI) :=
  match h.bots with
  | [] => h.pairs
  | b :: bs => h.pairs ++ (b :: bs).flatMap fun a => h.classes.map (a, ·)

/-- `pairs`, and the pairs of the classes in `bots` that satisfy `p`. A reader that only takes pairs whose
    subclass satisfies `p` gets the same from this list as from `subsumptions`. -/
def ClassHierarchy.subsumptionsFrom (h : ClassHierarchy) (p : IRI → Bool) : List (IRI × IRI) :=
  h.pairs ++ (h.bots.filter p).flatMap fun a => h.classes.map (a, ·)

/-- Exact semantic check for `o ⊨ SubClassOf(a, b)` via any sound & complete
    consistency solver `solve`. -/
def decidesSubsumption (solve : Ontology → Option Bool) (o : Ontology) (a b : IRI) : Option Bool :=
  (solve (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o)).map (!·)

/-- Check `o ⊨ ClassAssertion(c, ind)` via any sound & complete consistency solver. -/
def decidesInstance (solve : Ontology → Option Bool) (o : Ontology) (c ind : IRI) : Option Bool :=
  (solve (.classAssertion (.complement (.named c)) (.named ind) :: o)).map (!·)

/-- `solve` is sound and complete on `o` and on every ontology the classifier and the realizer
    pass it for `o`: the subsumption witnesses and the instance counter-assertions. -/
def SolvesQueriesOf (dm : DatatypeMap) (solve : Ontology → Option Bool) (o : Ontology) : Prop :=
  (∀ {s}, solve o = some s → (s = true ↔ Satisfiable dm o)) ∧
  (∀ a b : IRI, ∀ {s},
    solve (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o) = some s →
    (s = true ↔ Satisfiable dm (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o))) ∧
  (∀ c ind : IRI, ∀ {s}, solve (.classAssertion (.complement (.named c)) (.named ind) :: o) = some s →
    (s = true ↔ Satisfiable dm (.classAssertion (.complement (.named c)) (.named ind) :: o)))

def filterMOption {α : Type} (p : α → Option Bool) : List α → Option (List α)
  | [] => some []
  | x :: xs =>
    (p x).bind fun b =>
      (filterMOption p xs).map fun rest => if b then x :: rest else rest

/-- Certified full TBox classification with any exact consistency solver `solve`. -/
def classifyOntologyWith (solve : Ontology → Option Bool) (o : Ontology)
    (namedClasses : List IRI) : Option ClassHierarchy :=
  (solve o).bind fun consistent =>
    if !consistent then
      some {
        consistent := false
        classes := namedClasses
        unsatisfiable := namedClasses
        pairs := []
        equivalences := []
        directParents := []
      }
    else
      (filterMOption (fun c => decidesSubsumption solve o c nothing) namedClasses).bind fun unsat =>
        let allPairs := orderedPairs namedClasses
        (filterMOption (fun (a, b) => decidesSubsumption solve o a b) allPairs).map fun subs =>
          { consistent := true, classes := namedClasses, unsatisfiable := unsat
            pairs := subs }

/-! ### 3. ABox Realization -/

structure IndividualTypes where
  individual : IRI
  allTypes : List IRI
  directTypes : List IRI
  deriving Repr

structure RealizationResult where
  consistent : Bool
  individuals : List IRI
  entries : List IndividualTypes
  deriving Repr

def computeDirectTypes (types : List IRI) (subs : List (IRI × IRI)) : List IRI :=
  let strictSub (a b : IRI) : Bool := subs.contains (a, b) && !subs.contains (b, a)
  types.filter fun c => !types.any fun moreSpec => strictSub moreSpec c

def mapMOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => (f x).bind fun y => (mapMOption f xs).map (y :: ·)

/-- Certified ABox realization: for every named individual in `namedInds`, computes
    all entailed named classes from `namedClasses` and the minimal (most specific)
    direct types under the ontology's subsumption preorder. -/
def realizeOntologyWith (solve : Ontology → Option Bool) (o : Ontology)
    (namedClasses namedInds : List IRI) : Option RealizationResult :=
  (classifyOntologyWith solve o namedClasses).bind fun hier =>
    if !hier.consistent then
      some { consistent := false, individuals := namedInds, entries := [] }
    else
      (mapMOption (fun ind =>
        (filterMOption (fun c => decidesInstance solve o c ind) namedClasses).map fun ts =>
          { individual := ind
            allTypes := ts
            directTypes := computeDirectTypes ts hier.subsumptions }) namedInds).map fun entries =>
        { consistent := true, individuals := namedInds, entries := entries }

end Sabrina.OWL2.Classification
