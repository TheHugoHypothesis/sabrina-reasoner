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

theorem checkSummaryValid_sound {f : IRI → IRI} {o : Ontology} {rules : List SWRLRule}
    (h : checkSummaryValid f o rules = true) : SummaryValid f o rules := by
  simp only [checkSummaryValid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h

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

theorem pullbackInd_individuals {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI)
    (ind : Individual) :
    (i.pullbackInd f).individuals ind = i.individuals (abstractInd f ind) := by
  cases ind <;> rfl

theorem pullbackInd_withAnonymous {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI)
    (assign : String → String → i.Object) :
    (i.pullbackInd f).withAnonymous assign = (i.withAnonymous assign).pullbackInd f := by
  cases i
  dsimp only [Interpretation.pullbackInd, Interpretation.withAnonymous]
  congr 1

theorem pullbackInd_objectHolds {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI)
    (r : ObjectProperty) (x y : i.Object) :
    objectHolds (i.pullbackInd f) r x y ↔ objectHolds i r x y := by
  cases r <;> rfl

theorem pullbackInd_dataHolds {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI)
    (dr : DataRange) (x : i.Data) :
    dataHolds (i.pullbackInd f) x dr ↔ dataHolds i x dr := by
  induction dr with
  | datatype _ => rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ ih1 ih2 => exact and_congr ih1 ih2
  | union _ _ ih1 ih2 => exact or_congr ih1 ih2
  | oneOf _ => rfl
  | restriction _ _ => rfl

private theorem atLeast_congr {α : Type} {n : Nat} {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : AtLeast n p ↔ AtLeast n q :=
  exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun y => imp_congr Iff.rfl (h y)))

/-- `classHolds` is invariant under `pullbackInd` whenever `f` fixes all named individuals
    occurring inside `c`. -/
theorem pullbackInd_classHolds_iff {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI)
    {c : ClassExpr} (hpin : ∀ a ∈ classExprNamedInds c, f a = a) (x : i.Object) :
    classHolds (i.pullbackInd f) x c ↔ classHolds i x c := by
  induction c generalizing x with
  | named _ => rfl
  | complement b ih => exact not_congr (ih hpin x)
  | intersection a b iha ihb =>
    refine and_congr (iha (fun u hu => hpin u (List.mem_append_left _ hu)) x)
                     (ihb (fun u hu => hpin u (List.mem_append_right _ hu)) x)
  | union a b iha ihb =>
    refine or_congr (iha (fun u hu => hpin u (List.mem_append_left _ hu)) x)
                    (ihb (fun u hu => hpin u (List.mem_append_right _ hu)) x)
  | oneOf inds =>
    simp only [classHolds]
    constructor
    · rintro ⟨ind, hind, rfl⟩
      refine ⟨ind, hind, ?_⟩
      cases ind with
      | anonymous _ _ => rfl
      | named a =>
        have ha : f a = a := hpin a (List.mem_filterMap.mpr ⟨.named a, hind, rfl⟩)
        simp [Interpretation.pullbackInd, ha]
    · rintro ⟨ind, hind, rfl⟩
      refine ⟨ind, hind, ?_⟩
      cases ind with
      | anonymous _ _ => rfl
      | named a =>
        have ha : f a = a := hpin a (List.mem_filterMap.mpr ⟨.named a, hind, rfl⟩)
        simp [Interpretation.pullbackInd, ha]
  | objectSome r b ih =>
    simp only [classHolds]
    exact exists_congr fun y => and_congr (pullbackInd_objectHolds i f r x y) (ih hpin y)
  | objectAll r b ih =>
    simp only [classHolds]
    exact forall_congr' fun y => imp_congr (pullbackInd_objectHolds i f r x y) (ih hpin y)
  | objectValue r ind =>
    simp only [classHolds, pullbackInd_objectHolds, pullbackInd_individuals]
    cases ind with
    | anonymous _ _ => exact Iff.rfl
    | named a =>
      have ha : f a = a := hpin a (List.mem_singleton_self _)
      simp [abstractInd, ha]
  | objectSelf r =>
    simp only [classHolds, pullbackInd_objectHolds]
  | objectMin n r b ih =>
    simp only [classHolds]
    exact atLeast_congr fun y => and_congr (pullbackInd_objectHolds i f r x y) (ih hpin y)
  | objectMax n r b ih =>
    simp only [classHolds]
    exact not_congr (atLeast_congr fun y => and_congr (pullbackInd_objectHolds i f r x y) (ih hpin y))
  | objectExact n r b ih =>
    simp only [classHolds]
    exact and_congr
      (atLeast_congr fun y => and_congr (pullbackInd_objectHolds i f r x y) (ih hpin y))
      (not_congr (atLeast_congr fun y => and_congr (pullbackInd_objectHolds i f r x y) (ih hpin y)))
  | dataSome r dr =>
    simp only [classHolds]
    exact exists_congr fun y => and_congr Iff.rfl (pullbackInd_dataHolds i f dr y)
  | dataAll r dr =>
    simp only [classHolds]
    exact forall_congr' fun y => imp_congr Iff.rfl (pullbackInd_dataHolds i f dr y)
  | dataValue r lit => rfl
  | dataMin n r dr =>
    simp only [classHolds]
    exact atLeast_congr fun y => and_congr Iff.rfl (pullbackInd_dataHolds i f dr y)
  | dataMax n r dr =>
    simp only [classHolds]
    exact not_congr (atLeast_congr fun y => and_congr Iff.rfl (pullbackInd_dataHolds i f dr y))
  | dataExact n r dr =>
    simp only [classHolds]
    exact and_congr
      (atLeast_congr fun y => and_congr Iff.rfl (pullbackInd_dataHolds i f dr y))
      (not_congr (atLeast_congr fun y => and_congr Iff.rfl (pullbackInd_dataHolds i f dr y)))

private theorem rolePath_pullbackInd {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI)
    (rs : List ObjectProperty) (x y : i.Object) :
    rolePath (i.pullbackInd f) rs x y ↔ rolePath i rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    simp only [rolePath]
    exact exists_congr fun z => and_congr (pullbackInd_objectHolds i f r x z) (ih z)

private theorem pairwise_map_iff {α β : Type} (g : α → β) (R : β → β → Prop) (l : List α) :
    (l.map g).Pairwise R ↔ l.Pairwise (fun a b => R (g a) (g b)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, ih]
    refine and_congr ⟨fun h y hy => h (g y) ⟨y, hy, rfl⟩, ?_⟩ Iff.rfl
    rintro h _ ⟨y, hy, rfl⟩
    exact h y hy

/-- **Core Pullback Theorem for OWL 2 Axioms**: for every axiom whose class-expression
    nominals are pinned by `f`, `ax` holds in `i.pullbackInd f` iff `abstractAxiom f ax`
    holds in `i`. -/
theorem pullbackInd_axiomHolds_iff {dm : DatatypeMap} (i : Interpretation dm) (f : IRI → IRI)
    {ax : Axiom} (hpin : ∀ a ∈ axiomPinnedInds ax, f a = a) :
    axiomHolds (i.pullbackInd f) ax ↔ axiomHolds i (abstractAxiom f ax) := by
  cases ax with
  | subClassOf sub sup =>
    simp only [abstractAxiom, axiomHolds]
    exact forall_congr' fun x => imp_congr
      (pullbackInd_classHolds_iff i f (fun a ha => hpin a (List.mem_append_left _ ha)) x)
      (pullbackInd_classHolds_iff i f (fun a ha => hpin a (List.mem_append_right _ ha)) x)
  | equivalentClasses cs =>
    simp only [abstractAxiom, axiomHolds]
    refine forall_congr' fun c1 => forall_congr' fun hc1 => forall_congr' fun c2 =>
      forall_congr' fun hc2 => forall_congr' fun x => iff_congr
        (pullbackInd_classHolds_iff i f (fun a ha => hpin a (List.mem_flatMap.mpr ⟨c1, hc1, ha⟩)) x)
        (pullbackInd_classHolds_iff i f (fun a ha => hpin a (List.mem_flatMap.mpr ⟨c2, hc2, ha⟩)) x)
  | disjointClasses cs =>
    simp only [abstractAxiom, axiomHolds]
    have hsub : ∀ l : List ClassExpr, (∀ c ∈ l, ∀ a ∈ classExprNamedInds c, f a = a) →
        (l.Pairwise (fun a b => ∀ x, ¬ (classHolds (i.pullbackInd f) x a ∧ classHolds (i.pullbackInd f) x b)) ↔
         l.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b))) := by
      intro l hl
      induction l with
      | nil => simp
      | cons c rest ih =>
        simp only [List.pairwise_cons]
        refine and_congr (forall_congr' fun c' => imp_congr_right fun hc' => forall_congr' fun x => not_congr (and_congr
          (pullbackInd_classHolds_iff i f (hl c (List.mem_cons_self ..)) x)
          (pullbackInd_classHolds_iff i f (hl c' (List.mem_cons_of_mem _ hc')) x)))
          (ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')))
    exact hsub cs (fun c hc a ha => hpin a (List.mem_flatMap.mpr ⟨c, hc, ha⟩))
  | disjointUnion head cs =>
    simp only [abstractAxiom, axiomHolds]
    refine and_congr
      (forall_congr' fun x => iff_congr Iff.rfl
        (exists_congr fun c => and_congr_right fun hc =>
          pullbackInd_classHolds_iff i f (fun a ha => hpin a (List.mem_flatMap.mpr ⟨c, hc, ha⟩)) x))
      ?_
    have hsub : ∀ l : List ClassExpr, (∀ c ∈ l, ∀ a ∈ classExprNamedInds c, f a = a) →
        (l.Pairwise (fun a b => ∀ x, ¬ (classHolds (i.pullbackInd f) x a ∧ classHolds (i.pullbackInd f) x b)) ↔
         l.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b))) := by
      intro l hl
      induction l with
      | nil => simp
      | cons c rest ih =>
        simp only [List.pairwise_cons]
        refine and_congr (forall_congr' fun c' => imp_congr_right fun hc' => forall_congr' fun x => not_congr (and_congr
          (pullbackInd_classHolds_iff i f (hl c (List.mem_cons_self ..)) x)
          (pullbackInd_classHolds_iff i f (hl c' (List.mem_cons_of_mem _ hc')) x)))
          (ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')))
    exact hsub cs (fun c hc a ha => hpin a (List.mem_flatMap.mpr ⟨c, hc, ha⟩))
  | subObjectProperty _ _ => rfl
  | subObjectPropertyChain body sup =>
    simp only [abstractAxiom, axiomHolds]
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (rolePath_pullbackInd i f body x y) (pullbackInd_objectHolds i f sup x y)
  | equivalentObjectProperties _ => rfl
  | disjointObjectProperties _ => rfl
  | inverseObjectProperties _ _ => rfl
  | objectPropertyDomain r d =>
    simp only [abstractAxiom, axiomHolds]
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (pullbackInd_objectHolds i f r x y) (pullbackInd_classHolds_iff i f hpin x)
  | objectPropertyRange r d =>
    simp only [abstractAxiom, axiomHolds]
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (pullbackInd_objectHolds i f r x y) (pullbackInd_classHolds_iff i f hpin y)
  | functionalObjectProperty _ => rfl
  | inverseFunctionalObjectProperty _ => rfl
  | reflexiveObjectProperty _ => rfl
  | irreflexiveObjectProperty _ => rfl
  | symmetricObjectProperty _ => rfl
  | asymmetricObjectProperty _ => rfl
  | transitiveObjectProperty _ => rfl
  | subDataProperty _ _ => rfl
  | equivalentDataProperties _ => rfl
  | disjointDataProperties _ => rfl
  | dataPropertyDomain dp d =>
    simp only [abstractAxiom, axiomHolds]
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (pullbackInd_classHolds_iff i f hpin x)
  | dataPropertyRange dp dr =>
    simp only [abstractAxiom, axiomHolds]
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (pullbackInd_dataHolds i f dr y)
  | functionalDataProperty _ => rfl
  | datatypeDefinition dt dr =>
    simp only [abstractAxiom, axiomHolds]
    exact forall_congr' fun x => iff_congr Iff.rfl (pullbackInd_dataHolds i f dr x)
  | hasKey d rs dps =>
    simp only [abstractAxiom, axiomHolds]
    refine forall_congr' fun x => forall_congr' fun y =>
      imp_congr (pullbackInd_classHolds_iff i f hpin x)
        (imp_congr (pullbackInd_classHolds_iff i f hpin y)
          (imp_congr Iff.rfl (imp_congr Iff.rfl Iff.rfl)))
  | sameIndividuals inds =>
    simp only [abstractAxiom, axiomHolds, pullbackInd_individuals]
    constructor
    · intro h x' hx' y' hy'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      exact h x hx y hy
    · intro h x hx y hy
      exact h (abstractInd f x) (List.mem_map_of_mem hx) (abstractInd f y) (List.mem_map_of_mem hy)
  | differentIndividuals inds =>
    simp only [abstractAxiom, axiomHolds, pullbackInd_individuals]
    exact (pairwise_map_iff (abstractInd f) (fun a b => i.individuals a ≠ i.individuals b) inds).symm
  | classAssertion c ind =>
    simp only [abstractAxiom, axiomHolds, pullbackInd_individuals]
    exact pullbackInd_classHolds_iff i f hpin (i.individuals (abstractInd f ind))
  | objectAssertion r a b =>
    simp only [abstractAxiom, axiomHolds, pullbackInd_objectHolds, pullbackInd_individuals]
  | negativeObjectAssertion r a b =>
    simp only [abstractAxiom, axiomHolds, pullbackInd_objectHolds, pullbackInd_individuals]
  | dataAssertion dp a lit =>
    simp only [abstractAxiom, axiomHolds, pullbackInd_individuals]
    exact Iff.rfl
  | negativeDataAssertion dp a lit =>
    simp only [abstractAxiom, axiomHolds, pullbackInd_individuals]
    exact Iff.rfl

/-- Pullback theorem for ontology satisfaction: `i.pullbackInd f` satisfies `o` iff `i`
    satisfies `abstractOntology f o` (or any superset of it). -/
theorem pullbackInd_satisfies_abstract_iff {dm : DatatypeMap} (i : Interpretation dm)
    (f : IRI → IRI) {o : Ontology} (hpin : ∀ ax ∈ o, ∀ a ∈ axiomPinnedInds ax, f a = a) :
    satisfies (i.pullbackInd f) o ↔ satisfies i (abstractOntology f o) := by
  constructor
  · intro h ax hax
    obtain ⟨ax0, hax0, rfl⟩ := List.mem_map.mp hax
    exact (pullbackInd_axiomHolds_iff i f (hpin ax0 hax0)).mp (h ax0 hax0)
  · intro h ax hax
    exact (pullbackInd_axiomHolds_iff i f (hpin ax hax)).mpr
      (h (abstractAxiom f ax) (List.mem_map_of_mem hax))

/-! ## 3. Pullback Theorem for DL-Safe SWRL Rules -/

theorem pullbackInd_atomHolds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) f b xs, bSem (i.pullbackInd f) b xs ↔ bSem i b xs)
    (i : Interpretation dm) (f : IRI → IRI) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {atom : SWRLAtom} (hpin : ∀ a ∈ swrlAtomPinnedInds atom, f a = a) :
    atomHolds bSem (i.pullbackInd f) σI σD atom ↔ atomHolds bSem i σI σD atom := by
  have hIArg : ∀ (arg : IArg), (∀ a ∈ arg.namedIndividuals, f a = a) →
      evalIArg (i.pullbackInd f) σI arg = evalIArg i σI arg := by
    intro arg ha
    cases arg with
    | var _ => rfl
    | ind ind =>
      cases ind with
      | anonymous _ _ => rfl
      | named a =>
        have hfa : f a = a := ha a (List.mem_singleton_self _)
        simp [evalIArg, Interpretation.pullbackInd, hfa]
  have hDArg : ∀ d, evalDArg (i.pullbackInd f) σD d = evalDArg i σD d := by
    intro d; cases d <;> rfl
  cases atom with
  | classAtom c a =>
    simp only [atomHolds, hIArg a (fun x hx => hpin x (List.mem_append_right _ hx))]
    exact pullbackInd_classHolds_iff i f (fun x hx => hpin x (List.mem_append_left _ hx)) _
  | dataRangeAtom dr d =>
    simp only [atomHolds, hDArg]
    exact pullbackInd_dataHolds i f dr _
  | objectPropertyAtom r a b =>
    simp only [atomHolds, pullbackInd_objectHolds,
      hIArg a (fun x hx => hpin x (List.mem_append_left _ hx)),
      hIArg b (fun x hx => hpin x (List.mem_append_right _ hx))]
  | dataPropertyAtom dp a d =>
    simp only [atomHolds, hIArg a hpin, hDArg]
    exact Iff.rfl
  | sameIndividualAtom a b =>
    simp only [atomHolds,
      hIArg a (fun x hx => hpin x (List.mem_append_left _ hx)),
      hIArg b (fun x hx => hpin x (List.mem_append_right _ hx))]
    exact Iff.rfl
  | differentIndividualsAtom a b =>
    simp only [atomHolds,
      hIArg a (fun x hx => hpin x (List.mem_append_left _ hx)),
      hIArg b (fun x hx => hpin x (List.mem_append_right _ hx))]
    exact Iff.rfl
  | builtinAtom b args =>
    have hmap : args.map (evalDArg (i.pullbackInd f) σD) = args.map (evalDArg i σD) :=
      List.map_congr_left fun d _ => hDArg d
    simp only [atomHolds, hmap]
    exact hbSem i f b _

/-- **Pullback Theorem for DL-Safe SWRL Rules**: a rule satisfied over `N.map f` in `i`
    is satisfied over `N` in `i.pullbackInd f` (and conversely). -/
theorem pullbackInd_satisfiesDLSafeRule_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) f b xs, bSem (i.pullbackInd f) b xs ↔ bSem i b xs)
    {N : List IRI} (i : Interpretation dm) (f : IRI → IRI) {r : SWRLRule}
    (hpin : ∀ a ∈ swrlRulePinnedInds r, f a = a) :
    satisfiesDLSafeRule bSem N (i.pullbackInd f) r ↔
      satisfiesDLSafeRule bSem (N.map f) i r := by
  have hB : ∀ a ∈ r.body, ∀ σI σD,
      atomHolds bSem (i.pullbackInd f) σI σD a ↔ atomHolds bSem i σI σD a :=
    fun a ha σI σD => pullbackInd_atomHolds_iff bSem hbSem i f σI σD
      (fun x hx => hpin x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hx⟩)))
  have hH : ∀ a ∈ r.head, ∀ σI σD,
      atomHolds bSem (i.pullbackInd f) σI σD a ↔ atomHolds bSem i σI σD a :=
    fun a ha σI σD => pullbackInd_atomHolds_iff bSem hbSem i f σI σD
      (fun x hx => hpin x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hx⟩)))
  constructor
  · intro hr σI σD hsafe hbody ha haMem
    refine (hH ha haMem σI σD).mp (hr σI σD (fun v hv => ?_) (fun ba hba => (hB ba hba σI σD).mpr (hbody ba hba)) ha haMem)
    obtain ⟨s, hsMem, hvs⟩ := hsafe v hv
    obtain ⟨a, haMem', rfl⟩ := List.mem_map.mp hsMem
    exact ⟨a, haMem', hvs⟩
  · intro hr σI σD hsafe hbody ha haMem
    refine (hH ha haMem σI σD).mpr (hr σI σD (fun v hv => ?_) (fun ba hba => (hB ba hba σI σD).mp (hbody ba hba)) ha haMem)
    obtain ⟨a, haMem', hva⟩ := hsafe v hv
    exact ⟨f a, List.mem_map_of_mem haMem', hva⟩

theorem realBuiltinSem_pullbackInd (i : Interpretation realDatatypeMap) (f : IRI → IRI)
    (b : IRI) (xs : List i.Data) :
    realBuiltinSem (i.pullbackInd f) b xs ↔ realBuiltinSem i b xs := by
  unfold realBuiltinSem
  rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
    split <;> try exact Iff.rfl
  all_goals split <;> try exact Iff.rfl
  all_goals split <;> try exact Iff.rfl
  all_goals split <;> try exact Iff.rfl
  all_goals split <;> exact Iff.rfl

theorem stdBuiltinSem_pullbackInd (i : Interpretation datatypeMap) (f : IRI → IRI)
    (b : IRI) (xs : List i.Data) :
    stdBuiltinSem (i.pullbackInd f) b xs ↔ stdBuiltinSem i b xs := by
  unfold stdBuiltinSem
  rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
    split <;> try exact Iff.rfl
  all_goals split <;> exact Iff.rfl

/-! ## 4. Consistency & Entailment Transfer Corollaries -/

/-- **Consistency Transfer (OWL 2)**: if the summary ontology `o_S` (containing `abstractOntology f o`)
    is satisfiable, then the full ontology `o` is satisfiable. -/
theorem satisfiable_of_abstract {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hsat : Satisfiable dm o_S) :
    Satisfiable dm o := by
  obtain ⟨i, assign, hs⟩ := hsat
  refine ⟨i.pullbackInd f, assign, ?_⟩
  rw [pullbackInd_withAnonymous]
  intro ax hax
  exact (pullbackInd_axiomHolds_iff (i.withAnonymous assign) f (hv.1 ax hax)).mpr
    (hs (abstractAxiom f ax) (hcov ax hax))

/-- **Consistency Transfer (OWL 2 + DL-safe SWRL)**. -/
theorem satisfiableWithRules_of_abstract {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) f b xs, bSem (i.pullbackInd f) b xs ↔ bSem i b xs)
    {N : List IRI} {f : IRI → IRI} {o o_S : Ontology} {rules : List SWRLRule}
    (hv : SummaryValid f o rules)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hsat : SatisfiableWithRules dm bSem (N.map f) o_S rules) :
    SatisfiableWithRules dm bSem N o rules := by
  obtain ⟨i, assign, hsO, hsR⟩ := hsat
  refine ⟨i.pullbackInd f, assign, ?_, ?_⟩
  · rw [pullbackInd_withAnonymous]
    intro ax hax
    exact (pullbackInd_axiomHolds_iff (i.withAnonymous assign) f (hv.1 ax hax)).mpr
      (hsO (abstractAxiom f ax) (hcov ax hax))
  · rw [pullbackInd_withAnonymous]
    intro r hr
    exact (pullbackInd_satisfiesDLSafeRule_iff bSem hbSem (i.withAnonymous assign) f (hv.2 r hr)).mpr
      (hsR r hr)

/-- **Entailment Upper Bound (OWL 2)**: any query `q` entailed by `o` has its abstraction
    `abstractAxiom f q` entailed by any summary ontology `o_S` covering `abstractOntology f o`. -/
theorem entails_abstract_of_entails {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    {q : Axiom} (hv : SummaryValid f o)
    (hpinQ : ∀ a ∈ axiomPinnedInds q, f a = a)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hent : Entails dm o [q]) :
    Entails dm o_S [abstractAxiom f q] := by
  intro i ⟨assign, hs⟩
  have hmod : models (i.pullbackInd f) o := by
    refine ⟨assign, ?_⟩
    rw [pullbackInd_withAnonymous]
    intro ax hax
    exact (pullbackInd_axiomHolds_iff (i.withAnonymous assign) f (hv.1 ax hax)).mpr
      (hs (abstractAxiom f ax) (hcov ax hax))
  obtain ⟨assign', hq⟩ := hent (i.pullbackInd f) hmod
  refine ⟨assign', fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  have hq' := hq q (List.mem_singleton_self _)
  rw [show (i.pullbackInd f).withAnonymous assign' = (i.withAnonymous assign').pullbackInd f from
    pullbackInd_withAnonymous i f assign'] at hq'
  exact (pullbackInd_axiomHolds_iff (i.withAnonymous assign') f hpinQ).mp hq'

/-- **Non-Entailment Soundness (OWL 2)**: if `o_S` does NOT entail `abstractAxiom f q`,
    then `o` does NOT entail `q`. -/
theorem not_entails_of_abstract {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    {q : Axiom} (hv : SummaryValid f o)
    (hpinQ : ∀ a ∈ axiomPinnedInds q, f a = a)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hne : ¬ Entails dm o_S [abstractAxiom f q]) :
    ¬ Entails dm o [q] :=
  fun hent => hne (entails_abstract_of_entails hv hpinQ hcov hent)

/-- **Entailment Upper Bound (OWL 2 + DL-safe SWRL)**. -/
theorem entailsWithRules_abstract_of_entails {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) f b xs, bSem (i.pullbackInd f) b xs ↔ bSem i b xs)
    {N : List IRI} {f : IRI → IRI} {o o_S : Ontology} {rules : List SWRLRule} {q : Axiom}
    (hv : SummaryValid f o rules)
    (hpinQ : ∀ a ∈ axiomPinnedInds q, f a = a)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hent : EntailsWithRules dm bSem N o rules [q]) :
    EntailsWithRules dm bSem (N.map f) o_S rules [abstractAxiom f q] := by
  intro i ⟨assign, hsO, hsR⟩
  have hmod : modelsWithRules bSem N (i.pullbackInd f) o rules := by
    refine ⟨assign, ?_, ?_⟩
    · rw [pullbackInd_withAnonymous]
      intro ax hax
      exact (pullbackInd_axiomHolds_iff (i.withAnonymous assign) f (hv.1 ax hax)).mpr
        (hsO (abstractAxiom f ax) (hcov ax hax))
    · rw [pullbackInd_withAnonymous]
      intro r hr
      exact (pullbackInd_satisfiesDLSafeRule_iff bSem hbSem (i.withAnonymous assign) f (hv.2 r hr)).mpr
        (hsR r hr)
  obtain ⟨assign', hq⟩ := hent (i.pullbackInd f) hmod
  refine ⟨assign', fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  have hq' := hq q (List.mem_singleton_self _)
  rw [show (i.pullbackInd f).withAnonymous assign' = (i.withAnonymous assign').pullbackInd f from
    pullbackInd_withAnonymous i f assign'] at hq'
  exact (pullbackInd_axiomHolds_iff (i.withAnonymous assign') f hpinQ).mp hq'

/-- Specialization: `ClassAssertion C a` upper bound from `o_S`. -/
theorem entails_classAssertion_abstract {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    {c a : IRI} (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hent : Entails dm o [.classAssertion (.named c) (.named a)]) :
    Entails dm o_S [.classAssertion (.named c) (.named (f a))] :=
  entails_abstract_of_entails hv (fun _ h => by simp [axiomPinnedInds, classExprNamedInds] at h) hcov hent

/-- Specialization: `ObjectPropertyAssertion r a b` upper bound from `o_S`. -/
theorem entails_objAssertion_abstract {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    {r a b : IRI} (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hent : Entails dm o [.objectAssertion (.named r) (.named a) (.named b)]) :
    Entails dm o_S [.objectAssertion (.named r) (.named (f a)) (.named (f b))] :=
  entails_abstract_of_entails hv (fun _ h => by simp [axiomPinnedInds] at h) hcov hent

/-- Specialization: `DataPropertyAssertion dp a lit` upper bound from `o_S`. -/
theorem entails_dataAssertion_abstract {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    {dp a : IRI} {lit : Literal} (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hent : Entails dm o [.dataAssertion dp (.named a) lit]) :
    Entails dm o_S [.dataAssertion dp (.named (f a)) lit] :=
  entails_abstract_of_entails hv (fun _ h => by simp [axiomPinnedInds] at h) hcov hent

/-- Specialization: `SameIndividual [a, b]` upper bound from `o_S`. -/
theorem entails_sameInd_abstract {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    {a b : IRI} (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hent : Entails dm o [.sameIndividuals [.named a, .named b]]) :
    Entails dm o_S [.sameIndividuals [.named (f a), .named (f b)]] :=
  entails_abstract_of_entails hv (fun _ h => by simp [axiomPinnedInds] at h) hcov hent

/-- Specialization: named `SubClassOf C D` upper bound from `o_S`. -/
theorem entails_subClassOf_abstract {dm : DatatypeMap} {f : IRI → IRI} {o o_S : Ontology}
    {c d : IRI} (hv : SummaryValid f o)
    (hcov : ∀ ax ∈ o, abstractAxiom f ax ∈ o_S)
    (hent : Entails dm o [.subClassOf (.named c) (.named d)]) :
    Entails dm o_S [.subClassOf (.named c) (.named d)] :=
  entails_abstract_of_entails hv (fun _ h => by simp [axiomPinnedInds, classExprNamedInds] at h) hcov hent

/-- Abstracting an axiom preserves `Axiom.realFree`. -/
theorem abstractAxiom_realFree (f : IRI → IRI) (ax : Axiom) :
    (abstractAxiom f ax).realFree = ax.realFree := by
  cases ax <;> rfl

/-- Abstracting an ontology preserves `Ontology.realFree`. -/
theorem abstractOntology_realFree (f : IRI → IRI) (o : Ontology) :
    (abstractOntology f o).realFree = o.realFree := by
  simp only [Ontology.realFree, abstractOntology, List.all_map]
  congr 1
  funext ax
  exact abstractAxiom_realFree f ax

end Sabrina.OWL2.ABoxAbstraction
