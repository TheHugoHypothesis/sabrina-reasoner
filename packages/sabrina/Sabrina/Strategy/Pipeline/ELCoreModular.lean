import Sabrina.Strategy.Pipeline.EL
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Observability.Trace

/-!
# Certified EL-Core ⊥-Locality Modular Classification

When a large ontology `o` is mostly $\mathcal{EL}^{++}$ (`oEL`, e.g. 80k–200k classes) with a
relatively small set of non-EL axioms (`oNonEL`, e.g. 26 `ObjectUnionOf` axioms in `ore_ont_4208`),
global saturation on `o` blows up memory and time across all 80k classes even though >99% of
classes never interact with `oNonEL`.

This module implements the **EL-Core ⊥-Locality Sandwich**:
1. Partition `o` into `oEL` (axioms accepted by `EL.normAxiom`) and `oNonEL`.
2. Classify `oEL` in parallel with `ParallelEL.classifyParallelELCore` (~1–2 s).
   - If `oEL` is inconsistent, `o` is immediately inconsistent (`oEL ⊆ o`).
3. Heuristically compute `safeCls ⊆ namedClasses` that do not reach `oNonEL`, extract the
   certified ⊥-module `(mSafe, σSafe) := extractBotModuleWithIndex idxEL oEL safeCls`, and
   **certify** `oNonEL.all (isBotLocalAxiomFast (ModuleSig.ofSig σSafe)) = true`.
   - When certified, `mSafe` is a `ValidBotModule` of the **entire** ontology `o` with
     `mSafe ⊆ oEL`, so every `a ∈ σSafe.classes` has the **exact same** unsatisfiability and
     superclasses in `o` as in `oEL`!
4. For the remaining classes `resCls := namedClasses \ σSafe.classes`, extract the certified
   ⊥-module `(mRes, σRes) := extractBotModuleFast o resCls` (typically <1–5% of `o`), classify
   `mRes` with the exact full classifier (`classifyRes`), and merge the two exact hierarchies
   into a `CompactELHierarchy` without materializing flat `List (IRI × IRI)` pairs for the EL core.
-/

namespace Sabrina.OWL2.ELCoreModular

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction

/-- Whether `ax` is accepted by EL++ normalization (`normAxiom`). -/
def isELAxiomCandidate (ax : Axiom) : Bool :=
  (normAxiom ax {}).isSome

/-! ### Positive-Monotone Object-Property Erasure

If an object property `r ∈ S` (where `r ≠ bottomObjectProperty`) appears only in positive
(monotone) positions throughout `oKeep` (e.g. `SubClassOf(A, ∃r.B)` on the RHS, never on the LHS
or under negation/universals/cardinality/domain/range), then replacing every `r ∈ S` by the
universal relation `fun _ _ => True` preserves every model of `oKeep` and trivially satisfies
`SymmetricObjectProperty(r)`, `InverseObjectProperties(r, s)`, `TransitiveObjectProperty(r)`, and
`ReflexiveObjectProperty(r)`. Since class interpretations are untouched, consistency and all
named class subsumptions are preserved identically over any `DatatypeMap`. -/

def inUnivObj (S : Std.HashSet IRI) (r : IRI) : Bool :=
  r != bottomObjectProperty && S.contains r

def propInUnivObj (S : Std.HashSet IRI) : ObjectProperty → Bool
  | .named r => inUnivObj S r
  | .inverse r => inUnivObj S r

def withUnivObjProps {dm : DatatypeMap} (S : Std.HashSet IRI) (i : Interpretation dm) :
    Interpretation dm where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes := i.classes
  objectProperties := fun r x y => if inUnivObj S r = true then True else i.objectProperties r x y
  dataProperties := i.dataProperties
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt := i.thingExt
  nothingExt := i.nothingExt
  topObjectExt := fun x y => by
    by_cases h : inUnivObj S topObjectProperty = true
    · simp [h]
    · simp [h]; exact i.topObjectExt x y
  bottomObjectExt := fun x y => by
    have h : inUnivObj S bottomObjectProperty = false := by simp [inUnivObj]
    simp [h]; exact i.bottomObjectExt x y
  topDataExt := i.topDataExt
  bottomDataExt := i.bottomDataExt
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

private theorem objectHolds_withUniv_of_in {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {r : ObjectProperty} {x y : i.Object}
    (h : propInUnivObj S r = true) :
    objectHolds (withUnivObjProps S i) r x y := by
  cases r with
  | named p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]
  | inverse p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]

private theorem objectHolds_withUniv_of_not_in {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {r : ObjectProperty} {x y : i.Object}
    (h : propInUnivObj S r = false) :
    objectHolds (withUnivObjProps S i) r x y ↔ objectHolds i r x y := by
  cases r with
  | named p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]
  | inverse p => simp [objectHolds, withUnivObjProps, propInUnivObj] at h ⊢; simp [h]

private theorem objectHolds_withUniv_mono {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {r : ObjectProperty} {x y : i.Object}
    (h : objectHolds i r x y) :
    objectHolds (withUnivObjProps S i) r x y := by
  cases hp : propInUnivObj S r
  · exact (objectHolds_withUniv_of_not_in hp).mpr h
  · exact objectHolds_withUniv_of_in hp

def noObjPropInExpr (S : Std.HashSet IRI) : ClassExpr → Bool
  | .named _ => true
  | .complement c => noObjPropInExpr S c
  | .intersection a b => noObjPropInExpr S a && noObjPropInExpr S b
  | .union a b => noObjPropInExpr S a && noObjPropInExpr S b
  | .oneOf _ => true
  | .objectSome r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectAll r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectValue r _ => !propInUnivObj S r
  | .objectSelf r => !propInUnivObj S r
  | .objectMin _ r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectMax _ r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectExact _ r c => !propInUnivObj S r && noObjPropInExpr S c
  | .dataSome _ _ => true
  | .dataAll _ _ => true
  | .dataValue _ _ => true
  | .dataMin _ _ _ => true
  | .dataMax _ _ _ => true
  | .dataExact _ _ _ => true

def posObjPropInExpr (S : Std.HashSet IRI) : ClassExpr → Bool
  | .named _ => true
  | .intersection a b => posObjPropInExpr S a && posObjPropInExpr S b
  | .union a b => posObjPropInExpr S a && posObjPropInExpr S b
  | .oneOf _ => true
  | .objectSome _ c => posObjPropInExpr S c
  | .objectValue _ _ => true
  | .objectSelf _ => true
  | .dataSome _ _ => true
  | .dataAll _ _ => true
  | .dataValue _ _ => true
  | .dataMin _ _ _ => true
  | .dataMax _ _ _ => true
  | .dataExact _ _ _ => true
  | c => noObjPropInExpr S c

private theorem dataHolds_withUniv {dm : DatatypeMap} (S : Std.HashSet IRI)
    (i : Interpretation dm) (x : i.Data) (dr : DataRange) :
    dataHolds (withUnivObjProps S i) x dr ↔ dataHolds i x dr := by
  induction dr with
  | datatype _ => rfl
  | complement _ ih => simp only [dataHolds, ih]
  | intersection _ _ iha ihb => simp only [dataHolds, iha, ihb]
  | union _ _ iha ihb => simp only [dataHolds, iha, ihb]
  | oneOf _ => rfl
  | restriction _ _ => rfl

private theorem atLeast_iff_of_iff {α : Type} {n : Nat} {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : AtLeast n p ↔ AtLeast n q := by
  constructor
  · rintro ⟨xs, hlen, hnd, hmem⟩
    exact ⟨xs, hlen, hnd, fun x hx => (h x).mp (hmem x hx)⟩
  · rintro ⟨xs, hlen, hnd, hmem⟩
    exact ⟨xs, hlen, hnd, fun x hx => (h x).mpr (hmem x hx)⟩

private theorem noObjPropInExpr_iff {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {c : ClassExpr} (h : noObjPropInExpr S c = true) :
    ∀ x : i.Object, classHolds (withUnivObjProps S i) x c ↔ classHolds i x c := by
  induction c with
  | named _ => intro _; rfl
  | complement a ih =>
    intro x; simp only [classHolds]; exact not_congr (ih h x)
  | intersection a b iha ihb =>
    simp only [noObjPropInExpr, Bool.and_eq_true] at h
    intro x; simp only [classHolds]; exact and_congr (iha h.1 x) (ihb h.2 x)
  | union a b iha ihb =>
    simp only [noObjPropInExpr, Bool.and_eq_true] at h
    intro x; simp only [classHolds]; exact or_congr (iha h.1 x) (ihb h.2 x)
  | oneOf _ => intro _; rfl
  | objectSome r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact exists_congr fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
  | objectAll r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact forall_congr' fun y => imp_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
  | objectValue r a =>
    simp only [noObjPropInExpr, Bool.not_eq_true'] at h
    intro x; exact objectHolds_withUniv_of_not_in h
  | objectSelf r =>
    simp only [noObjPropInExpr, Bool.not_eq_true'] at h
    intro x; exact objectHolds_withUniv_of_not_in h
  | objectMin n r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact atLeast_iff_of_iff fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
  | objectMax n r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds]
    exact not_congr (atLeast_iff_of_iff fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y))
  | objectExact n r a ih =>
    simp only [noObjPropInExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x; simp only [classHolds, Exactly]
    have hiff : ∀ y, (objectHolds (withUnivObjProps S i) r x y ∧ classHolds (withUnivObjProps S i) y a) ↔
        (objectHolds i r x y ∧ classHolds i y a) :=
      fun y => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 y)
    exact and_congr (atLeast_iff_of_iff hiff) (not_congr (atLeast_iff_of_iff hiff))
  | dataSome _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact exists_congr fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
  | dataAll _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact forall_congr' fun y => imp_congr Iff.rfl (dataHolds_withUniv S i y dr)
  | dataValue _ _ => intro _; rfl
  | dataMin _ _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
  | dataMax _ _ dr =>
    intro x; simp only [classHolds, withUnivObjProps]
    exact not_congr (atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr))
  | dataExact _ p dr =>
    intro x; simp only [classHolds, Exactly, withUnivObjProps]
    have hiff : ∀ y, (i.dataProperties p x y ∧ dataHolds (withUnivObjProps S i) y dr) ↔
        (i.dataProperties p x y ∧ dataHolds i y dr) :=
      fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
    exact and_congr (atLeast_iff_of_iff hiff) (not_congr (atLeast_iff_of_iff hiff))

private theorem posObjPropInExpr_mono {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {c : ClassExpr} (h : posObjPropInExpr S c = true) :
    ∀ x : i.Object, classHolds i x c → classHolds (withUnivObjProps S i) x c := by
  induction c with
  | named _ => intro _ hx; exact hx
  | intersection a b iha ihb =>
    simp only [posObjPropInExpr, Bool.and_eq_true] at h
    intro x ⟨ha, hb⟩; exact ⟨iha h.1 x ha, ihb h.2 x hb⟩
  | union a b iha ihb =>
    simp only [posObjPropInExpr, Bool.and_eq_true] at h
    intro x hx; exact hx.elim (Or.inl ∘ iha h.1 x) (Or.inr ∘ ihb h.2 x)
  | oneOf _ => intro _ hx; exact hx
  | objectSome r a ih =>
    simp only [posObjPropInExpr] at h
    intro x ⟨y, hr, ha⟩; exact ⟨y, objectHolds_withUniv_mono hr, ih h y ha⟩
  | objectValue r a =>
    intro x hr; exact objectHolds_withUniv_mono hr
  | objectSelf r =>
    intro x hr; exact objectHolds_withUniv_mono hr
  | dataSome _ dr =>
    intro x ⟨y, hp, hd⟩; exact ⟨y, hp, (dataHolds_withUniv S i y dr).mpr hd⟩
  | dataAll _ dr =>
    intro x hall y hp; exact (dataHolds_withUniv S i y dr).mpr (hall y hp)
  | dataValue _ _ => intro _ hx; exact hx
  | dataMin _ _ dr =>
    intro x hx; exact (atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)).mpr hx
  | dataMax _ _ dr =>
    intro x hx; exact (not_congr (atLeast_iff_of_iff fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr))).mpr hx
  | dataExact _ p dr =>
    intro x ⟨h1, h2⟩
    have hiff : ∀ y, (i.dataProperties p x y ∧ dataHolds (withUnivObjProps S i) y dr) ↔
        (i.dataProperties p x y ∧ dataHolds i y dr) :=
      fun y => and_congr Iff.rfl (dataHolds_withUniv S i y dr)
    exact ⟨(atLeast_iff_of_iff hiff).mpr h1, (not_congr (atLeast_iff_of_iff hiff)).mpr h2⟩
  | complement _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectAll _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectMin _ _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectMax _ _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx
  | objectExact _ _ _ => intro x hx; exact (noObjPropInExpr_iff h x).mpr hx

def objPropMonotoneAxiom (S : Std.HashSet IRI) : Axiom → Bool
  | .subClassOf a b => noObjPropInExpr S a && posObjPropInExpr S b
  | .equivalentClasses cs => cs.all (noObjPropInExpr S)
  | .disjointClasses cs => cs.all (noObjPropInExpr S)
  | .disjointUnion _ cs => cs.all (noObjPropInExpr S)
  | .subObjectProperty r s => propInUnivObj S s || (!propInUnivObj S r && !propInUnivObj S s)
  | .subObjectPropertyChain rs s => propInUnivObj S s || (rs.all (!propInUnivObj S ·) && !propInUnivObj S s)
  | .equivalentObjectProperties rs => rs.all (propInUnivObj S) || rs.all (!propInUnivObj S ·)
  | .disjointObjectProperties rs => rs.all (!propInUnivObj S ·)
  | .inverseObjectProperties r s =>
    (propInUnivObj S r && propInUnivObj S s) || (!propInUnivObj S r && !propInUnivObj S s)
  | .objectPropertyDomain r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectPropertyRange r c => !propInUnivObj S r && noObjPropInExpr S c
  | .functionalObjectProperty r => !propInUnivObj S r
  | .inverseFunctionalObjectProperty r => !propInUnivObj S r
  | .reflexiveObjectProperty _ => true
  | .irreflexiveObjectProperty r => !propInUnivObj S r
  | .symmetricObjectProperty _ => true
  | .asymmetricObjectProperty r => !propInUnivObj S r
  | .transitiveObjectProperty _ => true
  | .subDataProperty _ _ => true
  | .equivalentDataProperties _ => true
  | .disjointDataProperties _ => true
  | .dataPropertyDomain _ c => noObjPropInExpr S c
  | .dataPropertyRange _ _ => true
  | .functionalDataProperty _ => true
  | .datatypeDefinition _ _ => true
  | .hasKey c rs _ => noObjPropInExpr S c && rs.all (!propInUnivObj S ·)
  | .sameIndividuals _ => true
  | .differentIndividuals _ => true
  | .classAssertion c _ => posObjPropInExpr S c
  | .objectAssertion _ _ _ => true
  | .negativeObjectAssertion r _ _ => !propInUnivObj S r
  | .dataAssertion _ _ _ => true
  | .negativeDataAssertion _ _ _ => true

def isUnivSatisfiedAxiom (S : Std.HashSet IRI) : Axiom → Bool
  | .symmetricObjectProperty r => propInUnivObj S r
  | .transitiveObjectProperty r => propInUnivObj S r
  | .reflexiveObjectProperty r => propInUnivObj S r
  | .inverseObjectProperties r s => propInUnivObj S r && propInUnivObj S s
  | _ => false

private theorem rolePath_withUniv_of_not_in {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {rs : List ObjectProperty}
    (h : rs.all (!propInUnivObj S ·) = true) :
    ∀ x y : i.Object, rolePath (withUnivObjProps S i) rs x y ↔ rolePath i rs x y := by
  induction rs with
  | nil => intro _ _; rfl
  | cons r tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x y; simp only [rolePath]
    exact exists_congr fun z => and_congr (objectHolds_withUniv_of_not_in h.1) (ih h.2 z y)

private theorem pairwise_imp {α : Type} {P Q : α → α → Prop} {xs : List α}
    (himp : ∀ a ∈ xs, ∀ b ∈ xs, P a b → Q a b) (h : xs.Pairwise P) : xs.Pairwise Q := by
  induction xs with
  | nil => exact .nil
  | cons x tl ih =>
    cases h with
    | cons hx htl =>
      exact .cons (fun y hy => himp x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) (hx y hy))
        (ih (fun a ha b hb => himp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) htl)

private theorem axiomHolds_withUniv_of_monotone {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {ax : Axiom}
    (hm : objPropMonotoneAxiom S ax = true) (hi : axiomHolds i ax) :
    axiomHolds (withUnivObjProps S i) ax := by
  cases ax with
  | subClassOf a b =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true] at hm
    intro (x : i.Object) hx
    exact posObjPropInExpr_mono (i := i) hm.2 x (hi x ((noObjPropInExpr_iff (i := i) hm.1 x).mp hx))
  | equivalentClasses cs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true] at hm
    intro a ha b hb (x : i.Object)
    rw [noObjPropInExpr_iff (i := i) (hm a ha) x, noObjPropInExpr_iff (i := i) (hm b hb) x]
    exact hi a ha b hb x
  | disjointClasses cs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true] at hm
    exact pairwise_imp (fun a ha b hb hab (x : i.Object) ⟨h1, h2⟩ =>
      hab x ⟨(noObjPropInExpr_iff (i := i) (hm a ha) x).mp h1,
             (noObjPropInExpr_iff (i := i) (hm b hb) x).mp h2⟩) hi
  | disjointUnion h cs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true] at hm
    refine ⟨fun (x : i.Object) => ?_, pairwise_imp (fun a ha b hb hab (x : i.Object) ⟨h1, h2⟩ =>
      hab x ⟨(noObjPropInExpr_iff (i := i) (hm a ha) x).mp h1,
             (noObjPropInExpr_iff (i := i) (hm b hb) x).mp h2⟩) hi.2⟩
    change i.classes h x ↔ _
    rw [hi.1 x]
    constructor
    · rintro ⟨c, hc, hcx⟩; exact ⟨c, hc, (noObjPropInExpr_iff (i := i) (hm c hc) x).mpr hcx⟩
    · rintro ⟨c, hc, hcx⟩; exact ⟨c, hc, (noObjPropInExpr_iff (i := i) (hm c hc) x).mp hcx⟩
  | subObjectProperty r s =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hx
    rcases hm with hs | ⟨hr, hs⟩
    · exact objectHolds_withUniv_of_in (i := i) hs
    · exact (objectHolds_withUniv_of_not_in (i := i) hs).mpr
        (hi x y ((objectHolds_withUniv_of_not_in (i := i) hr).mp hx))
  | subObjectPropertyChain rs s =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hx
    rcases hm with hs | ⟨hrs, hs⟩
    · exact objectHolds_withUniv_of_in (i := i) hs
    · exact (objectHolds_withUniv_of_not_in (i := i) hs).mpr
        (hi x y ((rolePath_withUniv_of_not_in (i := i) hrs x y).mp hx))
  | equivalentObjectProperties rs =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at hm
    intro r hr s hs (x : i.Object) (y : i.Object)
    rcases hm with hall | hnone
    · exact ⟨fun _ => objectHolds_withUniv_of_in (i := i) (hall s hs),
             fun _ => objectHolds_withUniv_of_in (i := i) (hall r hr)⟩
    · rw [objectHolds_withUniv_of_not_in (i := i) (hnone r hr),
          objectHolds_withUniv_of_not_in (i := i) (hnone s hs)]
      exact hi r hr s hs x y
  | disjointObjectProperties rs =>
    simp only [objPropMonotoneAxiom, List.all_eq_true, Bool.not_eq_true'] at hm
    exact pairwise_imp (fun r hr s hs hrs (x : i.Object) (y : i.Object) ⟨h1, h2⟩ =>
      hrs x y ⟨(objectHolds_withUniv_of_not_in (i := i) (hm r hr)).mp h1,
               (objectHolds_withUniv_of_not_in (i := i) (hm s hs)).mp h2⟩) hi
  | inverseObjectProperties r s =>
    simp only [objPropMonotoneAxiom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object)
    rcases hm with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · exact ⟨fun _ => objectHolds_withUniv_of_in (i := i) hs,
             fun _ => objectHolds_withUniv_of_in (i := i) hr⟩
    · rw [objectHolds_withUniv_of_not_in (i := i) hr, objectHolds_withUniv_of_not_in (i := i) hs]
      exact hi x y
  | objectPropertyDomain r c =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hxy
    exact (noObjPropInExpr_iff (i := i) hm.2 x).mpr
      (hi x y ((objectHolds_withUniv_of_not_in (i := i) hm.1).mp hxy))
  | objectPropertyRange r c =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hxy
    exact (noObjPropInExpr_iff (i := i) hm.2 y).mpr
      (hi x y ((objectHolds_withUniv_of_not_in (i := i) hm.1).mp hxy))
  | functionalObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) (z : i.Object) h1 h2
    exact hi x y z ((objectHolds_withUniv_of_not_in (i := i) hm).mp h1)
      ((objectHolds_withUniv_of_not_in (i := i) hm).mp h2)
  | inverseFunctionalObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) (z : i.Object) h1 h2
    exact hi x y z ((objectHolds_withUniv_of_not_in (i := i) hm).mp h1)
      ((objectHolds_withUniv_of_not_in (i := i) hm).mp h2)
  | reflexiveObjectProperty r =>
    intro (x : i.Object); exact objectHolds_withUniv_mono (i := i) (hi x)
  | irreflexiveObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) hx; exact hi x ((objectHolds_withUniv_of_not_in (i := i) hm).mp hx)
  | symmetricObjectProperty r =>
    intro (x : i.Object) (y : i.Object) hxy
    cases hp : propInUnivObj S r
    · exact (objectHolds_withUniv_of_not_in (i := i) hp).mpr
        (hi x y ((objectHolds_withUniv_of_not_in (i := i) hp).mp hxy))
    · exact objectHolds_withUniv_of_in (i := i) hp
  | asymmetricObjectProperty r =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) h1 h2
    exact hi x y ((objectHolds_withUniv_of_not_in (i := i) hm).mp h1)
      ((objectHolds_withUniv_of_not_in (i := i) hm).mp h2)
  | transitiveObjectProperty r =>
    intro (x : i.Object) (y : i.Object) (z : i.Object) h1 h2
    cases hp : propInUnivObj S r
    · exact (objectHolds_withUniv_of_not_in (i := i) hp).mpr
        (hi x y z ((objectHolds_withUniv_of_not_in (i := i) hp).mp h1)
          ((objectHolds_withUniv_of_not_in (i := i) hp).mp h2))
    · exact objectHolds_withUniv_of_in (i := i) hp
  | subDataProperty _ _ => exact hi
  | equivalentDataProperties _ => exact hi
  | disjointDataProperties _ => exact hi
  | dataPropertyDomain r c =>
    simp only [objPropMonotoneAxiom] at hm
    intro (x : i.Object) (y : i.Data) hxy; exact (noObjPropInExpr_iff (i := i) hm x).mpr (hi x y hxy)
  | dataPropertyRange r t =>
    intro (x : i.Object) (y : i.Data) hxy; exact (dataHolds_withUniv S i y t).mpr (hi x y hxy)
  | functionalDataProperty _ => exact hi
  | datatypeDefinition r t =>
    intro (y : i.Data); rw [dataHolds_withUniv S i y t]; exact hi y
  | hasKey c rs ds =>
    simp only [objPropMonotoneAxiom, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hm
    intro (x : i.Object) (y : i.Object) hx hy hnx hny hrs hds
    exact hi x y ((noObjPropInExpr_iff (i := i) hm.1 x).mp hx)
      ((noObjPropInExpr_iff (i := i) hm.1 y).mp hy) hnx hny
      (fun r hr => let ⟨z, hnz, h1, h2⟩ := hrs r hr
        ⟨z, hnz, (objectHolds_withUniv_of_not_in (i := i) (hm.2 r hr)).mp h1,
                 (objectHolds_withUniv_of_not_in (i := i) (hm.2 r hr)).mp h2⟩) hds
  | sameIndividuals _ => exact hi
  | differentIndividuals _ => exact hi
  | classAssertion c a =>
    simp only [objPropMonotoneAxiom] at hm
    exact posObjPropInExpr_mono (i := i) hm _ hi
  | objectAssertion r a b =>
    exact objectHolds_withUniv_mono (i := i) hi
  | negativeObjectAssertion r a b =>
    simp only [objPropMonotoneAxiom, Bool.not_eq_true'] at hm
    intro h; exact hi ((objectHolds_withUniv_of_not_in (i := i) hm).mp h)
  | dataAssertion _ _ _ => exact hi
  | negativeDataAssertion _ _ _ => exact hi

private theorem axiomHolds_withUniv_of_satisfied {dm : DatatypeMap} {S : Std.HashSet IRI}
    {i : Interpretation dm} {ax : Axiom} (h : isUnivSatisfiedAxiom S ax = true) :
    axiomHolds (withUnivObjProps S i) ax := by
  cases ax with
  | symmetricObjectProperty r =>
    intro _ _ _; exact objectHolds_withUniv_of_in (i := i) h
  | transitiveObjectProperty r =>
    intro _ _ _ _ _; exact objectHolds_withUniv_of_in (i := i) h
  | reflexiveObjectProperty r =>
    intro _; exact objectHolds_withUniv_of_in (i := i) h
  | inverseObjectProperties r s =>
    simp only [isUnivSatisfiedAxiom, Bool.and_eq_true] at h
    intro _ _; exact ⟨fun _ => objectHolds_withUniv_of_in (i := i) h.2,
                      fun _ => objectHolds_withUniv_of_in (i := i) h.1⟩
  | _ => simp [isUnivSatisfiedAxiom] at h

/-- Exactness of positive-monotone object-property erasure: dropping `oDrop` from `o` preserves
    satisfiability and every named class subsumption over arbitrary `DatatypeMap`. -/
theorem univObjProp_erasure_exact {dm : DatatypeMap} {o oKeep oDrop : Ontology}
    {S : Std.HashSet IRI}
    (hpart : ∀ a ∈ o, a ∈ oKeep ∨ a ∈ oDrop)
    (hsub : ∀ a ∈ oKeep, a ∈ o)
    (hmono : ∀ a ∈ oKeep, objPropMonotoneAxiom S a = true)
    (hdrop : ∀ a ∈ oDrop, isUnivSatisfiedAxiom S a = true) :
    (Satisfiable dm o ↔ Satisfiable dm oKeep) ∧
    (∀ a b : IRI, Entails dm o [.subClassOf (.named a) (.named b)] ↔
                  Entails dm oKeep [.subClassOf (.named a) (.named b)]) := by
  have hlift : ∀ (i : Interpretation dm), models i oKeep → models (withUnivObjProps S i) o := by
    intro i ⟨assign, hs⟩
    refine ⟨assign, fun ax hax => ?_⟩
    change axiomHolds (withUnivObjProps S (i.withAnonymous assign)) ax
    rcases hpart ax hax with hk | hd
    · exact axiomHolds_withUniv_of_monotone (hmono ax hk) (hs ax hk)
    · exact axiomHolds_withUniv_of_satisfied (hdrop ax hd)
  refine ⟨⟨fun ⟨i, assign, hs⟩ => ⟨i, assign, fun a ha => hs a (hsub a ha)⟩,
           fun ⟨i, hm⟩ => ⟨withUnivObjProps S i, hlift i hm⟩⟩, fun a b => ⟨?_, ?_⟩⟩
  · intro hent i hm
    obtain ⟨assign, hs⟩ := hent (withUnivObjProps S i) (hlift i hm)
    exact ⟨assign, fun ax hax => by
      simp only [List.mem_singleton] at hax; subst hax
      exact hs _ (List.mem_singleton.mpr rfl)⟩
  · intro hent i ⟨assign, hs⟩
    exact hent i ⟨assign, fun ax hax => hs ax (hsub ax hax)⟩

/-- Untrusted heuristic to find object properties `S` that can be safely erased from `oNonEL`
    via `univObjProp_erasure_exact` (empty when there are none). -/
private def erasableObjProps (oEL oNonEL : Ontology) : Std.HashSet IRI := Id.run do
  let mut cand : Std.HashSet IRI := {}
  for ax in oNonEL do
    match ax with
    | .symmetricObjectProperty (.named r) | .symmetricObjectProperty (.inverse r)
    | .transitiveObjectProperty (.named r) | .transitiveObjectProperty (.inverse r)
    | .reflexiveObjectProperty (.named r) | .reflexiveObjectProperty (.inverse r) =>
      if r != bottomObjectProperty then cand := cand.insert r
    | .inverseObjectProperties p q =>
      let rp := match p with | .named r | .inverse r => r
      let rq := match q with | .named r | .inverse r => r
      if rp != bottomObjectProperty && rq != bottomObjectProperty then
        cand := (cand.insert rp).insert rq
    | _ => pure ()
  if cand.isEmpty then return {}
  -- Close cand upward under SubObjectPropertyOf(p, q) and EquivalentObjectProperties
  let mut changed := true
  while changed do
    changed := false
    for ax in oEL do
      match ax with
      | .subObjectProperty p q =>
        let rp := match p with | .named r | .inverse r => r
        let rq := match q with | .named r | .inverse r => r
        if cand.contains rp && !cand.contains rq && rq != bottomObjectProperty then
          cand := cand.insert rq; changed := true
      | _ => pure ()
    for ax in oNonEL do
      match ax with
      | .inverseObjectProperties p q =>
        let rp := match p with | .named r | .inverse r => r
        let rq := match q with | .named r | .inverse r => r
        if cand.contains rp && !cand.contains rq && rq != bottomObjectProperty then
          cand := cand.insert rq; changed := true
        if cand.contains rq && !cand.contains rp && rp != bottomObjectProperty then
          cand := cand.insert rp; changed := true
      | _ => pure ()
  -- Iteratively remove any property from cand that violates objPropMonotoneAxiom on oEL or kept oNonEL
  let mut S := cand
  for _ in [0:4] do
    let mut bad : Std.HashSet IRI := {}
    let markProp (p : ObjectProperty) (b : Std.HashSet IRI) : Std.HashSet IRI :=
      let r := match p with | .named x | .inverse x => x
      if S.contains r then b.insert r else b
    let markSigObj (ax : Axiom) (b : Std.HashSet IRI) : Std.HashSet IRI :=
      (axiomSig ax).obj.foldl (fun acc r => if S.contains r then acc.insert r else acc) b
    for ax in oEL do
      if !objPropMonotoneAxiom S ax then
        match ax with
        | .subObjectProperty p _ => bad := markProp p bad
        | .subObjectPropertyChain ps _ => bad := ps.foldl (fun acc p => markProp p acc) bad
        | _ => bad := markSigObj ax bad
    for ax in oNonEL do
      if !isUnivSatisfiedAxiom S ax && !objPropMonotoneAxiom S ax then
        bad := markSigObj ax bad
    if bad.isEmpty then break
    let mut nextS : Std.HashSet IRI := {}
    for r in S do
      if !bad.contains r then nextS := nextS.insert r
    S := nextS
    if S.isEmpty then return {}
  return S

/-- Drop the non-EL axioms that hold once the erasable properties are universal, if every kept
    axiom is certified monotone in them. -/
def erasePositiveObjProps (oEL oNonEL : Ontology) : Ontology :=
  let S := erasableObjProps oEL oNonEL
  if S.isEmpty then oNonEL
  else
    let kept := oNonEL.filter (!isUnivSatisfiedAxiom S ·)
    if oEL.all (objPropMonotoneAxiom S) && kept.all (objPropMonotoneAxiom S) then kept else oNonEL

/-- Erasure changes neither consistency nor any named subsumption. -/
theorem erasePositiveObjProps_exact {dm : DatatypeMap} {o oEL oNonEL : Ontology}
    (ho : ∀ a, a ∈ o ↔ a ∈ oEL ∨ a ∈ oNonEL) :
    (Satisfiable dm o ↔ Satisfiable dm (oEL ++ erasePositiveObjProps oEL oNonEL)) ∧
    (∀ a b : IRI, Entails dm o [.subClassOf (.named a) (.named b)] ↔
      Entails dm (oEL ++ erasePositiveObjProps oEL oNonEL) [.subClassOf (.named a) (.named b)]) := by
  have same : (Satisfiable dm o ↔ Satisfiable dm (oEL ++ oNonEL)) ∧
      (∀ a b : IRI, Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm (oEL ++ oNonEL) [.subClassOf (.named a) (.named b)]) := by
    have hm : ∀ i : Interpretation dm, models i o ↔ models i (oEL ++ oNonEL) := fun i =>
      exists_congr fun s => forall_congr' fun a => by rw [ho a, List.mem_append]
    exact ⟨exists_congr hm, fun a b => forall_congr' fun i => by rw [hm i]⟩
  unfold erasePositiveObjProps
  dsimp only
  generalize erasableObjProps oEL oNonEL = S
  split
  · exact same
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      refine univObjProp_erasure_exact (S := S) (oDrop := oNonEL.filter (isUnivSatisfiedAxiom S ·))
        (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => (List.mem_filter.mp ha).2)
      · rcases (ho a).mp ha with h | h
        · exact .inl (List.mem_append_left _ h)
        · cases hs : isUnivSatisfiedAxiom S a with
          | true => exact .inr (List.mem_filter.mpr ⟨h, hs⟩)
          | false => exact .inl (List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp [hs]⟩))
      · rcases List.mem_append.mp ha with h | h
        · exact (ho a).mpr (.inl h)
        · exact (ho a).mpr (.inr (List.mem_filter.mp h).1)
      · rcases List.mem_append.mp ha with h | h
        · exact hc.1 a h
        · exact hc.2 a h
    · exact same

/-- Untrusted fast heuristic: compute the set of classes that may reach any non-EL axiom
    upward through class inclusions / equivalences / disjointness in `oEL`.
    Soundness does NOT depend on this heuristic: it is certified afterwards by
    `oNonEL.all (isBotLocalAxiomFast fsSafe)`. -/
private def computeBadClasses (oEL oNonEL : Ontology) : Std.HashSet IRI := Id.run do
  let mut bad : Std.HashSet IRI := {}
  for ax in oNonEL do
    for c in (axiomSig ax).cls do
      bad := bad.insert c
  -- Count class frequencies in oEL so we can block complex defining expressions
  -- via their single lowest-frequency class (which suffices to make an intersection/existential ⊥).
  let mut freq : Std.HashMap IRI Nat := {}
  for ax in oEL do
    for c in (axiomSig ax).cls do
      freq := freq.alter c fun o => some (o.getD 0 + 1)
  let pickMinFreq (cs : List IRI) (avoid : IRI) : Option IRI :=
    cs.foldl (init := none) fun best c =>
      if c == avoid then best
      else match best with
        | none => some c
        | some b => if freq.getD c 0 < freq.getD b 0 then some c else some b
  let mut rev : Std.HashMap IRI (Array IRI) := {}
  let addEdge (r l : IRI) (mp : Std.HashMap IRI (Array IRI)) : Std.HashMap IRI (Array IRI) :=
    mp.alter r fun o => some ((o.getD #[]).push l)
  for ax in oEL do
    match ax with
    | .subClassOf lhs rhs =>
      let lCls := (exprSig lhs).cls
      let rCls := (exprSig rhs).cls
      match lhs with
      | .named a =>
        for r in rCls do
          if a != r then rev := addEdge r a rev
      | _ =>
        -- Complex LHS (e.g. A ⊓ ∃r.B ⊑ C): blocking its lowest-frequency class makes LHS = ⊥.
        for r in rCls do
          if let some m := pickMinFreq lCls r then
            rev := addEdge r m rev
    | .equivalentClasses cs =>
      -- Propagate into defined named classes from their defining expressions,
      -- AND from a bad defined class to the lowest-frequency class in each defining expression
      -- so `extractBotModule` cannot pull the equivalence back in from the RHS.
      let named := cs.filterMap fun | .named c => some c | _ => none
      let complex := cs.filter fun | .named _ => false | _ => true
      let allC := cs.flatMap fun c => (exprSig c).cls
      for r in allC do
        for l in named do
          if l != r then rev := addEdge r l rev
      for l in named do
        for e in complex do
          if let some m := pickMinFreq (exprSig e).cls l then
            rev := addEdge l m rev
    | .disjointClasses cs =>
      let allC := cs.flatMap fun c => (exprSig c).cls
      for r in allC do
        for l in allC do
          if l != r then rev := addEdge r l rev
    | _ => pure ()
  let mut q : Array IRI := bad.toArray
  let mut qi : Nat := 0
  while qi < q.size do
    let u := q[qi]!
    qi := qi + 1
    for v in rev.getD u #[] do
      if !bad.contains v then
        bad := bad.insert v
        q := q.push v
  return bad

/-- Core soundness theorem for the EL-local side: if `(mSafe, σSafe)` is a `ValidBotModule` of
    `oEL` and every axiom in `oNonEL` is ⊥-local wrt `σSafe`, then `(mSafe, σSafe)` is a
    `ValidBotModule` of the entire ontology `o`. -/
theorem validBotModule_of_el_split {o oEL oNonEL mSafe : Ontology} {seed σSafe : Sig}
    (hpart : ∀ a ∈ o, a ∈ oEL ∨ a ∈ oNonEL)
    (hsubEL : ∀ a ∈ oEL, a ∈ o)
    (hvEL : ValidBotModule oEL seed mSafe σSafe)
    (hNonEL : ∀ a ∈ oNonEL, isBotLocalAxiom σSafe a = true) :
    ValidBotModule o seed mSafe σSafe where
  subset a ha := hsubEL a (hvEL.subset a ha)
  seedSub := hvEL.seedSub
  modSig := hvEL.modSig
  localRest a ha hnot := by
    rcases hpart a ha with hEL | hNE
    · exact hvEL.localRest a hEL hnot
    · exact hNonEL a hNE

private theorem exprSig_named_subset {σ : Sig} {a : IRI} (ha : σ.hasCls a = true) :
    (exprSig (.named a)).Subset σ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasCls, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing
    · simp [h1] at hx
    · simp [h1, addUnique] at hx; subst hx; exact ha
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasObj, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing <;> simp [h1] at hx
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasData, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing <;> simp [h1] at hx

private theorem exprSig_nothing_subset (σ : Sig) :
    (exprSig (.named nothing)).Subset σ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp [exprSig, Sig.addCls, Sig.empty, Sig.hasCls, Sig.hasObj, Sig.hasData] at hx

private theorem sig_union_subset {s1 s2 σ : Sig} (h1 : s1.Subset σ) (h2 : s2.Subset σ) :
    (s1.union s2).Subset σ := by
  have fold_mem : ∀ (ys xs : List IRI) (x : IRI),
      x ∈ ys.foldl addUnique xs → x ∈ xs ∨ x ∈ ys := by
    intro ys
    induction ys with
    | nil => intro xs x hx; exact .inl hx
    | cons y tl ih =>
      intro xs x hx
      rcases ih _ x hx with h | h
      · unfold addUnique at h
        split at h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h'
      · exact .inr (List.mem_cons_of_mem _ h)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Sig.union, Sig.hasCls, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.1 x (List.contains_iff_mem.mpr h)
    · exact h2.1 x (List.contains_iff_mem.mpr h)
  · simp only [Sig.union, Sig.hasObj, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.2.1 x (List.contains_iff_mem.mpr h)
    · exact h2.2.1 x (List.contains_iff_mem.mpr h)
  · simp only [Sig.union, Sig.hasData, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.2.2 x (List.contains_iff_mem.mpr h)
    · exact h2.2.2 x (List.contains_iff_mem.mpr h)

/-- For any class `a` in a certified ⊥-module `(mSafe, σSafe)` of `o` with `mSafe ⊆ oEL ⊆ o`,
    unsatisfiability of `a` in `o` coincides with unsatisfiability in `oEL`. -/
theorem elLocal_unsat_iff {dm : DatatypeMap} {o oEL mSafe : Ontology} {seed σSafe : Sig} {a : IRI}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o)
    (hv : ValidBotModule o seed mSafe σSafe)
    (hmSubEL : ∀ ax ∈ mSafe, ax ∈ oEL)
    (ha : σSafe.hasCls a = true) :
    Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm oEL [.subClassOf (.named a) (.named nothing)] := by
  have hq : ∀ q ∈ ([.subClassOf (.named a) (.named nothing)] : Ontology), (axiomSig q).Subset σSafe := by
    intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact sig_union_subset (exprSig_named_subset ha) (exprSig_nothing_subset σSafe)
  constructor
  · intro hent
    have hm := (hv.entails_iff_of_signature hq).mp hent
    intro i ⟨assign, hsat⟩
    exact hm i ⟨assign, fun ax hax => hsat ax (hmSubEL ax hax)⟩
  · intro hent i ⟨assign, hsat⟩
    exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩

/-- For any class `a ∈ σSafe` (with `mSafe ⊆ oEL ⊆ o` a `ValidBotModule` of `o`) and ANY
    named class `b ≠ owl:Thing`, `o ⊨ a ⊑ b ↔ oEL ⊨ a ⊑ b`. -/
theorem elLocal_sub_iff {dm : DatatypeMap} {o oEL mSafe : Ontology} {seed σSafe : Sig} {a b : IRI}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o)
    (hv : ValidBotModule o seed mSafe σSafe)
    (hmSubEL : ∀ ax ∈ mSafe, ax ∈ oEL)
    (ha : σSafe.hasCls a = true)
    (hbTop : b ≠ thing) :
    Entails dm o [.subClassOf (.named a) (.named b)] ↔
      Entails dm oEL [.subClassOf (.named a) (.named b)] := by
  by_cases hb : σSafe.hasCls b = true
  · have hq : ∀ q ∈ ([.subClassOf (.named a) (.named b)] : Ontology), (axiomSig q).Subset σSafe := by
      intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      exact sig_union_subset (exprSig_named_subset ha) (exprSig_named_subset hb)
    constructor
    · intro hent
      have hm := (hv.entails_iff_of_signature hq).mp hent
      intro i ⟨assign, hsat⟩
      exact hm i ⟨assign, fun ax hax => hsat ax (hmSubEL ax hax)⟩
    · intro hent i ⟨assign, hsat⟩
      exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩
  · have hbFalse : σSafe.hasCls b = false := by
      cases h : σSafe.hasCls b
      · rfl
      · exact absurd h hb
    constructor
    · intro hent
      by_cases hunsat : Entails dm o [.subClassOf (.named a) (.named nothing)]
      · have hunsatEL := (elLocal_unsat_iff hsubEL hv hmSubEL ha).mp hunsat
        intro i hi
        obtain ⟨assign, hbot⟩ := hunsatEL i hi
        refine ⟨assign, fun ax hax => ?_⟩
        simp only [List.mem_singleton] at hax; subst hax
        intro x hx
        exact False.elim (i.nothingExt x (hbot _ (List.mem_singleton.mpr rfl) x hx))
      · have hvA : ValidBotModule o (exprSig (.named a)) mSafe σSafe :=
          ⟨hv.subset, exprSig_named_subset ha, hv.modSig, hv.localRest⟩
        exact False.elim (hvA.not_entails_sub_of_absent hunsat hbFalse hbTop hent)
    · intro hent i ⟨assign, hsat⟩
      exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩

/-- For any class `a ∈ σRes` of a certified ⊥-module `(mRes, σRes)` of `o` and ANY `b ≠ thing`:
    - `o ⊨ a ⊑ ⊥ ↔ mRes ⊨ a ⊑ ⊥`
    - if `b ∈ σRes`: `o ⊨ a ⊑ b ↔ mRes ⊨ a ⊑ b`
    - if `b ∉ σRes`: `o ⊨ a ⊑ b ↔ mRes ⊨ a ⊑ ⊥`. -/
theorem resModule_sub_iff {dm : DatatypeMap} {o mRes : Ontology} {seed σRes : Sig} {a b : IRI}
    (hv : ValidBotModule o seed mRes σRes)
    (ha : σRes.hasCls a = true)
    (hbTop : b ≠ thing) :
    (Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm mRes [.subClassOf (.named a) (.named nothing)]) ∧
    (σRes.hasCls b = true →
      (Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm mRes [.subClassOf (.named a) (.named b)])) ∧
    (σRes.hasCls b = false →
      (Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm mRes [.subClassOf (.named a) (.named nothing)])) := by
  have hunsat : Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm mRes [.subClassOf (.named a) (.named nothing)] :=
    elLocal_unsat_iff hv.subset hv (fun _ h => h) ha
  refine ⟨hunsat, fun hb => ?_, fun hbFalse => ?_⟩
  · exact elLocal_sub_iff hv.subset hv (fun _ h => h) ha hbTop
  · constructor
    · intro hent
      by_cases hu : Entails dm o [.subClassOf (.named a) (.named nothing)]
      · exact hunsat.mp hu
      · have hvA : ValidBotModule o (exprSig (.named a)) mRes σRes :=
          ⟨hv.subset, exprSig_named_subset ha, hv.modSig, hv.localRest⟩
        exact False.elim (hvA.not_entails_sub_of_absent hu hbFalse hbTop hent)
    · intro hbot i hi
      have hbotO := hunsat.mpr hbot
      obtain ⟨assign, h⟩ := hbotO i hi
      refine ⟨assign, fun ax hax => ?_⟩
      simp only [List.mem_singleton] at hax; subst hax
      intro x hx
      exact False.elim (i.nothingExt x (h _ (List.mem_singleton.mpr rfl) x hx))

/-! ### The residual side of the merge -/

/-- Class name -> index in `NC`. -/
def nameIndex (NC : List IRI) : Std.HashMap IRI Nat :=
  NC.zipIdx.foldl (fun m (c, i) => m.insert c i) {}

/-- For each class, the indices of its superclasses in a list of subsumption pairs. -/
def supIndex (idx : Std.HashMap IRI Nat) (subs : List (IRI × IRI)) :
    Std.HashMap IRI (Std.HashSet Nat) :=
  subs.foldl (fun m (a, b) =>
    match idx[b]? with
    | some j => m.alter a fun cur => some ((cur.getD {}).insert j)
    | none => m) {}

private theorem nameIndex_spec {NC : List IRI} (hnd : NC.Nodup) (b : IRI) (j : Nat) :
    (nameIndex NC)[b]? = some j ↔ NC[j]? = some b := by
  have key : ∀ (L : List (IRI × Nat)) (m : Std.HashMap IRI Nat), (L.map Prod.fst).Nodup →
      ((L.foldl (fun m (c, i) => m.insert c i) m)[b]? = some j ↔
        (b, j) ∈ L ∨ (b ∉ L.map Prod.fst ∧ m[b]? = some j)) := by
    intro L
    induction L with
    | nil => intro m _; simp
    | cons x L ih =>
      obtain ⟨c, i⟩ := x
      intro m hn
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.foldl_cons, ih _ hn.2, Std.HashMap.getElem?_insert]
      by_cases hc : c = b
      · subst hc
        have hno : ∀ k, (c, k) ∉ L := fun k hk => hn.1 (List.mem_map.mpr ⟨_, hk, rfl⟩)
        simp only [hno, beq_self_eq_true, ↓reduceIte, Option.some.injEq, false_or, List.mem_cons,
          Prod.mk.injEq, true_and, or_false, List.map_cons, true_or, not_true, false_and]
        exact ⟨fun h => h.2.symm, fun h => ⟨hn.1, h.symm⟩⟩
      · simp [hc, Ne.symm hc]
  have hz : NC.zipIdx.map Prod.fst = NC := by simp
  unfold nameIndex
  rw [key _ _ (hz.symm ▸ hnd), hz]
  simp [List.mem_zipIdx_iff_getElem?]

private theorem supIndex_spec (idx : Std.HashMap IRI Nat) (subs : List (IRI × IRI)) (a : IRI)
    (j : Nat) : ((supIndex idx subs)[a]?.getD {}).contains j = true ↔
      ∃ b, (a, b) ∈ subs ∧ idx[b]? = some j := by
  unfold supIndex
  have key : ∀ (L : List (IRI × IRI)) (m : Std.HashMap IRI (Std.HashSet Nat)),
      ((L.foldl (fun m (a, b) =>
        match idx[b]? with
        | some j => m.alter a fun cur => some ((cur.getD {}).insert j)
        | none => m) m)[a]?.getD {}).contains j = true ↔
        (m[a]?.getD {}).contains j = true ∨ ∃ b, (a, b) ∈ L ∧ idx[b]? = some j := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons x L ih =>
      obtain ⟨a', b'⟩ := x
      intro m
      rw [List.foldl_cons, ih]
      have hstep : ((match idx[b']? with
          | some j => m.alter a' fun cur => some ((cur.getD {}).insert j)
          | none => m)[a]?.getD {}).contains j = true ↔
          (m[a]?.getD {}).contains j = true ∨ (a' = a ∧ idx[b']? = some j) := by
        cases hb : idx[b']? with
        | none => simp
        | some k =>
          simp only [Std.HashMap.getElem?_alter]
          by_cases ha : a' = a
          · subst ha
            simp [or_comm]
          · simp [ha]
      rw [hstep, or_assoc]
      refine or_congr_right ?_
      constructor
      · rintro (⟨rfl, h⟩ | ⟨b, h, h'⟩)
        · exact ⟨b', .head _, h⟩
        · exact ⟨b, .tail _ h, h'⟩
      · rintro ⟨b, h, h'⟩
        rcases List.mem_cons.mp h with h | h
        · cases h; exact .inl ⟨rfl, h'⟩
        · exact .inr ⟨b, h, h'⟩
  rw [key]; simp

/-- Merge the EL core (for the `safe` classes) with the exact hierarchy of the residual module
    (for the others). -/
def mergeResidual (cert : ParallelEL.ELCertState) (core : ParallelEL.CompactELHierarchy)
    (res : ClassHierarchy) (safe : Std.HashSet IRI) (NC : List IRI) (numWorkers : Nat) :
    ParallelEL.CompactELHierarchy :=
  let names := NC.toArray
  let ids := core.classIds
  let sup := supIndex (nameIndex NC) res.subsumptions
  let bot : Std.HashSet IRI := res.unsatisfiable.foldl (fun s c => s.insert c) {}
  let isSafe : Array Bool := names.map safe.contains
  ParallelEL.taxonomyOf names ids
    (fun i => if isSafe.getD i false then cert.hasSub (ids.getD i 0) 1
      else bot.contains (names.getD i thing))
    (fun i => if isSafe.getD i false then core.superClasses.getD i #[]
      else (sup[names.getD i thing]?.getD {}).toList.toArray)
    (fun i j => if isSafe.getD i false then cert.hasSub (ids.getD i 0) (ids.getD j 0)
      else (sup[names.getD i thing]?.getD {}).contains j) numWorkers

private theorem contains_foldl_insert (xs : List IRI) (s : Std.HashSet IRI) (x : IRI) :
    (xs.foldl (fun s c => s.insert c) s).contains x = true ↔ s.contains x = true ∨ x ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.mem_cons]
    simp only [Bool.or_eq_true, beq_iff_eq]
    rw [or_comm (a := y = x), or_assoc, eq_comm (a := y)]

theorem mergeResidual_correct {dm : DatatypeMap} {o oEL mSafe mRes : Ontology}
    {seed σSafe seedRes σRes : Sig} {NC : List IRI} {elAxs : List ELAxiom}
    {t : ParallelEL.InternTable} {cert : ParallelEL.ELCertState}
    {core : ParallelEL.CompactELHierarchy} {res : ClassHierarchy} {safe : Std.HashSet IRI} {nw : Nat}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o) (hvSafe : ValidBotModule o seed mSafe σSafe)
    (hmSub : ∀ ax ∈ mSafe, ax ∈ oEL) (hvRes : ValidBotModule o seedRes mRes σRes)
    (hsafe : ∀ c, safe.contains c = σSafe.hasCls c)
    (hrest : ∀ c ∈ NC, σSafe.hasCls c = false → σRes.hasCls c = true)
    (htop : ∀ c ∈ NC, c ≠ thing)
    (hnf : ELNormalForm dm oEL NC elAxs) (hx : ParallelEL.CertExact dm elAxs t cert)
    (hcore : ParallelEL.CompactOf dm elAxs t NC core)
    (hres : HierarchyCorrect dm mRes (NC.filter σRes.hasCls) res) (hcon : res.consistent = true) :
    ParallelEL.CompactCorrect dm o NC (mergeResidual cert core res safe NC nw) := by
  obtain ⟨hsatRes, hun, hsub⟩ := hres.2 hcon
  obtain ⟨_, hNC, hcoreTax⟩ := hcore.correct.2.2 hcore.consistent
  have hget : ∀ i, i < NC.length → NC.toArray.getD i thing = NC.getD i thing := fun i hi => by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hmem : ∀ i, i < NC.length → NC.getD i thing ∈ NC := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hflag : ∀ i, i < NC.length →
      (NC.toArray.map safe.contains).getD i false = σSafe.hasCls (NC.getD i thing) := fun i hi => by
    rw [← hsafe]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hidx : ∀ (j : Nat) (b : IRI), (nameIndex NC)[b]? = some j ↔
      j < NC.length ∧ NC.getD j thing = b := fun j b => by
    rw [nameIndex_spec hNC, List.getElem?_eq_some_iff, List.getD_eq_getElem?_getD]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h, by simp [h]⟩
    · rintro ⟨h, hb⟩; exact ⟨h, by simpa [h] using hb⟩
  -- Safe classes: the EL core decides them.
  have hsafeU : ∀ i, i < NC.length → σSafe.hasCls (NC.getD i thing) = true →
      (cert.hasSub (core.classIds.getD i 0) 1 = true ↔ ParallelEL.UnsatAt dm o NC i) := fun i hi hs =>
    ((hx.unsat (hcore.ids i hi)).trans (hnf.sub (hmem i hi) (.inr rfl))).trans
      (elLocal_unsat_iff hsubEL hvSafe hmSub hs).symm
  have hsafeE : ∀ i j, i < NC.length → j < NC.length → σSafe.hasCls (NC.getD i thing) = true →
      (ParallelEL.SubAt dm (elOntology elAxs) NC i j ↔ ParallelEL.SubAt dm o NC i j) :=
    fun i j hi hj hs => (hnf.sub (hmem i hi) (.inl (hmem j hj))).trans
      (elLocal_sub_iff hsubEL hvSafe hmSub hs (htop _ (hmem j hj))).symm
  -- The other classes: the residual module decides them.
  have hresU : ∀ i, i < NC.length → σSafe.hasCls (NC.getD i thing) = false →
      (NC.getD i thing ∈ res.unsatisfiable ↔ ParallelEL.UnsatAt dm o NC i) := fun i hi hs => by
    have hr := hrest _ (hmem i hi) hs
    rw [hun, ParallelEL.UnsatAt, elLocal_unsat_iff hvRes.subset hvRes (fun _ h => h) hr]
    simp only [List.mem_filter, hmem i hi, hr, and_self, true_and]
  have hresE : ∀ i, i < NC.length → σSafe.hasCls (NC.getD i thing) = false →
      ¬ ParallelEL.UnsatAt dm o NC i → ∀ j,
      ((supIndex (nameIndex NC) res.subsumptions)[NC.getD i thing]?.getD {}).contains j = true ↔
        j < NC.length ∧ ParallelEL.SubAt dm o NC i j := by
    intro i hi hs hu j
    have hr := hrest _ (hmem i hi) hs
    rw [supIndex_spec]
    constructor
    · rintro ⟨b, hb, hjb⟩
      obtain ⟨hj, rfl⟩ := (hidx j b).mp hjb
      obtain ⟨_, hbm, he⟩ := (hsub _ _).mp hb
      exact ⟨hj, ((resModule_sub_iff hvRes hr (htop _ (hmem j hj))).2.1
        (List.mem_filter.mp hbm).2).mpr he⟩
    · rintro ⟨hj, he⟩
      refine ⟨_, (hsub _ _).mpr ?_, (hidx j _).mpr ⟨hj, rfl⟩⟩
      obtain ⟨h1, h2, h3⟩ := resModule_sub_iff hvRes (dm := dm) hr (htop _ (hmem j hj))
      cases hbr : σRes.hasCls (NC.getD j thing) with
      | true => exact ⟨List.mem_filter.mpr ⟨hmem i hi, hr⟩, List.mem_filter.mpr ⟨hmem j hj, hbr⟩,
          (h2 hbr).mp he⟩
      | false => exact absurd (h1.mpr ((h3 hbr).mp he)) hu
  unfold mergeResidual
  dsimp only
  refine ParallelEL.taxonomyOf_correct (hvRes.sat_iff.mpr hsatRes) hNC ?_ ?_ ?_ ?_
  · intro i hi
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true => simpa using hsafeU i hi hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [contains_foldl_insert, ← hresU i hi hs]; simp
  · intro i hi hu j
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true =>
      simp only [↓reduceIte]
      rw [hcoreTax.sup i hi j]
      have hu' : ¬ ParallelEL.UnsatAt dm (elOntology elAxs) NC i := fun h =>
        hu ((hsafeU i hi hs).mp ((hx.unsat (hcore.ids i hi)).mpr h))
      simp only [hu', not_false_eq_true, true_and]
      exact and_congr_right fun hj => hsafeE i j hi hj hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.HashSet.mem_toList]
      exact hresE i hi hs hu j
  · intro i hi hu
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true => exact hcoreTax.supNodup i
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Std.HashSet.distinct_toList.imp fun h => by simpa using h
  · intro i j hi hj hu
    rw [hflag i hi, hget i hi]
    cases hs : σSafe.hasCls (NC.getD i thing) with
    | true =>
      simp only [↓reduceIte]
      have hb : cert.hasSub (core.classIds.getD i 0) 1 = false :=
        Bool.eq_false_iff.mpr fun h => hu ((hsafeU i hi hs).mp h)
      exact (hx.sub (hcore.ids i hi) (hcore.ids j hj) hb).trans (hsafeE i j hi hj hs)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hresE i hi hs hu j]
      simp [hj]

/-- The ⊥-module of `oEL` for `cls`, by its signature, with the axioms of `oNonEL` that are not
    ⊥-local for it. With none left it is a module of `oEL ++ oNonEL`. -/
def localModule (idx : LocalityIndex) (oEL oNonEL : Ontology) (cls : List IRI) :
    ModuleSig × Ontology :=
  let fs := ModuleSig.ofSig (extractBotModuleWithIndex idx oEL { cls := cls, obj := [], data := [] }).2
  (fs, oNonEL.filter (!isBotLocalAxiomFast fs ·))

private theorem localModule_valid {idx : LocalityIndex} {oEL oNonEL : Ontology} {cls : List IRI}
    (h : (localModule idx oEL oNonEL cls).2.isEmpty = true) :
    ∃ seed mSafe σSafe, ValidBotModule (oEL ++ oNonEL) seed mSafe σSafe ∧
      (∀ ax ∈ mSafe, ax ∈ oEL) ∧
      ∀ c, (localModule idx oEL oNonEL cls).1.cls.contains c = σSafe.hasCls c := by
  have hv := extractBotModuleWithIndex_valid idx oEL { cls := cls, obj := [], data := [] }
  refine ⟨_, _, _, validBotModule_of_el_split (fun a ha => List.mem_append.mp ha)
    (fun a ha => List.mem_append_left _ ha) hv fun a ha => ?_, hv.subset,
    ModuleSig.ofSig_cls_contains _⟩
  have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp h) a ha
  simp only [Bool.not_eq_true', Bool.not_eq_false] at this
  rw [isBotLocalAxiomFast_eq] at this
  exact isBotLocalAxiom_antitone (ModuleSig.subset_ofSig _) this

/-- A module that is local for `oNonEL`, if the heuristic finds one covering half of the classes:
    first the classes that cannot reach `oNonEL`, then one retry without those of the violations. -/
def findLocalModule (oEL oNonEL : Ontology) (namedClasses : List IRI) : Option ModuleSig :=
  -- Run the cheap ⊥-locality split check BEFORE ParallelEL so non-splittable ontologies abort fast.
  let badCls := Observability.timed "el_mod.bad_cls"
    (fun _ => computeBadClasses oEL oNonEL)
    (fun s => [("bad", .nat s.size)])
  let safeCls := namedClasses.filter (!badCls.contains ·)
  if safeCls.length * 2 < namedClasses.length then none
  else
    let idxEL := Observability.timed "el_mod.idx_el" (fun _ => LocalityIndex.build oEL) (fun _ => [])
    let first := Observability.timed "el_mod.mod_safe"
      (fun _ => localModule idxEL oEL oNonEL safeCls)
      (fun r => [("mod_cls", .nat r.1.cls.size), ("viol", .nat r.2.length)])
    if first.2.isEmpty then some first.1
    else if first.2.length > 16 then none
    else
      let extraBad := first.2.foldl (init := badCls) fun acc ax =>
        (axiomSig ax).cls.foldl (fun s c => s.insert c) acc
      let safeCls1 := namedClasses.filter (!extraBad.contains ·)
      if safeCls1.length * 2 < namedClasses.length then none
      else
        let second := localModule idxEL oEL oNonEL safeCls1
        if second.2.isEmpty then some second.1 else none

private theorem findLocalModule_valid {oEL oNonEL : Ontology} {NC : List IRI} {fs : ModuleSig}
    (h : findLocalModule oEL oNonEL NC = some fs) :
    ∃ seed mSafe σSafe, ValidBotModule (oEL ++ oNonEL) seed mSafe σSafe ∧
      (∀ ax ∈ mSafe, ax ∈ oEL) ∧ ∀ c, fs.cls.contains c = σSafe.hasCls c := by
  unfold findLocalModule at h
  dsimp only [Observability.timed_eq] at h
  split at h; · cases h
  split at h
  · rename_i hv; cases h; exact localModule_valid hv
  · split at h; · cases h
    split at h; · cases h
    split at h
    · rename_i hv; cases h; exact localModule_valid hv
    · cases h

/-- Certified EL-Core ⊥-Locality Modular classifier returning `CompactELHierarchy`.
    `classifyRes` is any certified exact classifier (e.g. `classifyOntologyFastWithModelRuntime`). -/
def classifyELCoreModularCompact (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat := 8)
    (classifyRes : Ontology → List IRI → Option ClassHierarchy) :
    Option ParallelEL.CompactELHierarchy :=
  if namedClasses.length < 25000 || o.length < 50000 then none
  else
    let (oEL, oNonEL0) := o.partition isELAxiomCandidate
    if oEL.length < 40000 || oNonEL0.isEmpty || oNonEL0.length * 4 > oEL.length then none
    else splitClassify oEL oNonEL0 namedClasses numWorkers classifyRes
where
  /-- The classifier on a given split, without the size limits that decide when it pays off. -/
  splitClassify (oEL oNonEL0 : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
      (classifyRes : Ontology → List IRI → Option ClassHierarchy) :
      Option ParallelEL.CompactELHierarchy :=
    let oNonEL := Observability.timed "el_mod.erase_obj"
      (fun _ => erasePositiveObjProps oEL oNonEL0)
      (fun r => [("before", .nat oNonEL0.length), ("after", .nat r.length)])
    let core := fun (_ : Unit) =>
      match Observability.timed "el_mod.normalize_el"
          (fun _ => normalizeEL oEL namedClasses)
          (fun r => [("axioms", .nat (match r with | some xs => xs.length | none => 0))]) with
      | none => none
      | some elAxs => Observability.timed "el_mod.parallel_el"
          (fun _ => ParallelEL.classifyParallelELCore elAxs namedClasses numWorkers)
          (fun r => [("answered", .bool r.isSome)])
    -- All non-EL axioms were certified positive-monotone erasable: pure ParallelEL on oEL is exact!
    if oNonEL.isEmpty then (core ()).map fun (_, _, h) => h
    else
      match findLocalModule oEL oNonEL namedClasses with
      | none => none
      | some fsSafe =>
        let resCls := namedClasses.filter (!fsSafe.cls.contains ·)
        if resCls.isEmpty then (core ()).map fun (_, _, h) => h
        else
          let (mRes, σRes) := Observability.timed "el_mod.mod_res"
            (fun _ => extractBotModuleFast (oEL ++ oNonEL) { cls := resCls, obj := [], data := [] })
            (fun r => [("res_cls", .nat resCls.length), ("res_axs", .nat r.1.length)])
          if mRes.length * 4 ≥ (oEL.length + oNonEL0.length) * 3 then none
          else
            match core () with
            | none => none
            | some (_, cert, elCompact) =>
              if !elCompact.consistent then some elCompact
              else
                let fsRes := ModuleSig.ofSig σRes
                match Observability.timed "el_mod.classify_res"
                    (fun _ => classifyRes mRes (namedClasses.filter (fsRes.cls.contains ·)))
                    (fun r => [("answered", .bool r.isSome)]) with
                | none => none
                | some resHier =>
                  if !resHier.consistent then
                    some (.inconsistent namedClasses.toArray elCompact.classIds)
                  else
                    some (mergeResidual cert elCompact resHier fsSafe.cls namedClasses numWorkers)

theorem splitClassify_correct {dm : DatatypeMap} {o oEL oNonEL0 : Ontology} {NC : List IRI}
    {nw : Nat} {classifyRes : Ontology → List IRI → Option ClassHierarchy}
    {h : ParallelEL.CompactELHierarchy} (ho : ∀ a, a ∈ o ↔ a ∈ oEL ∨ a ∈ oNonEL0)
    (htop : ∀ c ∈ NC, c ≠ thing)
    (hres : ∀ m out r, classifyRes m out = some r → HierarchyCorrect dm m out r)
    (hcls : classifyELCoreModularCompact.splitClassify oEL oNonEL0 NC nw classifyRes = some h) :
    ParallelEL.CompactCorrect dm o NC h := by
  unfold classifyELCoreModularCompact.splitClassify at hcls
  dsimp only [Observability.timed_eq] at hcls
  obtain ⟨hes, hee⟩ := erasePositiveObjProps_exact (dm := dm) ho
  generalize erasePositiveObjProps oEL oNonEL0 = oNonEL at hcls hes hee
  suffices hk : ParallelEL.CompactCorrect dm (oEL ++ oNonEL) NC h from
    hk.transfer hes.symm fun a _ b _ => (hee a b).symm
  have hELsub : ∀ ax ∈ oEL, ax ∈ oEL ++ oNonEL := fun _ h => List.mem_append_left _ h
  have hcore : ∀ t cert c, (match normalizeEL oEL NC with
      | none => none
      | some elAxs => ParallelEL.classifyParallelELCore elAxs NC nw) = some (t, cert, c) →
      ParallelEL.CompactCorrect dm oEL NC c ∧ (c.consistent = true → ∃ elAxs,
        ELNormalForm dm oEL NC elAxs ∧ ParallelEL.CertExact dm elAxs t cert ∧
          ParallelEL.CompactOf dm elAxs t NC c) := by
    intro t cert c hc
    split at hc; · cases hc
    rename_i elAxs hn
    have hnf := normalizeEL_normalForm (d := dm) hn
    obtain ⟨h1, h2⟩ := ParallelEL.classifyParallelELCore_correct (dm := dm) hc
    exact ⟨h1.transfer hnf.sat fun a ha b hb => hnf.sub ha hb, fun hh => ⟨elAxs, hnf, h2 hh⟩⟩
  split at hcls
  · rename_i hemp
    obtain ⟨⟨t, cert, c⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hcls
    rw [List.isEmpty_iff.mp hemp, List.append_nil]
    exact (hcore t cert c hc).1
  split at hcls; · cases hcls
  rename_i fsSafe hfs
  obtain ⟨seed, mSafe, σSafe, hvS, hmS, hsafe⟩ := findLocalModule_valid hfs
  have hincon : ¬ Satisfiable dm oEL → ¬ Satisfiable dm (oEL ++ oNonEL) := fun hn ⟨i, s, hs⟩ =>
    hn ⟨i, s, fun a ha => hs a (hELsub a ha)⟩
  split at hcls
  · rename_i hemp
    obtain ⟨⟨t, cert, c⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hcls
    have hall : ∀ a ∈ NC, σSafe.hasCls a = true := fun a ha => by
      have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp hemp) a ha
      rw [← hsafe]; simpa using this
    refine (hcore t cert c hc).1.transfer ⟨fun ⟨i, s, hs⟩ => hvS.sat_iff.mpr
      ⟨i, s, fun a ha => hs a (hmS a ha)⟩, fun ⟨i, s, hs⟩ => ⟨i, s, fun a ha => hs a (hELsub a ha)⟩⟩
      fun a ha b hb => ?_
    rcases hb with hb | rfl
    · exact (elLocal_sub_iff hELsub hvS hmS (hall a ha) (htop b hb)).symm
    · exact (elLocal_unsat_iff hELsub hvS hmS (hall a ha)).symm
  have hvR := extractBotModuleFast_valid (oEL ++ oNonEL)
    { cls := NC.filter (!fsSafe.cls.contains ·), obj := [], data := [] }
  generalize extractBotModuleFast (oEL ++ oNonEL)
    { cls := NC.filter (!fsSafe.cls.contains ·), obj := [], data := [] } = r at hcls hvR
  obtain ⟨mRes, σRes⟩ := r
  dsimp only at hcls hvR
  split at hcls; · cases hcls
  split at hcls; · cases hcls
  rename_i t cert c hc
  obtain ⟨hcc, hcx⟩ := hcore t cert c hc
  split at hcls
  · rename_i hi
    simp only [Bool.not_eq_true'] at hi
    cases hcls
    exact ⟨hcc.1, fun _ => ⟨hincon (hcc.2.1 hi).1, (hcc.2.1 hi).2⟩, fun h => by rw [hi] at h; cases h⟩
  rename_i hi
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hi
  obtain ⟨elAxs, hnf, hx, hco⟩ := hcx hi
  split at hcls; · cases hcls
  rename_i res hr
  have hr := hres _ _ _ hr
  split at hcls
  · rename_i hri
    simp only [Bool.not_eq_true'] at hri
    cases hcls
    exact .inconsistent fun hs => hr.1 hri (hvR.sat_iff.mp hs)
  · rename_i hri
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hri
    cases hcls
    have hfilter : NC.filter ((ModuleSig.ofSig σRes).cls.contains ·) = NC.filter σRes.hasCls :=
      List.filter_congr fun c _ => ModuleSig.ofSig_cls_contains σRes c
    rw [hfilter] at hr
    refine mergeResidual_correct hELsub hvS hmS hvR hsafe (fun c hc hs => ?_) htop hnf hx hco hr hri
    refine hvR.seedSub.1 c (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hc, ?_⟩))
    rw [hsafe, hs]; rfl

/-- **`classifyELCoreModularCompact` is sound and complete** when `classifyRes` is. -/
theorem classifyELCoreModularCompact_correct {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {nw : Nat} {classifyRes : Ontology → List IRI → Option ClassHierarchy}
    {h : ParallelEL.CompactELHierarchy} (htop : ∀ c ∈ NC, c ≠ thing)
    (hres : ∀ m out r, classifyRes m out = some r → HierarchyCorrect dm m out r)
    (hcls : classifyELCoreModularCompact o NC nw classifyRes = some h) :
    ParallelEL.CompactCorrect dm o NC h := by
  unfold classifyELCoreModularCompact at hcls
  split at hcls; · cases hcls
  rw [List.partition_eq_filter_filter] at hcls
  dsimp only at hcls
  split at hcls; · cases hcls
  refine splitClassify_correct (fun a => ?_) htop hres hcls
  simp only [List.mem_filter, Function.comp_apply, Bool.not_eq_true']
  cases isELAxiomCandidate a <;> simp

end Sabrina.OWL2.ELCoreModular
