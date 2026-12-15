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
    via `univObjProp_erasure_exact`, then certified by `oKeep.all (objPropMonotoneAxiom S)`. -/
private def erasePositiveObjProps (oEL oNonEL : Ontology) : Ontology := Id.run do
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
  if cand.isEmpty then return oNonEL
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
    if S.isEmpty then return oNonEL
  let oNonEL' := oNonEL.filter (!isUnivSatisfiedAxiom S ·)
  if oNonEL'.length == oNonEL.length then return oNonEL
  -- Certify soundness: every kept axiom must satisfy objPropMonotoneAxiom S
  if oEL.all (objPropMonotoneAxiom S) && oNonEL'.all (objPropMonotoneAxiom S) then
    return oNonEL'
  else
    return oNonEL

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
  else
    let oNonEL := Observability.timed "el_mod.erase_obj"
      (fun _ => erasePositiveObjProps oEL oNonEL0)
      (fun r => [("before", .nat oNonEL0.length), ("after", .nat r.length)])
    if oNonEL.isEmpty then
      -- All non-EL axioms were certified positive-monotone erasable: pure ParallelEL on oEL is exact!
      match Observability.timed "el_mod.normalize_el"
          (fun _ => normalizeEL oEL namedClasses)
          (fun r => [("axioms", .nat (match r with | some xs => xs.length | none => 0))]) with
      | none => none
      | some elAxs =>
        match Observability.timed "el_mod.parallel_el"
            (fun _ => ParallelEL.classifyParallelELCore elAxs namedClasses numWorkers)
            (fun r => [("answered", .bool r.isSome)]) with
        | none => none
        | some (_, _, elCompact) => some elCompact
    else
    -- Run the cheap ⊥-locality split check BEFORE ParallelEL so non-splittable ontologies abort fast.
    let badCls := Observability.timed "el_mod.bad_cls"
      (fun _ => computeBadClasses oEL oNonEL)
      (fun s => [("bad", .nat s.size)])
    let safeCls := namedClasses.filter (!badCls.contains ·)
    if safeCls.length * 2 < namedClasses.length then none
    else
      let idxEL := Observability.timed "el_mod.idx_el"
        (fun _ => LocalityIndex.build oEL)
        (fun _ => [])
      let (_mSafe0, σSafe0) := Observability.timed "el_mod.mod_safe"
        (fun _ => extractBotModuleWithIndex idxEL oEL { cls := safeCls, obj := [], data := [] })
        (fun r => [("mod_axs", .nat r.1.length), ("mod_cls", .nat r.2.cls.length)])
      let fsSafe0 := ModuleSig.ofSig σSafe0
      let viol0 := oNonEL.filter (!isBotLocalAxiomFast fsSafe0 ·)
      let (fsSafe, viol) :=
        if viol0.isEmpty || viol0.length > 16 then (fsSafe0, viol0)
        else
          -- 1-round shrink: remove classes of the few violating non-EL axioms from safeCls and retry.
          let extraBad := viol0.foldl (init := badCls) fun acc ax =>
            (axiomSig ax).cls.foldl (fun s c => s.insert c) acc
          let safeCls1 := namedClasses.filter (!extraBad.contains ·)
          if safeCls1.length * 2 < namedClasses.length then (fsSafe0, viol0)
          else
            let (_, σSafe1) := extractBotModuleWithIndex idxEL oEL { cls := safeCls1, obj := [], data := [] }
            let fs1 := ModuleSig.ofSig σSafe1
            (fs1, oNonEL.filter (!isBotLocalAxiomFast fs1 ·))
      if !viol.isEmpty then
        Observability.emit "el_mod.nonlocal" (fun _ => [("viol", .nat viol.length), ("non_el", .nat oNonEL.length)]) fun _ => none
      else
        let oKeep := if oNonEL.length == oNonEL0.length then o else oEL ++ oNonEL
        let resCls := namedClasses.filter (!fsSafe.cls.contains ·)
        let (mRes, σRes) := if resCls.isEmpty then ([], Sig.empty)
          else Observability.timed "el_mod.mod_res"
            (fun _ => extractBotModuleFast oKeep { cls := resCls, obj := [], data := [] })
            (fun r => [("res_cls", .nat resCls.length), ("res_axs", .nat r.1.length)])
        if !resCls.isEmpty && mRes.length * 4 ≥ o.length * 3 then none
        else
          match Observability.timed "el_mod.normalize_el"
              (fun _ => normalizeEL oEL namedClasses)
              (fun r => [("axioms", .nat (match r with | some xs => xs.length | none => 0))]) with
          | none => none
          | some elAxs =>
            -- Certify EL core via ParallelEL
            match Observability.timed "el_mod.parallel_el"
                (fun _ => ParallelEL.classifyParallelELCore elAxs namedClasses numWorkers)
                (fun r => [("answered", .bool r.isSome)]) with
            | none => none
            | some (_, cert, elCompact) =>
              if !elCompact.consistent || resCls.isEmpty then
                some elCompact
              else
                let fsRes := ModuleSig.ofSig σRes
                let resOutCls := namedClasses.filter (fsRes.cls.contains ·)
                match Observability.timed "el_mod.classify_res"
                    (fun _ => classifyRes mRes resOutCls)
                    (fun r => [("answered", .bool r.isSome)]) with
                | none => none
                | some resHier =>
                  if !resHier.consistent then
                    let clsArr := elCompact.classes
                    let unsat := Array.ofFn (n := clsArr.size) fun i => i.val
                    some {
                      consistent := false
                      classes := clsArr
                      classIds := elCompact.classIds
                      unsatisfiable := unsat
                      superClasses := #[]
                      equivalences := #[]
                      directParents := #[]
                    }
                  else
                    -- Merge elCompact (for a ∈ fsSafe.cls) and resHier (for a ∈ resCls)
                    let clsArr := elCompact.classes
                    let n := clsArr.size
                    let nameToIdx : Std.HashMap IRI Nat := Id.run do
                      let mut mp : Std.HashMap IRI Nat := {}
                      for i in [0:n] do
                        let c := clsArr[i]!
                        if !mp.contains c then mp := mp.insert c i
                      return mp
                    let resUnsat : Std.HashSet IRI :=
                      resHier.unsatisfiable.foldl (fun s c => s.insert c) {}
                    let resSupMap : Std.HashMap IRI (Array Nat) := Id.run do
                      let mut mp : Std.HashMap IRI (Array Nat) := {}
                      for (a, b) in resHier.subsumptions do
                        if let some bi := nameToIdx[b]? then
                          mp := mp.alter a fun cur =>
                            let arr := cur.getD #[]
                            some (if arr.contains bi then arr else arr.push bi)
                      return mp
                    let resSupSet : Std.HashSet (Nat × Nat) := Id.run do
                      let mut s : Std.HashSet (Nat × Nat) := {}
                      for (a, b) in resHier.subsumptions do
                        if let (some ai, some bi) := (nameToIdx[a]?, nameToIdx[b]?) then
                          s := s.insert (ai, bi)
                      return s
                    let isSafe : Array Bool := clsArr.map (fsSafe.cls.contains ·)
                    let isUnsat : Array Bool := Array.ofFn (n := n) fun i =>
                      if isSafe[i]! then cert.hasSub (elCompact.classIds[i]!) 1
                      else resUnsat.contains clsArr[i]!
                    let unsat : Array Nat := Id.run do
                      let mut out : Array Nat := #[]
                      for i in [0:n] do
                        if isUnsat[i]! then out := out.push i
                      return out
                    let superClasses : Array (Array Nat) := Array.ofFn (n := n) fun i =>
                      if isUnsat[i]! then #[]
                      else if isSafe[i]! then elCompact.superClasses[i]!
                      else resSupMap.getD clsArr[i]! #[]
                    let hasSubIdx (i j : Nat) : Bool :=
                      if isSafe[i]! then
                        cert.hasSub (elCompact.classIds[i]!) (elCompact.classIds[j]!)
                      else
                        resSupSet.contains (i, j)
                    let directParents : Array (Array Nat) := Array.ofFn (n := n) fun i =>
                      if isUnsat[i]! then #[]
                      else if isSafe[i]! then
                        -- All superclasses of a safe class are in σSafe, so EL directParents are exact!
                        elCompact.directParents[i]!
                      else
                        let sups := superClasses[i]!
                        let strictSups := sups.filter fun p => !hasSubIdx p i
                        strictSups.filter fun p =>
                          !strictSups.any fun mid => hasSubIdx mid p && !hasSubIdx p mid
                    let equivalences : Array (Array Nat) := Id.run do
                      let mut seen := Array.replicate n false
                      let mut groups : Array (Array Nat) := #[]
                      for i in [0:n] do
                        if !seen[i]! && !isUnsat[i]! then
                          let grp := (superClasses[i]!).filter fun j => hasSubIdx j i
                          for j in grp do seen := seen.set! j true
                          if !grp.isEmpty then groups := groups.push grp
                      return groups
                    some {
                      consistent := true
                      classes := clsArr
                      classIds := elCompact.classIds
                      unsatisfiable := unsat
                      superClasses
                      equivalences
                      directParents
                    }

end Sabrina.OWL2.ELCoreModular
