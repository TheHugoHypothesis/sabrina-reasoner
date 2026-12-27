import Sabrina.Procedures.Classification.CustomDatatypeSandwich
import Proofs.Semantics.SROIQD.Semantics
import Proofs.Semantics.Data.Datatypes

/-! Proofs about `Sabrina.Procedures.Classification.CustomDatatypeSandwich`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

private theorem weakenDR_mono {dm : DatatypeMap} (i : Interpretation dm) (y : i.Data) :
    ∀ (dr : DataRange) (pos : Bool),
      (if pos then dataHolds i y dr → dataHolds i y (weakenDR true dr)
       else dataHolds i y (weakenDR false dr) → dataHolds i y dr)
  | .datatype t, pos => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR]
    · split
      · intro h; exact absurd (i.literalDatatypeExt y) h
      · exact id
    · split
      · intro _; exact i.literalDatatypeExt y
      · exact id
  | .complement r, pos => by
    have ih := weakenDR_mono i y r (!pos)
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, weakenDR, dataHolds] at ih ⊢
    · exact mt ih
    · exact mt ih
  | .intersection a b, pos => by
    have iha := weakenDR_mono i y a pos
    have ihb := weakenDR_mono i y b pos
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR, dataHolds] at iha ihb ⊢
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
  | .union a b, pos => by
    have iha := weakenDR_mono i y a pos
    have ihb := weakenDR_mono i y b pos
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR, dataHolds] at iha ihb ⊢
    · exact Or.imp iha ihb
    · exact Or.imp iha ihb
  | .oneOf ls, pos => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR]
    · split
      · intro h; exact absurd (i.literalDatatypeExt y) h
      · exact id
    · split
      · intro _; exact i.literalDatatypeExt y
      · exact id
  | .restriction t fs, pos => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR]
    · split
      · intro h; exact absurd (i.literalDatatypeExt y) h
      · exact id
    · split
      · intro _; exact i.literalDatatypeExt y
      · exact id

private theorem atLeast_mono {α : Type} {n : Nat} {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : AtLeast n P → AtLeast n Q
  | ⟨xs, hlen, hnd, hall⟩ => ⟨xs, hlen, hnd, fun x hx => h x (hall x hx)⟩

private theorem weakenConcept_mono {dm : DatatypeMap} (i : Interpretation dm) :
    ∀ (c : Concept) (pos : Bool) (x : i.Object),
      (if pos then holds i x c → holds i x (weakenConcept true c)
       else holds i x (weakenConcept false c) → holds i x c)
  | .top, pos, _ | .bottom, pos, _ | .lit _ _, pos, _ | .nom _ _, pos, _ | .self _ _, pos, _ => by
    cases pos <;> exact id
  | .conj a b, pos, x => by
    have iha := weakenConcept_mono i a pos x
    have ihb := weakenConcept_mono i b pos x
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds] at iha ihb ⊢
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
  | .disj a b, pos, x => by
    have iha := weakenConcept_mono i a pos x
    have ihb := weakenConcept_mono i b pos x
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds] at iha ihb ⊢
    · exact Or.imp iha ihb
    · exact Or.imp iha ihb
  | .some r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · rintro ⟨y, hr, hc⟩
      exact ⟨y, hr, by simpa using weakenConcept_mono i c false y hc⟩
    · rintro ⟨y, hr, hc⟩
      exact ⟨y, hr, by simpa using weakenConcept_mono i c true y hc⟩
  | .all r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · intro hall y hr
      exact by simpa using weakenConcept_mono i c false y (hall y hr)
    · intro hall y hr
      exact by simpa using weakenConcept_mono i c true y (hall y hr)
  | .min n r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · exact atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c false y hc⟩
    · exact atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c true y hc⟩
  | .max n r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, weakenConcept, holds]
    · exact mt (atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c true y hc⟩)
    · exact mt (atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c false y hc⟩)
  | .dataSome r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · rintro ⟨y, hr, hd⟩
      exact ⟨y, hr, by simpa using weakenDR_mono i y d false hd⟩
    · rintro ⟨y, hr, hd⟩
      exact ⟨y, hr, by simpa using weakenDR_mono i y d true hd⟩
  | .dataAll r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · intro hall y hr
      exact by simpa using weakenDR_mono i y d false (hall y hr)
    · intro hall y hr
      exact by simpa using weakenDR_mono i y d true (hall y hr)
  | .dataMin n r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · exact atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d false hd⟩
    · exact atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d true hd⟩
  | .dataMax n r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, weakenConcept, holds]
    · exact mt (atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d true hd⟩)
    · exact mt (atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d false hd⟩)
  | .dataValue r l true, pos, x => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenConcept]
    · split
      · intro h; cases h
      · exact id
    · split
      · intro h; exact ⟨i.literalValue l, h, i.literalDatatypeExt _⟩
      · exact id
  | .dataValue r l false, pos, x => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenConcept]
    · split
      · intro hall hval
        exact hall (i.literalValue l) hval (i.literalDatatypeExt _)
      · exact id
    · split
      · intro _; trivial
      · exact id

theorem weakenCustomData_models {dm : DatatypeMap} {i : Interpretation dm} {p : Problem}
    (hm : p.Models i) : (weakenCustomData p).Models i where
  tbox := by
    intro q hq x hsub
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    have h1 : holds i x q₀.sub := by simpa using weakenConcept_mono i q₀.sub false x hsub
    have h2 : holds i x q₀.sup := hm.tbox q₀ hq₀ x h1
    simpa using weakenConcept_mono i q₀.sup true x h2
  rules := hm.rules
  chains := hm.chains
  reflexive := hm.reflexive
  irreflexive := hm.irreflexive
  asymmetric := hm.asymmetric
  disjoint := hm.disjoint
  subData := hm.subData
  disjointData := hm.disjointData
  funcData := hm.funcData
  dataRanges := by
    intro rd hrd x y hxy
    obtain ⟨⟨dp, d⟩, hrd₀, rfl⟩ := List.mem_map.mp hrd
    have h1 : dataHolds i y d := hm.dataRanges (dp, d) hrd₀ x y hxy
    simpa using weakenDR_mono i y d true h1
  keys := by
    intro k hk x y hx hy hnx hny hobj hdat
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
    have hx' : holds i x k₀.cls := by simpa using weakenConcept_mono i k₀.cls false x hx
    have hy' : holds i y k₀.cls := by simpa using weakenConcept_mono i k₀.cls false y hy
    exact hm.keys k₀ hk₀ x y hx' hy' hnx hny hobj hdat
  classAssertions := by
    intro ac hac
    rcases List.mem_append.mp hac with h1 | h2
    · obtain ⟨⟨a, c⟩, hac₀, rfl⟩ := List.mem_map.mp h1
      simpa using weakenConcept_mono i c true (i.individuals a) (hm.classAssertions (a, c) hac₀)
    · obtain ⟨⟨dp, a, l⟩, hmem, rfl⟩ := List.mem_map.mp h2
      have hda := (List.mem_filter.mp hmem).1
      exact ⟨i.literalValue l, hm.dataAssertions (dp, a, l) hda, i.literalDatatypeExt _⟩
  objAssertions := hm.objAssertions
  negObjAssertions := hm.negObjAssertions
  sameInds := hm.sameInds
  diffInds := hm.diffInds
  dataAssertions := fun ral h => hm.dataAssertions ral (List.mem_filter.mp h).1
  negDataAssertions := fun ral h => hm.negDataAssertions ral (List.mem_filter.mp h).1

private theorem dataHolds_strengthenInterpWith (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l) (g : IRI → DataRange)
    (i' : Interpretation datatypeMap) (y : i'.Data) :
    ∀ (dr : DataRange), drNoCustomRestr dr = true →
      (dataHolds (strengthenInterpWith f hf g i') y dr ↔ dataHolds i' y (strengthenDRWith f g dr))
  | .datatype t, _ => by
    simp only [dataHolds, strengthenInterpWith, strengthenDRWith]
    cases h : isCustomDT t with
    | true => simp only [↓reduceIte, dataHolds, i'.literalDatatypeExt y]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, dataHolds]
  | .complement r, h => not_congr (dataHolds_strengthenInterpWith f hf g i' y r h)
  | .intersection a b, h => by
    simp only [drNoCustomRestr, Bool.and_eq_true] at h
    exact and_congr (dataHolds_strengthenInterpWith f hf g i' y a h.1)
      (dataHolds_strengthenInterpWith f hf g i' y b h.2)
  | .union a b, h => by
    simp only [drNoCustomRestr, Bool.and_eq_true] at h
    exact or_congr (dataHolds_strengthenInterpWith f hf g i' y a h.1)
      (dataHolds_strengthenInterpWith f hf g i' y b h.2)
  | .oneOf ls, _ => by
    simp only [dataHolds, strengthenInterpWith, strengthenDRWith, List.mem_map]
    constructor
    · rintro ⟨l, hl, hEq⟩; exact ⟨f l, ⟨l, hl, rfl⟩, hEq⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, hEq⟩; exact ⟨l, hl, hEq⟩
  | .restriction t fs, h => by
    simp only [drNoCustomRestr, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [dataHolds, strengthenInterpWith, strengthenDRWith, h.1, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem holds_strengthenInterpWith (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l) (g : IRI → DataRange)
    (i' : Interpretation datatypeMap) :
    ∀ (c : Concept), conceptNoCustomRestr c = true → ∀ x,
      holds (strengthenInterpWith f hf g i') x c ↔ holds i' x (strengthenConceptWith f g c)
  | .top, _, _ | .bottom, _, _ => Iff.rfl
  | .lit _ b, _, _ | .nom _ b, _, _ | .self _ b, _, _ => by cases b <;> rfl
  | .conj a b, h, x => by
    simp only [conceptNoCustomRestr, Bool.and_eq_true] at h
    exact and_congr (holds_strengthenInterpWith f hf g i' a h.1 x)
      (holds_strengthenInterpWith f hf g i' b h.2 x)
  | .disj a b, h, x => by
    simp only [conceptNoCustomRestr, Bool.and_eq_true] at h
    exact or_congr (holds_strengthenInterpWith f hf g i' a h.1 x)
      (holds_strengthenInterpWith f hf g i' b h.2 x)
  | .some r c, h, x =>
    exists_congr fun y => and_congr Iff.rfl (holds_strengthenInterpWith f hf g i' c h y)
  | .all r c, h, x =>
    forall_congr' fun y => imp_congr Iff.rfl (holds_strengthenInterpWith f hf g i' c h y)
  | .min n r c, h, x => by
    have hp : (fun y => holdsOriented (strengthenInterpWith f hf g i') r x y ∧
        holds (strengthenInterpWith f hf g i') y c) =
        (fun y => holdsOriented i' r x y ∧ holds i' y (strengthenConceptWith f g c)) := by
      funext y; exact propext (and_congr Iff.rfl (holds_strengthenInterpWith f hf g i' c h y))
    change AtLeast n (fun y => holdsOriented (strengthenInterpWith f hf g i') r x y ∧
      holds (strengthenInterpWith f hf g i') y c) ↔ _
    rw [hp]; rfl
  | .max n r c, h, x => by
    have hp : (fun y => holdsOriented (strengthenInterpWith f hf g i') r x y ∧
        holds (strengthenInterpWith f hf g i') y c) =
        (fun y => holdsOriented i' r x y ∧ holds i' y (strengthenConceptWith f g c)) := by
      funext y; exact propext (and_congr Iff.rfl (holds_strengthenInterpWith f hf g i' c h y))
    change ¬ AtLeast (n + 1) (fun y => holdsOriented (strengthenInterpWith f hf g i') r x y ∧
      holds (strengthenInterpWith f hf g i') y c) ↔ _
    rw [hp]; rfl
  | .dataSome r d, h, x =>
    exists_congr fun y => and_congr Iff.rfl (dataHolds_strengthenInterpWith f hf g i' y d h)
  | .dataAll r d, h, x =>
    forall_congr' fun y => imp_congr Iff.rfl (dataHolds_strengthenInterpWith f hf g i' y d h)
  | .dataMin n r d, h, x => by
    have hp : (fun y => (strengthenInterpWith f hf g i').dataProperties r x y ∧
        dataHolds (strengthenInterpWith f hf g i') y d) =
        (fun y => i'.dataProperties r x y ∧ dataHolds i' y (strengthenDRWith f g d)) := by
      funext y; exact propext (and_congr Iff.rfl (dataHolds_strengthenInterpWith f hf g i' y d h))
    change AtLeast n (fun y => (strengthenInterpWith f hf g i').dataProperties r x y ∧
      dataHolds (strengthenInterpWith f hf g i') y d) ↔ _
    rw [hp]; rfl
  | .dataMax n r d, h, x => by
    have hp : (fun y => (strengthenInterpWith f hf g i').dataProperties r x y ∧
        dataHolds (strengthenInterpWith f hf g i') y d) =
        (fun y => i'.dataProperties r x y ∧ dataHolds i' y (strengthenDRWith f g d)) := by
      funext y; exact propext (and_congr Iff.rfl (dataHolds_strengthenInterpWith f hf g i' y d h))
    change ¬ AtLeast (n + 1) (fun y => (strengthenInterpWith f hf g i').dataProperties r x y ∧
      dataHolds (strengthenInterpWith f hf g i') y d) ↔ _
    rw [hp]; rfl
  | .dataValue r l b, _, x => by cases b <;> rfl

private theorem objPath_strengthenInterpWith (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l) (g : IRI → DataRange)
    (i' : Interpretation datatypeMap)
    (rs : List Sabrina.ALC.OrientedRole) (x y : i'.Object) :
    objPath (strengthenInterpWith f hf g i') rs x y ↔ objPath i' rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    exact exists_congr fun z => and_congr (by cases r.2 <;> rfl) (ih z)

theorem strengthenCustomDataWith_models (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l) (g : IRI → DataRange)
    {i' : Interpretation datatypeMap} {p : Problem}
    (hcust : problemHasCustomData p = true)
    (hm : (strengthenCustomDataWith f g p).Models i') : p.Models (strengthenInterpWith f hf g i') := by
  unfold problemHasCustomData at hcust
  simp only [Bool.and_eq_true, List.all_eq_true] at hcust
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htbox⟩, hdrs⟩, hkeys⟩, hca⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcust
  exact {
    tbox := fun q hq x hsub => by
      have hnc := htbox q hq
      have h1 := (holds_strengthenInterpWith f hf g i' q.sub hnc.1 x).mp hsub
      have h2 := hm.tbox ⟨strengthenConceptWith f g q.sub, strengthenConceptWith f g q.sup⟩
        (List.mem_map.mpr ⟨q, hq, rfl⟩) x h1
      exact (holds_strengthenInterpWith f hf g i' q.sup hnc.2 x).mpr h2
    rules := hm.rules
    chains := fun c hc x y hp =>
      hm.chains c hc x y ((objPath_strengthenInterpWith f hf g i' c.body x y).mp hp)
    reflexive := hm.reflexive
    irreflexive := hm.irreflexive
    asymmetric := hm.asymmetric
    disjoint := hm.disjoint
    subData := hm.subData
    disjointData := hm.disjointData
    funcData := hm.funcData
    dataRanges := fun rd hrd x y hxy => by
      have h1 := hm.dataRanges (rd.1, strengthenDRWith f g rd.2)
        (List.mem_map.mpr ⟨rd, hrd, rfl⟩) x y hxy
      exact (dataHolds_strengthenInterpWith f hf g i' y rd.2 (hdrs rd hrd)).mpr h1
    keys := fun k hk x y hx hy hnx hny hobj hdat => by
      have hnc := hkeys k hk
      exact hm.keys { k with cls := strengthenConceptWith f g k.cls }
        (List.mem_map.mpr ⟨k, hk, rfl⟩) x y
        ((holds_strengthenInterpWith f hf g i' k.cls hnc x).mp hx)
        ((holds_strengthenInterpWith f hf g i' k.cls hnc y).mp hy)
        hnx hny hobj hdat
    classAssertions := fun ac hac => by
      have h1 := hm.classAssertions (ac.1, strengthenConceptWith f g ac.2)
        (List.mem_map.mpr ⟨ac, hac, rfl⟩)
      exact (holds_strengthenInterpWith f hf g i' ac.2 (hca ac hac) (i'.individuals ac.1)).mpr h1
    objAssertions := hm.objAssertions
    negObjAssertions := hm.negObjAssertions
    sameInds := hm.sameInds
    diffInds := hm.diffInds
    dataAssertions := fun ral hral =>
      hm.dataAssertions (ral.1, ral.2.1, f ral.2.2) (List.mem_map.mpr ⟨ral, hral, rfl⟩)
    negDataAssertions := fun ral hral =>
      hm.negDataAssertions (ral.1, ral.2.1, f ral.2.2) (List.mem_map.mpr ⟨ral, hral, rfl⟩)
  }

theorem strengthenCustomData_models {g : IRI → DataRange} {i' : Interpretation datatypeMap} {p : Problem}
    (hcust : problemHasCustomData p = true)
    (hm : (strengthenCustomData g p).Models i') : p.Models (strengthenInterp g p i') :=
  strengthenCustomDataWith_models (strengthenLitFor p) (fun _ h => strengthenLitFor_eq_self p h) g
    hcust hm

private theorem findIntRange_sound {p : Problem} {dp t : IRI}
    (h : findIntRange p dp = some t) :
    (dp, .datatype t) ∈ p.dataRanges ∧ (integerBounds t).isSome = true := by
  unfold findIntRange at h
  split at h
  · rename_i dp' hfind
    cases h
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hp.1 ▸ hmem, hp.2⟩
  · cases h

private theorem valueSpace_int_to_real {t : IRI} {v : Value}
    (ht : (integerBounds t).isSome = true) (hv : valueSpace t v) :
    (∃ q, v = .number q) ∧ valueSpace owlReal v := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
  have hv' := (valueSpace_integerSubtype_iff hb v).mp hv
  obtain ⟨z, _, rfl⟩ := hv'
  exact ⟨⟨Rat.ofInt z, rfl⟩, (valueSpace_real_iff _).mpr (.inl ⟨Rat.ofInt z, rfl⟩)⟩

private theorem facetSpace_int_iff_real {t : IRI} {f : IRI} {w : Value} {q : Rat}
    (ht : (integerBounds t).isSome = true) (hv : valueSpace t (.number q)) :
    facetSpace t f w (.number q) ↔ facetSpace owlReal f w (.number q) := by
  have hr := (valueSpace_int_to_real ht hv).2
  cases w <;> simp [facetSpace, hv, hr]

private theorem dataHolds_tightenRealDR_iff {i : Interpretation datatypeMap}
    {t : IRI} (ht : (integerBounds t).isSome = true) {y : i.Data}
    (hy : i.datatypes t y) :
    ∀ (d : DataRange), dataHolds i y (tightenRealDR t d) ↔ dataHolds i y d
  | .datatype _ | .oneOf _ => Iff.rfl
  | .complement r => not_congr (dataHolds_tightenRealDR_iff ht hy r)
  | .intersection a b =>
    and_congr (dataHolds_tightenRealDR_iff ht hy a) (dataHolds_tightenRealDR_iff ht hy b)
  | .union a b =>
    or_congr (dataHolds_tightenRealDR_iff ht hy a) (dataHolds_tightenRealDR_iff ht hy b)
  | .restriction dt fs => by
    simp only [tightenRealDR]
    by_cases hdt : dt = owlReal
    · subst hdt
      simp only [beq_self_eq_true, ↓reduceIte, dataHolds]
      have hbi_t : datatypeMap.builtin t := integerBounds_supported (Option.isSome_iff_exists.mp ht).choose_spec
      have hbi_r : datatypeMap.builtin owlReal := by
        show supportedDatatype owlReal = true; decide
      obtain ⟨v, hv_t, rfl⟩ := (i.datatypeAgreement t hbi_t y).mp hy
      obtain ⟨⟨q, rfl⟩, hv_r⟩ := valueSpace_int_to_real ht hv_t
      have hy_r : i.datatypes owlReal (i.embedValue (.number q)) :=
        (i.datatypeAgreement owlReal hbi_r _).mpr ⟨.number q, hv_r, rfl⟩
      simp only [hy, hy_r, true_and]
      apply forall_congr'
      intro f
      apply imp_congr_right
      intro _
      simp only [facetHolds]
      exact exists_congr fun w => exists_congr fun val =>
        and_congr_right fun _ => and_congr_left fun hEmb => by
          have hvEq : val = Value.number q := i.embedValue_injective hEmb
          subst hvEq
          exact facetSpace_int_iff_real ht hv_t
    · simp [hdt]

private theorem holds_tightenRealConcept_iff {p : Problem} {i : Interpretation datatypeMap}
    (hdr : ∀ rd ∈ p.dataRanges, ∀ x y, i.dataProperties rd.1 x y → dataHolds i y rd.2) :
    ∀ (c : Concept) (x : i.Object),
      holds i x (tightenRealConcept p c) ↔ holds i x c
  | .top, _ | .bottom, _ | .lit _ _, _ | .nom _ _, _ | .self _ _, _ | .dataValue _ _ _, _ => Iff.rfl
  | .conj a b, x =>
    and_congr (holds_tightenRealConcept_iff hdr a x) (holds_tightenRealConcept_iff hdr b x)
  | .disj a b, x =>
    or_congr (holds_tightenRealConcept_iff hdr a x) (holds_tightenRealConcept_iff hdr b x)
  | .some r c, x =>
    exists_congr fun y => and_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y)
  | .all r c, x =>
    forall_congr' fun y => imp_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y)
  | .min n r c, x => by
    have hp : (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) =
        (fun y => holdsOriented i r x y ∧ holds i y c) := by
      funext y; exact propext (and_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y))
    change AtLeast n (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) ↔
      AtLeast n (fun y => holdsOriented i r x y ∧ holds i y c)
    rw [hp]
  | .max n r c, x => by
    have hp : (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) =
        (fun y => holdsOriented i r x y ∧ holds i y c) := by
      funext y; exact propext (and_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y))
    change ¬ AtLeast (n + 1) (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) ↔
      ¬ AtLeast (n + 1) (fun y => holdsOriented i r x y ∧ holds i y c)
    rw [hp]
  | .dataSome dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      exact exists_congr fun y => and_congr_right fun hxy =>
        dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d
  | .dataAll dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      exact forall_congr' fun y => imp_congr_right fun hxy =>
        dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d
  | .dataMin n dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      have hp : (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) =
          (fun y => i.dataProperties dp x y ∧ dataHolds i y d) := by
        funext y; exact propext (and_congr_right fun hxy =>
          dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d)
      change AtLeast n (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) ↔
        AtLeast n (fun y => i.dataProperties dp x y ∧ dataHolds i y d)
      rw [hp]
  | .dataMax n dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      have hp : (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) =
          (fun y => i.dataProperties dp x y ∧ dataHolds i y d) := by
        funext y; exact propext (and_congr_right fun hxy =>
          dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d)
      change ¬ AtLeast (n + 1) (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) ↔
        ¬ AtLeast (n + 1) (fun y => i.dataProperties dp x y ∧ dataHolds i y d)
      rw [hp]

theorem tightenOwlRealRanges_models_iff {i : Interpretation datatypeMap} (p : Problem) :
    p.Models i ↔ (tightenOwlRealRanges p).Models i := by
  constructor
  · intro hm
    have hiff := holds_tightenRealConcept_iff (p := p) (i := i) hm.dataRanges
    exact {
      tbox := fun q hq x hsub => by
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact (hiff q₀.sup x).mpr (hm.tbox q₀ hq₀ x ((hiff q₀.sub x).mp hsub))
      rules := hm.rules
      chains := hm.chains
      reflexive := hm.reflexive
      irreflexive := hm.irreflexive
      asymmetric := hm.asymmetric
      disjoint := hm.disjoint
      subData := hm.subData
      disjointData := hm.disjointData
      funcData := hm.funcData
      dataRanges := hm.dataRanges
      keys := fun k hk x y hx hy hnx hny hobj hdat => by
        obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
        exact hm.keys k₀ hk₀ x y ((hiff k₀.cls x).mp hx) ((hiff k₀.cls y).mp hy)
          hnx hny hobj hdat
      classAssertions := fun ac hac => by
        obtain ⟨⟨a, c⟩, hac₀, rfl⟩ := List.mem_map.mp hac
        exact (hiff c (i.individuals a)).mpr (hm.classAssertions (a, c) hac₀)
      objAssertions := hm.objAssertions
      negObjAssertions := hm.negObjAssertions
      sameInds := hm.sameInds
      diffInds := hm.diffInds
      dataAssertions := hm.dataAssertions
      negDataAssertions := hm.negDataAssertions
    }
  · intro hm
    have hiff := holds_tightenRealConcept_iff (p := p) (i := i) hm.dataRanges
    exact {
      tbox := fun q hq x hsub =>
        (hiff q.sup x).mp (hm.tbox ⟨tightenRealConcept p q.sub, tightenRealConcept p q.sup⟩
          (List.mem_map.mpr ⟨q, hq, rfl⟩) x ((hiff q.sub x).mpr hsub))
      rules := hm.rules
      chains := hm.chains
      reflexive := hm.reflexive
      irreflexive := hm.irreflexive
      asymmetric := hm.asymmetric
      disjoint := hm.disjoint
      subData := hm.subData
      disjointData := hm.disjointData
      funcData := hm.funcData
      dataRanges := hm.dataRanges
      keys := fun k hk x y hx hy hnx hny hobj hdat =>
        hm.keys { k with cls := tightenRealConcept p k.cls } (List.mem_map.mpr ⟨k, hk, rfl⟩)
          x y ((hiff k.cls x).mpr hx) ((hiff k.cls y).mpr hy) hnx hny hobj hdat
      classAssertions := fun ac hac =>
        (hiff ac.2 (i.individuals ac.1)).mp
          (hm.classAssertions (ac.1, tightenRealConcept p ac.2) (List.mem_map.mpr ⟨ac, hac, rfl⟩))
      objAssertions := hm.objAssertions
      negObjAssertions := hm.negObjAssertions
      sameInds := hm.sameInds
      diffInds := hm.diffInds
      dataAssertions := hm.dataAssertions
      negDataAssertions := hm.negDataAssertions
    }

#print axioms weakenCustomData_models

#print axioms strengthenCustomData_models

#print axioms tightenOwlRealRanges_models_iff

private theorem holdsOriented_converse_iff {dm : DatatypeMap} (i : Interpretation dm) (r : ALC.OrientedRole)
    (x y : i.Object) : holdsOriented i (ALC.converse r) x y ↔ holdsOriented i r y x := by
  rcases r with ⟨name, _ | _⟩ <;> rfl

theorem guardTopInclusion_holds_iff {dm : DatatypeMap} (i : Interpretation dm)
    (skip keep : Std.HashSet ALC.OrientedRole) (q : Inclusion) :
    (∀ x, holds i x (guardTopInclusion skip keep q).sub → holds i x (guardTopInclusion skip keep q).sup) ↔
      ∀ x, holds i x q.sub → holds i x q.sup := by
  unfold guardTopInclusion
  split
  · split
    · exact ⟨fun h x _ y hxy => h x ⟨y, hxy, trivial⟩ y hxy, fun h x _ => h x trivial⟩
    · split
      · exact Iff.rfl
      · rename_i r c _ _
        exact ⟨fun h x _ y hxy => h y ⟨x, (holdsOriented_converse_iff i r y x).mpr hxy, trivial⟩,
          fun h y ⟨x, hyx, _⟩ => h x trivial y ((holdsOriented_converse_iff i r y x).mp hyx)⟩
  · split
    · exact Iff.rfl
    · refine ⟨fun h x _ hn => ?_, fun h x _ => h x trivial⟩
      obtain ⟨xs, hlen, hnd, hxs⟩ := hn
      cases xs with
      | nil => simp at hlen
      | cons y ys => exact h x ⟨y, (hxs y List.mem_cons_self).1, trivial⟩ ⟨_, hlen, hnd, hxs⟩
  · exact Iff.rfl

theorem splitUnionAntecedent_holds_iff {dm : DatatypeMap} (i : Interpretation dm)
    (sup : Concept) : ∀ (sub : Concept) (acc : List Inclusion),
    (∀ q ∈ splitUnionAntecedent sub sup acc, ∀ x, holds i x q.sub → holds i x q.sup) ↔
      (∀ x, holds i x sub → holds i x sup) ∧
        ∀ q ∈ acc, ∀ x, holds i x q.sub → holds i x q.sup := by
  intro sub acc
  fun_induction splitUnionAntecedent sub sup acc with
  | case1 acc a b ihb iha =>
    rw [iha, ihb, ← and_assoc]
    refine and_congr_left' ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ?_⟩
    exact ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  | case2 acc c => simp only [List.forall_mem_cons]

theorem splitNamed_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (whole : Std.HashSet Concept) (q : Inclusion)
    (acc : List Inclusion) :
    (∀ q' ∈ splitNamed whole q acc, ∀ x, holds i x q'.sub → holds i x q'.sup) ↔
      (∀ x, holds i x q.sub → holds i x q.sup) ∧ ∀ q' ∈ acc, ∀ x, holds i x q'.sub → holds i x q'.sup := by
  unfold splitNamed
  split
  · split
    · exact List.forall_mem_cons
    · exact splitUnionAntecedent_holds_iff i q.sup q.sub acc
  · exact List.forall_mem_cons

theorem guardTopInclusions_tbox_iff {dm : DatatypeMap} (i : Interpretation dm)
    (skip keep : Std.HashSet ALC.OrientedRole) (whole : Std.HashSet Concept) : ∀ qs : List Inclusion,
    (∀ q ∈ qs.foldr (init := []) (fun q acc => splitNamed whole (guardTopInclusion skip keep q) acc),
      ∀ x, holds i x q.sub → holds i x q.sup) ↔
      ∀ q ∈ qs, ∀ x, holds i x q.sub → holds i x q.sup
  | [] => Iff.rfl
  | q :: qs => by
    rw [List.foldr_cons, splitNamed_holds_iff, guardTopInclusion_holds_iff,
      guardTopInclusions_tbox_iff i skip keep whole qs, List.forall_mem_cons]

theorem guardTopInclusions_models_iff {dm : DatatypeMap} {i : Interpretation dm} (p : Problem) :
    p.Models i ↔ (guardTopInclusions p).Models i := by
  unfold guardTopInclusions
  dsimp only
  split
  · exact Iff.rfl
  have hq := guardTopInclusions_tbox_iff i (p.tbox.foldl (init := unmarkedRoles p) fun s q => edgeRoles true q.sub s)
    (p.tbox.foldl (init := withSuperRoles p (chainHeads p)) fun s q => edgeRoles true q.sub s)
    (p.tbox.foldl (init := {}) fun s q => addUnions false q.sup s) p.tbox
  constructor
  · intro hm
    exact { hm with tbox := hq.mpr hm.tbox }
  · intro hm
    exact { hm with tbox := hq.mp hm.tbox }

#print axioms guardTopInclusions_models_iff

end Sabrina.OWL2.Classifiers
