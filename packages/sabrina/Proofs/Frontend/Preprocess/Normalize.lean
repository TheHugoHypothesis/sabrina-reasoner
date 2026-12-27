import Sabrina.Frontend.Preprocess.Normalize
import Proofs.Semantics.SROIQD.Semantics
import Proofs.Logics.RoleChains.Model
import Proofs.Logics.RoleChains.Regularity

/-! Proofs about `Sabrina.Frontend.Preprocess.Normalize`. -/

namespace Sabrina.OWL2.Normalize

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (datatypeMap supportedDatatype)
open Sabrina.OWL2.DataRanges (lowerSmallRanges)
open Sabrina.ALC (OrientedRole InclusionVerdict)

theorem normClassExpr_iff (i : Interpretation datatypeMap) (x : i.Object) (c : ClassExpr) :
    classHolds i x c ↔ SROIQD.holds i x (normClassExpr c) :=
  normClassExpr_iff_with (fun d => (lowerSmallRanges d).2) i x c

theorem addAxiom_models_iff (i : Interpretation datatypeMap) (p p' : Problem) (ax : Axiom)
    (h : addAxiom p ax = some p') :
    p'.Models i ↔ axiomHolds i ax ∧ p.Models i :=
  addAxiom_models_iff_with (fun d => (lowerSmallRanges d).2) i p p' ax h

theorem normalize_satisfies_iff (i : Interpretation datatypeMap) (o : Ontology) {p : Problem}
    (h : normalize o = some p) :
    satisfies i o ↔ p.Models i :=
  normalize_satisfies_iff_with (fun d => (lowerSmallRanges d).2) i o h

theorem normalize_models_iff (i : Interpretation datatypeMap) (o : Ontology) {p : Problem}
    (h : normalize o = some p) :
    models i o ↔ models i p.toOntology :=
  normalize_models_iff_with (fun d => (lowerSmallRanges d).2) i o h

theorem normalize_sat_iff {o : Ontology} {p : Problem} (h : normalize o = some p) :
    Satisfiable datatypeMap o ↔ Satisfiable datatypeMap p.toOntology :=
  normalize_sat_iff_with (fun d => (lowerSmallRanges d).2) h

private theorem expandOnce_iff {i : Interpretation dm} {defs : DatatypeDefs}
    (hdefs : DefsHold i defs) : ∀ (r : DataRange) (y : i.Data),
    dataHolds i y (expandOnce defs r) ↔ dataHolds i y r
  | .datatype d, y => by
    simp only [expandOnce]
    cases h : defs.lookup d with
    | none => rfl
    | some body => exact (hdefs d body h y).symm
  | .complement r, y => not_congr (expandOnce_iff hdefs r y)
  | .intersection a b, y => and_congr (expandOnce_iff hdefs a y) (expandOnce_iff hdefs b y)
  | .union a b, y => or_congr (expandOnce_iff hdefs a y) (expandOnce_iff hdefs b y)
  | .oneOf _, _ => Iff.rfl
  | .restriction _ _, _ => Iff.rfl

theorem expandRange_iff {i : Interpretation dm} {defs : DatatypeDefs}
    (hdefs : DefsHold i defs) : ∀ (n : Nat) (r : DataRange) (y : i.Data),
    dataHolds i y (expandRange defs n r) ↔ dataHolds i y r
  | 0, _, _ => Iff.rfl
  | n + 1, r, y => (expandRange_iff hdefs n (expandOnce defs r) y).trans (expandOnce_iff hdefs r y)

private theorem expandOnce_of_noDef {defs : DatatypeDefs} :
    ∀ {r : DataRange}, hasDefinedDatatype defs r = false → expandOnce defs r = r
  | .datatype d, h => by
    simp only [hasDefinedDatatype, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [expandOnce, h]
  | .complement r, h => congrArg DataRange.complement (expandOnce_of_noDef h)
  | .intersection a b, h => by
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at h
    simp only [expandOnce, expandOnce_of_noDef h.1, expandOnce_of_noDef h.2]
  | .union a b, h => by
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at h
    simp only [expandOnce, expandOnce_of_noDef h.1, expandOnce_of_noDef h.2]
  | .oneOf _, _ => rfl
  | .restriction _ _, _ => rfl

private theorem expandRange_comm (defs : DatatypeDefs) (n : Nat) (r : DataRange) :
    expandRange defs n (expandOnce defs r) = expandOnce defs (expandRange defs n r) := by
  induction n generalizing r with
  | zero => rfl
  | succ k ih => exact ih (expandOnce defs r)

private theorem expandRange_succ_eq {defs : DatatypeDefs} {n : Nat} {r : DataRange}
    (h : hasDefinedDatatype defs (expandRange defs n r) = false) :
    expandRange defs (n + 1) r = expandRange defs n r := by
  rw [expandRange, expandRange_comm, expandOnce_of_noDef h]

private theorem expandRange_complement (defs : DatatypeDefs) (n : Nat) (r : DataRange) :
    expandRange defs n (.complement r) = .complement (expandRange defs n r) := by
  induction n generalizing r with | zero => rfl | succ k ih => exact ih (expandOnce defs r)

private theorem expandRange_intersection (defs : DatatypeDefs) (n : Nat) (a b : DataRange) :
    expandRange defs n (.intersection a b) = .intersection (expandRange defs n a) (expandRange defs n b) := by
  induction n generalizing a b with | zero => rfl | succ k ih => exact ih _ _

private theorem expandRange_union (defs : DatatypeDefs) (n : Nat) (a b : DataRange) :
    expandRange defs n (.union a b) = .union (expandRange defs n a) (expandRange defs n b) := by
  induction n generalizing a b with | zero => rfl | succ k ih => exact ih _ _

private theorem expandRange_oneOf (defs : DatatypeDefs) (n : Nat) (ls : List Literal) :
    expandRange defs n (.oneOf ls) = .oneOf ls := by
  induction n with | zero => rfl | succ k ih => exact ih

private theorem expandRange_restriction (defs : DatatypeDefs) (n : Nat) (t : IRI) (fs : List Facet) :
    expandRange defs n (.restriction t fs) = .restriction t fs := by
  induction n with | zero => rfl | succ k ih => exact ih

theorem expandRange_none (defs : DatatypeDefs) (n : Nat) {d : IRI} (h : defs.lookup d = none) :
    expandRange defs n (.datatype d) = .datatype d := by
  induction n with
  | zero => rfl
  | succ k ih => simp [expandRange, expandOnce, h, ih]

private theorem collectDefs_props {o : Ontology} {defs : DatatypeDefs}
    (h : collectDefs o = some defs) :
    (∀ d body, defs.lookup d = some body → .datatypeDefinition d body ∈ o) ∧
    (∀ d body, .datatypeDefinition d body ∈ o → defs.lookup d = some body) ∧
    (defs.lookup literalDatatype = none) ∧
    (∀ t, datatypeMap.builtin t → defs.lookup t = none) := by
  induction o generalizing defs with
  | nil =>
    simp [collectDefs] at h; subst h
    exact ⟨by simp, by simp, rfl, fun _ _ => rfl⟩
  | cons ax tail ih =>
    cases ax with
    | datatypeDefinition d' b' =>
      simp only [collectDefs] at h
      split at h
      · cases h
      · rename_i hnot
        obtain ⟨tailDefs, ht, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hmem, hrev, hlit, hbi⟩ := ih ht
        split at h2
        case h_2 b hsome =>
          split at h2
          · rename_i hb
            cases h2; subst hb
            refine ⟨fun d body hl => List.mem_cons_of_mem _ (hmem d body hl), ?_, hlit, hbi⟩
            intro d body hm
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; exact hsome
            · exact hrev d body hm'
          · cases h2
        case h_1 hdupNone =>
          simp only [Option.some.injEq] at h2; subst h2
          have hnot' : d' ≠ literalDatatype ∧ supportedDatatype d' = false := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hnot
            exact hnot
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro d body hl
            simp only [List.lookup] at hl
            cases hbeq : (d == d') with
            | true =>
              simp only [hbeq, Option.some.injEq] at hl
              have hd := beq_iff_eq.mp hbeq; subst hd hl
              exact List.mem_cons_self ..
            | false =>
              simp only [hbeq] at hl
              exact List.mem_cons_of_mem _ (hmem d body hl)
          · intro d body hm
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; simp [List.lookup]
            · have htl := hrev d body hm'
              simp only [List.lookup]
              cases hbeq : (d == d') with
              | true =>
                have hd := beq_iff_eq.mp hbeq; subst hd
                rw [hdupNone] at htl; cases htl
              | false => exact htl
          · simp only [List.lookup]
            have hne : (literalDatatype == d') = false := beq_false_of_ne hnot'.1.symm
            rw [hne]; exact hlit
          · intro t hbt
            have hsup : supportedDatatype t = true := hbt
            have hne : t ≠ d' := fun e => by subst e; rw [hsup] at hnot'; cases hnot'.2
            simp only [List.lookup, beq_false_of_ne hne]
            exact hbi t hbt
    | _ =>
      obtain ⟨hmem, hrev, hlit, hbi⟩ := ih h
      exact ⟨fun d b hl => List.mem_cons_of_mem _ (hmem d b hl),
             fun d b hm => hrev d b ((List.mem_cons.mp hm).resolve_left (by intro e; cases e)),
             hlit, hbi⟩

theorem withExpandedDefs_dataHolds (i : Interpretation dm) {defs : DatatypeDefs}
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, dm.builtin t → defs.lookup t = none) :
    ∀ (r : DataRange) (y : i.Data),
      hasDefinedDatatype defs (expandRange defs (defs.length + 1) r) = false →
      (dataHolds (withExpandedDefs i defs hlit hbi) y r ↔
        dataHolds i y (expandRange defs (defs.length + 1) r))
  | .datatype d, y, _ => by
    simp only [dataHolds]
    cases hl : defs.lookup d with
    | none => rw [expandRange_none defs _ hl]; rfl
    | some body => simp [expandRange, expandOnce, hl]
  | .complement r, y, h => by
    rw [expandRange_complement] at h ⊢
    exact not_congr (withExpandedDefs_dataHolds i hlit hbi r y h)
  | .intersection a b, y, h => by
    rw [expandRange_intersection] at h ⊢
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at h
    exact and_congr (withExpandedDefs_dataHolds i hlit hbi a y h.1)
      (withExpandedDefs_dataHolds i hlit hbi b y h.2)
  | .union a b, y, h => by
    rw [expandRange_union] at h ⊢
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at h
    exact or_congr (withExpandedDefs_dataHolds i hlit hbi a y h.1)
      (withExpandedDefs_dataHolds i hlit hbi b y h.2)
  | .oneOf ls, y, _ => by rw [expandRange_oneOf]; rfl
  | .restriction t fs, y, h => by
    rw [expandRange_restriction] at h ⊢
    simp only [hasDefinedDatatype, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [dataHolds, withExpandedDefs, h, facetHolds]

private theorem unfoldAxiom_eq_none {defs : DatatypeDefs} {ax : Axiom}
    (h : unfoldAxiom defs ax = some none) : ∃ d b, ax = .datatypeDefinition d b := by
  cases ax with
  | datatypeDefinition d b => exact ⟨d, b, rfl⟩
  | subClassOf a b =>
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h2; cases heq
  | equivalentClasses cs | disjointClasses cs | disjointUnion _ cs
  | objectPropertyDomain _ _ | objectPropertyRange _ _ | dataPropertyDomain _ _
  | dataPropertyRange _ _ | hasKey _ _ _ | classAssertion _ _ =>
    obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
  | _ => simp [unfoldAxiom] at h

theorem unfoldClassExpr_fwd {i : Interpretation dm} {defs : DatatypeDefs}
    (hdefs : DefsHold i defs) {c c' : ClassExpr} (h : unfoldClassExpr defs c = some c')
    (x : i.Object) : classHolds i x c' ↔ classHolds i x c := by
  induction c generalizing c' x with
  | named _ | oneOf _ | objectValue _ _ | objectSelf _ | dataValue _ _ =>
    simp [unfoldClassExpr] at h; subst h; rfl
  | complement a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact not_congr (ih ha x)
  | intersection a b iha ihb =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact and_congr (iha ha x) (ihb hb x)
  | union a b iha ihb =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact or_congr (iha ha x) (ihb hb x)
  | objectSome r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact exists_congr fun y => and_congr Iff.rfl (ih ha y)
  | objectAll r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact forall_congr' fun y => imp_congr Iff.rfl (ih ha y)
  | objectMin n r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mpr (hp y hy).2⟩⟩⟩
  | objectMax n r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mpr (hp y hy).2⟩⟩⟩
  | objectExact n r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hAt : ∀ k, AtLeast k (fun y => objectHolds i r x y ∧ classHolds i y a') ↔
        AtLeast k (fun y => objectHolds i r x y ∧ classHolds i y a) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))
  | dataSome dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd
      exact exists_congr fun y => and_congr Iff.rfl (expandRange_iff hdefs _ d y)
  | dataAll dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd
      exact forall_congr' fun y => imp_congr Iff.rfl (expandRange_iff hdefs _ d y)
  | dataMin n dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd
      exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (expandRange_iff hdefs _ d y).mp (hp y hy).2⟩⟩,
             fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (expandRange_iff hdefs _ d y).mpr (hp y hy).2⟩⟩⟩
  | dataMax n dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd
      exact not_congr
        ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (expandRange_iff hdefs _ d y).mp (hp y hy).2⟩⟩,
         fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (expandRange_iff hdefs _ d y).mpr (hp y hy).2⟩⟩⟩
  | dataExact n dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd
      have hAt : ∀ k, AtLeast k (fun y => i.dataProperties dp x y ∧ dataHolds i y (expandRange defs (defs.length + 1) d)) ↔
          AtLeast k (fun y => i.dataProperties dp x y ∧ dataHolds i y d) := fun k =>
        ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (expandRange_iff hdefs _ d y).mp (hp y hy).2⟩⟩,
         fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (expandRange_iff hdefs _ d y).mpr (hp y hy).2⟩⟩⟩
      exact and_congr (hAt n) (not_congr (hAt (n + 1)))

theorem unfoldClassExpr_bwd (i : Interpretation dm) {defs : DatatypeDefs}
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, dm.builtin t → defs.lookup t = none)
    {c c' : ClassExpr} (h : unfoldClassExpr defs c = some c') (x : i.Object) :
    classHolds (withExpandedDefs i defs hlit hbi) x c ↔ classHolds i x c' := by
  induction c generalizing c' x with
  | named _ | oneOf _ | objectValue _ _ | objectSelf _ | dataValue _ _ =>
    simp [unfoldClassExpr] at h; subst h; rfl
  | complement a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact not_congr (ih ha x)
  | intersection a b iha ihb =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact and_congr (iha ha x) (ihb hb x)
  | union a b iha ihb =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact or_congr (iha ha x) (ihb hb x)
  | objectSome r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact exists_congr fun y => and_congr Iff.rfl (ih ha y)
  | objectAll r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact forall_congr' fun y => imp_congr Iff.rfl (ih ha y)
  | objectMin n r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mpr (hp y hy).2⟩⟩⟩
  | objectMax n r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mpr (hp y hy).2⟩⟩⟩
  | objectExact n r a ih =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hAt : ∀ k, AtLeast k (fun y => objectHolds (withExpandedDefs i defs hlit hbi) r x y ∧
            classHolds (withExpandedDefs i defs hlit hbi) y a) ↔
        AtLeast k (fun y => objectHolds i r x y ∧ classHolds i y a') := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih ha y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))
  | dataSome dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    cases hdef : hasDefinedDatatype defs (expandRange defs (defs.length + 1) d) with
    | true => simp [hdef] at hd
    | false =>
      simp only [hdef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      exact exists_congr fun y => and_congr Iff.rfl (withExpandedDefs_dataHolds i hlit hbi d y hdef)
  | dataAll dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    cases hdef : hasDefinedDatatype defs (expandRange defs (defs.length + 1) d) with
    | true => simp [hdef] at hd
    | false =>
      simp only [hdef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      exact forall_congr' fun y => imp_congr Iff.rfl (withExpandedDefs_dataHolds i hlit hbi d y hdef)
  | dataMin n dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    cases hdef : hasDefinedDatatype defs (expandRange defs (defs.length + 1) d) with
    | true => simp [hdef] at hd
    | false =>
      simp only [hdef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (withExpandedDefs_dataHolds i hlit hbi d y hdef).mp (hp y hy).2⟩⟩,
             fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (withExpandedDefs_dataHolds i hlit hbi d y hdef).mpr (hp y hy).2⟩⟩⟩
  | dataMax n dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    cases hdef : hasDefinedDatatype defs (expandRange defs (defs.length + 1) d) with
    | true => simp [hdef] at hd
    | false =>
      simp only [hdef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      exact not_congr
        ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (withExpandedDefs_dataHolds i hlit hbi d y hdef).mp (hp y hy).2⟩⟩,
         fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (withExpandedDefs_dataHolds i hlit hbi d y hdef).mpr (hp y hy).2⟩⟩⟩
  | dataExact n dp d =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    cases hdef : hasDefinedDatatype defs (expandRange defs (defs.length + 1) d) with
    | true => simp [hdef] at hd
    | false =>
      simp only [hdef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      have hAt : ∀ k, AtLeast k (fun y => (withExpandedDefs i defs hlit hbi).dataProperties dp x y ∧
              dataHolds (withExpandedDefs i defs hlit hbi) y d) ↔
          AtLeast k (fun y => i.dataProperties dp x y ∧ dataHolds i y (expandRange defs (defs.length + 1) d)) := fun k =>
        ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (withExpandedDefs_dataHolds i hlit hbi d y hdef).mp (hp y hy).2⟩⟩,
         fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (withExpandedDefs_dataHolds i hlit hbi d y hdef).mpr (hp y hy).2⟩⟩⟩
      exact and_congr (hAt n) (not_congr (hAt (n + 1)))

private theorem mapM_unfoldClassExpr {i1 i2 : Interpretation dm}
    (heq : i1.Object = i2.Object)
    {defs : DatatypeDefs} {cs cs' : List ClassExpr}
    (h : cs.mapM (unfoldClassExpr defs) = some cs')
    (hiff : ∀ c c', unfoldClassExpr defs c = some c' → ∀ x : i1.Object, classHolds i1 x c ↔ classHolds i2 (heq ▸ x) c') :
    (∀ c ∈ cs, ∃ c' ∈ cs', ∀ x : i1.Object, classHolds i1 x c ↔ classHolds i2 (heq ▸ x) c') ∧
    (∀ c' ∈ cs', ∃ c ∈ cs, ∀ x : i1.Object, classHolds i1 x c ↔ classHolds i2 (heq ▸ x) c') ∧
    (∀ (R : ClassExpr → ClassExpr → Prop) (S : ClassExpr → ClassExpr → Prop),
      (∀ c1 c1' c2 c2', (∀ x : i1.Object, classHolds i1 x c1 ↔ classHolds i2 (heq ▸ x) c1') →
        (∀ x : i1.Object, classHolds i1 x c2 ↔ classHolds i2 (heq ▸ x) c2') → (R c1 c2 ↔ S c1' c2')) →
      (cs.Pairwise R ↔ cs'.Pairwise S)) := by
  induction cs generalizing cs' with
  | nil => simp [List.mapM_nil, pure] at h; subst h; simp
  | cons a tail ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : unfoldClassExpr defs a with
    | none => simp [ha] at h
    | some a' =>
      simp only [ha] at h
      cases hrest : tail.mapM (unfoldClassExpr defs) with
      | none => simp [hrest] at h
      | some rest =>
        simp only [hrest, pure, Option.some.injEq] at h; subst h
        obtain ⟨hf, hb, hpw⟩ := ih hrest
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨a', List.mem_cons_self .., hiff c a' ha⟩
          · obtain ⟨c', hc'', hi⟩ := hf c hc'
            exact ⟨c', List.mem_cons_of_mem _ hc'', hi⟩
        · intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hc''
          · exact ⟨a, List.mem_cons_self .., hiff a c' ha⟩
          · obtain ⟨c, hc, hi⟩ := hb c' hc''
            exact ⟨c, List.mem_cons_of_mem _ hc, hi⟩
        · intro R S hRS
          simp only [List.pairwise_cons, hpw R S hRS]
          refine and_congr ?_ Iff.rfl
          constructor
          · intro h1 b' hb'
            obtain ⟨b, hb, hi⟩ := hb b' hb'
            exact (hRS a a' b b' (hiff a a' ha) hi).mp (h1 b hb)
          · intro h1 b hb
            obtain ⟨b', hb', hi⟩ := hf b hb
            exact (hRS a a' b b' (hiff a a' ha) hi).mpr (h1 b' hb')

private theorem unfoldAxiom_fwd {i : Interpretation dm} {defs : DatatypeDefs}
    (hdefs : DefsHold i defs) {ax ax' : Axiom} (h : unfoldAxiom defs ax = some (some ax'))
    (hax : axiomHolds i ax) : axiomHolds i ax' := by
  cases ax with
  | datatypeDefinition _ _ => simp [unfoldAxiom] at h
  | subClassOf a b =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, heq⟩ := Option.map_eq_some_iff.mp h2; cases heq
    intro x hx
    exact (unfoldClassExpr_fwd hdefs hb x).mpr (hax x ((unfoldClassExpr_fwd hdefs ha x).mp hx))
  | equivalentClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨_, hb, _⟩ := mapM_unfoldClassExpr (i1 := i) (i2 := i) rfl hcs
      (fun c c' hc x => (unfoldClassExpr_fwd hdefs hc x).symm)
    intro a' ha' b' hb' x
    obtain ⟨a, ha, hia⟩ := hb a' ha'
    obtain ⟨b, hbm, hib⟩ := hb b' hb'
    exact (hia x).symm.trans ((hax a ha b hbm x).trans (hib x))
  | disjointClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨_, _, hpw⟩ := mapM_unfoldClassExpr (i1 := i) (i2 := i) rfl hcs
      (fun c c' hc x => (unfoldClassExpr_fwd hdefs hc x).symm)
    exact (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mp hax
  | disjointUnion head cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨hf, hb, hpw⟩ := mapM_unfoldClassExpr (i1 := i) (i2 := i) rfl hcs
      (fun c c' hc x => (unfoldClassExpr_fwd hdefs hc x).symm)
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨c', hc', hcx⟩ => ?_⟩,
      (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mp hax.2⟩
    · obtain ⟨c, hc, hcx⟩ := (hax.1 x).mp hx
      obtain ⟨c', hc', hi⟩ := hf c hc
      exact ⟨c', hc', (hi x).mp hcx⟩
    · obtain ⟨c, hc, hi⟩ := hb c' hc'
      exact (hax.1 x).mpr ⟨c, hc, (hi x).mpr hcx⟩
  | objectPropertyDomain r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_fwd hdefs hc x).mpr (hax x y hxy)
  | objectPropertyRange r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_fwd hdefs hc y).mpr (hax x y hxy)
  | dataPropertyDomain dp c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_fwd hdefs hc x).mpr (hax x y hxy)
  | dataPropertyRange dp d =>
    obtain ⟨d', hd, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd
      exact fun x y hxy => (expandRange_iff hdefs _ d y).mpr (hax x y hxy)
  | hasKey c rs ds =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hx hy hnx hny ho hd =>
      hax x y ((unfoldClassExpr_fwd hdefs hc x).mp hx) ((unfoldClassExpr_fwd hdefs hc y).mp hy) hnx hny ho hd
  | classAssertion c a =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact (unfoldClassExpr_fwd hdefs hc _).mpr hax
  | _ => simp [unfoldAxiom] at h; subst h; exact hax

private theorem unfoldAxiom_bwd (i : Interpretation dm) {defs : DatatypeDefs}
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, dm.builtin t → defs.lookup t = none)
    {ax ax' : Axiom} (h : unfoldAxiom defs ax = some (some ax'))
    (hax' : axiomHolds i ax') : axiomHolds (withExpandedDefs i defs hlit hbi) ax := by
  cases ax with
  | datatypeDefinition _ _ => simp [unfoldAxiom] at h
  | subClassOf a b =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, heq⟩ := Option.map_eq_some_iff.mp h2; cases heq
    intro x hx
    exact (unfoldClassExpr_bwd i hlit hbi hb x).mpr (hax' x ((unfoldClassExpr_bwd i hlit hbi ha x).mp hx))
  | equivalentClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨hf, _, _⟩ := mapM_unfoldClassExpr (i1 := withExpandedDefs i defs hlit hbi) (i2 := i) rfl hcs
      (fun c c' hc x => unfoldClassExpr_bwd i hlit hbi hc x)
    intro a ha b hb x
    obtain ⟨a', ha', hia⟩ := hf a ha
    obtain ⟨b', hb', hib⟩ := hf b hb
    exact (hia x).trans ((hax' a' ha' b' hb' x).trans (hib x).symm)
  | disjointClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨_, _, hpw⟩ := mapM_unfoldClassExpr (i1 := withExpandedDefs i defs hlit hbi) (i2 := i) rfl hcs
      (fun c c' hc x => unfoldClassExpr_bwd i hlit hbi hc x)
    exact (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mpr hax'
  | disjointUnion head cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨hf, hb, hpw⟩ := mapM_unfoldClassExpr (i1 := withExpandedDefs i defs hlit hbi) (i2 := i) rfl hcs
      (fun c c' hc x => unfoldClassExpr_bwd i hlit hbi hc x)
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨c, hc, hcx⟩ => ?_⟩,
      (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mpr hax'.2⟩
    · obtain ⟨c', hc', hcx⟩ := (hax'.1 x).mp hx
      obtain ⟨c, hc, hi⟩ := hb c' hc'
      exact ⟨c, hc, (hi x).mpr hcx⟩
    · obtain ⟨c', hc', hi⟩ := hf c hc
      exact (hax'.1 x).mpr ⟨c', hc', (hi x).mp hcx⟩
  | objectPropertyDomain r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_bwd i hlit hbi hc x).mpr (hax' x y hxy)
  | objectPropertyRange r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_bwd i hlit hbi hc y).mpr (hax' x y hxy)
  | dataPropertyDomain dp c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_bwd i hlit hbi hc x).mpr (hax' x y hxy)
  | dataPropertyRange dp d =>
    obtain ⟨d', hd, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    unfold unfoldDataRange at hd
    cases hdef : hasDefinedDatatype defs (expandRange defs (defs.length + 1) d) with
    | true => simp [hdef] at hd
    | false =>
      simp only [hdef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      exact fun x y hxy => (withExpandedDefs_dataHolds i hlit hbi d y hdef).mpr (hax' x y hxy)
  | hasKey c rs ds =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hx hy hnx hny ho hd =>
      hax' x y ((unfoldClassExpr_bwd i hlit hbi hc x).mp hx) ((unfoldClassExpr_bwd i hlit hbi hc y).mp hy) hnx hny ho hd
  | classAssertion c a =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact (unfoldClassExpr_bwd i hlit hbi hc _).mpr hax'
  | subObjectPropertyChain rs s =>
    simp [unfoldAxiom] at h; subst h
    have hrp : ∀ (ps : List ObjectProperty) (x y : i.Object),
        rolePath (withExpandedDefs i defs hlit hbi) ps x y → rolePath i ps x y := fun ps => by
      induction ps with
      | nil => intro _ _ hp; exact hp
      | cons r tail ih =>
        intro x y ⟨z, hxz, hzy⟩
        exact ⟨z, hxz, ih z y hzy⟩
    exact fun x y hp => hax' x y (hrp rs x y hp)
  | _ => simp [unfoldAxiom] at h; subst h; exact hax'

theorem mapM_unfold_mem {α β : Type} {xs : List α} {f : α → Option β} {ys : List β}
    (h : xs.mapM f = some ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) := by
  induction xs generalizing ys with
  | nil => simp [List.mapM_nil, pure] at h; subst h; simp
  | cons a tail ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      simp only [ha] at h
      cases hr : tail.mapM f with
      | none => simp [hr] at h
      | some bs =>
        simp only [hr, pure, Option.some.injEq] at h; subst h
        obtain ⟨hf, hb⟩ := ih hr
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨b, List.mem_cons_self .., ha⟩
          · obtain ⟨y, hy, hfy⟩ := hf x hx'; exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · obtain ⟨x, hx, hfx⟩ := hb y hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem mem_of_lookup_defs {defs : DatatypeDefs} {d : IRI} {body : DataRange}
    (h : defs.lookup d = some body) : (d, body) ∈ defs := by
  induction defs with
  | nil => simp [List.lookup] at h
  | cons hd tail ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at h
    cases hb : (d == k) with
    | true =>
      simp only [hb, Option.some.injEq] at h
      have hk := beq_iff_eq.mp hb; subst hk h; exact List.mem_cons_self ..
    | false => simp only [hb] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Two-way satisfiability preservation for acyclic `DatatypeDefinition` unfolding. -/
theorem unfoldOntology_sat_iff_with {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t) {o o' : Ontology} {defs : DatatypeDefs}
    (h : unfoldOntology o = some (defs, o')) :
    Satisfiable dm o ↔ Satisfiable dm o' := by
  unfold unfoldOntology at h
  obtain ⟨defs', hcd, h2⟩ := Option.bind_eq_some_iff.mp h
  cases hacyc : defsAcyclic defs' with
  | false => simp [hacyc] at h2
  | true =>
    simp only [hacyc, ↓reduceIte] at h2
    obtain ⟨axs, hmap, heq⟩ := Option.map_eq_some_iff.mp h2
    cases heq
    obtain ⟨hmem, hrev, hlit, hbi₀⟩ := collectDefs_props hcd
    have hbi : ∀ t, dm.builtin t → defs.lookup t = none := fun t ht => hbi₀ t (builtin t ht)
    obtain ⟨hf, hb⟩ := mapM_unfold_mem hmap
    constructor
    · rintro ⟨i, assign, hsat⟩
      let j := i.withAnonymous assign
      have hdefs : DefsHold j defs := fun d body hl => hsat _ (hmem d body hl)
      refine ⟨i, assign, fun ax' hax' => ?_⟩
      obtain ⟨opt, hopt, hval⟩ := List.mem_filterMap.mp hax'
      cases opt with
      | none => cases hval
      | some a' =>
        cases hval
        obtain ⟨ax, hax, huf⟩ := hb (some ax') hopt
        exact unfoldAxiom_fwd hdefs huf (hsat ax hax)
    · rintro ⟨i, assign, hsat⟩
      let j := i.withAnonymous assign
      let j' := withExpandedDefs j defs hlit hbi
      refine ⟨j', satisfies_models fun ax hax => ?_⟩
      cases ax with
      | datatypeDefinition d body =>
        have hlu := hrev d body hax
        have hno : hasDefinedDatatype defs (expandRange defs defs.length body) = false := by
          have hall := List.all_eq_true.mp hacyc (d, body) (mem_of_lookup_defs hlu)
          simpa using hall
        have hstep : expandRange defs (defs.length + 1) body = expandRange defs defs.length body :=
          expandRange_succ_eq hno
        have hno1 : hasDefinedDatatype defs (expandRange defs (defs.length + 1) body) = false :=
          hstep ▸ hno
        intro y
        change (match defs.lookup d with
          | some b => dataHolds j y (expandRange defs defs.length b)
          | none => j.datatypes d y) ↔ dataHolds j' y body
        rw [hlu, withExpandedDefs_dataHolds j hlit hbi body y hno1, hstep]
      | _ =>
        obtain ⟨opt, hopt, huf⟩ := hf _ hax
        cases opt with
        | none =>
          obtain ⟨d, b, hEq⟩ := unfoldAxiom_eq_none huf
          cases hEq
        | some ax' =>
          exact unfoldAxiom_bwd j hlit hbi huf (hsat ax' (List.mem_filterMap.mpr ⟨some ax', hopt, rfl⟩))

/-- Two-way satisfiability preservation for `normalizeWithDefs`. -/
theorem normalizeWithDefs_sat_iff_with {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t)
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d) {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (h : normalizeWithDefs o = some (defs, p)) :
    Satisfiable dm o ↔ Satisfiable dm p.toOntology := by
  unfold normalizeWithDefs at h
  obtain ⟨⟨defs', o'⟩, huf, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p', hnorm, heq⟩ := Option.map_eq_some_iff.mp h2
  cases heq
  exact (unfoldOntology_sat_iff_with builtin huf).trans (normalize_sat_iff_with lower hnorm)

/-- A model `j` of the unfolded ontology becomes a model of the original one by reinterpreting
    only the defined datatypes (`withExpandedDefs`); classes, properties and individuals keep
    their interpretation. -/
theorem unfoldOntology_satisfies_bwd {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t) {o o' : Ontology} {defs : DatatypeDefs}
    (h : unfoldOntology o = some (defs, o')) (j : Interpretation dm) (hsat : satisfies j o') :
    ∃ (hlit : defs.lookup literalDatatype = none) (hbi : ∀ t, dm.builtin t → defs.lookup t = none),
      satisfies (withExpandedDefs j defs hlit hbi) o := by
  unfold unfoldOntology at h
  obtain ⟨defs', hcd, h2⟩ := Option.bind_eq_some_iff.mp h
  cases hacyc : defsAcyclic defs' with
  | false => simp [hacyc] at h2
  | true =>
    simp only [hacyc, ↓reduceIte] at h2
    obtain ⟨axs, hmap, heq⟩ := Option.map_eq_some_iff.mp h2
    cases heq
    obtain ⟨hmem, hrev, hlit, hbi₀⟩ := collectDefs_props hcd
    have hbi : ∀ t, dm.builtin t → defs.lookup t = none := fun t ht => hbi₀ t (builtin t ht)
    obtain ⟨hf, hb⟩ := mapM_unfold_mem hmap
    let j' := withExpandedDefs j defs hlit hbi
    refine ⟨hlit, hbi, fun ax hax => ?_⟩
    cases ax with
    | datatypeDefinition d body =>
      have hlu := hrev d body hax
      have hno : hasDefinedDatatype defs (expandRange defs defs.length body) = false := by
        have hall := List.all_eq_true.mp hacyc (d, body) (mem_of_lookup_defs hlu)
        simpa using hall
      have hstep : expandRange defs (defs.length + 1) body = expandRange defs defs.length body :=
        expandRange_succ_eq hno
      have hno1 : hasDefinedDatatype defs (expandRange defs (defs.length + 1) body) = false :=
        hstep ▸ hno
      intro y
      change (match defs.lookup d with
        | some b => dataHolds j y (expandRange defs defs.length b)
        | none => j.datatypes d y) ↔ dataHolds j' y body
      rw [hlu, withExpandedDefs_dataHolds j hlit hbi body y hno1, hstep]
    | _ =>
      obtain ⟨opt, hopt, huf⟩ := hf _ hax
      cases opt with
      | none =>
        obtain ⟨d, b, hEq⟩ := unfoldAxiom_eq_none huf
        cases hEq
      | some ax' =>
        exact unfoldAxiom_bwd j hlit hbi huf (hsat ax' (List.mem_filterMap.mpr ⟨some ax', hopt, rfl⟩))

theorem unfoldOntology_sat_iff {o o' : Ontology} {defs : DatatypeDefs}
    (h : unfoldOntology o = some (defs, o')) :
    Satisfiable datatypeMap o ↔ Satisfiable datatypeMap o' :=
  unfoldOntology_sat_iff_with (fun _ ht => ht) h

theorem normalizeWithDefs_sat_iff {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (h : normalizeWithDefs o = some (defs, p)) :
    Satisfiable datatypeMap o ↔ Satisfiable datatypeMap p.toOntology :=
  normalizeWithDefs_sat_iff_with (fun _ ht => ht) (fun d => (lowerSmallRanges d).2) h

/-- A model `i` of the normalized problem gives a model of the source ontology that differs
    from `i` only on the defined datatypes. -/
theorem normalizeWithDefs_satisfies_bwd_with {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t)
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d)
    {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (h : normalizeWithDefs o = some (defs, p)) (i : Interpretation dm) (hi : p.Models i) :
    ∃ (hlit : defs.lookup literalDatatype = none)
      (hbi : ∀ t, dm.builtin t → defs.lookup t = none),
      satisfies (withExpandedDefs i defs hlit hbi) o := by
  unfold normalizeWithDefs at h
  obtain ⟨⟨defs', o'⟩, huf, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p', hnorm, heq⟩ := Option.map_eq_some_iff.mp h2
  cases heq
  exact unfoldOntology_satisfies_bwd builtin huf i
    ((normalize_satisfies_iff_with lower i o' hnorm).mpr hi)

theorem normalizeWithDefs_satisfies_bwd {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (h : normalizeWithDefs o = some (defs, p)) (i : Interpretation datatypeMap) (hi : p.Models i) :
    ∃ (hlit : defs.lookup literalDatatype = none)
      (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none),
      satisfies (withExpandedDefs i defs hlit hbi) o :=
  normalizeWithDefs_satisfies_bwd_with (fun _ ht => ht) (fun d => (lowerSmallRanges d).2) h i hi

/-- Every model of the source ontology is a model of its normalized problem, under the same
    interpretation. -/
theorem normalizeWithDefs_satisfies_fwd_with {dm : DatatypeMap}
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d)
    {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (h : normalizeWithDefs o = some (defs, p)) (i : Interpretation dm) (hs : satisfies i o) :
    p.Models i := by
  unfold normalizeWithDefs at h
  obtain ⟨⟨defs', o'⟩, huf, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p', hnp, heq⟩ := Option.map_eq_some_iff.mp h2
  cases heq
  unfold unfoldOntology at huf
  obtain ⟨defs'', hcd, h3⟩ := Option.bind_eq_some_iff.mp huf
  cases hacyc : defsAcyclic defs'' with
  | false => simp [hacyc] at h3
  | true =>
    simp only [hacyc, ↓reduceIte] at h3
    obtain ⟨axs, hmap, heq2⟩ := Option.map_eq_some_iff.mp h3
    cases heq2
    obtain ⟨hmem, _, _, _⟩ := collectDefs_props hcd
    obtain ⟨_, hb⟩ := mapM_unfold_mem hmap
    have hdefs : DefsHold i defs := fun d body hl => hs _ (hmem d body hl)
    have hsat' : satisfies i (axs.filterMap id) := by
      intro ax' hax'
      obtain ⟨opt, hopt, hval⟩ := List.mem_filterMap.mp hax'
      cases opt with
      | none => cases hval
      | some a' =>
        cases hval
        obtain ⟨ax, hax, hufAx⟩ := hb (some ax') hopt
        exact unfoldAxiom_fwd hdefs hufAx (hs ax hax)
    exact (normalize_satisfies_iff_with lower i _ hnp).mp hsat'

/-- A model of the source ontology is a model of the unfolded one and reads the defined datatypes
    as defined. -/
theorem unfoldOntology_satisfies_fwd {dm : DatatypeMap} {o o' : Ontology} {defs : DatatypeDefs}
    (h : unfoldOntology o = some (defs, o')) (i : Interpretation dm) (hs : satisfies i o) :
    DefsHold i defs ∧ satisfies i o' := by
  unfold unfoldOntology at h
  obtain ⟨defs', hcd, h2⟩ := Option.bind_eq_some_iff.mp h
  split at h2
  · obtain ⟨axs, hmap, heq⟩ := Option.map_eq_some_iff.mp h2
    cases heq
    obtain ⟨hmem, _, _, _⟩ := collectDefs_props hcd
    obtain ⟨_, hb⟩ := mapM_unfold_mem hmap
    have hdefs : DefsHold i defs := fun d body hl => hs _ (hmem d body hl)
    refine ⟨hdefs, fun ax' hax' => ?_⟩
    obtain ⟨opt, hopt, hval⟩ := List.mem_filterMap.mp hax'
    cases opt with
    | none => cases hval
    | some a' =>
      cases hval
      obtain ⟨ax, hax, huf⟩ := hb (some ax') hopt
      exact unfoldAxiom_fwd hdefs huf (hs ax hax)
  · cases h2

/-- Satisfiability of the source ontology is the existence of a model of the normalized
    problem, for any datatype map. -/
theorem normalizeWithDefs_satisfiable_iff_models {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t)
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d)
    {o : Ontology} {defs : DatatypeDefs} {p : Problem} (h : normalizeWithDefs o = some (defs, p)) :
    Satisfiable dm o ↔ ∃ i : Interpretation dm, p.Models i := by
  constructor
  · rintro ⟨i, assign, hs⟩
    exact ⟨_, normalizeWithDefs_satisfies_fwd_with lower h _ hs⟩
  · rintro ⟨i, hm⟩
    obtain ⟨hlit, hbi, hs⟩ := normalizeWithDefs_satisfies_bwd_with builtin lower h i hm
    exact ⟨_, satisfies_models hs⟩

/-- A named subsumption is entailed by the source ontology iff it holds in every model of the
    normalized problem, for any datatype map. -/
theorem normalizeWithDefs_entails_subClass_iff_models {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t)
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d)
    {o : Ontology} {defs : DatatypeDefs} {p : Problem} (h : normalizeWithDefs o = some (defs, p))
    (a b : IRI) :
    Entails dm o [.subClassOf (.named a) (.named b)] ↔
      ∀ i : Interpretation dm, p.Models i → ∀ x, i.classes a x → i.classes b x := by
  constructor
  · intro hent i hm x hx
    obtain ⟨hlit, hbi, hs⟩ := normalizeWithDefs_satisfies_bwd_with builtin lower h i hm
    obtain ⟨_, hq⟩ := hent _ (satisfies_models hs)
    exact hq _ (List.mem_singleton_self _) x hx
  · intro hall i ⟨assign, hs⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    intro x hx
    exact hall _ (normalizeWithDefs_satisfies_fwd_with lower h _ hs) x hx

/-- A named class assertion is entailed by the source ontology iff it holds in every model of
    the normalized problem, for any datatype map. -/
theorem normalizeWithDefs_entails_classAssertion_iff_models {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t)
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d)
    {o : Ontology} {defs : DatatypeDefs} {p : Problem} (h : normalizeWithDefs o = some (defs, p))
    (c a : IRI) :
    Entails dm o [.classAssertion (.named c) (.named a)] ↔
      ∀ i : Interpretation dm, p.Models i → i.classes c (i.individuals (.named a)) := by
  constructor
  · intro hent i hm
    obtain ⟨hlit, hbi, hs⟩ := normalizeWithDefs_satisfies_bwd_with builtin lower h i hm
    obtain ⟨_, hq⟩ := hent _ (satisfies_models hs)
    exact hq _ (List.mem_singleton_self _)
  · intro hall i ⟨assign, hs⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    exact hall _ (normalizeWithDefs_satisfies_fwd_with lower h _ hs)

theorem addAxiom_root {p p' : Problem} {ax : Axiom} (h : addAxiom p ax = some p') :
    p'.root = p.root := by
  cases ax <;> simp only [addAxiom] at h <;> (try split at h) <;> (try split at h) <;>
    (try simp only [Option.some.injEq] at h) <;> (try subst h) <;> (try rfl) <;> simp_all

private theorem foldlM_addAxiom_root : ∀ (o : Ontology) (p p' : Problem),
    o.foldlM addAxiom p = some p' → p'.root = p.root
  | [], p, p', h => by simp only [List.foldlM, pure] at h; cases h; rfl
  | ax :: rest, p, p', h => by
    simp only [List.foldlM] at h
    obtain ⟨q, hq, hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [foldlM_addAxiom_root rest q p' hrest, addAxiom_root hq]

/-- Normalization leaves the root concept at `⊤`. -/
theorem normalize_root {o : Ontology} {p : Problem} (h : normalize o = some p) : p.root = .top :=
  foldlM_addAxiom_root o {} p h

theorem normalizeWithDefs_root {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (h : normalizeWithDefs o = some (defs, p)) : p.root = .top := by
  unfold normalizeWithDefs at h
  obtain ⟨⟨defs', o'⟩, _, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p', hnorm, heq⟩ := Option.map_eq_some_iff.mp h2
  cases heq
  exact normalize_root hnorm

private theorem rawQueryToInclusions_holds_iff (i : Interpretation datatypeMap)
    {ax : Axiom} {qs : List Inclusion} (h : rawQueryToInclusions ax = some qs) :
    axiomHolds i ax ↔ ∀ q ∈ qs, ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup := by
  cases ax with
  | subClassOf a b =>
    simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_singleton, forall_eq, normClassExpr_iff]
  | equivalentClasses cs =>
    rcases cs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    subst h
    simp only [axiomHolds, List.mem_cons, List.not_mem_nil, or_false, normClassExpr_iff]
    constructor
    · intro heq q hq x hx
      rcases hq with rfl | rfl
      · exact (heq a (Or.inl rfl) b (Or.inr rfl) x).mp hx
      · exact (heq b (Or.inr rfl) a (Or.inl rfl) x).mp hx
    · intro hinc c1 hc1 c2 hc2 x
      have hab := hinc ⟨normClassExpr a, normClassExpr b⟩ (Or.inl rfl) x
      have hba := hinc ⟨normClassExpr b, normClassExpr a⟩ (Or.inr rfl) x
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · exact Iff.rfl
      · exact ⟨hab, hba⟩
      · exact ⟨hba, hab⟩
      · exact Iff.rfl
  | disjointClasses cs =>
    rcases cs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    subst h
    simp [axiomHolds, normClassExpr_iff, SROIQD.holds]
  | classAssertion c ind =>
    cases ind with
    | anonymous _ _ => simp [rawQueryToInclusions] at h
    | named a =>
      simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
      simp only [axiomHolds, List.mem_singleton, forall_eq, normClassExpr_iff, SROIQD.holds]
  | objectAssertion r ind1 ind2 =>
    cases ind1 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named a =>
    cases ind2 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named b =>
    simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_singleton, forall_eq, Concept.hasValue, SROIQD.holds, oriented_iff]
    exact ⟨fun hr => ⟨i.individuals (.named b), hr, rfl⟩,
           fun ⟨_, hy, heq⟩ => heq ▸ hy⟩
  | negativeObjectAssertion r ind1 ind2 =>
    cases ind1 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named a =>
    cases ind2 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named b =>
    simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_singleton, forall_eq, Concept.hasValue, Concept.dual,
      SROIQD.holds, oriented_iff]
    exact ⟨fun hnr y hy heq => hnr (heq ▸ hy),
           fun h hnr => h _ hnr rfl⟩
  | dataAssertion dp ind l =>
    cases ind with
    | anonymous _ _ => simp [rawQueryToInclusions] at h
    | named a =>
      simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
      simp only [axiomHolds, List.mem_singleton, forall_eq, SROIQD.holds]
  | negativeDataAssertion dp ind l =>
    cases ind with
    | anonymous _ _ => simp [rawQueryToInclusions] at h
    | named a =>
      simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
      simp only [axiomHolds, List.mem_singleton, forall_eq, SROIQD.holds]
  | sameIndividuals inds =>
    rcases inds with _ | ⟨ind1, _ | ⟨ind2, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    cases ind1 with | anonymous _ _ => simp at h | named a =>
    cases ind2 with | anonymous _ _ => simp at h | named b =>
    simp only [Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, SROIQD.holds]
    constructor
    · intro hs
      exact hs (.named a) (Or.inl rfl) (.named b) (Or.inr rfl)
    · intro hab u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact hab
      · exact hab.symm
      · rfl
  | differentIndividuals inds =>
    rcases inds with _ | ⟨ind1, _ | ⟨ind2, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    cases ind1 with | anonymous _ _ => simp at h | named a =>
    cases ind2 with | anonymous _ _ => simp at h | named b =>
    simp only [Option.some.injEq] at h; subst h
    simp [axiomHolds, SROIQD.holds]
  | _ => simp [rawQueryToInclusions] at h

private theorem rawQueryToInclusions_holds_iff_with {dm : DatatypeMap}
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d) (i : Interpretation dm)
    {ax : Axiom} {qs : List Inclusion} (h : rawQueryToInclusions ax = some qs) :
    axiomHolds i ax ↔ ∀ q ∈ qs, ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup := by
  cases ax with
  | subClassOf a b =>
    simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_singleton, forall_eq, normClassExpr_iff_with lower]
  | equivalentClasses cs =>
    rcases cs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    subst h
    simp only [axiomHolds, List.mem_cons, List.not_mem_nil, or_false, normClassExpr_iff_with lower]
    constructor
    · intro heq q hq x hx
      rcases hq with rfl | rfl
      · exact (heq a (Or.inl rfl) b (Or.inr rfl) x).mp hx
      · exact (heq b (Or.inr rfl) a (Or.inl rfl) x).mp hx
    · intro hinc c1 hc1 c2 hc2 x
      have hab := hinc ⟨normClassExpr a, normClassExpr b⟩ (Or.inl rfl) x
      have hba := hinc ⟨normClassExpr b, normClassExpr a⟩ (Or.inr rfl) x
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · exact Iff.rfl
      · exact ⟨hab, hba⟩
      · exact ⟨hba, hab⟩
      · exact Iff.rfl
  | disjointClasses cs =>
    rcases cs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    subst h
    simp [axiomHolds, normClassExpr_iff_with lower, SROIQD.holds]
  | classAssertion c ind =>
    cases ind with
    | anonymous _ _ => simp [rawQueryToInclusions] at h
    | named a =>
      simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
      simp only [axiomHolds, List.mem_singleton, forall_eq, normClassExpr_iff_with lower, SROIQD.holds]
  | objectAssertion r ind1 ind2 =>
    cases ind1 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named a =>
    cases ind2 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named b =>
    simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_singleton, forall_eq, Concept.hasValue, SROIQD.holds, oriented_iff]
    exact ⟨fun hr => ⟨i.individuals (.named b), hr, rfl⟩,
           fun ⟨_, hy, heq⟩ => heq ▸ hy⟩
  | negativeObjectAssertion r ind1 ind2 =>
    cases ind1 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named a =>
    cases ind2 with | anonymous _ _ => simp [rawQueryToInclusions] at h | named b =>
    simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_singleton, forall_eq, Concept.hasValue, Concept.dual,
      SROIQD.holds, oriented_iff]
    exact ⟨fun hnr y hy heq => hnr (heq ▸ hy),
           fun h hnr => h _ hnr rfl⟩
  | dataAssertion dp ind l =>
    cases ind with
    | anonymous _ _ => simp [rawQueryToInclusions] at h
    | named a =>
      simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
      simp only [axiomHolds, List.mem_singleton, forall_eq, SROIQD.holds]
  | negativeDataAssertion dp ind l =>
    cases ind with
    | anonymous _ _ => simp [rawQueryToInclusions] at h
    | named a =>
      simp only [rawQueryToInclusions, Option.some.injEq] at h; subst h
      simp only [axiomHolds, List.mem_singleton, forall_eq, SROIQD.holds]
  | sameIndividuals inds =>
    rcases inds with _ | ⟨ind1, _ | ⟨ind2, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    cases ind1 with | anonymous _ _ => simp at h | named a =>
    cases ind2 with | anonymous _ _ => simp at h | named b =>
    simp only [Option.some.injEq] at h; subst h
    simp only [axiomHolds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, SROIQD.holds]
    constructor
    · intro hs
      exact hs (.named a) (Or.inl rfl) (.named b) (Or.inr rfl)
    · intro hab u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact hab
      · exact hab.symm
      · rfl
  | differentIndividuals inds =>
    rcases inds with _ | ⟨ind1, _ | ⟨ind2, _ | _⟩⟩ <;> simp [rawQueryToInclusions] at h
    cases ind1 with | anonymous _ _ => simp at h | named a =>
    cases ind2 with | anonymous _ _ => simp at h | named b =>
    simp only [Option.some.injEq] at h; subst h
    simp [axiomHolds, SROIQD.holds]
  | _ => simp [rawQueryToInclusions] at h

private theorem unfoldAxiom_fwd_iff {i : Interpretation dm} {defs : DatatypeDefs}
    (hdefs : DefsHold i defs) {ax ax' : Axiom} (h : unfoldAxiom defs ax = some (some ax')) :
    axiomHolds i ax' ↔ axiomHolds i ax := by
  refine ⟨fun hax' => ?_, unfoldAxiom_fwd hdefs h⟩
  cases ax with
  | datatypeDefinition _ _ => simp [unfoldAxiom] at h
  | subClassOf a b =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, heq⟩ := Option.map_eq_some_iff.mp h2; cases heq
    exact fun x hx => (unfoldClassExpr_fwd hdefs hb x).mp (hax' x ((unfoldClassExpr_fwd hdefs ha x).mpr hx))
  | equivalentClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨hf, _, _⟩ := mapM_unfoldClassExpr (i1 := i) (i2 := i) rfl hcs
      (fun c c' hc x => (unfoldClassExpr_fwd hdefs hc x).symm)
    intro a ha b hb x
    obtain ⟨a', ha', hia⟩ := hf a ha
    obtain ⟨b', hb', hib⟩ := hf b hb
    exact (hia x).trans ((hax' a' ha' b' hb' x).trans (hib x).symm)
  | disjointClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨_, _, hpw⟩ := mapM_unfoldClassExpr (i1 := i) (i2 := i) rfl hcs
      (fun c c' hc x => (unfoldClassExpr_fwd hdefs hc x).symm)
    exact (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mpr hax'
  | disjointUnion head cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨hf, hb, hpw⟩ := mapM_unfoldClassExpr (i1 := i) (i2 := i) rfl hcs
      (fun c c' hc x => (unfoldClassExpr_fwd hdefs hc x).symm)
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨c, hc, hcx⟩ => ?_⟩,
      (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mpr hax'.2⟩
    · obtain ⟨c', hc', hcx⟩ := (hax'.1 x).mp hx
      obtain ⟨c, hc, hi⟩ := hb c' hc'
      exact ⟨c, hc, (hi x).mpr hcx⟩
    · obtain ⟨c', hc', hi⟩ := hf c hc
      exact (hax'.1 x).mpr ⟨c', hc', (hi x).mp hcx⟩
  | objectPropertyDomain r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_fwd hdefs hc x).mp (hax' x y hxy)
  | objectPropertyRange r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_fwd hdefs hc y).mp (hax' x y hxy)
  | dataPropertyDomain dp c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_fwd hdefs hc x).mp (hax' x y hxy)
  | dataPropertyRange dp d =>
    obtain ⟨d', hd, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd
      exact fun x y hxy => (expandRange_iff hdefs _ d y).mp (hax' x y hxy)
  | hasKey c rs ds =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hx hy hnx hny ho hd =>
      hax' x y ((unfoldClassExpr_fwd hdefs hc x).mpr hx) ((unfoldClassExpr_fwd hdefs hc y).mpr hy) hnx hny ho hd
  | classAssertion c a =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact (unfoldClassExpr_fwd hdefs hc _).mp hax'
  | _ => simp [unfoldAxiom] at h; subst h; exact hax'

theorem unfoldAxiom_bwd_iff (i : Interpretation dm) {defs : DatatypeDefs}
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, dm.builtin t → defs.lookup t = none)
    {ax ax' : Axiom} (h : unfoldAxiom defs ax = some (some ax')) :
    axiomHolds (withExpandedDefs i defs hlit hbi) ax ↔ axiomHolds i ax' := by
  refine ⟨fun hax => ?_, unfoldAxiom_bwd i hlit hbi h⟩
  cases ax with
  | datatypeDefinition _ _ => simp [unfoldAxiom] at h
  | subClassOf a b =>
    obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, heq⟩ := Option.map_eq_some_iff.mp h2; cases heq
    exact fun x hx => (unfoldClassExpr_bwd i hlit hbi hb x).mp (hax x ((unfoldClassExpr_bwd i hlit hbi ha x).mpr hx))
  | equivalentClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨_, hb, _⟩ := mapM_unfoldClassExpr (i1 := withExpandedDefs i defs hlit hbi) (i2 := i) rfl hcs
      (fun c c' hc x => unfoldClassExpr_bwd i hlit hbi hc x)
    intro a' ha' b' hb' x
    obtain ⟨a, ha, hia⟩ := hb a' ha'
    obtain ⟨b, hbm, hib⟩ := hb b' hb'
    exact (hia x).symm.trans ((hax a ha b hbm x).trans (hib x))
  | disjointClasses cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨_, _, hpw⟩ := mapM_unfoldClassExpr (i1 := withExpandedDefs i defs hlit hbi) (i2 := i) rfl hcs
      (fun c c' hc x => unfoldClassExpr_bwd i hlit hbi hc x)
    exact (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mp hax
  | disjointUnion head cs =>
    obtain ⟨cs', hcs, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    obtain ⟨hf, hb, hpw⟩ := mapM_unfoldClassExpr (i1 := withExpandedDefs i defs hlit hbi) (i2 := i) rfl hcs
      (fun c c' hc x => unfoldClassExpr_bwd i hlit hbi hc x)
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨c', hc', hcx⟩ => ?_⟩,
      (hpw _ _ fun _ _ _ _ h1 h2 => forall_congr' fun x => not_congr (and_congr (h1 x) (h2 x))).mp hax.2⟩
    · obtain ⟨c, hc, hcx⟩ := (hax.1 x).mp hx
      obtain ⟨c', hc', hi⟩ := hf c hc
      exact ⟨c', hc', (hi x).mp hcx⟩
    · obtain ⟨c, hc, hi⟩ := hb c' hc'
      exact (hax.1 x).mpr ⟨c, hc, (hi x).mpr hcx⟩
  | objectPropertyDomain r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_bwd i hlit hbi hc x).mp (hax x y hxy)
  | objectPropertyRange r c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_bwd i hlit hbi hc y).mp (hax x y hxy)
  | dataPropertyDomain dp c =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hxy => (unfoldClassExpr_bwd i hlit hbi hc x).mp (hax x y hxy)
  | dataPropertyRange dp d =>
    obtain ⟨d', hd, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    unfold unfoldDataRange at hd
    cases hdef : hasDefinedDatatype defs (expandRange defs (defs.length + 1) d) with
    | true => simp [hdef] at hd
    | false =>
      simp only [hdef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      exact fun x y hxy => (withExpandedDefs_dataHolds i hlit hbi d y hdef).mp (hax x y hxy)
  | hasKey c rs ds =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact fun x y hx hy hnx hny ho hd =>
      hax x y ((unfoldClassExpr_bwd i hlit hbi hc x).mpr hx) ((unfoldClassExpr_bwd i hlit hbi hc y).mpr hy) hnx hny ho hd
  | classAssertion c a =>
    obtain ⟨c', hc, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact (unfoldClassExpr_bwd i hlit hbi hc _).mp hax
  | subObjectPropertyChain rs s =>
    simp [unfoldAxiom] at h; subst h
    have hrp : ∀ (ps : List ObjectProperty) (x y : i.Object),
        rolePath i ps x y → rolePath (withExpandedDefs i defs hlit hbi) ps x y := fun ps => by
      induction ps with
      | nil => intro _ _ hp; exact hp
      | cons r tail ih =>
        intro x y ⟨z, hxz, hzy⟩
        exact ⟨z, hxz, ih z y hzy⟩
    exact fun x y hp => hax x y (hrp rs x y hp)
  | _ => simp [unfoldAxiom] at h; subst h; exact hax

private theorem normalizeWithDefs_props {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (hnorm : normalizeWithDefs o = some (defs, p)) :
    ∃ o' : Ontology,
      unfoldOntology o = some (defs, o') ∧
      normalize o' = some p ∧
      (∀ i : Interpretation datatypeMap, satisfies i o → DefsHold i defs ∧ p.Models i) ∧
      (defs.lookup literalDatatype = none) ∧
      (∀ t, datatypeMap.builtin t → defs.lookup t = none) ∧
      (∀ i : Interpretation datatypeMap, ∀ hlit hbi, p.Models i →
        satisfies (withExpandedDefs i defs hlit hbi) o) := by
  unfold normalizeWithDefs at hnorm
  obtain ⟨⟨defs', o'⟩, huf, h2⟩ := Option.bind_eq_some_iff.mp hnorm
  obtain ⟨p', hnp, heq⟩ := Option.map_eq_some_iff.mp h2
  cases heq
  have huf' := huf
  unfold unfoldOntology at huf
  obtain ⟨defs'', hcd, h3⟩ := Option.bind_eq_some_iff.mp huf
  cases hacyc : defsAcyclic defs'' with
  | false => simp [hacyc] at h3
  | true =>
    simp only [hacyc, ↓reduceIte] at h3
    obtain ⟨axs, hmap, heq2⟩ := Option.map_eq_some_iff.mp h3
    cases heq2
    obtain ⟨hmem, hrev, hlit, hbi⟩ := collectDefs_props hcd
    obtain ⟨hf, hb⟩ := mapM_unfold_mem hmap
    refine ⟨axs.filterMap id, huf', hnp, ?_, hlit, hbi, ?_⟩
    · intro i hsat
      have hdefs : DefsHold i defs := fun d body hl => hsat _ (hmem d body hl)
      have hsat' : satisfies i (axs.filterMap id) := by
        intro ax' hax'
        obtain ⟨opt, hopt, hval⟩ := List.mem_filterMap.mp hax'
        cases opt with
        | none => cases hval
        | some a' =>
          cases hval
          obtain ⟨ax, hax, hufAx⟩ := hb (some ax') hopt
          exact unfoldAxiom_fwd hdefs hufAx (hsat ax hax)
      exact ⟨hdefs, (normalize_satisfies_iff i _ hnp).mp hsat'⟩
    · intro i hlit' hbi' hm
      have hsat' : satisfies i (axs.filterMap id) := (normalize_satisfies_iff i _ hnp).mpr hm
      intro ax hax
      cases ax with
      | datatypeDefinition d body =>
        have hlu := hrev d body hax
        have hno : hasDefinedDatatype defs (expandRange defs defs.length body) = false := by
          have hall := List.all_eq_true.mp hacyc (d, body) (mem_of_lookup_defs hlu)
          simpa using hall
        have hstep : expandRange defs (defs.length + 1) body = expandRange defs defs.length body :=
          expandRange_succ_eq hno
        have hno1 : hasDefinedDatatype defs (expandRange defs (defs.length + 1) body) = false :=
          hstep ▸ hno
        intro y
        change (match defs.lookup d with
          | some b => dataHolds i y (expandRange defs defs.length b)
          | none => i.datatypes d y) ↔ dataHolds (withExpandedDefs i defs hlit' hbi') y body
        rw [hlu, withExpandedDefs_dataHolds i hlit' hbi' body y hno1, hstep]
      | _ =>
        obtain ⟨opt, hopt, hufAx⟩ := hf _ hax
        cases opt with
        | none =>
          obtain ⟨d, b, hEq⟩ := unfoldAxiom_eq_none hufAx
          cases hEq
        | some ax' =>
          exact unfoldAxiom_bwd i hlit' hbi' hufAx
            (hsat' ax' (List.mem_filterMap.mpr ⟨some ax', hopt, rfl⟩))

private theorem dataHolds_withAnonymous_eq (i : Interpretation dm)
    (assign : String → String → i.Object) (y : i.Data) (r : DataRange) :
    dataHolds (i.withAnonymous assign) y r = dataHolds i y r := by
  induction r with
  | datatype _ | oneOf _ | restriction _ _ => rfl
  | complement a ih => exact congrArg Not ih
  | intersection a b iha ihb => exact propext (and_congr (iff_of_eq iha) (iff_of_eq ihb))
  | union a b iha ihb => exact propext (or_congr (iff_of_eq iha) (iff_of_eq ihb))

private theorem unfoldQuery_mem {defs : DatatypeDefs} {q q' : Ontology}
    (h : unfoldQuery defs q = some q') :
    (∀ ax ∈ q, ∃ ax' ∈ q', unfoldAxiom defs ax = some (some ax')) ∧
    (∀ ax' ∈ q', ∃ ax ∈ q, unfoldAxiom defs ax = some (some ax')) := by
  obtain ⟨hf, hb⟩ := mapM_unfold_mem h
  have key : ∀ ax ax', (match unfoldAxiom defs ax with
      | some (some ax') => some ax'
      | _ => none) = some ax' → unfoldAxiom defs ax = some (some ax') := by
    intro ax ax' he
    split at he
    · rename_i a hu; cases he; exact hu
    · cases he
  exact ⟨fun ax hax => let ⟨ax', hm, he⟩ := hf ax hax; ⟨ax', hm, key _ _ he⟩,
    fun ax' hax' => let ⟨ax, hm, he⟩ := hb ax' hax'; ⟨ax, hm, key _ _ he⟩⟩

private theorem unfoldOntology_fwd {o o' : Ontology} {defs : DatatypeDefs}
    (h : unfoldOntology o = some (defs, o')) :
    defs.lookup literalDatatype = none ∧ (∀ t, datatypeMap.builtin t → defs.lookup t = none) ∧
      ∀ (i : Interpretation dm), satisfies i o → DefsHold i defs ∧ satisfies i o' := by
  unfold unfoldOntology at h
  obtain ⟨defs', hcd, h2⟩ := Option.bind_eq_some_iff.mp h
  cases hacyc : defsAcyclic defs' with
  | false => simp [hacyc] at h2
  | true =>
    simp only [hacyc, ↓reduceIte] at h2
    obtain ⟨axs, hmap, heq⟩ := Option.map_eq_some_iff.mp h2
    cases heq
    obtain ⟨hmem, -, hlit, hbi⟩ := collectDefs_props hcd
    obtain ⟨-, hb⟩ := mapM_unfold_mem hmap
    refine ⟨hlit, hbi, fun i hsat => ⟨fun d body hl => hsat _ (hmem d body hl), fun ax' hax' => ?_⟩⟩
    obtain ⟨opt, hopt, hval⟩ := List.mem_filterMap.mp hax'
    cases opt with
    | none => cases hval
    | some a' =>
      cases hval
      obtain ⟨ax, hax, huf⟩ := hb (some ax') hopt
      exact unfoldAxiom_fwd (fun d body hl => hsat _ (hmem d body hl)) huf (hsat ax hax)

private theorem withExpandedDefs_withAnonymous (i : Interpretation dm) {defs : DatatypeDefs}
    (hlit : defs.lookup literalDatatype = none) (hbi : ∀ t, dm.builtin t → defs.lookup t = none)
    (a : String → String → i.Object) :
    (withExpandedDefs i defs hlit hbi).withAnonymous a =
      withExpandedDefs (i.withAnonymous a) defs hlit hbi := by
  have hd : (fun t y => match defs.lookup t with
      | some body => dataHolds i y (expandRange defs defs.length body)
      | none => i.datatypes t y) =
    (fun t y => match defs.lookup t with
      | some body => dataHolds (i.withAnonymous a) y (expandRange defs defs.length body)
      | none => (i.withAnonymous a).datatypes t y) := by
    funext t y
    split
    · exact (dataHolds_withAnonymous_eq i a y _).symm
    · rfl
  simp only [Interpretation.withAnonymous, withExpandedDefs]
  congr 1

/-- Entailment is preserved by unfolding the datatype definitions of the ontology and, with the
    same definitions, of the query. For any datatype map whose built-ins are built-ins of
    `datatypeMap`. -/
theorem unfoldOntology_entails_iff_with
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t) {o o' q q' : Ontology}
    {defs : DatatypeDefs} (h : unfoldOntology o = some (defs, o'))
    (hq : unfoldQuery defs q = some q') :
    Entails dm o q ↔ Entails dm o' q' := by
  obtain ⟨hlit, hbi₀, hfwd⟩ := unfoldOntology_fwd (dm := dm) h
  have hbi : ∀ t, dm.builtin t → defs.lookup t = none := fun t ht => hbi₀ t (builtin t ht)
  obtain ⟨hqf, hqb⟩ := unfoldQuery_mem hq
  constructor
  · rintro hE i ⟨a, hsat'⟩
    let k := withExpandedDefs i defs hlit hbi
    obtain ⟨_, _, hsatO⟩ := unfoldOntology_satisfies_bwd builtin h (i.withAnonymous a) hsat'
    obtain ⟨b, hsatQ⟩ := hE k ⟨a, by rw [withExpandedDefs_withAnonymous]; exact hsatO⟩
    refine ⟨b, fun ax' hax' => ?_⟩
    obtain ⟨ax, hax, huf⟩ := hqb ax' hax'
    have hk := hsatQ ax hax
    rw [withExpandedDefs_withAnonymous] at hk
    exact (unfoldAxiom_bwd_iff (i.withAnonymous b) hlit hbi huf).mp hk
  · rintro hE i ⟨a, hsat⟩
    obtain ⟨hdefs, hsat'⟩ := hfwd (i.withAnonymous a) hsat
    obtain ⟨b, hsatQ'⟩ := hE i ⟨a, hsat'⟩
    have hdefsB : DefsHold (i.withAnonymous b) defs := fun d body hl y => by
      have h1 := hdefs d body hl y
      have e1 := dataHolds_withAnonymous_eq i a y body
      have e2 := dataHolds_withAnonymous_eq i b y body
      change i.datatypes d y ↔ _ at h1 ⊢
      rw [e2]; rw [e1] at h1; exact h1
    refine ⟨b, fun ax hax => ?_⟩
    obtain ⟨ax', hax', huf⟩ := hqf ax hax
    exact (unfoldAxiom_fwd_iff hdefsB huf).mp (hsatQ' ax' hax')

/-- The witness ontology `⊤ ⊑ ∃ owl:topObjectProperty.e` with `base` is satisfiable iff some
    model of the normalized base has an element in a query inclusion's left side and not in its
    right side, where the inclusions come from `e ⊑ ⊥`. Anonymous individuals are allowed: the
    same interpretation is used throughout. -/
theorem normalizeWithDefs_witness_sat_iff {base : Ontology} {defs : DatatypeDefs} {p : Problem}
    {e : ClassExpr} {qs : List Inclusion}
    (hnorm : normalizeWithDefs base = some (defs, p))
    (hq : queryToInclusions defs (.subClassOf e (.named nothing)) = some qs) :
    Satisfiable datatypeMap
        (.subClassOf (.named thing) (.objectSome (.named topObjectProperty) e) :: base) ↔
      ∃ i : Interpretation datatypeMap, p.Models i ∧
        ∃ q ∈ qs, ∃ x, SROIQD.holds i x q.sub ∧ ¬ SROIQD.holds i x q.sup := by
  obtain ⟨o', _, _, hfwd, hlit, hbi, hbwd⟩ := normalizeWithDefs_props hnorm
  unfold queryToInclusions at hq
  obtain ⟨opt, hufQ, hraw⟩ := Option.bind_eq_some_iff.mp hq
  cases opt with
  | none => cases hraw
  | some qAx' =>
    have hqHolds : ∀ i : Interpretation datatypeMap,
        axiomHolds i qAx' ↔ ∀ q ∈ qs, ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup :=
      fun i => rawQueryToInclusions_holds_iff i hraw
    have hW : ∀ i : Interpretation datatypeMap,
        axiomHolds i (.subClassOf (.named thing) (.objectSome (.named topObjectProperty) e)) ↔
          ¬ axiomHolds i (.subClassOf e (.named nothing)) := by
      intro i
      simp only [axiomHolds, classHolds, objectHolds, i.topObjectExt, true_and]
      constructor
      · intro h hall
        obtain ⟨x⟩ := i.objectNonempty
        obtain ⟨y, hy⟩ := h x (i.thingExt x)
        exact i.nothingExt y (hall y hy)
      · intro h _ _
        exact Classical.byContradiction fun hn => h fun y hy => (hn ⟨y, hy⟩).elim
    constructor
    · rintro ⟨i, assign, hsat⟩
      let j := i.withAnonymous assign
      have hsatO : satisfies j base := fun ax hax => hsat ax (List.mem_cons_of_mem _ hax)
      have hWj := hsat _ (List.mem_cons_self ..)
      obtain ⟨hdefs, hm⟩ := hfwd j hsatO
      have hnq : ¬ axiomHolds j qAx' := fun h =>
        (hW j).mp hWj ((unfoldAxiom_fwd_iff hdefs hufQ).mp h)
      rw [hqHolds] at hnq
      refine ⟨j, hm, Classical.byContradiction fun hno => hnq fun q hqm x hs =>
        Classical.byContradiction fun hns => hno ⟨q, hqm, x, hs, hns⟩⟩
    · rintro ⟨i, hm, q, hqm, x, hs, hns⟩
      have hnq' : ¬ axiomHolds i qAx' := fun h => hns ((hqHolds i).mp h q hqm x hs)
      have hnq : ¬ axiomHolds (withExpandedDefs i defs hlit hbi) (.subClassOf e (.named nothing)) :=
        fun h => hnq' ((unfoldAxiom_bwd_iff i hlit hbi hufQ).mp h)
      have hsatO := hbwd i hlit hbi hm
      refine ⟨withExpandedDefs i defs hlit hbi, satisfies_models fun ax hax => ?_⟩
      rcases List.mem_cons.mp hax with rfl | hax'
      · exact (hW _).mpr hnq
      · exact hsatO ax hax'

/-- `normalizeWithDefs_witness_sat_iff` under any datatype map the normalization is exact for
    (`realDatatypeMap` among them). -/
theorem normalizeWithDefs_witness_sat_iff_with {dm : DatatypeMap}
    (builtin : ∀ t, dm.builtin t → datatypeMap.builtin t)
    (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
      dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d)
    {base : Ontology} {defs : DatatypeDefs} {p : Problem}
    {e : ClassExpr} {qs : List Inclusion}
    (hnorm : normalizeWithDefs base = some (defs, p))
    (hq : queryToInclusions defs (.subClassOf e (.named nothing)) = some qs) :
    Satisfiable dm
        (.subClassOf (.named thing) (.objectSome (.named topObjectProperty) e) :: base) ↔
      ∃ i : Interpretation dm, p.Models i ∧
        ∃ q ∈ qs, ∃ x, SROIQD.holds i x q.sub ∧ ¬ SROIQD.holds i x q.sup := by
  have huf : ∃ o', unfoldOntology base = some (defs, o') := by
    unfold normalizeWithDefs at hnorm
    obtain ⟨⟨defs', o'⟩, huf, h2⟩ := Option.bind_eq_some_iff.mp hnorm
    obtain ⟨p', -, heq⟩ := Option.map_eq_some_iff.mp h2
    cases heq
    exact ⟨o', huf⟩
  obtain ⟨o', huf⟩ := huf
  unfold queryToInclusions at hq
  obtain ⟨opt, hufQ, hraw⟩ := Option.bind_eq_some_iff.mp hq
  cases opt with
  | none => cases hraw
  | some qAx' =>
    have hqHolds : ∀ i : Interpretation dm,
        axiomHolds i qAx' ↔ ∀ q ∈ qs, ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup :=
      fun i => rawQueryToInclusions_holds_iff_with lower i hraw
    have hW : ∀ i : Interpretation dm,
        axiomHolds i (.subClassOf (.named thing) (.objectSome (.named topObjectProperty) e)) ↔
          ¬ axiomHolds i (.subClassOf e (.named nothing)) := by
      intro i
      simp only [axiomHolds, classHolds, objectHolds, i.topObjectExt, true_and]
      constructor
      · intro h hall
        obtain ⟨x⟩ := i.objectNonempty
        obtain ⟨y, hy⟩ := h x (i.thingExt x)
        exact i.nothingExt y (hall y hy)
      · intro h _ _
        exact Classical.byContradiction fun hn => h fun y hy => (hn ⟨y, hy⟩).elim
    constructor
    · rintro ⟨i, assign, hsat⟩
      let j := i.withAnonymous assign
      have hsatO : satisfies j base := fun ax hax => hsat ax (List.mem_cons_of_mem _ hax)
      have hWj := hsat _ (List.mem_cons_self ..)
      have hdefs := ((unfoldOntology_fwd (dm := dm) huf).2.2 j hsatO).1
      have hm := normalizeWithDefs_satisfies_fwd_with lower hnorm j hsatO
      have hnq : ¬ axiomHolds j qAx' := fun h =>
        (hW j).mp hWj ((unfoldAxiom_fwd_iff hdefs hufQ).mp h)
      rw [hqHolds] at hnq
      refine ⟨j, hm, Classical.byContradiction fun hno => hnq fun q hqm x hs =>
        Classical.byContradiction fun hns => hno ⟨q, hqm, x, hs, hns⟩⟩
    · rintro ⟨i, hm, q, hqm, x, hs, hns⟩
      obtain ⟨hlit, hbi, hsatO⟩ := normalizeWithDefs_satisfies_bwd_with builtin lower hnorm i hm
      have hnq' : ¬ axiomHolds i qAx' := fun h => hns ((hqHolds i).mp h q hqm x hs)
      have hnq : ¬ axiomHolds (withExpandedDefs i defs hlit hbi) (.subClassOf e (.named nothing)) :=
        fun h => hnq' ((unfoldAxiom_bwd_iff i hlit hbi hufQ).mp h)
      refine ⟨withExpandedDefs i defs hlit hbi, satisfies_models fun ax hax => ?_⟩
      rcases List.mem_cons.mp hax with rfl | hax'
      · exact (hW _).mpr hnq
      · exact hsatO ax hax'

theorem query_entails_iff_inclusions {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    {qAx : Axiom} {qs : List Inclusion}
    (hnorm : normalizeWithDefs o = some (defs, p))
    (hq : queryToInclusions defs qAx = some qs)
    (hnoAnon : ∀ q ∈ qs, q.sub.hasNoAnon = true ∧ q.sup.hasNoAnon = true) :
    (Entails datatypeMap o [qAx] ↔
      ∀ q ∈ qs, Entails datatypeMap p.toOntology [.subClassOf q.sub.toClassExpr q.sup.toClassExpr]) ∧
    (Satisfiable datatypeMap (qAx :: o) ↔
      ∃ i : Interpretation datatypeMap, p.Models i ∧ ∀ q ∈ qs, ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup) := by
  obtain ⟨o', _, _, hfwd, hlit, hbi, hbwd⟩ := normalizeWithDefs_props hnorm
  unfold queryToInclusions at hq
  obtain ⟨opt, hufQ, hraw⟩ := Option.bind_eq_some_iff.mp hq
  cases opt with
  | none => cases hraw
  | some qAx' =>
    have hqHolds : ∀ i : Interpretation datatypeMap,
        axiomHolds i qAx' ↔ ∀ q ∈ qs, ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup :=
      fun i => rawQueryToInclusions_holds_iff i hraw
    constructor
    · constructor
      · intro hent q hqMem i ⟨assign, hsatP⟩
        let j := i.withAnonymous assign
        have hm : p.Models j := (satisfies_toOntology_iff j p).mp hsatP
        let j' := withExpandedDefs j defs hlit hbi
        have hsatO : satisfies j' o := hbwd j hlit hbi hm
        obtain ⟨assign', hqSat⟩ := hent j' (satisfies_models hsatO)
        have hcomm : j'.withAnonymous assign' = withExpandedDefs (j.withAnonymous assign') defs hlit hbi := by
          dsimp only [j', Interpretation.withAnonymous, withExpandedDefs]
          congr 1; funext t y
          cases defs.lookup t with
          | none => rfl
          | some body => exact (dataHolds_withAnonymous_eq j assign' y _).symm
        have hqAx : axiomHolds (withExpandedDefs (j.withAnonymous assign') defs hlit hbi) qAx :=
          hcomm ▸ hqSat qAx (List.mem_singleton_self _)
        have hqAx' : axiomHolds (j.withAnonymous assign') qAx' :=
          (unfoldAxiom_bwd_iff (j.withAnonymous assign') hlit hbi hufQ).mp hqAx
        have hinc : ∀ x, SROIQD.holds (j.withAnonymous assign') x q.sub →
            SROIQD.holds (j.withAnonymous assign') x q.sup :=
          (hqHolds (j.withAnonymous assign')).mp hqAx' q hqMem
        have ⟨hsubNo, hsupNo⟩ := hnoAnon q hqMem
        refine ⟨assign, fun ax hax => ?_⟩
        rw [List.mem_singleton.mp hax]
        intro x hx
        rw [toClassExpr_iff] at hx ⊢
        have hx' := (holds_withAnonymous_of_noAnon j assign' x q.sub hsubNo).mpr hx
        exact (holds_withAnonymous_of_noAnon j assign' x q.sup hsupNo).mp (hinc x hx')
      · intro hall i ⟨assign, hsatO⟩
        let j := i.withAnonymous assign
        obtain ⟨hdefs, hm⟩ := hfwd j hsatO
        have hmodP : models j p.toOntology :=
          satisfies_models ((satisfies_toOntology_iff j p).mpr hm)
        have hallJ : ∀ q ∈ qs, ∀ x, SROIQD.holds j x q.sub → SROIQD.holds j x q.sup := by
          intro q hqMem x hx
          obtain ⟨assign', hqSat⟩ := hall q hqMem j hmodP
          have hax := hqSat _ (List.mem_singleton_self _)
          have ⟨hsubNo, hsupNo⟩ := hnoAnon q hqMem
          have hx' : classHolds (j.withAnonymous assign') x q.sub.toClassExpr :=
            (toClassExpr_iff (j.withAnonymous assign') x q.sub).mpr
              ((holds_withAnonymous_of_noAnon j assign' x q.sub hsubNo).mpr hx)
          have hy' := (toClassExpr_iff (j.withAnonymous assign') x q.sup).mp (hax x hx')
          exact (holds_withAnonymous_of_noAnon j assign' x q.sup hsupNo).mp hy'
        have hqAx' : axiomHolds j qAx' := (hqHolds j).mpr hallJ
        have hqAx : axiomHolds j qAx := (unfoldAxiom_fwd_iff hdefs hufQ).mp hqAx'
        exact ⟨assign, fun ax hax => (List.mem_singleton.mp hax) ▸ hqAx⟩
    · constructor
      · rintro ⟨i, assign, hsat⟩
        let j := i.withAnonymous assign
        have hsatO : satisfies j o := fun ax hax => hsat ax (List.mem_cons_of_mem _ hax)
        have hqAx : axiomHolds j qAx := hsat qAx (List.mem_cons_self ..)
        obtain ⟨hdefs, hm⟩ := hfwd j hsatO
        have hqAx' : axiomHolds j qAx' := (unfoldAxiom_fwd_iff hdefs hufQ).mpr hqAx
        exact ⟨j, hm, (hqHolds j).mp hqAx'⟩
      · rintro ⟨i, hm, hall⟩
        let j' := withExpandedDefs i defs hlit hbi
        have hsatO : satisfies j' o := hbwd i hlit hbi hm
        have hqAx' : axiomHolds i qAx' := (hqHolds i).mpr hall
        have hqAx : axiomHolds j' qAx := (unfoldAxiom_bwd_iff i hlit hbi hufQ).mpr hqAx'
        exact ⟨j', satisfies_models fun ax hax =>
          (List.mem_cons.mp hax).elim (fun e => e ▸ hqAx) (hsatO ax)⟩

theorem checkFreshClass_iff (X : IRI) (o q : Ontology) :
    checkFreshClass X o q = true ↔
      (thing == X) = false ∧ (nothing == X) = false ∧
      ontologyUsesClass X o = false ∧ ontologyUsesClass X q = false := by
  simp [checkFreshClass, and_assoc]

/-- Internal auxiliary class extensions never alter named-individual membership
    (`i.named`), preserving `HasKey` semantics identically. -/
theorem withClass_named {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) (x : i.Object) :
    (withClass i X hthing hnothing P).named x ↔ i.named x := Iff.rfl

private theorem dataHolds_withClass_eq {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) (y : i.Data) (r : DataRange) :
    dataHolds (withClass i X hthing hnothing P) y r = dataHolds i y r := by
  induction r with
  | datatype _ | oneOf _ | restriction _ _ => rfl
  | complement a ih => exact congrArg Not ih
  | intersection a b iha ihb => exact propext (and_congr (iff_of_eq iha) (iff_of_eq ihb))
  | union a b iha ihb => exact propext (or_congr (iff_of_eq iha) (iff_of_eq ihb))

private theorem rolePath_withClass_iff {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) (rs : List ObjectProperty) (x y : i.Object) :
    rolePath (withClass i X hthing hnothing P) rs x y ↔ rolePath i rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r tail ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

theorem classHolds_withClass_self {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) (x : i.Object) :
    classHolds (withClass i X hthing hnothing P) x (.named X) ↔ P x := by
  simp [classHolds]

theorem classHolds_withClass_of_not_uses {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) {c : ClassExpr} (h : exprUsesClass X c = false) (x : i.Object) :
    classHolds (withClass i X hthing hnothing P) x c ↔ classHolds i x c := by
  induction c generalizing x with
  | named iri =>
    simp only [exprUsesClass] at h
    simp [classHolds, h]
  | complement a ih =>
    simp only [exprUsesClass] at h
    exact not_congr (ih h x)
  | intersection a b iha ihb =>
    simp only [exprUsesClass, Bool.or_eq_false_iff] at h
    exact and_congr (iha h.1 x) (ihb h.2 x)
  | union a b iha ihb =>
    simp only [exprUsesClass, Bool.or_eq_false_iff] at h
    exact or_congr (iha h.1 x) (ihb h.2 x)
  | oneOf _ | objectValue _ _ | objectSelf _ | dataValue _ _ => rfl
  | objectSome r a ih =>
    simp only [exprUsesClass] at h
    exact exists_congr fun y => and_congr Iff.rfl (ih h y)
  | objectAll r a ih =>
    simp only [exprUsesClass] at h
    exact forall_congr' fun y => imp_congr Iff.rfl (ih h y)
  | objectMin n r a ih =>
    simp only [exprUsesClass] at h
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih h y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih h y).mpr (hp y hy).2⟩⟩⟩
  | objectMax n r a ih =>
    simp only [exprUsesClass] at h
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih h y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih h y).mpr (hp y hy).2⟩⟩⟩
  | objectExact n r a ih =>
    simp only [exprUsesClass] at h
    have hAt : ∀ k, AtLeast k (fun y => objectHolds (withClass i X hthing hnothing P) r x y ∧
            classHolds (withClass i X hthing hnothing P) y a) ↔
        AtLeast k (fun y => objectHolds i r x y ∧ classHolds i y a) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih h y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih h y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))
  | dataSome dp d =>
    exact exists_congr fun y => and_congr Iff.rfl (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d))
  | dataAll dp d =>
    exact forall_congr' fun y => imp_congr Iff.rfl (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d))
  | dataMin n dp d =>
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d)).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d)).mpr (hp y hy).2⟩⟩⟩
  | dataMax n dp d =>
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d)).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d)).mpr (hp y hy).2⟩⟩⟩
  | dataExact n dp d =>
    have hAt : ∀ k, AtLeast k (fun y => (withClass i X hthing hnothing P).dataProperties dp x y ∧
            dataHolds (withClass i X hthing hnothing P) y d) ↔
        AtLeast k (fun y => i.dataProperties dp x y ∧ dataHolds i y d) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d)).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d)).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))

private theorem pairwise_classHolds_withClass {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) {cs : List ClassExpr}
    (h : cs.any (exprUsesClass X) = false) :
    (cs.Pairwise fun a b => ∀ x, ¬ (classHolds (withClass i X hthing hnothing P) x a ∧
        classHolds (withClass i X hthing hnothing P) x b)) ↔
    (cs.Pairwise fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.pairwise_cons]
    refine and_congr (forall₂_congr fun d hd => forall_congr' fun x => not_congr ?_) (ih h.2)
    have hdNo : exprUsesClass X d = false := by
      cases hdu : exprUsesClass X d with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (h.2 ▸ List.any_eq_true.mpr ⟨d, hd, hdu⟩))
    exact and_congr (classHolds_withClass_of_not_uses i X hthing hnothing P h.1 x)
      (classHolds_withClass_of_not_uses i X hthing hnothing P hdNo x)

theorem axiomHolds_withClass_of_not_uses {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) {ax : Axiom} (h : axiomUsesClass X ax = false) :
    axiomHolds (withClass i X hthing hnothing P) ax ↔ axiomHolds i ax := by
  cases ax with
  | subClassOf a b =>
    simp only [axiomUsesClass, Bool.or_eq_false_iff] at h
    exact forall_congr' fun x => imp_congr
      (classHolds_withClass_of_not_uses i X hthing hnothing P h.1 x)
      (classHolds_withClass_of_not_uses i X hthing hnothing P h.2 x)
  | equivalentClasses cs =>
    simp only [axiomUsesClass] at h
    have hmem : ∀ c ∈ cs, exprUsesClass X c = false := fun c hc => by
      cases hcu : exprUsesClass X c with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (h ▸ List.any_eq_true.mpr ⟨c, hc, hcu⟩))
    exact forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun x =>
      iff_congr (classHolds_withClass_of_not_uses i X hthing hnothing P (hmem a ha) x)
        (classHolds_withClass_of_not_uses i X hthing hnothing P (hmem b hb) x)
  | disjointClasses cs =>
    simp only [axiomUsesClass] at h
    exact pairwise_classHolds_withClass i X hthing hnothing P h
  | disjointUnion head cs =>
    simp only [axiomUsesClass, Bool.or_eq_false_iff] at h
    have hmem : ∀ c ∈ cs, exprUsesClass X c = false := fun c hc => by
      cases hcu : exprUsesClass X c with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (h.2 ▸ List.any_eq_true.mpr ⟨c, hc, hcu⟩))
    refine and_congr (forall_congr' fun x => iff_congr ?_ ?_) (pairwise_classHolds_withClass i X hthing hnothing P h.2)
    · simp [h.1]
    · exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, hc, (classHolds_withClass_of_not_uses i X hthing hnothing P (hmem c hc) x).mp hx⟩,
             fun ⟨c, hc, hx⟩ => ⟨c, hc, (classHolds_withClass_of_not_uses i X hthing hnothing P (hmem c hc) x).mpr hx⟩⟩
  | objectPropertyDomain r c =>
    simp only [axiomUsesClass] at h
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withClass_of_not_uses i X hthing hnothing P h x)
  | objectPropertyRange r c =>
    simp only [axiomUsesClass] at h
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withClass_of_not_uses i X hthing hnothing P h y)
  | dataPropertyDomain dp c =>
    simp only [axiomUsesClass] at h
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withClass_of_not_uses i X hthing hnothing P h x)
  | dataPropertyRange dp d =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d))
  | datatypeDefinition dt d =>
    exact forall_congr' fun y => iff_congr Iff.rfl (iff_of_eq (dataHolds_withClass_eq i X hthing hnothing P y d))
  | hasKey c os ds =>
    simp only [axiomUsesClass] at h
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (classHolds_withClass_of_not_uses i X hthing hnothing P h x)
        (imp_congr (classHolds_withClass_of_not_uses i X hthing hnothing P h y) Iff.rfl)
  | classAssertion c a =>
    simp only [axiomUsesClass] at h
    exact classHolds_withClass_of_not_uses i X hthing hnothing P h (i.individuals a)
  | subObjectPropertyChain rs s =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (rolePath_withClass_iff i X hthing hnothing P rs x y) Iff.rfl
  | _ => rfl

theorem satisfies_withClass_of_not_uses {D : DatatypeMap} (i : Interpretation D)
    (X : IRI) (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) {o : Ontology} (h : ontologyUsesClass X o = false) :
    satisfies (withClass i X hthing hnothing P) o ↔ satisfies i o := by
  have hmem : ∀ ax ∈ o, axiomUsesClass X ax = false := fun ax hax => by
    cases hau : axiomUsesClass X ax with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (h ▸ List.any_eq_true.mpr ⟨ax, hax, hau⟩))
  exact forall₂_congr fun ax hax => axiomHolds_withClass_of_not_uses i X hthing hnothing P (hmem ax hax)

/-- Model extension for definitional normalization: any model `i` of `o` extends
    along fresh class `X` (`X ∉ o`, `X ∉ D`) to a model of `(X ≡ D) :: o`. -/
theorem definitional_model_extension {D : DatatypeMap} (i : Interpretation D)
    {X : IRI} {defExpr : ClassExpr} {o : Ontology}
    (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (hDef : exprUsesClass X defExpr = false)
    (hOnt : ontologyUsesClass X o = false)
    (hsat : satisfies i o) :
    satisfies (withClass i X hthing hnothing (fun x => classHolds i x defExpr))
      (.equivalentClasses [.named X, defExpr] :: o) := by
  intro ax hax
  rcases List.mem_cons.mp hax with rfl | hmem
  · intro a ha b hb x
    have hX : classHolds (withClass i X hthing hnothing (fun x => classHolds i x defExpr)) x (.named X) ↔
        classHolds i x defExpr := classHolds_withClass_self i X hthing hnothing _ x
    have hD : classHolds (withClass i X hthing hnothing (fun x => classHolds i x defExpr)) x defExpr ↔
        classHolds i x defExpr := classHolds_withClass_of_not_uses i X hthing hnothing _ hDef x
    rcases List.mem_cons.mp ha with rfl | ha2 <;> rcases List.mem_cons.mp hb with rfl | hb2
    · exact Iff.rfl
    · rcases List.mem_singleton.mp hb2 with rfl; exact hX.trans hD.symm
    · rcases List.mem_singleton.mp ha2 with rfl; exact hD.trans hX.symm
    · rcases List.mem_singleton.mp ha2 with rfl; rcases List.mem_singleton.mp hb2 with rfl; exact Iff.rfl
  · exact ((satisfies_withClass_of_not_uses i X hthing hnothing _ hOnt).mpr hsat) ax hmem

/-- Model reduct for definitional normalization: any model of `(X ≡ D) :: o`
    is a model of `o` in which `X` and `D` have identical extensions. -/
theorem definitional_model_reduct {D : DatatypeMap} (i : Interpretation D)
    {X : IRI} {defExpr : ClassExpr} {o : Ontology}
    (hsat : satisfies i (.equivalentClasses [.named X, defExpr] :: o)) :
    satisfies i o ∧ ∀ x : i.Object, classHolds i x (.named X) ↔ classHolds i x defExpr :=
  ⟨fun ax hax => hsat ax (List.mem_cons_of_mem _ hax),
   fun x => hsat (.equivalentClasses [.named X, defExpr]) (List.mem_cons_self ..)
     (.named X) (by simp) defExpr (by simp) x⟩

/-- Two-way satisfiability preservation for fresh definitional extension `(X ≡ D) :: o`. -/
theorem definitional_extension_sat_iff {D : DatatypeMap}
    {X : IRI} {defExpr : ClassExpr} {o : Ontology}
    (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (hDef : exprUsesClass X defExpr = false)
    (hOnt : ontologyUsesClass X o = false) :
    Satisfiable D (.equivalentClasses [.named X, defExpr] :: o) ↔ Satisfiable D o := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    exact ⟨i, assign, (definitional_model_reduct (i.withAnonymous assign) hsat).1⟩
  · rintro ⟨i, assign, hsat⟩
    let j := i.withAnonymous assign
    exact ⟨withClass j X hthing hnothing (fun x => classHolds j x defExpr), assign,
      definitional_model_extension j hthing hnothing hDef hOnt hsat⟩

/-- Two-way query entailment preservation for fresh definitional extension:
    every query `q` in the original vocabulary (`X ∉ q`) has identical entailment
    over `(X ≡ D) :: o` and `o`. -/
theorem definitional_extension_entails_iff {D : DatatypeMap}
    {X : IRI} {defExpr : ClassExpr} {o q : Ontology}
    (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (hDef : exprUsesClass X defExpr = false)
    (hOnt : ontologyUsesClass X o = false)
    (hQuery : ontologyUsesClass X q = false) :
    Entails D (.equivalentClasses [.named X, defExpr] :: o) q ↔ Entails D o q := by
  constructor
  · intro hent i ⟨assign, hsat⟩
    let j := i.withAnonymous assign
    let jExt := withClass j X hthing hnothing (fun x => classHolds j x defExpr)
    have hsatExt : satisfies jExt (.equivalentClasses [.named X, defExpr] :: o) :=
      definitional_model_extension j hthing hnothing hDef hOnt hsat
    obtain ⟨assign', hqExt⟩ := hent jExt ⟨assign, hsatExt⟩
    refine ⟨assign', ?_⟩
    exact (satisfies_withClass_of_not_uses (i.withAnonymous assign') X hthing hnothing
      (fun x => classHolds j x defExpr) hQuery).mp hqExt
  · intro hent i ⟨assign, hsat⟩
    obtain ⟨assign', hq⟩ := hent i ⟨assign, (definitional_model_reduct (i.withAnonymous assign) hsat).1⟩
    exact ⟨assign', hq⟩

/-- Worked Proof Checkpoint (Reduct): any model of `{X ≡ B ⊓ ∃S.C, A ⊑ ∃R.X} ∪ o`
    is a model of `{A ⊑ ∃R.(B ⊓ ∃S.C)} ∪ o`. -/
theorem workedCheckpoint_reduct {D : DatatypeMap} (i : Interpretation D)
    {A : IRI} {R : ObjectProperty} {B : IRI} {S : ObjectProperty} {C X : IRI} {o : Ontology}
    (hsat : satisfies i (workedFlattenedAxioms A R B S C X ++ o)) :
    satisfies i (workedNestedAxiom A R B S C :: o) := by
  have heq : ∀ y : i.Object, classHolds i y (.named X) ↔
      classHolds i y (.intersection (.named B) (.objectSome S (.named C))) :=
    fun y => hsat (.equivalentClasses [.named X, .intersection (.named B) (.objectSome S (.named C))])
      (by simp [workedFlattenedAxioms]) (.named X) (by simp)
      (.intersection (.named B) (.objectSome S (.named C))) (by simp) y
  have hsub : axiomHolds i (.subClassOf (.named A) (.objectSome R (.named X))) :=
    hsat (.subClassOf (.named A) (.objectSome R (.named X))) (by simp [workedFlattenedAxioms])
  intro ax hax
  rcases List.mem_cons.mp hax with rfl | hmem
  · intro x hx
    obtain ⟨y, hxy, hyX⟩ := hsub x hx
    exact ⟨y, hxy, (heq y).mp hyX⟩
  · exact hsat ax (List.mem_append_right _ hmem)

/-- Worked Proof Checkpoint (Extension): any model `i` of `{A ⊑ ∃R.(B ⊓ ∃S.C)} ∪ o`
    extends along fresh `X` (`X ∉ {A, B, C}` and `X ∉ o`) to a model of
    `{X ≡ B ⊓ ∃S.C, A ⊑ ∃R.X} ∪ o`. -/
theorem workedCheckpoint_extension {D : DatatypeMap} (i : Interpretation D)
    {A : IRI} {R : ObjectProperty} {B : IRI} {S : ObjectProperty} {C X : IRI} {o : Ontology}
    (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (hXA : (A == X) = false) (hXB : (B == X) = false) (hXC : (C == X) = false)
    (hOnt : ontologyUsesClass X o = false)
    (hsat : satisfies i (workedNestedAxiom A R B S C :: o)) :
    satisfies (withClass i X hthing hnothing
      (fun y => classHolds i y (.intersection (.named B) (.objectSome S (.named C)))))
      (workedFlattenedAxioms A R B S C X ++ o) := by
  let defExpr := ClassExpr.intersection (.named B) (.objectSome S (.named C))
  have hDef : exprUsesClass X defExpr = false := by
    simp [defExpr, exprUsesClass, hXB, hXC]
  have hsatO : satisfies i o := fun ax hax => hsat ax (List.mem_cons_of_mem _ hax)
  have hExtO := definitional_model_extension i hthing hnothing hDef hOnt hsatO
  have hNested : axiomHolds i (workedNestedAxiom A R B S C) := hsat _ (List.mem_cons_self ..)
  intro ax hax
  rcases List.mem_append.mp hax with hflat | hmem
  · simp only [workedFlattenedAxioms, List.mem_cons, List.not_mem_nil, or_false] at hflat
    rcases hflat with rfl | rfl
    · exact hExtO _ (List.mem_cons_self ..)
    · intro x hx
      have hxA : classHolds i x (.named A) := by
        simpa [classHolds, withClass, hXA] using hx
      obtain ⟨y, hxy, hyDef⟩ := hNested x hxA
      exact ⟨y, hxy, (classHolds_withClass_self i X hthing hnothing _ y).mpr hyDef⟩
  · exact hExtO ax (List.mem_cons_of_mem _ hmem)

/-- Worked Proof Checkpoint (Query Preservation): compiling `A ⊑ ∃R.(B ⊓ ∃S.C)`
    through fresh class `X` preserves all query entailments in the original vocabulary. -/
theorem workedCheckpoint_entails_iff {D : DatatypeMap}
    {A : IRI} {R : ObjectProperty} {B : IRI} {S : ObjectProperty} {C X : IRI} {o q : Ontology}
    (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (hXA : (A == X) = false) (hXB : (B == X) = false) (hXC : (C == X) = false)
    (hOnt : ontologyUsesClass X o = false)
    (hQuery : ontologyUsesClass X q = false) :
    Entails D (workedFlattenedAxioms A R B S C X ++ o) q ↔
      Entails D (workedNestedAxiom A R B S C :: o) q := by
  constructor
  · intro hent i ⟨assign, hsat⟩
    let j := i.withAnonymous assign
    let jExt := withClass j X hthing hnothing
      (fun y => classHolds j y (.intersection (.named B) (.objectSome S (.named C))))
    have hsatExt := workedCheckpoint_extension j hthing hnothing hXA hXB hXC hOnt hsat
    obtain ⟨assign', hqExt⟩ := hent jExt ⟨assign, hsatExt⟩
    exact ⟨assign', (satisfies_withClass_of_not_uses (i.withAnonymous assign') X hthing hnothing
      (fun y => classHolds j y (.intersection (.named B) (.objectSome S (.named C)))) hQuery).mp hqExt⟩
  · intro hent i ⟨assign, hsat⟩
    exact hent i ⟨assign, workedCheckpoint_reduct (i.withAnonymous assign) hsat⟩

end Sabrina.OWL2.Normalize
