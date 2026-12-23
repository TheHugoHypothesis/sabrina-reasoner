import Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition

/-! # `owl:real` under the official semantics

`datatypeMap` treats `owl:real` symbolically (`Value.irrational` witnesses). When the wider data
encoding of the normalized problem succeeds, `encodeWiderData_symbolic_real_iff` shows that the
problem has the same models' existence under `datatypeMap` and `realDatatypeMap`. Changing the
root of the problem to a data-free concept keeps the encoding, which gives the classification and
realization queries:

* `Ontology.realWider o`: the wider encoding of `normalizeWithDefs o` succeeds;
* `satisfiable_real_iff_wider`, `entails_subClass_real_iff_wider`,
  `entails_classAssertion_real_iff_wider`: under it, `datatypeMap` answers are
  `realDatatypeMap` answers. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-- A concept without data: it adds nothing to the wider data encoding. -/
def _root_.Sabrina.OWL2.SROIQD.Concept.dataFree (c : Concept) : Prop :=
  c.dataPropsOf = [] ∧ c.dataLiteralsOf = [] ∧ c.dataRangesOf = []

private theorem allDataProps_root {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) : ({ p with root := C } : Problem).allDataProps = p.allDataProps := by
  simp [Problem.allDataProps, Problem.allConcepts, hC.1, hp.1]

private theorem allDataLiterals_root {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) :
    ({ p with root := C } : Problem).allDataLiterals = p.allDataLiterals := by
  simp [Problem.allDataLiterals, Problem.allConcepts, hC.2.1, hp.2.1]

private theorem allDataAtoms_root {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) : ({ p with root := C } : Problem).allDataAtoms = p.allDataAtoms := by
  simp [Problem.allDataAtoms, Problem.allDataRanges, Problem.allConcepts, hC.2.2, hp.2.2]

/-- The wider encoding succeeds or fails independently of a data-free root. -/
theorem encodeWiderData_root_isSome {p : Problem} {C : Concept} (hC : C.dataFree)
    (hp : p.root.dataFree) (h : (encodeWiderData p).isSome = true) :
    (encodeWiderData { p with root := C }).isSome = true := by
  rw [encodeWiderData_eq_spec, Option.isSome_map] at h ⊢
  unfold buildWiderEncoding at h ⊢
  rw [allDataProps_root hC hp, allDataLiterals_root hC hp, allDataAtoms_root hC hp]
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte, Option.isSome_some]
  · cases h

/-- A simple root concept that is invariant under `lowerBottom`, `substUnivDataConcept`,
    and `lowerTopDataConcept?`, and contains no data expressions. -/
structure RootSafe (C : Concept) : Prop where
  dataFree : C.dataFree
  lowerBottom : C.lowerBottom = C
  substUniv : ∀ u, substUnivDataConcept u C = C
  lowerTop : lowerTopDataConcept? C = some C
  noTop : hasTopDataConcept C = false

private theorem usesTopData_root {p : Problem} {C : Concept}
    (hp : hasTopDataConcept p.root = false) (hC : hasTopDataConcept C = false) :
    usesTopData { p with root := C } = usesTopData p := by
  simp only [usesTopData, hp, hC]

private theorem lowerTopDataDirect_root {q p1 : Problem} {C : Concept}
    (hq : lowerTopDataConcept? q.root = some q.root)
    (hC : lowerTopDataConcept? C = some C)
    (h : lowerTopDataDirect? q = some p1) :
    lowerTopDataDirect? { q with root := C } = some { p1 with root := C } ∧ p1.root = q.root := by
  unfold lowerTopDataDirect? at h ⊢
  dsimp only at h ⊢
  rw [hq] at h
  rw [hC]
  simp only [Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at h ⊢
  obtain ⟨tbox', ht, keys', hk, ca', hca, rfl⟩ := h
  exact ⟨⟨tbox', ht, keys', hk, ca', hca, rfl⟩, rfl⟩

theorem lowerTopData_root_encode {p : Problem} {C : Concept}
    (hp : RootSafe p.root) (hC : RootSafe C)
    (h : (match lowerTopData? p with | some p1 => (encodeWiderData p1).isSome | none => false) = true) :
    (match lowerTopData? { p with root := C } with
     | some p1 => (encodeWiderData p1).isSome
     | none => false) = true := by
  unfold lowerTopData? at h ⊢
  rw [usesTopData_root hp.noTop hC.noTop]
  cases huse : usesTopData p with
  | false =>
    simp only [huse, Bool.not_false, ↓reduceIte] at h ⊢
    exact encodeWiderData_root_isSome hC.dataFree hp.dataFree h
  | true =>
    simp only [huse, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hbot : (univDataProps p.subData).contains bottomDataProperty with
    | true =>
      have hc1 : collapseUnivDataProps p = unsatDataProblem := by
        simp only [collapseUnivDataProps, hbot, ↓reduceIte]
      have hc2 : collapseUnivDataProps { p with root := C } = unsatDataProblem := by
        simp only [collapseUnivDataProps, hbot, ↓reduceIte]
      rw [hc1] at h; rw [hc2]; exact h
    | false =>
      have hcr : collapseUnivDataProps { p with root := C } = { collapseUnivDataProps p with root := C } := by
        simp only [collapseUnivDataProps, hbot, Bool.false_eq_true, ↓reduceIte, hC.substUniv]
      have hqr : (collapseUnivDataProps p).root = p.root := by
        simp only [collapseUnivDataProps, hbot, Bool.false_eq_true, ↓reduceIte, hp.substUniv]
      rw [hcr]
      cases hld : lowerTopDataDirect? (collapseUnivDataProps p) with
      | none => rw [hld] at h; cases h
      | some p1 =>
        rw [hld] at h
        have hq : lowerTopDataConcept? (collapseUnivDataProps p).root = some (collapseUnivDataProps p).root := by
          rw [hqr]; exact hp.lowerTop
        obtain ⟨hld', hpr⟩ := lowerTopDataDirect_root hq hC.lowerTop hld
        rw [hld']
        have hp1 : p1.root.dataFree := by rw [hpr, hqr]; exact hp.dataFree
        exact encodeWiderData_root_isSome hC.dataFree hp1 h

/-- Problem-level check: after lowering `owl:bottom*` and `owl:topDataProperty`,
    the wider data encoding succeeds. -/
def problemRealWider (p : Problem) : Bool :=
  match lowerTopData? p.lowerBottom with
  | some p1 => (encodeWiderData p1).isSome
  | none => false

/-- The runtime condition for an ontology with `owl:real`, `owl:topDataProperty`, or
    `owl:bottomDataProperty`: its normalized problem lowers and has a wider data encoding. -/
def _root_.Sabrina.OWL2.Ontology.realWider (o : Ontology) : Bool :=
  match Normalize.normalizeWithDefs o with
  | some (_, p) => problemRealWider p
  | none => false

end Sabrina.OWL2.SROIQD.Termination.WiderData
