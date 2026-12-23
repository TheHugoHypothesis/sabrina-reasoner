import Sabrina.Kernel.LocalModelCheck.Soundness
import Proofs.Kernel.LocalModelCheck.SoundnessHelpers

/-! Proofs about `Sabrina.Kernel.LocalModelCheck.Soundness`. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Every certified local model grafts onto the saturation into a closed graph (`SatClosed`). -/
theorem checkLocalModel_satClosed (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    SatClosed c (graftState st g) (graftCrit crit g) :=
  (checkLocalModel_satClosed_root c hcore hctx hg).1

/-- `localRootOk` at local node `u` discharges the unravelling root condition at the grafted node
    `st.rep.size + u`: node `0` by `checkLocalModel_satClosed_root`, other nodes because they have no
    active predecessor (`rootSomeOk_of_noActiveInn`). -/
theorem localRootOk_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true)
    {u : Nat} (hu : u < g.rep.size) (h : localRootOk allowPred st g u = true) :
    RootSomeOk c (graftState st g) (graftCrit crit g) (st.rep.size + u) := by
  obtain ⟨hcl, hroot0⟩ := checkLocalModel_satClosed_root c hcore hctx hg
  unfold localRootOk at h
  rcases Bool.or_eq_true_iff.mp h with h0 | hno
  · rcases Bool.or_eq_true_iff.mp h0 with hap | h0
    · exact hroot0 u hu (.inl (by simpa using hap))
    · exact hroot0 u hu (.inr (beq_iff_eq.mp h0))
  · have hclSt := certLocalCertCtx_satClosed c hcore hctx
    have hv : ActiveNode (graftState st g) (graftCrit crit g) (st.rep.size + u) :=
      (activeNode_graft_iff hclSt.clashedSize hclSt.critSize).mpr (.inr ⟨by omega, by omega⟩)
    have hgoutS : g.out.size = g.rep.size := by
      have h1 := hcl.outSize; have h2 := hclSt.outSize
      simp only [graftState, Array.size_append, Array.size_map] at h1; omega
    refine rootSomeOk_of_noActiveInn hcl hv fun ρ' w hin _ => ?_
    simp only [graftState] at hin
    rw [mem_graftInn_ge hu] at hin
    obtain ⟨u₀, hu₀, e, he, hres, _⟩ := hin
    have hu₀o : u₀ < g.out.size := hgoutS ▸ hu₀
    have hgo : g.out.getD u₀ #[] ∈ g.out.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu₀o, Option.getD_some]
      exact Array.mem_def.mp (Array.getElem_mem hu₀o)
    have h1 := array_all_sound (array_all_sound hno _ hgo) e he
    rw [hres] at h1
    simp at h1

/-! ### 6. Headline Soundness & Bulk Countermodel Theorems -/

/-- Generalized soundness theorem for certified local models at any local node `u < g.rep.size`:
    if `certLocalCertCtx` and `checkLocalModel` pass on a core problem, then for every `u < g.rep.size`
    there exists a model `i` of `p` and an element `x₀` realizing every concept in `g.labels[u]`,
    and a core named class `b` holds at `x₀` iff `b` appears as a positive literal in `g.labels[u]`. -/
theorem checkLocalModel_sound_at (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true)
    (u : Nat) (hu : u < g.rep.size) (hroot : localRootOk allowPred st g u = true) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧
      ∃ x₀ : i.Object,
        (∀ j ∈ g.labels.getD u {}, holds i x₀ (c.concept j)) ∧
        (∀ b : IRI, isCoreClassIRI b = true →
          (i.classes b x₀ ↔ ∃ j ∈ g.labels.getD u {}, c.concept j = .lit b true)) := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := checkLocalModel_satClosed c hcore hctx hg
  have hstCl := certLocalCertCtx_satClosed c hcore hctx
  have hstClS : st.clashed.size = st.rep.size := hstCl.clashedSize
  have hcritS : crit.size = st.rep.size := hstCl.critSize
  have hlabS : st.labels.size = st.rep.size := hstCl.labelsSize
  have hglabS : g.labels.size = g.rep.size := by
    have h1 := hcl.labelsSize
    simp only [graftState, Array.size_append] at h1
    omega
  let v₀ := st.rep.size + u
  have hv₀ : ActiveNode (graftState st g) (graftCrit crit g) v₀ :=
    (activeNode_graft_iff hstClS hcritS).mpr (.inr ⟨by omega, by omega⟩)
  have hv₀Lab : (graftState st g).labels.getD v₀ {} = g.labels.getD u {} := by
    simp only [graftState, v₀]
    rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
  have hrootV := localRootOk_sound c hcore hctx hg hu hroot
  have hm := unravel_models c hcl hcore hv₀ hrootV
  let i := unravelInterp c (graftState st g) (graftCrit crit g) v₀ hcl hv₀
  let x₀ := rootObj c (graftState st g) (graftCrit crit g) v₀ hcl hv₀
  refine ⟨i, hm, x₀, ?_, ?_⟩
  · intro j hj
    have hj' : j ∈ (graftState st g).labels.getD v₀ {} := hv₀Lab.symm ▸ hj
    have hjlt := hcl.labelInBounds v₀ hv₀ j hj'
    have hjRoot := (rootObj_labels_iff c hcl hv₀ j).mpr hj'
    exact unravel_holds_label hcl hcore hv₀ hrootV j hjlt x₀ hjRoot
  · intro b hcoreB'
    have hiff := unravel_named_iff c hcl hv₀ hcoreB'
    rw [hv₀Lab] at hiff
    exact hiff

/-- Headline soundness theorem for certified local models at root node `0`. -/
theorem checkLocalModel_sound (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧
      ∃ x₀ : i.Object,
        (∀ j ∈ g.labels.getD 0 {}, holds i x₀ (c.concept j)) ∧
        (∀ b : IRI, isCoreClassIRI b = true →
          (i.classes b x₀ ↔ ∃ j ∈ g.labels.getD 0 {}, c.concept j = .lit b true)) := by
  have hmPos : 0 < g.rep.size := Nat.pos_of_ne_zero fun hz => by
    unfold checkLocalModel at hg; simp [hz] at hg
  exact checkLocalModel_sound_at c hcoreB hctx hg 0 hmPos (by simp [localRootOk])

/-- Generalized bulk satisfiability and countermodel harvesting at any local node `u < g.rep.size`
    of a shared multi-root certified `LocalGraph`. -/
theorem checkLocalModel_sat_and_nonEntails_at (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true)
    (u : Nat) (hu : u < g.rep.size) (hroot : localRootOk allowPred st g u = true) :
    (∃ (i : Interpretation datatypeMap), p.Models i) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD u {} →
      ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD u {} →
      ∀ b, isCoreClassIRI b = true →
        (∀ idxB, c.table.lookup (.lit b true) = some idxB → idxB ∉ g.labels.getD u {}) →
        ¬ (∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x)) := by
  have hcore := certifyCoreProblem_sound c hcoreB
  obtain ⟨i, hm, x₀, hholds, hnamed⟩ := checkLocalModel_sound_at c hcoreB hctx hg u hu hroot
  refine ⟨⟨i, hm⟩, ?_, ?_⟩
  · intro a idx hlk hmem
    have ha := hholds idx hmem
    rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)] at ha
    exact ⟨i, hm, x₀, ha⟩
  · intro a idx hlk hmem b hcoreB' hnotB hent
    have ha := hholds idx hmem
    rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)] at ha
    have hb : i.classes b x₀ := hent i hm x₀ ha
    obtain ⟨j, hjMem, hcj⟩ := (hnamed b hcoreB').mp hb
    have hjlt : j < c.table.concepts.size := by
      have hcl := checkLocalModel_satClosed c hcore hctx hg
      have hstCl := certLocalCertCtx_satClosed c hcore hctx
      have hstClS := hstCl.clashedSize
      have hcritS := hstCl.critSize
      have hlabS := hstCl.labelsSize
      have hglabS : g.labels.size = g.rep.size := by
        have h1 := hcl.labelsSize
        simp only [graftState, Array.size_append] at h1
        omega
      have hv₀ : ActiveNode (graftState st g) (graftCrit crit g) (st.rep.size + u) :=
        (activeNode_graft_iff hstClS hcritS).mpr (.inr ⟨by omega, by omega⟩)
      have hv₀Lab : (graftState st g).labels.getD (st.rep.size + u) {} = g.labels.getD u {} := by
        simp only [graftState]
        rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
      exact hcl.labelInBounds (st.rep.size + u) hv₀ j (hv₀Lab.symm ▸ hjMem)
    have hcj' : c.table.concepts[j]'hjlt = .lit b true := by
      have : c.concept j = c.table.concepts[j]'hjlt := by
        simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
      exact this.symm.trans hcj
    have hlkB : c.table.lookup (.lit b true) = some j := by
      rw [← hcj']; exact hcore.canon.lookupComplete j hjlt
    exact hnotB j hlkB hjMem

/-- Bulk satisfiability and countermodel harvesting from a single certified `LocalGraph`:
    proves `a` is satisfiable AND simultaneously refutes `a ⊑ b` for every core named class `b`
    absent from `g.labels[0]`. -/
theorem checkLocalModel_sat_and_nonEntails (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    (∃ (i : Interpretation datatypeMap), p.Models i) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD 0 {} →
      ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD 0 {} →
      ∀ b, isCoreClassIRI b = true →
        (∀ idxB, c.table.lookup (.lit b true) = some idxB → idxB ∉ g.labels.getD 0 {}) →
        ¬ (∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x)) := by
  have hmPos : 0 < g.rep.size := Nat.pos_of_ne_zero fun hz => by
    unfold checkLocalModel at hg; simp [hz] at hg
  exact checkLocalModel_sat_and_nonEntails_at c hcoreB hctx hg 0 hmPos (by simp [localRootOk])

end Sabrina.OWL2.SatGraph.Coupled
