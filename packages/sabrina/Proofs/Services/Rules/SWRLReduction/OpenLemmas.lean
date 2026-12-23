import Sabrina.Services.Rules.SWRLReduction.OpenLemmas
import Proofs.Services.Rules.SWRLReduction.FastCheckSound

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.OpenLemmas`. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

theorem cutAtom_holds {i : Interpretation realDatatypeMap} {σI : IRI → i.Object}
    {σD : IRI → i.Data} {lit : IRI → Option Literal} {first : Bool} {a : SWRLAtom}
    (h : ∀ a' ∈ cutAtom lit first a, atomHolds realBuiltinSem i σI σD a') :
    atomHolds realBuiltinSem i σI σD a := by
  unfold cutAtom at h
  split at h
  · rename_i b v w
    split at h
    · rename_i wk l hwk _
      split at h
      · rename_i c hl
        split at h <;>
          (have h1 := h _ (List.mem_cons_self ..)
           have h2 := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        · exact realBuiltinSem_cut i hwk hl (.inr ⟨h1, h2⟩)
        · exact realBuiltinSem_cut i hwk hl (.inl ⟨h1, h2⟩)
      · exact h _ (List.mem_singleton_self _)
    · exact h _ (List.mem_singleton_self _)
  · exact h _ (List.mem_singleton_self _)

theorem cutRule_holds {i : Interpretation realDatatypeMap} {lit : IRI → Option Literal}
    {first : Bool} {r : SWRLRule} (h : GHolds realBuiltinSem i r) :
    GHolds realBuiltinSem i (cutRule lit first r) := fun σI σD hb =>
  h σI σD fun _ ha => cutAtom_holds fun a' ha' => hb a' (List.mem_flatMap.mpr ⟨_, ha, ha'⟩)

theorem widenHead_holds {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {i : Interpretation dm}
    {region : IRI → Option DataRange} {r : SWRLRule} (h : GHolds bSem i r) :
    GHolds bSem i (widenHead region r) := by
  intro σI σD hb a ha
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  have h0 := h σI σD (fun b hb' => hb b (List.mem_append_left _ hb')) a0 ha0
  unfold widenAtom
  split
  · rename_i q y v
    split
    · rename_i d hd
      refine ⟨σD v, h0, hb (.dataRangeAtom d (.var v)) (List.mem_append_right _ ?_)⟩
      refine List.mem_filterMap.mpr ⟨v, ?_, by rw [hd]; rfl⟩
      simp only [SWRLRule.headDVars, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨_, ha0, by simp [SWRLAtom.dVars, DArg.vars]⟩
    · exact h0
  · exact h0

/-! ## 3. Rolling up, over integers -/

theorem gHolds_iff_dlSafe {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)
    {r : SWRLRule} (h : r.iVars = []) : satisfiesDLSafeRule bSem [] i r ↔ GHolds bSem i r := by
  unfold satisfiesDLSafeRule GHolds
  simp [h]

theorem dedupBody_holds {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {i : Interpretation dm}
    {r : SWRLRule} (h : GHolds bSem i r) : GHolds bSem i (dedupBody r) := fun σI σD hb =>
  h σI σD fun a ha => hb a (List.mem_eraseDups.mpr ha)

theorem rollGround_holds {i : Interpretation realDatatypeMap} {r : SWRLRule}
    (h : GHolds realBuiltinSem i r) : GHolds realBuiltinSem i (rollGround r) := by
  unfold rollGround
  dsimp only
  split
  · rename_i he
    simp only [Bool.and_eq_true, List.isEmpty_iff] at he
    exact (gHolds_iff_dlSafe _ i he.2).mp ((rollupLocalDataVars_real_holds_iff [] i r).mpr
      ((gHolds_iff_dlSafe _ i he.1).mpr h))
  · exact h

theorem tightenRule_holds {i : Interpretation realDatatypeMap} {r : SWRLRule}
    (h : GHolds realBuiltinSem i r) : GHolds realBuiltinSem i (tightenRule r) := by
  intro σI σD hb
  refine h σI σD fun a ha => ?_
  have ht := hb _ (List.mem_map_of_mem ha)
  unfold tightenAtom at ht
  split at ht
  · obtain ⟨y, hy, hd⟩ := ht
    exact ⟨y, hy, DataModelCheck.tightenRealToInt_imp i _ y hd⟩
  · exact ht

theorem mem_instanceLemmas_holds {m : SROIQDModel} {rs : List DataRange} {r1 gr : SWRLRule}
    {envD : List (IRI × Value)} (hm : gr ∈ instanceLemmas m rs r1 envD)
    {i : Interpretation realDatatypeMap} (h : GHolds realBuiltinSem i r1) :
    GHolds realBuiltinSem i gr := by
  unfold instanceLemmas at hm
  dsimp only at hm
  obtain ⟨r', hr', hm⟩ := List.mem_flatMap.mp hm
  rw [List.mem_eraseDups] at hr'
  have hr1 : GHolds realBuiltinSem i r' := by
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hr'
    have h2 : GHolds realBuiltinSem i r2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2
      rcases hr2 with rfl | rfl <;> exact cutRule_holds h
    split
    · exact tightenRule_holds (rollGround_holds (widenHead_holds (dedupBody_holds h2)))
    · exact rollGround_holds (widenHead_holds (dedupBody_holds h2))
  split at hm
  · rename_i hb
    cases hv : DataModelCheck.buildViolatedDataRules r' envD with
    | none => simp [hv] at hm
    | some grs =>
      rw [hv] at hm
      exact DataModelCheck.buildViolatedDataRules_sound (beq_iff_eq.mp hb) hv hm i hr1
  · cases hm

theorem mem_openLemmas_holds {m : SROIQDModel} {rs : List DataRange} {N : List IRI}
    {rules : List SWRLRule} {gr : SWRLRule} (hm : gr ∈ openLemmas m rs N rules)
    {i : Interpretation realDatatypeMap}
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N i r) : GHolds realBuiltinSem i gr := by
  unfold openLemmas at hm
  rw [List.mem_mergeSort, List.mem_eraseDups] at hm
  obtain ⟨r, hrm, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨env, henv, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨envD, -, hm⟩ := List.mem_flatMap.mp hm
  split at hm
  · exact mem_instanceLemmas_holds hm (groundInstance_gHolds realBuiltinSem
      (hr r (List.mem_filter.mp hrm).1) (filteredVarAssignments_bound henv))
  · cases hm

end Sabrina.OWL2.SWRL
