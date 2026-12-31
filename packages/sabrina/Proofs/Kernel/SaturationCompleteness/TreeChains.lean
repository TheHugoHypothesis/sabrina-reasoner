import Sabrina.Kernel.SaturationCompleteness.TreeChains
import Proofs.Kernel.SaturationCompleteness.CertifyLabels

/-! Proofs about `Sabrina.Kernel.SaturationCompleteness.TreeChains`. -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 1. Packing `(q, dir)` and step helpers -/

theorem unpackQ_packQD (q : Nat) (d : Bool) : unpackQ (packQD q d) = q := by
  cases d <;> simp [unpackQ, packQD] <;> omega

theorem unpackD_packQD (q : Nat) (d : Bool) : unpackD (packQD q d) = d := by
  cases d <;> simp [unpackD, packQD] <;> omega

theorem packQD_unpack (qd : Nat) : packQD (unpackQ qd) (unpackD qd) = qd := by
  unfold packQD unpackQ unpackD
  have hmod : qd % 2 = 0 ∨ qd % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]; omega
  · simp [h1]; omega

theorem allCanonUpSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonUpSteps c.index st tbl u f = true)
    {a u' : Nat} (hstep : CanonUpStep c st crit u a u') :
    f a u' = true := by
  unfold allCanonUpSteps at h
  obtain ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩ := hstep
  have hmemW := (checkNomCanonTable_sound c htbl).2 w hwAct
  rw [hwCan] at hmemW
  exact array_all_sound (array_all_sound h w hmemW) (ρ_in, u') hin

theorem allCanonDownSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonDownSteps st crit tbl u f = true)
    {a u' : Nat} (hstep : CanonDownStep c st crit u a u') :
    f a u' = true := by
  unfold allCanonDownSteps at h
  obtain ⟨e, he, htAct, rfl, htCan⟩ := hstep
  have h1 := array_all_sound h e he
  rw [isActive_iff.mpr htAct, Bool.not_true, Bool.false_or,
    (checkNomCanonTable_sound c htbl).1 e.target htAct, htCan] at h1
  exact h1

theorem allCanonRevUpSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u' : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonRevUpSteps c.index st crit tbl u' f = true)
    {a u : Nat} (hstep : CanonRevUpStep c st crit u' a u) :
    f a u = true := by
  unfold allCanonRevUpSteps at h
  obtain ⟨e, he, htAct, htCan, rfl⟩ := hstep
  have h1 := array_all_sound h e he
  rw [isActive_iff.mpr htAct, Bool.not_true, Bool.false_or,
    (checkNomCanonTable_sound c htbl).1 e.target htAct, htCan] at h1
  exact h1

theorem allCanonRevDownSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u' : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonRevDownSteps st tbl u' f = true)
    {a u : Nat} (hstep : CanonRevDownStep c st crit u' a u) :
    f a u = true := by
  unfold allCanonRevDownSteps at h
  obtain ⟨w, hwAct, hwCan, hin⟩ := hstep
  have hmemW := (checkNomCanonTable_sound c htbl).2 w hwAct
  rw [hwCan] at hmemW
  exact array_all_sound (array_all_sound h w hmemW) (a, u) hin

/-! ### 2. Soundness of `checkRTTable` -/

theorem checkRTTable_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} {rt : RTTable}
    (hauto : RoleAutoCert c auto)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (h : checkRTTable c c.index st crit auto rt = true) :
    (∀ q a q', q < auto.numStates → (auto.step.getD q {})[a]? = some q' →
      q ∈ ((rt.revStepMap.getD q' {}).getD a #[]).toList) ∧
    (∀ u, ActiveNode st crit u → ∀ q1 q2, (q1, q2) ∈ rt.pairs.getD u {} →
      q2 ∈ ((rt.bySrc.getD u {}).getD q1 #[]).toList ∧
      q1 ∈ ((rt.byDst.getD u {}).getD q2 #[]).toList) ∧
    (∀ u q1 q2, RoundTrip c st crit auto u q1 q2 →
      ActiveNode st crit u → q1 < auto.numStates →
      q2 < auto.numStates ∧ (q1 = q2 ∨ (q1, q2) ∈ rt.pairs.getD u {})) := by
  unfold checkRTTable at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hroleTransOk, hrevStepOk⟩, hnodesOk⟩ := h
  have hrtTrans : ∀ q a q', q < auto.numStates → (auto.step.getD q {})[a]? = some q' →
      (q, q') ∈ (rt.roleTrans.getD a #[]).toList := by
    intro q a q' hqlt hst
    have hmem := (hauto.wf.stepMemList q hqlt a q' hst).1
    exact mem_of_contains_array (array_all_sound (allRange_sound hroleTransOk q hqlt) (a, q') hmem)
  have hrev : ∀ q a q', q < auto.numStates → (auto.step.getD q {})[a]? = some q' →
      q ∈ ((rt.revStepMap.getD q' {}).getD a #[]).toList := by
    intro q a q' hqlt hst
    have hmem := (hauto.wf.stepMemList q hqlt a q' hst).1
    exact mem_of_contains_array (array_all_sound (allRange_sound hrevStepOk q hqlt) (a, q') hmem)
  have huParts : ∀ u, ActiveNode st crit u → _ := fun u hu => by
    have h1 := parAllRangeC_sound hnodesOk u hu.1
    have hact : isActive st crit u = true := isActive_iff.mpr hu
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  have hidx : ∀ u, ActiveNode st crit u → ∀ q1 q2, (q1, q2) ∈ rt.pairs.getD u {} →
      q2 ∈ ((rt.bySrc.getD u {}).getD q1 #[]).toList ∧
      q1 ∈ ((rt.byDst.getD u {}).getD q2 #[]).toList := by
    intro u hu q1 q2 hmem
    have h1 := Bool.and_eq_true_iff.mp (allHashSet_sound (huParts u hu).1.1.1 (q1, q2) hmem)
    exact ⟨mem_of_contains_array h1.1, mem_of_contains_array h1.2⟩
  refine ⟨hrev, hidx, ?_⟩
  intro u q1 q2 hrt
  induction hrt with
  | refl u q =>
    intro _ hqlt
    exact ⟨hqlt, .inl rfl⟩
  | @loop u q1 a q2 hlo hst =>
    intro hu hqlt
    have hq2lt := (hauto.wf.stepMemList q1 hqlt a q2 hst).2
    have h1 := array_all_sound (allHashSet_sound (huParts u hu).1.2 a hlo) (q1, q2) (hrtTrans q1 a q2 hqlt hst)
    rcases Bool.or_eq_true_iff.mp h1 with heq | hmem
    · exact ⟨hq2lt, .inl (beq_iff_eq.mp heq)⟩
    · exact ⟨hq2lt, .inr (Std.HashSet.contains_iff_mem.mp hmem)⟩
  | @trans u q1 q2 q3 _ _ ih1 ih2 =>
    intro hu hq1lt
    obtain ⟨hq2lt, h12⟩ := ih1 hu hq1lt
    obtain ⟨hq3lt, h23⟩ := ih2 hu hq2lt
    refine ⟨hq3lt, ?_⟩
    rcases h12 with rfl | h12m
    · exact h23
    · rcases h23 with rfl | h23m
      · exact .inr h12m
      · have hq3Src := (hidx u hu q2 q3 h23m).1
        have h1 := array_all_sound (allHashSet_sound (huParts u hu).1.1.2 (q1, q2) h12m) q3 hq3Src
        rcases Bool.or_eq_true_iff.mp h1 with heq | hmem
        · exact .inl (beq_iff_eq.mp heq)
        · exact .inr (Std.HashSet.contains_iff_mem.mp hmem)
  | @excursion u q1 qa qb q2 e1 e2 he1 he2 hgrp hwAct hnoNom hst1 hrtW hst2 ihW =>
    intro hu hq1lt
    have hqalt := (hauto.wf.stepMemList q1 hq1lt e1.role qa hst1).2
    obtain ⟨hqblt, hab⟩ := ihW hwAct hqalt
    have hq2lt := (hauto.wf.stepMemList qb hqblt _ q2 hst2).2
    refine ⟨hq2lt, ?_⟩
    have hnomF : hasPosNomArr c st e1.target = false :=
      Bool.eq_false_iff.mpr fun ht => hnoNom ((hasPosNomArr_iff c (hll e1.target hwAct)).mp ht)
    have h1 := array_all_sound (huParts u hu).2 e1 he1
    rw [isActive_iff.mpr hwAct, hnomF] at h1
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 e2 he2
    have hgrpF : (e1.group != e2.group) = false := by simp [hgrp]
    rw [hgrpF, ite_eq_right (by decide)] at h2
    obtain ⟨hexc0, hexcRt⟩ := Bool.and_eq_true_iff.mp h2
    rcases hab with rfl | habM
    · have h3 := array_all_sound hexc0 (q1, qa) (hrtTrans q1 e1.role qa hq1lt hst1)
      rw [hst2] at h3; dsimp only at h3
      rcases Bool.or_eq_true_iff.mp h3 with heq | hmem
      · exact .inl (beq_iff_eq.mp heq)
      · exact .inr (Std.HashSet.contains_iff_mem.mp hmem)
    · have h3 := allHashSet_sound hexcRt (qa, qb) habM
      rw [hst2] at h3; dsimp only at h3
      have h4 := array_all_sound h3 q1 (hrev q1 e1.role qa hq1lt hst1)
      rcases Bool.or_eq_true_iff.mp h4 with heq | hmem
      · exact .inl (beq_iff_eq.mp heq)
      · exact .inr (Std.HashSet.contains_iff_mem.mp hmem)

/-! ### 3. Soundness of `certTreeChainAllVisOk` and `certLabelsTreeChainMaxNodesD` -/

theorem certTreeChainAllVisOk_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} {nomTbl : NomCanonTable} {rt : RTTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    (hauto : RoleAutoCert c auto)
    (htbl : checkNomCanonTable c st crit nomTbl = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hrtOk : checkRTTable c c.index st crit auto rt = true)
    (h : certTreeChainAllVisOk c c.index st crit auto nomTbl rt visMap = true) :
    TreeChainAllVisSound c st crit auto visMap := by
  intro ρ' g vis hvisGet u q d huqS
  have hcan := (checkNomCanonTable_sound c htbl).1
  obtain ⟨_, hrtIdx, hrtSound⟩ := checkRTTable_sound c hauto hll hrtOk
  have hEntry := parAllHashSet_sound (parAllHashMap_sound h (ρ', g) vis hvisGet) (u, packQD q d) huqS
  dsimp only at hEntry
  rw [unpackQ_packQD, unpackD_packQD] at hEntry
  simp only [Bool.and_eq_true] at hEntry
  obtain ⟨⟨⟨⟨⟨huActB, hqltB⟩, hnullB⟩, hrtB⟩, hupB⟩, hdownB⟩ := hEntry
  have huAct : ActiveNode st crit u := isActive_iff.mp huActB
  have hqlt : q < auto.numStates := decide_eq_true_eq.mp hqltB
  refine ⟨huAct, hqlt, ?_, ?_, ?_, ?_⟩
  · intro hnull
    rw [hnull, Bool.not_true, Bool.false_or] at hnullB
    exact Std.HashSet.contains_iff_mem.mp hnullB
  · intro q' hrt
    obtain ⟨_, hEqOrMem⟩ := hrtSound u q q' hrt huAct hqlt
    rcases hEqOrMem with rfl | hmem
    · exact huqS
    · have hsrc := (hrtIdx u huAct q q' hmem).1
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hrtB q' hsrc)
  · intro hd a u' hu'Act hu'Can hup q' hstq
    rw [hd, Bool.false_or] at hupB
    have h1 := allCanonUpSteps_sound c htbl hupB hup
    rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
      Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro a u' hu'Act hu'Can hdown q' hstq
    have h1 := allCanonDownSteps_sound c htbl hdownB hdown
    rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
      Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
    have hmem := Std.HashSet.contains_iff_mem.mp h1
    refine ⟨fun hnom => ?_, fun hnoNom => ?_⟩
    · have hnomT : hasPosNomArr c st u' = true := (hasPosNomArr_iff c (hll u' hu'Act)).mpr hnom
      rw [hnomT] at hmem; exact hmem
    · have hnomF : hasPosNomArr c st u' = false :=
        Bool.eq_false_iff.mpr fun ht => hnoNom ((hasPosNomArr_iff c (hll u' hu'Act)).mp ht)
      rw [hnomF] at hmem; exact hmem

theorem certLabelsTreeChainMaxNodesD_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto : RoleAuto}
    {nomTbl : NomCanonTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    {dualArr : Array (Option Nat)}
    (hdual : ∀ d, dualArr.getD d none = c.table.lookup (c.concept d).dual ∨ dualArr.getD d none = none)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : RoleAutoCert c auto)
    (hnomTbl : checkNomCanonTable c st crit nomTbl = true)
    (hvisSound : TreeChainAllVisSound c st crit auto visMap)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsTreeChainMaxNodesD c c.index st crit affSet auto nomTbl visMap dualArr = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AnyAutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) := by
  unfold certLabelsTreeChainMaxNodesD at h
  dsimp only at h
  have hvBoth : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  have hdecSound : ∀ {w d : Nat},
      ((st.labels.getD w {}).contains d ||
        match dualArr.getD d none with
        | some nd => (st.labels.getD w {}).contains nd
        | none => false) = true →
      d ∈ st.labels.getD w {} ∨ ∃ nd ∈ st.labels.getD w {}, c.concept nd = (c.concept d).dual := by
    intro w d hd
    rcases Bool.or_eq_true_iff.mp hd with h1 | h2
    · exact .inl (Std.HashSet.contains_iff_mem.mp h1)
    · cases hlk : dualArr.getD d none with
      | none => rw [hlk] at h2; cases h2
      | some nd =>
        rw [hlk] at h2; dsimp only at h2
        have hlk' : c.table.lookup (c.concept d).dual = some nd := by
          rcases hdual d with heq | hnone
          · exact heq.symm.trans hlk
          · rw [hnone] at hlk; cases hlk
        exact .inr ⟨nd, Std.HashSet.contains_iff_mem.mp h2, c.concept_eq_of_getElem? (Table.lookup_spec hlk')⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- allChainClosed
    intro v hv j hj ρ' g hnd haffR
    have hjlt := hlb v hv j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    have hget : c.table.nodes[j]? = some (.all ρ' g) := by
      have h1 := Array.getElem?_eq_getElem hjN
      have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
      exact h1.trans (congrArg some (h2.symm.trans hnd))
    unfold Table.NodeOK at hok
    rw [hget] at hok
    have hρ'lt : ρ' < c.table.roles.size := by
      cases hck : c.table.concepts[j]? with
      | none => rw [hck] at hok; exact absurd hok id
      | some _ => rw [hck] at hok; obtain ⟨_, _, _, hrr, _, _⟩ := hok; exact Table.lt_of_getElem? hrr
    have hρ'Aff : affSet.contains ρ' = true :=
      Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hρ'lt haffR)
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    rw [hρ'Aff, Bool.not_true, Bool.false_or] at h1
    rcases Bool.or_eq_true_iff.mp h1 with hemp | hvisChk
    · simp only [Bool.and_eq_true] at hemp
      exact .inl ⟨Array.isEmpty_iff.mp hemp.1.1, Array.isEmpty_iff.mp hemp.1.2,
        not_mem_of_hashSet_isEmpty hemp.2⟩
    · refine .inr (.inl ⟨auto, hauto, .inr ?_⟩)
      cases hvisGet : visMap[(ρ', g)]? with
      | none => rw [hvisGet] at hvisChk; cases hvisChk
      | some vis =>
        rw [hvisGet] at hvisChk
        have hcanV := (checkNomCanonTable_sound c hnomTbl).1 v hv
        rw [hcanV] at hvisChk
        have hrootMem : (canonNom c st crit v, packQD (auto.init.getD ρ' 0) false) ∈ vis :=
          Std.HashSet.contains_iff_mem.mp hvisChk
        refine ⟨fun u q d => (u, packQD q d) ∈ vis, hrootMem, ?_, ?_, ?_, ?_⟩
        · intro u q d huq hnull
          exact (hvisSound ρ' g vis hvisGet u q d huq).2.2.1 hnull
        · intro u q q' d huq hrt
          exact (hvisSound ρ' g vis hvisGet u q d huq).2.2.2.1 q' hrt
        · intro u q huq a u' hu'Act hu'Can hup q' hstq
          exact (hvisSound ρ' g vis hvisGet u q false huq).2.2.2.2.1 rfl a u' hu'Act hu'Can hup q' hstq
        · intro u q d huq a u' hu'Act hu'Can hdown q' hstq
          exact (hvisSound ρ' g vis hvisGet u q d huq).2.2.2.2.2 a u' hu'Act hu'Can hdown q' hstq
  · -- maxNotAffected
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact not_affected_of_not_mem_affSet c hcore haff h1.1.1.1.1.1 h1.1.1.1.1.2
  · -- maxBound
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1.2
  · -- maxLoopDecided
    intro v hv j hj m s d hnd hlo
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1.2
    rw [Std.HashSet.contains_iff_mem.mpr hlo] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxOutDecided
    intro v hv j hj m s d hnd e he hsup
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 e he
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxTightParent
    intro u hu e he hnoNom j hj m s d hnd htight hsup
    have hwAct := hactOut u hu e he
    have h1 := array_all_sound (hvBoth e.target hwAct).1 j ((hll e.target hwAct j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    have heqB : (mergeCandidates c c.index st e.target s d != m) = false := by
      simp [htight]
    rw [heqB, Bool.false_or] at h2
    have htp := array_all_sound (hvBoth u hu).2 e he
    have hnomF : hasPosNomArr c st e.target = false :=
      Bool.eq_false_iff.mpr fun ht => hnoNom ((hasPosNomArr_iff c (hll e.target hwAct)).mp ht)
    rcases Bool.or_eq_true_iff.mp htp with h1 | htp
    · rcases Bool.or_eq_true_iff.mp h1 with hemp | hnomT
      · exfalso; have hmem := mem_of_contains_array h2; rw [Array.isEmpty_iff.mp hemp] at hmem; simp at hmem
      · rw [hnomF] at hnomT; cases hnomT
    have hpair := array_all_sound htp (s, d) (mem_of_contains_array h2)
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at hpair; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpair
    refine ⟨fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hpair; simp at hpair, ?_⟩
    cases hlk : dualArr.getD d none with
    | none => rw [hlk] at hpair; simp at hpair
    | some nd =>
      rw [hlk] at hpair; dsimp only at hpair
      have hlk' : c.table.lookup (c.concept d).dual = some nd := by
        rcases hdual d with heq | hnone
        · exact heq.symm.trans hlk
        · rw [hnone] at hlk; cases hlk
      exact ⟨nd, Std.HashSet.contains_iff_mem.mp hpair.2, c.concept_eq_of_getElem? (Table.lookup_spec hlk')⟩

/-! ### 4. Soundness of `checkTreeChainExistAuto` -/

theorem checkTreeChainExistAuto_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} {nomTbl : NomCanonTable} {rt : RTTable}
    {chainExistTriples : Array (Nat × Nat × Nat)}
    (hauto : RoleAutoCert c auto)
    (htbl : checkNomCanonTable c st crit nomTbl = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    (hrtOk : checkRTTable c c.index st crit auto rt = true)
    (h : checkTreeChainExistAuto c c.index st crit auto nomTbl rt chainExistTriples = true)
    {v k r f : Nat} (hv : ActiveNode st crit v) (hrlt : r < c.table.roles.size)
    (hmem : (k, r, f) ∈ chainExistTriples.toList)
    (hkNot : k ∉ st.labels.getD v {}) :
    TreeAutoExistClosed c st crit auto v r f := by
  unfold checkTreeChainExistAuto at h
  have hne : chainExistTriples.isEmpty = false := by
    cases hemp : chainExistTriples.isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp hemp] at hmem; simp at hmem
  rw [hne, ite_eq_right (by decide)] at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hreachOk, haccMapOk⟩, hinitMapOk⟩, hwitBaseOk⟩, hwitStepOk⟩, hwitInitOk⟩
  have hcan := (checkNomCanonTable_sound c htbl).1
  obtain ⟨hrevStep, hrtIdx, hrtSound⟩ := checkRTTable_sound c hauto hll hrtOk
  let w := buildTreeChainExistWitness c c.index st crit auto nomTbl rt chainExistTriples
  let q0 := auto.init.getD r 0
  have hrTriple := Bool.and_eq_true_iff.mp (array_all_sound hreachOk (k, r, f) hmem)
  have hreach : ∀ q, AutoReach auto q0 q →
      q < auto.numStates ∧ q ∈ w.reachByRole.getD r {} := by
    intro q hqr
    induction hqr with
    | refl =>
      exact ⟨hauto.wf.initLt r hrlt, Std.HashSet.contains_iff_mem.mp hrTriple.1⟩
    | step _ hst ih =>
      obtain ⟨hq1lt, hq1Mem⟩ := ih
      obtain ⟨haMem, hq2lt⟩ := hauto.wf.stepMemList _ hq1lt _ _ hst
      have hq1All := allHashSet_sound hrTriple.2 _ hq1Mem
      exact ⟨hq2lt, Std.HashSet.contains_iff_mem.mp (array_all_sound hq1All (_, _) haMem)⟩
  have hinitK := mem_of_contains_array (array_all_sound hinitMapOk (k, r, f) hmem)
  refine ⟨fun u q d => f ∈ w.witnessedAt.getD (u, packQD q d) {}, ?_, ?_, ?_, ?_, ?_⟩
  · -- ¬ B (canonNom v) q0 false
    intro hwt
    have hcvSpec := canonNom_spec_of_nomCoo c hll hcoo hv
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := parAllHashMap_sound hwitInitOk (canonNom c st crit v, packQD q0 false) fs hget
    rw [isActive_iff.mpr hcvSpec.1, unpackD_packQD, unpackQ_packQD] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    have h2 := allHashSet_sound h1 f hfFs
    have hk := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hinitK)
    exact hkNot ((hcvSpec.2.2.1 k).mpr hk)
  · -- nullable filler base (both `d = false` and `d = true`)
    intro u q d hu huCan hqr hnull hfU
    have hqMem := (hreach q hqr).2
    have hacc1 := allHashSet_sound (array_all_sound haccMapOk (k, r, f) hmem) q hqMem
    rw [hnull, Bool.not_true, Bool.false_or] at hacc1
    have h1 := parAllRangeC_sound hwitBaseOk u hu.1
    rw [isActive_iff.mpr hu, hcan u hu, huCan] at h1
    simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 f ((hll u hu f).mpr hfU)
    have h3 := Bool.and_eq_true_iff.mp (array_all_sound h2 q (mem_of_contains_array hacc1))
    cases d with
    | false => exact Std.HashSet.contains_iff_mem.mp h3.1
    | true => exact Std.HashSet.contains_iff_mem.mp h3.2
  · -- backward RoundTrip at `u`
    intro u q q' d hu _ hqr hrt hwt
    have hqlt := (hreach q hqr).1
    obtain ⟨_, hEqOrMem⟩ := hrtSound u q q' hrt hu hqlt
    rcases hEqOrMem with rfl | hrtM
    · exact hwt
    · have hqDst := (hrtIdx u hu q q' hrtM).2
      obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
      have h1 := parAllHashMap_sound hwitStepOk (u, packQD q' d) fs hget
      dsimp only at h1
      rw [unpackQ_packQD, unpackD_packQD] at h1
      simp only [Bool.and_eq_true] at h1
      have h2 := array_all_sound h1.1.1 q hqDst
      exact Std.HashSet.contains_iff_mem.mp (allHashSet_sound h2 f hfFs)
  · -- backward CanonRevUpStep (`d = false`)
    intro u u' a q q' hu huCan _ _ hqr hrevUp hst hwt
    have hqlt := (hreach q hqr).1
    have hqRev := hrevStep q a q' hqlt hst
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := parAllHashMap_sound hwitStepOk (u', packQD q' false) fs hget
    dsimp only at h1
    rw [unpackQ_packQD, unpackD_packQD] at h1
    simp only [Bool.and_eq_true, Bool.false_or] at h1
    have h2 := allCanonRevUpSteps_sound c htbl h1.2 hrevUp
    rw [isActive_iff.mpr hu, hcan u hu, huCan, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_or] at h2
    have h3 := array_all_sound h2 q hqRev
    exact Std.HashSet.contains_iff_mem.mp (allHashSet_sound h3 f hfFs)
  · -- backward CanonRevDownStep (`d` arbitrary)
    intro u u' a q q' d hu huCan hu' _ hqr hrevDown hst hdisj
    have hqlt := (hreach q hqr).1
    have hqRev := hrevStep q a q' hqlt hst
    have hstepWith : ∀ d', d' = !hasPosNomArr c st u' →
        f ∈ w.witnessedAt.getD (u', packQD q' d') {} →
        f ∈ w.witnessedAt.getD (u, packQD q d) {} := by
      intro d' hd' hwt
      obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
      have h1 := parAllHashMap_sound hwitStepOk (u', packQD q' d') fs hget
      dsimp only at h1
      rw [unpackQ_packQD, unpackD_packQD] at h1
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.1.2
      have hneqF : (d' != !hasPosNomArr c st u') = false := by simp [hd']
      rw [hneqF, Bool.false_or] at h2
      have h3 := allCanonRevDownSteps_sound c htbl h2 hrevDown
      rw [isActive_iff.mpr hu, hcan u hu, huCan, beq_self_eq_true, Bool.and_self,
        Bool.not_true, Bool.false_or] at h3
      have h4 := Bool.and_eq_true_iff.mp (allHashSet_sound (array_all_sound h3 q hqRev) f hfFs)
      cases d with
      | false => exact Std.HashSet.contains_iff_mem.mp h4.1
      | true => exact Std.HashSet.contains_iff_mem.mp h4.2
    rcases hdisj with ⟨hnom, hwt⟩ | ⟨hnoNom, hwt⟩
    · have hnomT : hasPosNomArr c st u' = true := (hasPosNomArr_iff c (hll u' hu')).mpr hnom
      exact hstepWith false (by simp [hnomT]) hwt
    · have hnomF : hasPosNomArr c st u' = false :=
        Bool.eq_false_iff.mpr fun ht => hnoNom ((hasPosNomArr_iff c (hll u' hu')).mp ht)
      exact hstepWith true (by simp [hnomF]) hwt

end Sabrina.OWL2.SatGraph.Verification
