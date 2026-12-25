import Sabrina.Kernel.LocalModelCheck.CertCtx
import Proofs.Kernel.LocalModelCheck.Graph

/-! Proofs about `Sabrina.Kernel.LocalModelCheck.CertCtx`. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

theorem conjRefutedLocalD_sound (c : CoreTBox p) {dualOf : Array (Option Nat)}
    (hdual : ∀ k, k < c.table.concepts.size → dualOf.getD k none = c.table.lookup (c.concept k).dual)
    {st : State} {v fuel k : Nat}
    (h : conjRefutedLocalD c dualOf (st.labels.getD v {}) fuel k = true) : ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjRefutedLocalD at h
    by_cases h1 : (decide (k < c.table.concepts.size) &&
        !isUnsupportedAntecedent c.table (k + 1) k &&
        !(st.labels.getD v {}).contains k) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact .posAbsent h1.1.1 h1.1.2 (fun hm => by rw [Std.HashSet.contains_iff_mem.mpr hm] at h1; cases h1.2)
    · rw [if_neg h1] at h
      by_cases hdual' : (decide (k < c.table.concepts.size) && containsOpt (st.labels.getD v {}) (dualOf.getD k none)) = true
      · rw [Bool.and_eq_true, decide_eq_true_eq] at hdual'
        obtain ⟨hk, hd⟩ := hdual'
        rw [hdual k hk] at hd
        cases hlk : c.table.lookup (c.concept k).dual with
        | none => rw [hlk] at hd; cases hd
        | some nk =>
          rw [hlk] at hd
          have hsp := Table.lookup_spec hlk
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hd)
      · rw [if_neg hdual'] at h
        by_cases hkN : k < c.table.nodes.size
        · rw [if_pos hkN] at h
          cases hnd : c.table.nodes.getD k .top with
          | conj l r =>
            rw [hnd] at h; dsimp only at h
            rcases Bool.or_eq_true_iff.mp h with hl | hr
            · exact .conjL hkN hnd (ih hl)
            · exact .conjR hkN hnd (ih hr)
          | _ => rw [hnd] at h; cases h
        · rw [if_neg hkN] at h; cases h

theorem unpackVisNode_packVisNode {strideG strideQ ρ' g q : Nat}
    (hg : g < strideG) (hq : q < strideQ) :
    unpackVisNode strideG strideQ (packVisNode strideG strideQ ρ' g q) = (ρ', g, q) := by
  have hQpos : 0 < strideQ := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hGpos : 0 < strideG := Nat.lt_of_le_of_lt (Nat.zero_le _) hg
  unfold unpackVisNode packVisNode
  have hmodQ : ((ρ' * strideG + g) * strideQ + q) % strideQ = q := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]
  have hdivQ : ((ρ' * strideG + g) * strideQ + q) / strideQ = ρ' * strideG + g := by
    rw [Nat.mul_comm (ρ' * strideG + g) strideQ, Nat.mul_add_div hQpos, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hdivG : (ρ' * strideG + g) / strideG = ρ' := by
    rw [Nat.mul_comm ρ' strideG, Nat.mul_add_div hGpos, Nat.div_eq_of_lt hg, Nat.add_zero]
  have hmodG : (ρ' * strideG + g) % strideG = g := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg]
  simp only [hmodQ, hdivQ, hdivG, hmodG]

theorem allStCanonGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {u : Nat} {f : Nat → Nat → Bool}
    (hcan : ∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v)
    (hmem : ∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList)
    (h : allStCanonGraphSteps c.index st crit ctx u f = true)
    {a u' : Nat} (hstep : CanonGraphStep c st crit u a u') :
    f a u' = true := by
  unfold allStCanonGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hout⟩, hinn⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have h1 := array_all_sound hout e he
    rw [isActiveB_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1
  · have hwMem : w ∈ (ctx.stNomMembers.getD u #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (ρ_in, u') hin

theorem allStCanonRevGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {u' : Nat} {f : Nat → Nat → Bool}
    (hcan : ∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v)
    (hmem : ∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList)
    (h : allStCanonRevGraphSteps c.index st crit ctx u' f = true)
    {a u : Nat} (hstep : CanonRevGraphStep c st crit u' a u) :
    f a u = true := by
  unfold allStCanonRevGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hinn⟩, hout⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨w, hwAct, hwCan, hin⟩ | ⟨e, he, htAct, rfl, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have hwMem : w ∈ (ctx.stNomMembers.getD u' #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (a, u) hin
  · have h1 := array_all_sound hout e he
    rw [isActiveB_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1

private theorem binSearchGo_sound {α : Type} [BEq α] [LawfulBEq α] {lt : α → α → Bool}
    {arr : Array α} {x : α} {fuel lo hi : Nat}
    (h : binSearchGo lt arr x fuel lo hi = true) : x ∈ arr.toList := by
  induction fuel generalizing lo hi with
  | zero => cases h
  | succ fuel ih =>
    unfold binSearchGo at h
    split at h
    · cases h
    · dsimp only at h
      cases hget : arr[lo + (hi - lo) / 2]? with
      | none => rw [hget] at h; cases h
      | some v =>
        rw [hget] at h; dsimp only at h
        by_cases heq : (v == x) = true
        · have hveq := beq_iff_eq.mp heq; subst hveq
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
        · rw [ite_eq_right heq] at h
          by_cases hlt : lt v x = true
          · rw [ite_eq_left hlt] at h; exact ih h
          · rw [ite_eq_right hlt] at h; exact ih h

theorem checkArrMemSorted_sound {α : Type} [BEq α] [LawfulBEq α] {lt : α → α → Bool}
    {arrs : Array (Array α)} {u : Nat} {x : α}
    (h : checkArrMemSorted lt arrs u x = true) :
    x ∈ (arrs.getD u #[]).toList := by
  unfold checkArrMemSorted at h
  dsimp only at h
  by_cases hsz : (arrs.getD u #[]).size ≤ 16
  · rw [ite_eq_left hsz] at h
    exact mem_of_contains_array h
  · rw [ite_eq_right hsz] at h
    exact binSearchGo_sound h

theorem certLocalCertCtx_satClosed (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx}
    (h : certLocalCertCtx c c.index st crit ctx = true) :
    SatClosed c st crit := by
  unfold certLocalCertCtx at h
  simp only [parAnd2_eq, Bool.and_eq_true] at h
  obtain ⟨hsatOk, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hposOk, haffOk⟩, hautoOk⟩, htopOk⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    ⟨⟨hstNomCanonOk, _⟩, ⟨hvisOk, _⟩⟩⟩ := h
  simp only [beq_iff_eq] at htopOk
  obtain ⟨⟨_, hdualSz⟩, hdualAll⟩ := htopOk
  have hdualEq : ∀ k, k < c.table.concepts.size → ctx.dualOf.getD k none = c.table.lookup (c.concept k).dual :=
    fun k hk => beq_iff_eq.mp (parAllRangeC_sound hdualAll k hk)
  have hdualOpt : ∀ k, ctx.dualOf.getD k none = c.table.lookup (c.concept k).dual ∨ ctx.dualOf.getD k none = none := by
    intro k
    by_cases hk : k < c.table.concepts.size
    · exact .inl (hdualEq k hk)
    · right
      have hk' : ¬ k < ctx.dualOf.size := by omega
      simp [Array.getD_eq_getD_getElem?, hk']
  have hautoCert : ∀ auto, ctx.auto? = some auto → RoleAutoCert c auto := by
    intro auto ha; rw [ha] at hautoOk; exact certifyRoleAuto_sound c auto hautoOk
  have hnomTblOk : ∀ auto, ctx.auto? = some auto →
      checkNomCanonTable c st crit { canonArr := ctx.stCanonArr, members := ctx.stNomMembers } = true := by
    intro auto ha; rw [ha] at hstNomCanonOk; exact hstNomCanonOk
  have hvisSound : ∀ auto, ctx.auto? = some auto → ChainAllVisSound c st crit auto ctx.visByPair := by
    intro auto ha ρ' g vis hget u q huq
    cases hha : ctx.hasActiveChainAll with
    | false =>
      rw [hha] at hvisOk; simp only [Bool.not_false, ↓reduceIte] at hvisOk
      exact absurd (allHashMap_sound hvisOk (ρ', g) vis hget) (by decide)
    | true =>
      rw [hha] at hvisOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha] at hvisOk
      have h1 := allHashSet_sound (parAllHashMap_sound hvisOk (ρ', g) vis hget) (u, q) huq
      simp only [Bool.and_eq_true] at h1
      obtain ⟨hcan, hmem⟩ := checkNomCanonTable_sound c (hnomTblOk auto ha)
      refine ⟨fun hnull => ?_, fun a u' hu'Act hu'Can hcgs q' hstq => ?_⟩
      · have h2 := h1.1.2
        rw [hnull, Bool.not_true, Bool.false_or] at h2
        exact Std.HashSet.contains_iff_mem.mp h2
      · have h2 := allStCanonGraphSteps_sound c hcan hmem h1.2 hcgs
        rw [isActiveB_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
          Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h2
        exact Std.HashSet.contains_iff_mem.mp h2
  exact certifySatClosedWithVisD_sound c hcore hdualEq hdualOpt hposOk haffOk hautoCert hnomTblOk hvisSound hsatOk

theorem certLocalCertCtx_rootSomeOk (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx}
    (h : certLocalCertCtx c c.index st crit ctx = true) :
    ∀ v, ActiveNode st crit v → rootOkB c c.index st crit v = true → RootSomeOk c st crit v := by
  have hcl := certLocalCertCtx_satClosed c hcore h
  exact fun _ hv hr => rootSomeOk_of_rootOkB hcl.labelListIff hcl.activeOut hv hr

end Sabrina.OWL2.SatGraph.Coupled
