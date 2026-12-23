import Sabrina.Calculi.Saturation.Horn.Saturate
import Proofs.Calculi.Saturation.ParallelEL
import Proofs.Calculi.Saturation.Horn.Normalize

/-! Proofs about `Sabrina.Calculi.Saturation.Horn.Saturate`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.ParallelEL

/-! ### 3. Kernel Soundness Proofs for `checkCBSound` -/

private theorem mem_toList_of_getElem? {α : Type} {xs : Array α} {idx : Nat} {v : α}
    (h : xs[idx]? = some v) : v ∈ xs.toList := by
  have hlt : idx < xs.size := by
    apply Classical.byContradiction; intro hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [Array.getElem?_eq_getElem hlt] at h
  cases h
  exact Array.getElem_mem_toList hlt

private theorem array_all_iff {α : Type} {xs : Array α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x ∈ xs.toList, p x = true := by
  rw [← Array.all_toList, List.all_eq_true]

private theorem array_any_iff {α : Type} {xs : Array α} {p : α → Bool} :
    xs.any p = true ↔ ∃ x ∈ xs.toList, p x = true := by
  rw [← Array.any_toList, List.any_eq_true]

private theorem array_contains_iff {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α} :
    xs.contains a = true ↔ a ∈ xs.toList := by
  rw [Array.contains_iff_mem, Array.mem_def]

private theorem checkRoleFacts_sound {dm : DatatypeMap} {norm : NormResult} {cert : CBCert}
    {i : Interpretation dm}
    (hax : ∀ ax ∈ norm.axioms.toList, ax.holds norm.table i)
    (hall : ∀ idx, idx < cert.roleFacts.size → checkRoleFact norm cert idx = true) :
    ∀ (idx : Nat) (rf : RoleFact), cert.roleFacts[idx]? = some rf → rf.holds norm.table i := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro rf hrf
    have hlt : idx < cert.roleFacts.size := by
      apply Classical.byContradiction; intro hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrf; cases hrf
    have hchk := hall idx hlt
    unfold checkRoleFact at hchk
    rw [hrf] at hchk
    cases hj : rf.just with
    | refl =>
      simp only [hj, beq_iff_eq] at hchk
      intro x y hxy; rw [← hchk]; exact hxy
    | ax axIdx =>
      simp only [hj] at hchk
      cases hget : norm.axioms[axIdx]? with
      | none => rw [hget] at hchk; cases hchk
      | some ax =>
        rw [hget] at hchk
        cases ax with
        | roleSub r s =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨hr, hs⟩ := hchk
          have hh := hax (.roleSub r s) (mem_toList_of_getElem? hget)
          rw [hr, hs] at hh
          exact hh
        | _ => cases hchk
    | trans f1 f2 =>
      simp only [hj, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hf1, hf2⟩, hrest⟩ := hchk
      cases h1 : cert.roleFacts[f1]? with
      | none => rw [h1] at hrest; cases hrest
      | some rf1 =>
        cases h2 : cert.roleFacts[f2]? with
        | none => rw [h1, h2] at hrest; cases hrest
        | some rf2 =>
          rw [h1, h2] at hrest
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨he1, he2⟩, he3⟩ := hrest
          have hh1 := ih f1 hf1 rf1 h1
          have hh2 := ih f2 hf2 rf2 h2
          intro x y hxy
          rw [← he1] at hxy
          rw [← he3]
          exact hh2 x y (he2 ▸ hh1 x y hxy)

private theorem deliveredByAllPrems_sound {dm : DatatypeMap} {norm : NormResult} {cert : CBCert}
    {i : Interpretation dm}
    (hax : ∀ ax ∈ norm.axioms.toList, ax.holds norm.table i)
    (hroles : ∀ (idx : Nat) (rf : RoleFact), cert.roleFacts[idx]? = some rf → rf.holds norm.table i)
    {h r myRank : Nat} {allPrems : Array (Nat × Nat × Nat)} {ctxH : Array Nat}
    (hctxH : cert.contexts[h]? = some ctxH)
    (hsubIH : ∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.rank < myRank →
      sf.holds norm.table cert.contexts i)
    {x y : i.Object} (hx : ctxHolds norm.table i x ctxH) (hry : rolePath i (norm.table.roleOf r) x y)
    {c : Nat} (hdel : deliveredByAllPrems norm cert h r myRank allPrems c = true) :
    classHolds i y (norm.table.exprOf c) := by
  unfold deliveredByAllPrems at hdel
  obtain ⟨⟨allAxIdx, subAllAIdx, rfIdx⟩, _, hp⟩ := array_any_iff.mp hdel
  rw [beq_iff_eq] at hp
  unfold checkAllPrem at hp
  dsimp only at hp
  cases hgetAx : norm.axioms[allAxIdx]? with
  | none => simp [hgetAx] at hp
  | some ax =>
    cases hgetSf : cert.subFacts[subAllAIdx]? with
    | none => simp [hgetAx, hgetSf] at hp
    | some sfA =>
      cases hgetRf : cert.roleFacts[rfIdx]? with
      | none => simp [hgetAx, hgetSf, hgetRf] at hp
      | some rf =>
        simp only [hgetAx, hgetSf, hgetRf] at hp
        cases ax with
        | allR a s d =>
          dsimp only at hp
          split at hp
          · rename_i hc
            have hdc : d = c := Option.some.inj hp
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨hhA, hcA⟩, hrA⟩, hrr⟩, hrs⟩ := hc
            have haxH := hax (.allR a s d) (mem_toList_of_getElem? hgetAx)
            have hsfH := hsubIH subAllAIdx sfA hgetSf hrA ctxH (hhA.symm ▸ hctxH) x hx
            rw [hcA] at hsfH
            have hrfH := hroles rfIdx rf hgetRf x y (hrr.symm ▸ hry)
            rw [hrs] at hrfH
            rw [← hdc]
            exact haxH x hsfH y hrfH
          · cases hp
        | _ => cases hp

/-- Mutual rank-stratified soundness of all `SubFact`s and `LinkFact`s in a verified `CBCert`. -/
theorem checkCBSound_holds {dm : DatatypeMap} {norm : NormResult} {cert : CBCert}
    {numWorkers : Nat} {i : Interpretation dm}
    (hwf : norm.table.WF)
    (hax : ∀ ax ∈ norm.axioms.toList, ax.holds norm.table i)
    (hcheck : checkCBSound norm cert numWorkers = true) :
    (∀ (idx : Nat) (rf : RoleFact), cert.roleFacts[idx]? = some rf → rf.holds norm.table i) ∧
    (∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.holds norm.table cert.contexts i) ∧
    (∀ (idx : Nat) (lf : LinkFact), cert.linkFacts[idx]? = some lf → lf.holds norm.table cert.contexts i) := by
  unfold checkCBSound at hcheck
  simp only [Bool.and_eq_true, allRangePar_iff] at hcheck
  obtain ⟨⟨hRoleAll, hSubAll⟩, hLinkAll⟩ := hcheck
  have hroles := checkRoleFacts_sound hax hRoleAll
  have hmut : ∀ (rk : Nat),
      (∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.rank = rk →
        sf.holds norm.table cert.contexts i) ∧
      (∀ (idx : Nat) (lf : LinkFact), cert.linkFacts[idx]? = some lf → lf.rank = rk →
        lf.holds norm.table cert.contexts i) := by
    intro rk
    induction rk using Nat.strongRecOn with
    | ind rk ih =>
      have hsubLT : ∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.rank < rk →
          sf.holds norm.table cert.contexts i :=
        fun idx sf hsf hlt => (ih sf.rank hlt).1 idx sf hsf rfl
      have hlinkLT : ∀ (idx : Nat) (lf : LinkFact), cert.linkFacts[idx]? = some lf → lf.rank < rk →
          lf.holds norm.table cert.contexts i :=
        fun idx lf hlf hlt => (ih lf.rank hlt).2 idx lf hlf rfl
      constructor
      · -- SubFact case
        intro idx sf hsf hrk ctxH hctxH x hx
        have hlt : idx < cert.subFacts.size := by
          apply Classical.byContradiction; intro hge
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsf; cases hsf
        have hchk := hSubAll idx hlt
        unfold checkSubFact at hchk
        rw [hsf] at hchk
        cases hj : sf.just with
        | inCtx pos =>
          simp only [hj, hctxH, beq_iff_eq] at hchk
          exact hx sf.c (mem_toList_of_getElem? hchk)
        | top =>
          simp only [hj, beq_iff_eq] at hchk
          rw [hchk, CBTable.exprOf_zero hwf]
          exact i.thingExt x
        | conj axIdx prems =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => rw [hgetAx] at hchk; cases hchk
          | some ax =>
            rw [hgetAx] at hchk
            cases ax with
            | sub lhs rhs =>
              simp only [Bool.and_eq_true, beq_iff_eq, allRangeSeq_iff] at hchk
              obtain ⟨⟨hrhs, hsz⟩, hprems⟩ := hchk
              have haxH := hax (.sub lhs rhs) (mem_toList_of_getElem? hgetAx)
              rw [← hrhs]
              apply haxH x
              intro c hc
              obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hc
              have hjlt' : j < lhs.size := by simpa using hjlt
              have hpj := hprems j (Nat.zero_le _) hjlt'
              have hlj : lhs[j]? = some lhs[j] := Array.getElem?_eq_getElem hjlt'
              have hjltP : j < prems.size := hsz.symm ▸ hjlt'
              have hpIdx : prems[j]? = some prems[j] := Array.getElem?_eq_getElem hjltP
              simp only [hlj, hpIdx] at hpj
              cases hgetP : cert.subFacts[prems[j]]? with
              | none => simp [hgetP] at hpj
              | some sfP =>
                simp only [hgetP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpj
                obtain ⟨⟨hhP, hcP⟩, hrP⟩ := hpj
                have hhold := hsubLT prems[j] sfP hgetP (hrk ▸ hrP) ctxH (hhP.symm ▸ hctxH) x hx
                rw [hcP] at hhold
                exact hhold
            | _ => cases hchk
        | exElim axIdx linkIdx rfIdx subKIdx =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetL : cert.linkFacts[linkIdx]? with
            | none => simp [hgetAx, hgetL] at hchk
            | some lf =>
              cases hgetRf : cert.roleFacts[rfIdx]? with
              | none => simp [hgetAx, hgetL, hgetRf] at hchk
              | some rf =>
                cases hgetSk : cert.subFacts[subKIdx]? with
                | none => simp [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                | some sfK =>
                  simp only [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                  cases ax with
                  | existL s a b =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Option.isSome_iff_exists] at hchk
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hhl⟩, hrl⟩, hrr⟩, hrs⟩, hhk⟩, hca⟩, hrkK⟩, ⟨ctxK, hctxK⟩⟩ := hchk
                    have haxH := hax (.existL s a b) (mem_toList_of_getElem? hgetAx)
                    obtain ⟨y, hry, hyK⟩ :=
                      hlinkLT linkIdx lf hgetL (hrk ▸ hrl) ctxH ctxK (hhl.symm ▸ hctxH) hctxK x hx
                    have hsy := hroles rfIdx rf hgetRf x y (hrr.symm ▸ hry)
                    rw [hrs] at hsy
                    have hya := hsubLT subKIdx sfK hgetSk (hrk ▸ hrkK) ctxK (hhk.symm ▸ hctxK) y hyK
                    rw [hca] at hya
                    rw [← hb]
                    exact haxH x y hsy hya
                  | _ => cases hchk
        | invAll axIdx linkIdx rfIdx subKIdx =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetL : cert.linkFacts[linkIdx]? with
            | none => simp [hgetAx, hgetL] at hchk
            | some lf =>
              cases hgetRf : cert.roleFacts[rfIdx]? with
              | none => simp [hgetAx, hgetL, hgetRf] at hchk
              | some rf =>
                cases hgetSk : cert.subFacts[subKIdx]? with
                | none => simp [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                | some sfK =>
                  simp only [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                  cases ax with
                  | allR a sInv b =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Option.isSome_iff_exists] at hchk
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hhl⟩, hrl⟩, hrr⟩, hrs⟩, hhk⟩, hca⟩, hrkK⟩, ⟨ctxK, hctxK⟩⟩ := hchk
                    have haxH := hax (.allR a sInv b) (mem_toList_of_getElem? hgetAx)
                    obtain ⟨y, hry, hyK⟩ :=
                      hlinkLT linkIdx lf hgetL (hrk ▸ hrl) ctxH ctxK (hhl.symm ▸ hctxH) hctxK x hx
                    have hinv := hroles rfIdx rf hgetRf x y (hrr.symm ▸ hry)
                    rw [hrs, CBTable.roleOf_invRole hwf i sInv x y] at hinv
                    have hya := hsubLT subKIdx sfK hgetSk (hrk ▸ hrkK) ctxK (hhk.symm ▸ hctxK) y hyK
                    rw [hca] at hya
                    rw [← hb]
                    exact haxH y hya x hinv
                  | _ => cases hchk
        | botLink linkIdx subKBotIdx =>
          simp only [hj] at hchk
          cases hgetL : cert.linkFacts[linkIdx]? with
          | none => simp [hgetL] at hchk
          | some lf =>
            cases hgetSk : cert.subFacts[subKBotIdx]? with
            | none => simp [hgetL, hgetSk] at hchk
            | some sfK =>
              simp only [hgetL, hgetSk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                Option.isSome_iff_exists] at hchk
              obtain ⟨⟨⟨⟨⟨⟨hc1, hhl⟩, hrl⟩, hhk⟩, hk1⟩, hrkK⟩, ⟨ctxK, hctxK⟩⟩ := hchk
              obtain ⟨y, _, hyK⟩ :=
                hlinkLT linkIdx lf hgetL (hrk ▸ hrl) ctxH ctxK (hhl.symm ▸ hctxH) hctxK x hx
              have hyBot := hsubLT subKBotIdx sfK hgetSk (hrk ▸ hrkK) ctxK (hhk.symm ▸ hctxK) y hyK
              rw [hk1, CBTable.exprOf_one hwf] at hyBot
              exact absurd hyBot (i.nothingExt y)
        | reflAll reflAxIdx rfIdx allAxIdx subAIdx =>
          simp only [hj] at hchk
          cases hgetR : norm.axioms[reflAxIdx]? with
          | none => simp [hgetR] at hchk
          | some axR =>
            cases hgetRf : cert.roleFacts[rfIdx]? with
            | none => simp [hgetR, hgetRf] at hchk
            | some rf =>
              cases hgetA : norm.axioms[allAxIdx]? with
              | none => simp [hgetR, hgetRf, hgetA] at hchk
              | some axA =>
                cases hgetSf : cert.subFacts[subAIdx]? with
                | none => simp [hgetR, hgetRf, hgetA, hgetSf] at hchk
                | some sfA =>
                  simp only [hgetR, hgetRf, hgetA, hgetSf] at hchk
                  cases axR with
                  | roleRefl r0 =>
                    cases axA with
                    | allR a s b =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
                      obtain ⟨⟨⟨⟨⟨hb, hrr⟩, hrs⟩, hha⟩, hca⟩, hrA⟩ := hchk
                      have hrefl := hax (.roleRefl r0) (mem_toList_of_getElem? hgetR) x
                      have hsxx := hroles rfIdx rf hgetRf x x (hrr.symm ▸ hrefl)
                      rw [hrs] at hsxx
                      have hxa := hsubLT subAIdx sfA hgetSf (hrk ▸ hrA) ctxH (hha.symm ▸ hctxH) x hx
                      rw [hca] at hxa
                      have hallA := hax (.allR a s b) (mem_toList_of_getElem? hgetA)
                      rw [← hb]
                      exact hallA x hxa x hsxx
                    | _ => cases hchk
                  | _ => cases hchk
        | parentMerge maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx subK2CIdx =>
          simp only [hj] at hchk
          cases hgetM : norm.axioms[maxAxIdx]? with
          | none => simp [hgetM] at hchk
          | some axM =>
            cases hgetL1 : cert.linkFacts[link1Idx]? with
            | none => simp [hgetM, hgetL1] at hchk
            | some l1 =>
              cases hgetRf1 : cert.roleFacts[rf1Idx]? with
              | none => simp [hgetM, hgetL1, hgetRf1] at hchk
              | some rf1 =>
                cases hgetHB : cert.subFacts[subHBIdx]? with
                | none => simp [hgetM, hgetL1, hgetRf1, hgetHB] at hchk
                | some sfHB =>
                  cases hgetKA : cert.subFacts[subKAIdx]? with
                  | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA] at hchk
                  | some sfKA =>
                    cases hgetL2 : cert.linkFacts[link2Idx]? with
                    | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2] at hchk
                    | some l2 =>
                      cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                      | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2] at hchk
                      | some rf2 =>
                        cases hgetK2B : cert.subFacts[subK2BIdx]? with
                        | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B] at hchk
                        | some sfK2B =>
                          cases hgetK2C : cert.subFacts[subK2CIdx]? with
                          | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B, hgetK2C] at hchk
                          | some sfK2C =>
                            simp only [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B, hgetK2C] at hchk
                            cases axM with
                            | maxOne a s b =>
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                                Option.isSome_iff_exists, and_assoc] at hchk
                              obtain ⟨hl1h, hl1r, hrf1r, hrf1s, hhbH, hhbC, hhbR,
                                hkaH, hkaC, hkaR, hl2h, hl2r, hrf2r, hrf2s,
                                hk2bH, hk2bC, hk2bR, hk2cH, hk2cC, hk2cR,
                                ⟨ctxK1, hctxK1⟩, ⟨ctxK2, hctxK2⟩⟩ := hchk
                              obtain ⟨y, hr1y, hyK1⟩ :=
                                hlinkLT link1Idx l1 hgetL1 (hrk ▸ hl1r) ctxH ctxK1 (hl1h.symm ▸ hctxH) hctxK1 x hx
                              have hsyx := hroles rf1Idx rf1 hgetRf1 x y (hrf1r.symm ▸ hr1y)
                              rw [hrf1s, CBTable.roleOf_invRole hwf i s x y] at hsyx
                              have hxb := hsubLT subHBIdx sfHB hgetHB (hrk ▸ hhbR) ctxH (hhbH.symm ▸ hctxH) x hx
                              rw [hhbC] at hxb
                              have hya := hsubLT subKAIdx sfKA hgetKA (hrk ▸ hkaR) ctxK1 (hkaH.symm ▸ hctxK1) y hyK1
                              rw [hkaC] at hya
                              obtain ⟨z, hr2z, hzK2⟩ :=
                                hlinkLT link2Idx l2 hgetL2 (hrk ▸ hl2r) ctxK1 ctxK2 (hl2h.symm ▸ hctxK1) hctxK2 y hyK1
                              have hsyz := hroles rf2Idx rf2 hgetRf2 y z (hrf2r.symm ▸ hr2z)
                              rw [hrf2s] at hsyz
                              have hzb := hsubLT subK2BIdx sfK2B hgetK2B (hrk ▸ hk2bR) ctxK2 (hk2bH.symm ▸ hctxK2) z hzK2
                              rw [hk2bC] at hzb
                              have hzc := hsubLT subK2CIdx sfK2C hgetK2C (hrk ▸ hk2cR) ctxK2 (hk2cH.symm ▸ hctxK2) z hzK2
                              rw [hk2cC] at hzc
                              have hmax := hax (.maxOne a s b) (mem_toList_of_getElem? hgetM)
                              have hxz : x = z := hmax y hya x z hsyx hxb hsyz hzb
                              exact hxz ▸ hzc
                            | _ => cases hchk
      · -- LinkFact case
        intro idx lf hlf hrk ctxH ctxK hctxH hctxK x hx
        have hlt : idx < cert.linkFacts.size := by
          apply Classical.byContradiction; intro hge
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlf; cases hlf
        have hchk := hLinkAll idx hlt
        unfold checkLinkFact at hchk
        simp only [hlf, hctxK] at hchk
        cases hj : lf.just with
        | exIntro axIdx subAIdx allPrems =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetSf : cert.subFacts[subAIdx]? with
            | none => simp [hgetAx, hgetSf] at hchk
            | some sfA =>
              simp only [hgetAx, hgetSf] at hchk
              cases ax with
              | existR a r b =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
                obtain ⟨⟨⟨⟨⟨hr, hha⟩, hca⟩, hrA⟩, _⟩, hmemAll⟩ := hchk
                have hxa := hsubLT subAIdx sfA hgetSf (hrk ▸ hrA) ctxH (hha.symm ▸ hctxH) x hx
                rw [hca] at hxa
                have haxH := hax (.existR a r b) (mem_toList_of_getElem? hgetAx)
                obtain ⟨y, hry, hyb⟩ := haxH x hxa
                rw [hr] at hry
                refine ⟨y, hry, fun c hc => ?_⟩
                have hcov := array_all_iff.mp hmemAll c hc
                simp only [Bool.or_eq_true, beq_iff_eq] at hcov
                rcases hcov with rfl | hdel
                · exact hyb
                · exact deliveredByAllPrems_sound hax hroles hctxH
                    (fun i' s' hs' hlt' => hsubLT i' s' hs' (hrk ▸ hlt')) hx hry hdel
              | _ => cases hchk
        | allProp prevLinkIdx allPrems =>
          simp only [hj] at hchk
          cases hgetPrev : cert.linkFacts[prevLinkIdx]? with
          | none => simp [hgetPrev] at hchk
          | some prevLf =>
            simp only [hgetPrev] at hchk
            cases hctx0 : cert.contexts[prevLf.k]? with
            | none => simp [hctx0] at hchk
            | some ctxK0 =>
              simp only [hctx0, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
              obtain ⟨⟨⟨⟨hhl, hrl⟩, hrkP⟩, _⟩, hmemAll⟩ := hchk
              obtain ⟨y, hry, hyK0⟩ :=
                hlinkLT prevLinkIdx prevLf hgetPrev (hrk ▸ hrkP) ctxH ctxK0 (hhl.symm ▸ hctxH) hctx0 x hx
              rw [hrl] at hry
              refine ⟨y, hry, fun c hc => ?_⟩
              have hcov := array_all_iff.mp hmemAll c hc
              simp only [Bool.or_eq_true] at hcov
              rcases hcov with hinc | hdel
              · exact hyK0 c (array_contains_iff.mp hinc)
              · exact deliveredByAllPrems_sound hax hroles hctxH
                  (fun i' s' hs' hlt' => hsubLT i' s' hs' (hrk ▸ hlt')) hx hry hdel
        | chainComp axIdx link1Idx rf1Idx link2Idx rf2Idx =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetL1 : cert.linkFacts[link1Idx]? with
            | none => simp [hgetAx, hgetL1] at hchk
            | some l1 =>
              cases hgetRf1 : cert.roleFacts[rf1Idx]? with
              | none => simp [hgetAx, hgetL1, hgetRf1] at hchk
              | some rf1 =>
                cases hgetL2 : cert.linkFacts[link2Idx]? with
                | none => simp [hgetAx, hgetL1, hgetRf1, hgetL2] at hchk
                | some l2 =>
                  cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                  | none => simp [hgetAx, hgetL1, hgetRf1, hgetL2, hgetRf2] at hchk
                  | some rf2 =>
                    simp only [hgetAx, hgetL1, hgetRf1, hgetL2, hgetRf2] at hchk
                    cases ax with
                    | roleChain s1 s2 s =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                        Option.isSome_iff_exists] at hchk
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hl1h⟩, hr1⟩, hrf1r⟩, hrf1s⟩, hl2h⟩, hl2k⟩, hr2⟩, hrf2r⟩, hrf2s⟩,
                        ⟨ctxK1, hctxK1⟩⟩ := hchk
                      obtain ⟨y, hr1y, hyK1⟩ :=
                        hlinkLT link1Idx l1 hgetL1 (hrk ▸ hr1) ctxH ctxK1 (hl1h.symm ▸ hctxH) hctxK1 x hx
                      obtain ⟨z, hr2z, hzK2⟩ :=
                        hlinkLT link2Idx l2 hgetL2 (hrk ▸ hr2) ctxK1 ctxK (hl2h.symm ▸ hctxK1) (hl2k.symm ▸ hctxK) y hyK1
                      have hs1y := hroles rf1Idx rf1 hgetRf1 x y (hrf1r.symm ▸ hr1y)
                      rw [hrf1s] at hs1y
                      have hs2z := hroles rf2Idx rf2 hgetRf2 y z (hrf2r.symm ▸ hr2z)
                      rw [hrf2s] at hs2z
                      have haxH := hax (.roleChain s1 s2 s) (mem_toList_of_getElem? hgetAx)
                      exact ⟨z, hs ▸ haxH x y z hs1y hs2z, hzK2⟩
                    | _ => cases hchk
        | reflLink reflAxIdx rfIdx =>
          simp only [hj] at hchk
          cases hgetR : norm.axioms[reflAxIdx]? with
          | none => simp [hgetR] at hchk
          | some axR =>
            cases hgetRf : cert.roleFacts[rfIdx]? with
            | none => simp [hgetR, hgetRf] at hchk
            | some rf =>
              simp only [hgetR, hgetRf] at hchk
              cases axR with
              | roleRefl r0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                obtain ⟨⟨hk, hrr⟩, hrs⟩ := hchk
                have hrefl := hax (.roleRefl r0) (mem_toList_of_getElem? hgetR) x
                have hrx := hroles rfIdx rf hgetRf x x (hrr.symm ▸ hrefl)
                rw [hrs] at hrx
                have heqCtx : ctxK = ctxH := by
                  rw [hk] at hctxK; rw [hctxK] at hctxH; exact Option.some.inj hctxH
                exact ⟨x, hrx, heqCtx ▸ hx⟩
              | _ => cases hchk
        | siblingMerge maxAxIdx subAIdx link1Idx rf1Idx subK1BIdx link2Idx rf2Idx subK2BIdx =>
          simp only [hj] at hchk
          cases hgetM : norm.axioms[maxAxIdx]? with
          | none => simp [hgetM] at hchk
          | some axM =>
            cases hgetA : cert.subFacts[subAIdx]? with
            | none => simp [hgetM, hgetA] at hchk
            | some sfA =>
              cases hgetL1 : cert.linkFacts[link1Idx]? with
              | none => simp [hgetM, hgetA, hgetL1] at hchk
              | some l1 =>
                cases hgetRf1 : cert.roleFacts[rf1Idx]? with
                | none => simp [hgetM, hgetA, hgetL1, hgetRf1] at hchk
                | some rf1 =>
                  cases hgetK1B : cert.subFacts[subK1BIdx]? with
                  | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B] at hchk
                  | some sfK1B =>
                    cases hgetL2 : cert.linkFacts[link2Idx]? with
                    | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2] at hchk
                    | some l2 =>
                      cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                      | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2, hgetRf2] at hchk
                      | some rf2 =>
                        cases hgetK2B : cert.subFacts[subK2BIdx]? with
                        | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2, hgetRf2, hgetK2B] at hchk
                        | some sfK2B =>
                          simp only [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2, hgetRf2, hgetK2B] at hchk
                          cases axM with
                          | maxOne a s b =>
                            cases hctx1 : cert.contexts[l1.k]? with
                            | none => simp [hctx1] at hchk
                            | some ctxK1 =>
                              cases hctx2 : cert.contexts[l2.k]? with
                              | none => simp [hctx1, hctx2] at hchk
                              | some ctxK2 =>
                                simp only [hctx1, hctx2, Bool.and_eq_true, beq_iff_eq,
                                  decide_eq_true_eq, and_assoc] at hchk
                                obtain ⟨hha, hca, hra, hl1h, hl1r, hl1rk, hrf1r, hrf1s,
                                  hk1H, hk1C, hk1R, hl2h, hl2rk, hrf2r, hrf2s,
                                  hk2H, hk2C, hk2R, hcov⟩ := hchk
                                have hxa := hsubLT subAIdx sfA hgetA (hrk ▸ hra) ctxH (hha.symm ▸ hctxH) x hx
                                rw [hca] at hxa
                                obtain ⟨y1, hr1y1, hy1K1⟩ :=
                                  hlinkLT link1Idx l1 hgetL1 (hrk ▸ hl1rk) ctxH ctxK1 (hl1h.symm ▸ hctxH) hctx1 x hx
                                have hsy1 := hroles rf1Idx rf1 hgetRf1 x y1 (hrf1r.symm ▸ hr1y1)
                                rw [hrf1s] at hsy1
                                have hy1b := hsubLT subK1BIdx sfK1B hgetK1B (hrk ▸ hk1R) ctxK1 (hk1H.symm ▸ hctx1) y1 hy1K1
                                rw [hk1C] at hy1b
                                obtain ⟨y2, hr2y2, hy2K2⟩ :=
                                  hlinkLT link2Idx l2 hgetL2 (hrk ▸ hl2rk) ctxH ctxK2 (hl2h.symm ▸ hctxH) hctx2 x hx
                                have hsy2 := hroles rf2Idx rf2 hgetRf2 x y2 (hrf2r.symm ▸ hr2y2)
                                rw [hrf2s] at hsy2
                                have hy2b := hsubLT subK2BIdx sfK2B hgetK2B (hrk ▸ hk2R) ctxK2 (hk2H.symm ▸ hctx2) y2 hy2K2
                                rw [hk2C] at hy2b
                                have hmax := hax (.maxOne a s b) (mem_toList_of_getElem? hgetM)
                                have heqY : y1 = y2 := hmax x hxa y1 y2 hsy1 hy1b hsy2 hy2b
                                refine ⟨y1, hl1r ▸ hr1y1, fun c hc => ?_⟩
                                have hmem := array_all_iff.mp hcov c hc
                                simp only [Bool.or_eq_true] at hmem
                                rcases hmem with h1 | h2
                                · exact hy1K1 c (array_contains_iff.mp h1)
                                · exact heqY ▸ hy2K2 c (array_contains_iff.mp h2)
                          | _ => cases hchk
        | parentInv maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx =>
          simp only [hj] at hchk
          cases hgetM : norm.axioms[maxAxIdx]? with
          | none => simp [hgetM] at hchk
          | some axM =>
            cases hgetL1 : cert.linkFacts[link1Idx]? with
            | none => simp [hgetM, hgetL1] at hchk
            | some l1 =>
              cases hgetRf1 : cert.roleFacts[rf1Idx]? with
              | none => simp [hgetM, hgetL1, hgetRf1] at hchk
              | some rf1 =>
                cases hgetHB : cert.subFacts[subHBIdx]? with
                | none => simp [hgetM, hgetL1, hgetRf1, hgetHB] at hchk
                | some sfHB =>
                  cases hgetKA : cert.subFacts[subKAIdx]? with
                  | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA] at hchk
                  | some sfKA =>
                    cases hgetL2 : cert.linkFacts[link2Idx]? with
                    | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2] at hchk
                    | some l2 =>
                      cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                      | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2] at hchk
                      | some rf2 =>
                        cases hgetK2B : cert.subFacts[subK2BIdx]? with
                        | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B] at hchk
                        | some sfK2B =>
                          simp only [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B] at hchk
                          cases axM with
                          | maxOne a s b =>
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                              Option.isSome_iff_exists, and_assoc] at hchk
                            obtain ⟨hl1h, hl1k, hl1r, hrf1r, hrf1s, hhbH, hhbC, hhbR,
                              hkaH, hkaC, hkaR, hl2h, hrl, hl2r, hrf2r, hrf2s,
                              hk2bH, hk2bC, hk2bR, ⟨ctxK2, hctxK2⟩⟩ := hchk
                            obtain ⟨y, hr1y, hyK⟩ :=
                              hlinkLT link1Idx l1 hgetL1 (hrk ▸ hl1r) ctxH ctxK (hl1h.symm ▸ hctxH) (hl1k.symm ▸ hctxK) x hx
                            have hsyx := hroles rf1Idx rf1 hgetRf1 x y (hrf1r.symm ▸ hr1y)
                            rw [hrf1s, CBTable.roleOf_invRole hwf i s x y] at hsyx
                            have hxb := hsubLT subHBIdx sfHB hgetHB (hrk ▸ hhbR) ctxH (hhbH.symm ▸ hctxH) x hx
                            rw [hhbC] at hxb
                            have hya := hsubLT subKAIdx sfKA hgetKA (hrk ▸ hkaR) ctxK (hkaH.symm ▸ hl1k.symm ▸ hctxK) y hyK
                            rw [hkaC] at hya
                            obtain ⟨z, hr2z, hzK2⟩ :=
                              hlinkLT link2Idx l2 hgetL2 (hrk ▸ hl2r) ctxK ctxK2 (hl2h.symm ▸ hl1k.symm ▸ hctxK) hctxK2 y hyK
                            have hsyz := hroles rf2Idx rf2 hgetRf2 y z (hrf2r.symm ▸ hr2z)
                            rw [hrf2s] at hsyz
                            have hzb := hsubLT subK2BIdx sfK2B hgetK2B (hrk ▸ hk2bR) ctxK2 (hk2bH.symm ▸ hctxK2) z hzK2
                            rw [hk2bC] at hzb
                            have hmax := hax (.maxOne a s b) (mem_toList_of_getElem? hgetM)
                            have hxz : x = z := hmax y hya x z hsyx hxb hsyz hzb
                            rw [← hxz] at hr2z
                            have hinv : rolePath i (norm.table.roleOf (invRole l2.r)) x y :=
                              (CBTable.roleOf_invRole hwf i l2.r x y).mpr hr2z
                            rw [hrl] at hinv
                            exact ⟨y, hinv, hyK⟩
                          | _ => cases hchk
  exact ⟨hroles,
         fun idx sf hsf => (hmut sf.rank).1 idx sf hsf rfl,
         fun idx lf hlf => (hmut lf.rank).2 idx lf hlf rfl⟩

private theorem ctxHolds_singleton_of_getElem? {dm : DatatypeMap} {t : CBTable}
    {i : Interpretation dm} {ctx : Array Nat} {idA : Nat} {a : IRI} {x : i.Object}
    (hsz : ctx.size = 1) (h0 : ctx[0]? = some idA)
    (heq : t.classes[idA]? = some (.named a)) (hx : i.classes a x) :
    ctxHolds t i x ctx := by
  intro c hc
  obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hc
  have hj0 : j = 0 := by
    have : j < ctx.size := by simpa using hjlt
    omega
  subst hj0
  have hlt0 : 0 < ctx.size := by omega
  have hget : ctx[0]? = some ctx[0] := Array.getElem?_eq_getElem hlt0
  rw [h0] at hget
  have hid : ctx[0] = idA := (Option.some.inj hget).symm
  change classHolds i x (t.exprOf ctx[0])
  rw [hid]
  simp only [CBTable.exprOf, heq, Option.getD_some, classHolds]
  exact hx

/-- Every named subsumption read off a checked certificate is entailed, for every datatype map. -/
theorem extractNamedSubs_sound {dm : DatatypeMap} {o : Ontology} {cert : CBCert} {numWorkers : Nat}
    (hcheck : checkCBSound (extractHornSHIQ o) cert numWorkers = true) {a b : IRI}
    (hmem : (a, b) ∈ extractNamedSubs (extractHornSHIQ o) cert) :
    Entails dm o [.subClassOf (.named a) (.named b)] := by
  simp only [extractNamedSubs, List.mem_filterMap] at hmem
  obtain ⟨sf, hsfMem, hsfEq⟩ := hmem
  intro i ⟨assign, hsat⟩
  let j := i.withAnonymous assign
  have ⟨hwf, hax, _⟩ := extractHornSHIQ_sound (i := j) hsat
  have ⟨_, hSubHolds, _⟩ := checkCBSound_holds hwf hax hcheck
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hsfMem
  have hidxLt' : idx < cert.subFacts.size := by simpa using hidxLt
  have hsfGet : cert.subFacts[idx]? = some sf := by
    rw [Array.getElem?_eq_getElem hidxLt']; exact congrArg some hidxEq
  have hsfH := hSubHolds idx sf hsfGet
  cases hctx : cert.contexts[sf.h]? with
  | none => simp [hctx] at hsfEq
  | some ctx =>
    simp only [hctx] at hsfEq
    split at hsfEq
    · rename_i hsz
      have hsz' : ctx.size = 1 := beq_iff_eq.mp hsz
      cases h0 : (ctx[0]? : Option Nat) with
      | none => simp [h0] at hsfEq
      | some idA =>
        simp only [h0] at hsfEq
        cases hca : (extractHornSHIQ o).table.classes[idA]? with
        | none => simp [hca] at hsfEq
        | some ea =>
          cases hcb : (extractHornSHIQ o).table.classes[sf.c]? with
          | none => simp [hca, hcb] at hsfEq
          | some eb =>
            simp only [hca, hcb] at hsfEq
            cases ea with
            | named a' =>
              cases eb with
              | named b' =>
                cases hsfEq
                refine ⟨assign, fun q hq => ?_⟩
                simp only [List.mem_singleton] at hq; subst hq
                intro x hx
                have hctxX := ctxHolds_singleton_of_getElem? hsz' h0 hca hx
                have hres := hsfH ctx hctx x hctxX
                simpa [CBTable.exprOf, hcb, classHolds] using hres
              | _ => cases hsfEq
            | _ => cases hsfEq
    · cases hsfEq

/-- Every named class read off a checked certificate as unsatisfiable is, for every datatype map. -/
theorem extractNamedUnsats_sound {dm : DatatypeMap} {o : Ontology} {cert : CBCert} {numWorkers : Nat}
    (hcheck : checkCBSound (extractHornSHIQ o) cert numWorkers = true) {a : IRI}
    (hmem : a ∈ extractNamedUnsats (extractHornSHIQ o) cert) :
    Entails dm o [.subClassOf (.named a) (.named nothing)] := by
  simp only [extractNamedUnsats, List.mem_filterMap] at hmem
  obtain ⟨sf, hsfMem, hsfEq⟩ := hmem
  intro i ⟨assign, hsat⟩
  let j := i.withAnonymous assign
  have ⟨hwf, hax, _⟩ := extractHornSHIQ_sound (i := j) hsat
  have ⟨_, hSubHolds, _⟩ := checkCBSound_holds hwf hax hcheck
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hsfMem
  have hidxLt' : idx < cert.subFacts.size := by simpa using hidxLt
  have hsfGet : cert.subFacts[idx]? = some sf := by
    rw [Array.getElem?_eq_getElem hidxLt']; exact congrArg some hidxEq
  have hsfH := hSubHolds idx sf hsfGet
  split at hsfEq
  · rename_i hc1
    have hc1' : sf.c = 1 := beq_iff_eq.mp hc1
    cases hctx : cert.contexts[sf.h]? with
    | none => simp [hctx] at hsfEq
    | some ctx =>
      simp only [hctx] at hsfEq
      split at hsfEq
      · rename_i hsz
        have hsz' : ctx.size = 1 := beq_iff_eq.mp hsz
        cases h0 : (ctx[0]? : Option Nat) with
        | none => simp [h0] at hsfEq
        | some idA =>
          simp only [h0] at hsfEq
          cases hca : (extractHornSHIQ o).table.classes[idA]? with
          | none => simp [hca] at hsfEq
          | some ea =>
            simp only [hca] at hsfEq
            cases ea with
            | named a' =>
              cases hsfEq
              refine ⟨assign, fun q hq => ?_⟩
              simp only [List.mem_singleton] at hq; subst hq
              intro x hx
              have hctxX := ctxHolds_singleton_of_getElem? hsz' h0 hca hx
              have hres := hsfH ctx hctx x hctxX
              rw [hc1', CBTable.exprOf_one hwf] at hres
              exact hres
            | _ => cases hsfEq
      · cases hsfEq
  · cases hsfEq

/-- Kernel soundness theorem for `runHornCB`: every returned `(a, b)` in `subs` is
    semantically entailed by `o` under arbitrary `DatatypeMap`. -/
theorem runHornCB_subs_sound {dm : DatatypeMap} {o : Ontology}
    {numWorkers maxContexts maxCtxSize maxLinks : Nat} {a b : IRI}
    (hmem : (a, b) ∈ (runHornCB o numWorkers maxContexts maxCtxSize maxLinks).subs) :
    Entails dm o [.subClassOf (.named a) (.named b)] := by
  dsimp only [runHornCB] at hmem
  split at hmem
  · rename_i hcheck
    exact extractNamedSubs_sound hcheck hmem
  · simp at hmem

/-- Kernel soundness theorem for `runHornCB`: every returned `a` in `unsats` is
    semantically unsatisfiable in `o` under arbitrary `DatatypeMap`. -/
theorem runHornCB_unsats_sound {dm : DatatypeMap} {o : Ontology}
    {numWorkers maxContexts maxCtxSize maxLinks : Nat} {a : IRI}
    (hmem : a ∈ (runHornCB o numWorkers maxContexts maxCtxSize maxLinks).unsats) :
    Entails dm o [.subClassOf (.named a) (.named nothing)] := by
  dsimp only [runHornCB] at hmem
  split at hmem
  · rename_i hcheck
    exact extractNamedUnsats_sound hcheck hmem
  · simp at hmem

/-- Worker-count invariance of `runHornCB`: `checkCBSound` is independent of `numWorkers`. -/
theorem checkCBSound_workers_eq (norm : NormResult) (cert : CBCert) (w : Nat) :
    checkCBSound norm cert w = checkCBSound norm cert 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBSound, Bool.and_eq_true, allRangePar_iff]

theorem runHornCB_workers_eq (o : Ontology) (w maxContexts maxCtxSize maxLinks : Nat) :
    runHornCB o w maxContexts maxCtxSize maxLinks =
      runHornCB o 1 maxContexts maxCtxSize maxLinks := by
  dsimp only [runHornCB]
  rw [checkCBSound_workers_eq]

end Sabrina.OWL2.HornCB
