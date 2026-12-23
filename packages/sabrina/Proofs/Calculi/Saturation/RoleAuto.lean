import Sabrina.Calculi.Saturation.RoleAuto
import Proofs.Frontend.Preprocess.Interned

/-! Proofs about `Sabrina.Calculi.Saturation.RoleAuto`. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

private theorem allRangeRA_iff {n : Nat} {f : Nat → Bool} :
    allRangeRA n f = true ↔ ∀ i, i < n → f i = true := by
  have hgo : ∀ i, allRangeRA.go n f i = true ↔ ∀ j, i ≤ j → j < n → f j = true := by
    intro i
    induction h : n - i generalizing i with
    | zero =>
      have hge : ¬ i < n := by omega
      unfold allRangeRA.go; simp only [hge, ↓reduceIte, true_iff]; intro j _ _; omega
    | succ k ih =>
      have hlt : i < n := by omega
      unfold allRangeRA.go; simp only [hlt, ↓reduceIte]
      cases hfi : f i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        exact fun hall => by have := hall i (Nat.le_refl _) hlt; rw [hfi] at this; cases this
      | true =>
        simp only [↓reduceIte, ih (i + 1) (by omega)]
        constructor
        · intro hall j hij hj
          rcases Nat.eq_or_lt_of_le hij with rfl | hgt
          · exact hfi
          · exact hall j hgt hj
        · intro hall j hij hj
          exact hall j (by omega) hj
  simpa [allRangeRA] using hgo 0

private theorem contains_foldl_insert_pair (arr : Array (Nat × Nat))
    (init : Std.HashSet (Nat × Nat)) (x : Nat × Nat) :
    (arr.foldl (fun s p => s.insert p) init).contains x = true →
    init.contains x = true ∨ x ∈ arr.toList := by
  rw [← Array.foldl_toList]
  induction arr.toList generalizing init with
  | nil => intro h; exact Or.inl h
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (init.insert hd) h with h1 | h2
    · rw [Std.HashSet.contains_insert] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hhd | hinit
      · have heq := beq_iff_eq.mp hhd
        subst heq
        exact Or.inr List.mem_cons_self
      · exact Or.inl hinit
    · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem checkAutoWf_sound {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (h : checkAutoWf c auto = true) : AutoWf c auto := by
  unfold checkAutoWf at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hinitS, _⟩, _⟩, _⟩, hinitLt⟩, hqAll⟩ := h
  refine ⟨hinitS, fun r hr => decide_eq_true_iff.mp (allRangeRA_iff.mp hinitLt r hr), ?_, ?_⟩
  · intro q hq a q' hstep
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have hmem : (a, q') ∈ (auto.step.getD q {}).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hstep
    have hmOk := hqOk.1
    split at hmOk
    · have h1 := List.all_eq_true.mp hmOk (a, q') hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1.1), h1.2⟩
    · have h1 := List.all_eq_true.mp hmOk (a, q') hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases contains_foldl_insert_pair (auto.stepList.getD q #[]) {} (a, q') h1.1 with hnil | hIn
      · simp at hnil
      · exact ⟨hIn, h1.2⟩
  · intro q hq a q' hmem
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have h1 := Array.all_eq_true.mp hqOk.2
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    have hidx' : idx < (auto.stepList.getD q #[]).size := hidx
    have h2 := h1 idx hidx'
    have heq' : (auto.stepList.getD q #[])[idx] = (a, q') := heq
    rw [heq'] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    exact h2

private theorem checkSubSim_sound {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (hwf : AutoWf c auto) {q1 q2 : Nat} (hq1 : q1 < auto.numStates)
    (hsim : checkSubSim auto q1 q2 = true) :
    ∀ w, AutoWord auto q1 w → AutoWord auto q2 w := by
  unfold checkSubSim at hsim
  simp only [Bool.and_eq_true] at hsim
  obtain ⟨hstart, hall⟩ := hsim
  have hinv : ∀ w u v, u < auto.numStates →
      (collectSubSim auto q1 q2).contains (u, v) = true →
      AutoWord auto u w → AutoWord auto v w := by
    intro w
    induction w with
    | nil =>
      intro u v _ hvis haw
      cases haw with
      | nil hnull =>
        have hmem : (u, v) ∈ (collectSubSim auto q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
        have hvNull : auto.nullable.getD v false = true :=
          hrow.1.resolve_left (by simp [hnull])
        exact .nil hvNull
    | cons a rest ih =>
      intro u v huLt hvis haw
      cases haw with
      | cons hstep haw' =>
        have hmem : (u, v) ∈ (collectSubSim auto q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true] at hrow
        obtain ⟨hlist, hu'Lt⟩ := hwf.stepMemList u huLt a _ hstep
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
        have h2 := Array.all_eq_true.mp hrow.2 idx hidx
        have heq' : (auto.stepList.getD u #[])[idx] = (a, _) := heq
        rw [heq'] at h2
        cases hvStep : (auto.step.getD v {})[a]? with
        | none => rw [hvStep] at h2; cases h2
        | some v' =>
          rw [hvStep] at h2
          exact .cons hvStep (ih _ v' hu'Lt h2 haw')
  exact fun w haw => hinv w q1 q2 hq1 hstart haw

private theorem checkChainSim_sound {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (hwf : AutoWf c auto) {body : Array Nat} {hInit : Nat}
    (hbodyLt : ∀ i (hi : i < body.size), body[i] < c.table.roles.size)
    (hsim : checkChainSim auto body hInit = true) :
    ∀ (i : Nat) (_hi : i < body.size) (qc qt : Nat) (u : List Nat) (ws : List (List Nat)),
      qc < auto.numStates →
      (collectChainSim auto body hInit).contains (i, qc, qt) = true →
      AutoWord auto qc u →
      ws.length = body.size - (i + 1) →
      (∀ k (hk : k < ws.length),
        AutoWord auto (auto.init.getD (body.getD (i + 1 + k) 0) 0) ws[k]) →
      AutoWord auto qt (u ++ ws.flatten) := by
  unfold checkChainSim at hsim
  split at hsim
  · rename_i hpos
    simp only [Bool.and_eq_true] at hsim
    obtain ⟨_, hall⟩ := hsim
    -- Nested induction: outer on `rem = body.size - (i + 1)`, inner on `u`.
    have hmain : ∀ rem i (hi : i < body.size), body.size - (i + 1) = rem →
        ∀ (u : List Nat) (qc qt : Nat) (ws : List (List Nat)), qc < auto.numStates →
        (collectChainSim auto body hInit).contains (i, qc, qt) = true →
        AutoWord auto qc u →
        ws.length = rem →
        (∀ k (hk : k < ws.length),
          AutoWord auto (auto.init.getD (body.getD (i + 1 + k) 0) 0) ws[k]) →
        AutoWord auto qt (u ++ ws.flatten) := by
      intro rem
      induction rem with
      | zero =>
        intro i hi hrem u
        induction u with
        | nil =>
          intro qc qt ws _ hvis haw hlen _
          cases ws with
          | cons _ _ => simp at hlen
          | nil =>
            cases haw with
            | nil hnull =>
              have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
                Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
              have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
              have hltF : ¬ i + 1 < body.size := by omega
              have h1 := hrow.1.resolve_left (by simp [hnull])
              simp only [hltF, ↓reduceIte] at h1
              exact .nil h1
        | cons a rest ihu =>
          intro qc qt ws hqcLt hvis haw hlen hws
          cases haw with
          | cons hstep haw' =>
            have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
              Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
            have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
            simp only [Bool.and_eq_true] at hrow
            obtain ⟨hlist, hqc'Lt⟩ := hwf.stepMemList qc hqcLt a _ hstep
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
            have h2 := Array.all_eq_true.mp hrow.2 idx hidx
            have heq' : (auto.stepList.getD qc #[])[idx] = (a, _) := heq
            rw [heq'] at h2
            cases hqtStep : (auto.step.getD qt {})[a]? with
            | none => rw [hqtStep] at h2; cases h2
            | some qt' =>
              rw [hqtStep] at h2
              exact .cons hqtStep (ihu _ qt' ws hqc'Lt h2 haw' hlen hws)
      | succ rem' ihRem =>
        intro i hi hrem u
        induction u with
        | nil =>
          intro qc qt ws _ hvis haw hlen hws
          cases ws with
          | nil => simp at hlen
          | cons w0 wtail =>
            cases haw with
            | nil hnull =>
              have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
                Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
              have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
              have hltT : i + 1 < body.size := by omega
              have h1 := hrow.1.resolve_left (by simp [hnull])
              simp only [hltT, ↓reduceIte] at h1
              have hnextGet : body[i + 1]! = body[i + 1] := by
                simp [getElem!_pos, hltT]
              rw [hnextGet] at h1
              have hqNxtLt : auto.init.getD body[i + 1] 0 < auto.numStates :=
                hwf.initLt body[i + 1] (hbodyLt (i + 1) hltT)
              have hw0 : AutoWord auto (auto.init.getD body[i + 1] 0) w0 := by
                have h0 := hws 0 (by simp)
                have hgd : body.getD (i + 1 + 0) 0 = body[i + 1] := by
                  simp [Array.getD_eq_getD_getElem?, hltT]
                rw [hgd] at h0
                exact h0
              have hwtail : ∀ k (hk : k < wtail.length),
                  AutoWord auto (auto.init.getD (body.getD (i + 1 + 1 + k) 0) 0) wtail[k] := by
                intro k hk
                have hk' := hws (k + 1) (by simp; omega)
                have heqIdx : i + 1 + (k + 1) = i + 1 + 1 + k := by omega
                rw [heqIdx] at hk'
                exact hk'
              simpa only [List.nil_append, List.flatten_cons] using
                ihRem (i + 1) hltT (by omega) w0 (auto.init.getD body[i + 1] 0) qt wtail
                  hqNxtLt h1 hw0 (by simp at hlen; omega) hwtail
        | cons a rest ihu =>
          intro qc qt ws hqcLt hvis haw hlen hws
          cases haw with
          | cons hstep haw' =>
            have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
              Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
            have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
            simp only [Bool.and_eq_true] at hrow
            obtain ⟨hlist, hqc'Lt⟩ := hwf.stepMemList qc hqcLt a _ hstep
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
            have h2 := Array.all_eq_true.mp hrow.2 idx hidx
            have heq' : (auto.stepList.getD qc #[])[idx] = (a, _) := heq
            rw [heq'] at h2
            cases hqtStep : (auto.step.getD qt {})[a]? with
            | none => rw [hqtStep] at h2; cases h2
            | some qt' =>
              rw [hqtStep] at h2
              exact .cons hqtStep (ihu _ qt' ws hqc'Lt h2 haw' hlen hws)
    intro i hi qc qt u ws hqcLt hvis haw hlen hws
    exact hmain (body.size - (i + 1)) i hi rfl u qc qt ws hqcLt hvis haw hlen hws
  · cases hsim

private theorem mapM_lookupRole_lt {t : Table} {rs : List Sabrina.ALC.OrientedRole} {ws : List Nat}
    (h : rs.mapM (t.lookupRole ·) = some ws) : ∀ r ∈ ws, r < t.roles.size := by
  induction rs generalizing ws with
  | nil => simp [List.mapM_nil, pure] at h; subst h; simp
  | cons a tl ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : t.lookupRole a with
    | none => simp [ha] at h
    | some ir =>
      simp only [ha] at h
      cases htl : tl.mapM (t.lookupRole ·) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, pure, Option.some.injEq] at h; subst h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact Table.lt_of_getElem? (Table.lookupRole_spec ha)
        · exact ih htl r hmem

private theorem checkChainSim_flatten {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (hwf : AutoWf c auto) {body : List Nat} {hInit : Nat}
    (hbodyLt : ∀ r ∈ body, r < c.table.roles.size)
    (hsim : checkChainSim auto body.toArray hInit = true)
    (us : List (List Nat)) (hlen : us.length = body.length)
    (hus : ∀ k (hk : k < us.length),
      AutoWord auto (auto.init.getD (body.toArray.getD k 0) 0) us[k]) :
    AutoWord auto hInit us.flatten := by
  cases body with
  | nil => simp [checkChainSim] at hsim
  | cons b0 brest =>
    cases us with
    | nil => simp at hlen
    | cons u0 utail =>
      have hpos : 0 < (b0 :: brest).toArray.size := by simp
      have hstart : (collectChainSim auto (b0 :: brest).toArray hInit).contains
          (0, auto.init.getD (b0 :: brest).toArray[0] 0, hInit) = true := by
        unfold checkChainSim at hsim
        simp only [hpos, ↓reduceDIte, Bool.and_eq_true] at hsim
        exact hsim.1
      have harrLt : ∀ i (hi : i < (b0 :: brest).toArray.size),
          (b0 :: brest).toArray[i] < c.table.roles.size := fun i hi =>
        hbodyLt _ (by simp)
      have hu0 : AutoWord auto (auto.init.getD (b0 :: brest).toArray[0] 0) u0 := by
        have h0 := hus 0 (by simp)
        simpa [Array.getD_eq_getD_getElem?] using h0
      have hutail : ∀ k (hk : k < utail.length),
          AutoWord auto (auto.init.getD ((b0 :: brest).toArray.getD (0 + 1 + k) 0) 0) utail[k] := by
        intro k hk
        have hk' := hus (k + 1) (by simp; omega)
        have heq : 0 + 1 + k = k + 1 := by omega
        rw [heq]; exact hk'
      have hq0Lt := hwf.initLt _ (harrLt 0 hpos)
      simpa only [List.flatten_cons] using
        checkChainSim_sound hwf harrLt hsim 0 hpos _ hInit u0 utail hq0Lt hstart hu0
          (by simp at hlen ⊢; omega) hutail

/-- Headline soundness theorem for `certifyRoleAuto`: a passing certificate guarantees
    well-formedness, single-letter acceptance, subrole inclusion, and forward/converse
    chain closure for `RoleAuto`. -/
theorem certifyRoleAuto_sound {p : Problem} (c : CoreTBox p) (auto : RoleAuto)
    (h : certifyRoleAuto c auto = true) : RoleAutoCert c auto := by
  unfold certifyRoleAuto at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hwfB, hsingleB⟩, hsubB⟩, hchB⟩ := h
  have hwf := checkAutoWf_sound hwfB
  refine ⟨hwf, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h1 := allRangeRA_iff.mp hsingleB a ha
    cases hst : (auto.step.getD (auto.init.getD a 0) {})[a]? with
    | none => rw [hst] at h1; cases h1
    | some q' =>
      rw [hst] at h1
      exact .cons hst (.nil h1)
  · intro rs hrs ir is_ hir his
    have h1 := List.all_eq_true.mp hsubB rs hrs
    rw [hir, his] at h1
    simp only [Bool.and_eq_true] at h1
    have hirLt : ir < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hir)
    have hinvLt : c.index.inverse.getD ir ir < c.table.roles.size := (c.index_inverse_sound hirLt).1
    exact ⟨checkSubSim_sound hwf (hwf.initLt ir hirLt) h1.1,
           checkSubSim_sound hwf (hwf.initLt _ hinvLt) h1.2⟩
  · intro ch hch ih ws hih hws us hlen hus
    have h1 := List.all_eq_true.mp hchB ch hch
    rw [hih, hws] at h1
    simp only [Bool.and_eq_true] at h1
    exact checkChainSim_flatten hwf (mapM_lookupRole_lt hws) h1.1 us hlen hus
  · intro ch hch ih ws hih hws us hlen hus
    have h1 := List.all_eq_true.mp hchB ch hch
    rw [hih, hws] at h1
    simp only [Bool.and_eq_true] at h1
    have hconvLt : ∀ r ∈ ws.reverse.map (fun r => c.index.inverse.getD r r),
        r < c.table.roles.size := by
      intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (c.index_inverse_sound (mapM_lookupRole_lt hws r0 (List.mem_reverse.mp hr0))).1
    exact checkChainSim_flatten hwf hconvLt h1.2 us hlen hus

private theorem checkDfaWf_sound {dfa : RoleAuto} (h : checkDfaWf dfa = true) : DfaWf dfa := by
  unfold checkDfaWf at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨_, _⟩, _⟩, hqAll⟩ := h
  refine ⟨?_, ?_⟩
  · intro q hq a q' hstep
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have hmem : (a, q') ∈ (dfa.step.getD q {}).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hstep
    have h1 := List.all_eq_true.mp hqOk.1 (a, q') hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1.1), h1.2⟩
  · intro q hq a q' hmem
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have h1 := Array.all_eq_true.mp hqOk.2
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    have h2 := h1 idx hidx
    have heq' : (dfa.stepList.getD q #[])[idx] = (a, q') := heq
    rw [heq'] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    exact h2

private theorem checkSubSimCross_sound {a1 a2 : RoleAuto}
    (hwf1 : DfaWf a1) {q1 q2 : Nat} (hq1 : q1 < a1.numStates)
    (hsim : checkSubSimCross a1 a2 q1 q2 = true) :
    ∀ w, AutoWord a1 q1 w → AutoWord a2 q2 w := by
  unfold checkSubSimCross at hsim
  simp only [Bool.and_eq_true] at hsim
  obtain ⟨hstart, hall⟩ := hsim
  have hinv : ∀ w u v, u < a1.numStates →
      (collectSubSimCross a1 a2 q1 q2).contains (u, v) = true →
      AutoWord a1 u w → AutoWord a2 v w := by
    intro w
    induction w with
    | nil =>
      intro u v _ hvis haw
      cases haw with
      | nil hnull =>
        have hmem : (u, v) ∈ (collectSubSimCross a1 a2 q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
        exact .nil (hrow.1.resolve_left (by simp [hnull]))
    | cons a rest ih =>
      intro u v huLt hvis haw
      cases haw with
      | cons hstep haw' =>
        have hmem : (u, v) ∈ (collectSubSimCross a1 a2 q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true] at hrow
        obtain ⟨hlist, hu'Lt⟩ := hwf1.stepMemList u huLt a _ hstep
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
        have h2 := Array.all_eq_true.mp hrow.2 idx hidx
        have heq' : (a1.stepList.getD u #[])[idx] = (a, _) := heq
        rw [heq'] at h2
        cases hvStep : (a2.step.getD v {})[a]? with
        | none => rw [hvStep] at h2; cases h2
        | some v' =>
          rw [hvStep] at h2
          exact .cons hvStep (ih _ v' hu'Lt h2 haw')
  exact fun w haw => hinv w q1 q2 hq1 hstart haw

private theorem verifyEpsParent_sound {n src : Nat} {eps : Array (Array Nat)}
    {dist : Array (Option Nat)} {parent : Array Nat}
    {P : Nat → Prop}
    (hver : verifyEpsParent n eps src dist parent = true)
    (heps : ∀ u v, u < n → v ∈ (eps.getD u #[]).toList → P v → P u) :
    ∀ d w, w < n → dist.getD w none = some d → P w → P src := by
  unfold verifyEpsParent at hver
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  obtain ⟨⟨_, _⟩, hall⟩ := hver
  intro d
  induction d with
  | zero =>
    intro w hw hdw hpw
    have h1 := allRangeRA_iff.mp hall w hw
    rw [hdw] at h1
    rw [← beq_iff_eq.mp h1]
    exact hpw
  | succ d ih =>
    intro w hw hdw hpw
    have h1 := allRangeRA_iff.mp hall w hw
    rw [hdw] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    obtain ⟨⟨huLt, hdu⟩, hmem⟩ := h1
    exact ih (parent.getD w 0) huLt hdu
      (heps (parent.getD w 0) w huLt (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmem)) hpw)

private theorem objPath_append_ra {dm : DatatypeMap} (i : Interpretation dm)
    (u v : List Sabrina.ALC.OrientedRole) (x z : i.Object) :
    objPath i (u ++ v) x z ↔ ∃ y, objPath i u x y ∧ objPath i v y z := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append, objPath]
    exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons a rest ih =>
    simp only [List.cons_append, objPath]
    constructor
    · rintro ⟨w, haw, hrest⟩
      obtain ⟨y, hu, hv⟩ := (ih w).mp hrest
      exact ⟨y, ⟨w, haw, hu⟩, hv⟩
    · rintro ⟨y, ⟨w, haw, hu⟩, hv⟩
      exact ⟨w, haw, (ih w).mpr ⟨y, hu, hv⟩⟩

private theorem mapM_lookupRole_spec_ra {t : Table} {bs : List Sabrina.ALC.OrientedRole} {ws : List Nat}
    (h : bs.mapM (t.lookupRole ·) = some ws) :
    (∀ r ∈ ws, r < t.roles.size) ∧ ws.map (fun r => t.roles.getD r ("", false)) = bs := by
  induction bs generalizing ws with
  | nil => simp [List.mapM_nil, pure] at h; subst h; simp
  | cons a tl ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : t.lookupRole a with
    | none => simp [ha] at h
    | some ir =>
      simp only [ha] at h
      cases htl : tl.mapM (t.lookupRole ·) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, pure, Option.some.injEq] at h; subst h
        obtain ⟨hlt, hmap⟩ := ih htl
        have hspec := Table.lookupRole_spec ha
        refine ⟨fun r hr => ?_, ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hm
          · exact Table.lt_of_getElem? hspec
          · exact hlt r hm
        · rw [List.map_cons, hmap]; simp [Array.getD_eq_getD_getElem?, hspec]

private theorem checkChainMatches_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {r mode : Nat} {rem : List Nat}
    (h : checkChainMatches c c.index r mode rem = true) :
    (mode = 0 → ∀ x y z, holdsOriented i (c.role r) x y → holdsOriented i (c.role r) y z →
      holdsOriented i (c.role r) x z) ∧
    (mode = 1 → ∀ x y, objPath i (rem.map c.role) x y → holdsOriented i (c.role r) x y) ∧
    (mode = 2 → ∀ x y z, objPath i (rem.map c.role) x y → holdsOriented i (c.role r) y z →
      holdsOriented i (c.role r) x z) ∧
    (mode = 3 → ∀ w x y, holdsOriented i (c.role r) w x → objPath i (rem.map c.role) x y →
      holdsOriented i (c.role r) w y) := by
  unfold checkChainMatches at h
  obtain ⟨ch, hch, hchk⟩ := List.any_eq_true.mp h
  cases hih : c.table.lookupRole (ch.head, false) with
  | none => rw [hih] at hchk; simp at hchk
  | some ih =>
    cases hws : ch.body.mapM (c.table.lookupRole ·) with
    | none => rw [hih, hws] at hchk; simp at hchk
    | some ws =>
      rw [hih, hws] at hchk; dsimp only at hchk
      have hspecIh := Table.lookupRole_spec hih
      have hihLt : ih < c.table.roles.size := Table.lt_of_getElem? hspecIh
      obtain ⟨hwsLt, hwsMap⟩ := mapM_lookupRole_spec_ra hws
      have hfwd : ∀ x y, objPath i (ws.map c.role) x y → holdsOriented i (c.role ih) x y := by
        intro x y hp
        have hmapEq : ws.map c.role = ch.body := hwsMap
        rw [hmapEq] at hp
        have := hm.chains ch hch x y hp
        rw [c.role_eq_of_getElem? hspecIh]; exact this
      have hrev : ∀ x y,
          objPath i ((ws.reverse.map fun x => c.index.inverse.getD x x).map c.role) x y →
          holdsOriented i (c.role (c.index.inverse.getD ih ih)) x y := by
        intro x y hp
        have hmap : (ws.reverse.map fun x => c.index.inverse.getD x x).map c.role =
            RoleChains.TransitivePaths.flipWord (ws.map c.role) := by
          unfold RoleChains.TransitivePaths.flipWord
          rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left
          intro a ha; exact (c.index_inverse_sound (hwsLt a ha)).2
        rw [hmap] at hp
        have h1 := hfwd y x ((objPath_flip_iff i (ws.map c.role) y x).mp hp)
        have hinv := (c.index_inverse_sound hihLt).2
        rw [hinv]
        rcases hcih : c.role ih with ⟨_, b⟩
        rw [hcih] at h1
        cases b <;> exact h1
      have hpair : ∃ (h0 : Nat) (w0 : List Nat),
          (∀ x y, objPath i (w0.map c.role) x y → holdsOriented i (c.role h0) x y) ∧
          checkChainOne c.index r mode rem h0 w0 = true := by
        rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
        · exact ⟨ih, ws, hfwd, h1⟩
        · exact ⟨c.index.inverse.getD ih ih, ws.reverse.map (fun x => c.index.inverse.getD x x), hrev, h2⟩
      obtain ⟨h0, w0, hchain0, hcond⟩ := hpair
      unfold checkChainOne at hcond
      obtain ⟨hsupH, hmode⟩ := Bool.and_eq_true_iff.mp hcond
      have hHR : ∀ x y, holdsOriented i (c.role h0) x y → holdsOriented i (c.role r) x y :=
        c.index_superRoles_sound i hm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupH))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hm0; subst hm0
        cases w0 with
        | nil => simp at hmode
        | cons b0 tl =>
          cases tl with
          | nil => simp at hmode
          | cons b1 tl2 =>
            cases tl2 with
            | cons _ _ => simp at hmode
            | nil =>
              simp only [Bool.and_eq_true] at hmode
              intro x y z hxy hyz
              have h1 := c.index_superRoles_sound i hm
                (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmode.1)) x y hxy
              have h2 := c.index_superRoles_sound i hm
                (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmode.2)) y z hyz
              exact hHR x z (hchain0 x z ⟨y, h1, z, h2, rfl⟩)
      · intro hm1; subst hm1
        have hwEq : w0 = rem := beq_iff_eq.mp hmode
        subst hwEq
        intro x y hp; exact hHR x y (hchain0 x y hp)
      · intro hm2; subst hm2
        cases hrevW : w0.reverse with
        | nil => rw [hrevW] at hmode; cases hmode
        | cons bLast revInit =>
          rw [hrevW] at hmode
          obtain ⟨hremEq, hsupB⟩ := Bool.and_eq_true_iff.mp hmode
          have hwEq : w0 = rem ++ [bLast] := by
            have := congrArg List.reverse hrevW
            simp only [List.reverse_reverse, List.reverse_cons] at this
            rw [this, beq_iff_eq.mp hremEq]
          intro x y z hxy hyz
          have h2 := c.index_superRoles_sound i hm
            (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupB)) y z hyz
          apply hHR x z (hchain0 x z ?_)
          rw [hwEq, List.map_append, List.map_singleton]
          exact (objPath_append_ra i _ _ x z).mpr ⟨y, hxy, z, h2, rfl⟩
      · intro hm3; subst hm3
        cases w0 with
        | nil => simp at hmode
        | cons b0 rest =>
          obtain ⟨hremEq, hsupB⟩ := Bool.and_eq_true_iff.mp hmode
          have hrestEq : rest = rem := beq_iff_eq.mp hremEq
          subst hrestEq
          intro w x y hwx hxy
          have h1 := c.index_superRoles_sound i hm
            (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupB)) w x hwx
          exact hHR w y (hchain0 w y ⟨x, h1, hxy⟩)

private theorem checkSimpleRole_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {auto : RoleAuto} (hwf : AutoWf c auto)
    {r : Nat} (hr : r < c.table.roles.size) (h : checkSimpleRole c.index auto r = true) :
    ∀ w, AutoWord auto (auto.init.getD r 0) w →
    ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role r) x y := by
  unfold checkSimpleRole at h
  obtain ⟨hnotNull, hall⟩ := Bool.and_eq_true_iff.mp h
  intro w haw x y hp
  cases haw with
  | nil hnull => rw [hnull] at hnotNull; cases hnotNull
  | @cons _ a q1 rest hstep haw' =>
    obtain ⟨hmem, hq1Lt⟩ := hwf.stepMemList _ (hwf.initLt r hr) a q1 hstep
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    have hrow := Array.all_eq_true.mp hall idx hidx
    have heq' : (auto.stepList.getD (auto.init.getD r 0) #[])[idx] = (a, q1) := heq
    rw [heq'] at hrow
    obtain ⟨hsup, hemp⟩ := Bool.and_eq_true_iff.mp hrow
    cases haw' with
    | nil _ =>
      obtain ⟨z, haz, hzEq⟩ := hp
      cases hzEq
      exact c.index_superRoles_sound i hm
        (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsup)) x y haz
    | @cons _ b q2 _ hstep2 _ =>
      obtain ⟨hmem2, _⟩ := hwf.stepMemList q1 hq1Lt b q2 hstep2
      rw [Array.isEmpty_iff.mp hemp] at hmem2
      simp at hmem2

private theorem checkLocalNfa_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {auto : RoleAuto} {rankOf : Array Nat}
    {k r : Nat} {nfa : LocalNfaCert}
    (hih : ∀ b, b < c.table.roles.size → rankOf.getD b k < k →
      ∀ w, AutoWord auto (auto.init.getD b 0) w →
      ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role b) x y)
    (h : checkLocalNfa c c.index auto rankOf k r nfa = true) :
    2 ≤ nfa.numStates ∧
    (∀ x z, nfaTagSem c i auto r nfa.tags 0 x z ↔ holdsOriented i (c.role r) x z) ∧
    (∀ x, nfaTagSem c i auto r nfa.tags 1 x x) ∧
    (∀ u v, u < nfa.numStates → v ∈ (nfa.eps.getD u #[]).toList →
      ∀ x z, nfaTagSem c i auto r nfa.tags v x z → nfaTagSem c i auto r nfa.tags u x z) ∧
    (∀ u a v, u < nfa.numStates → (a, v) ∈ (nfa.trans.getD u #[]).toList →
      ∀ x y z, holdsOriented i (c.role a) x y →
        nfaTagSem c i auto r nfa.tags v y z → nfaTagSem c i auto r nfa.tags u x z) := by
  unfold checkLocalNfa at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hge2, htagSz⟩, _⟩, _⟩, ht0⟩, ht1⟩, hspl⟩, hepsAll⟩, htrAll⟩ := h
  have ht0' : nfa.tags.getD 0 .start = .start := by
    have h0 : 0 < nfa.tags.size := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some] at ht0 ⊢
    exact ht0
  refine ⟨hge2, ?_, ?_, ?_, ?_⟩
  · intro x z; unfold nfaTagSem; rw [ht0']; exact Iff.rfl
  · intro x; unfold nfaTagSem; rw [ht1]; exact fun _ h => h
  · -- ε-transitions
    intro u v huLt hvMem x z hvSem
    have hrow := allRangeRA_iff.mp hepsAll u huLt
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hvMem
    have hcond := Array.all_eq_true.mp hrow idx hidx
    have heq' : (nfa.eps.getD u #[])[idx] = v := heq
    rw [heq'] at hcond
    obtain ⟨hvLt, hmatch⟩ := Bool.and_eq_true_iff.mp hcond
    have hvLt' : v < nfa.numStates := decide_eq_true_eq.mp hvLt
    unfold nfaTagSem at hvSem ⊢
    cases htu : nfa.tags.getD u .start with
    | start =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | start => rw [htv] at hmatch; cases hmatch
      | accept => rw [htv] at hmatch; cases hmatch
      | suffix rem dst =>
        rw [htv] at hmatch hvSem
        cases dst with
        | zero =>
          have hrr := (checkChainMatches_sound c i hm hmatch).2.2.1 rfl
          obtain ⟨y, hp, hyz⟩ := hvSem
          exact hrr x y z hp hyz
        | succ d' =>
          cases d' with
          | zero =>
            have hac := (checkChainMatches_sound c i hm hmatch).2.1 rfl
            obtain ⟨y, hp, hyz⟩ := hvSem
            exact hyz x (hac x y hp)
          | succ _ => cases hmatch
      | splice roleB qB dst =>
        rw [htv] at hmatch hvSem
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨hqEq, hsupB⟩, hdstAcc⟩ := hmatch
        have hsplOk := allRangeRA_iff.mp hspl v hvLt'
        rw [htv] at hsplOk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsplOk
        obtain ⟨uWord, y, haw, hp, hbase⟩ := hvSem
        rw [hqEq] at haw
        have hrb := hih roleB hsplOk.1.1.1.1 hsplOk.1.1.1.2 uWord haw x y hp
        have hrr := c.index_superRoles_sound i hm
          (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupB)) x y hrb
        rw [hdstAcc] at hbase
        exact hbase x hrr
    | accept =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | start =>
        rw [htv] at hmatch hvSem
        have htr := (checkChainMatches_sound c i hm hmatch).1 rfl
        intro w hwx; exact htr w x z hwx hvSem
      | accept => rw [htv] at hmatch; cases hmatch
      | suffix rem dst =>
        rw [htv] at hmatch hvSem
        cases dst with
        | zero => cases hmatch
        | succ d' =>
          cases d' with
          | zero =>
            have hlr := (checkChainMatches_sound c i hm hmatch).2.2.2 rfl
            obtain ⟨y, hp, hyz⟩ := hvSem
            intro w hwx; exact hyz w (hlr w x y hwx hp)
          | succ _ => cases hmatch
      | splice _ _ _ => rw [htv] at hmatch; cases hmatch
    | suffix rem dst0 =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | splice roleB qB dst =>
        rw [htv] at hmatch hvSem
        cases rem with
        | nil => cases hmatch
        | cons b rest =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          obtain ⟨⟨rfl, hqEq⟩, hdstMatch⟩ := hmatch
          have hsplOk := allRangeRA_iff.mp hspl v hvLt'
          rw [htv] at hsplOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsplOk
          obtain ⟨uWord, y, haw, hp, hbase⟩ := hvSem
          rw [hqEq] at haw
          have hrb := hih roleB hsplOk.1.1.1.1 hsplOk.1.1.1.2 uWord haw x y hp
          cases rest with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, beq_iff_eq] at hdstMatch
            rw [hdstMatch] at hbase
            refine ⟨y, ⟨y, hrb, rfl⟩, ?_⟩
            cases dst0 <;> exact hbase
          | cons r2 rs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hdstMatch
            rw [hdstMatch] at hbase
            obtain ⟨y2, hp2, hy2z⟩ := hbase
            exact ⟨y2, ⟨y, hrb, hp2⟩, hy2z⟩
      | start => rw [htv] at hmatch; cases rem <;> cases hmatch
      | accept => rw [htv] at hmatch; cases rem <;> cases hmatch
      | suffix _ _ => rw [htv] at hmatch; cases rem <;> cases hmatch
    | splice roleB qB dst =>
      rw [htu] at hmatch
      have hsplOk := allRangeRA_iff.mp hspl u huLt
      rw [htu] at hsplOk
      simp only [Bool.and_eq_true] at hsplOk
      have hcond' : (v == dst && auto.nullable.getD qB false) = true := by
        cases htv : nfa.tags.getD v .start <;> rw [htv] at hmatch <;> exact hmatch
      obtain ⟨hveq, hnull⟩ := Bool.and_eq_true_iff.mp hcond'
      have hveq' : v = dst := beq_iff_eq.mp hveq
      subst hveq'
      have hns := hsplOk.2
      cases htv : nfa.tags.getD v .start with
      | splice _ _ _ => rw [htv] at hns; cases hns
      | start => rw [htv] at hvSem; exact ⟨[], x, .nil hnull, rfl, by rw [htv]; exact hvSem⟩
      | accept => rw [htv] at hvSem; exact ⟨[], x, .nil hnull, rfl, by rw [htv]; exact hvSem⟩
      | suffix _ _ => rw [htv] at hvSem; exact ⟨[], x, .nil hnull, rfl, by rw [htv]; exact hvSem⟩
  · -- letter transitions
    intro u a v huLt havMem x y z hxy hvSem
    have hrow := allRangeRA_iff.mp htrAll u huLt
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem havMem
    have hcond := Array.all_eq_true.mp hrow idx hidx
    have heq' : (nfa.trans.getD u #[])[idx] = (a, v) := heq
    rw [heq'] at hcond
    obtain ⟨_, hmatch⟩ := Bool.and_eq_true_iff.mp hcond
    unfold nfaTagSem at hvSem ⊢
    cases htu : nfa.tags.getD u .start with
    | start =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | accept =>
        rw [htv] at hmatch hvSem
        have hrr := c.index_superRoles_sound i hm
          (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmatch)) x y hxy
        exact hvSem x hrr
      | start => rw [htv] at hmatch; cases hmatch
      | suffix _ _ => rw [htv] at hmatch; cases hmatch
      | splice _ _ _ => rw [htv] at hmatch; cases hmatch
    | splice roleB qB dst =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | splice roleB' qB' dst' =>
        rw [htv] at hmatch hvSem
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨rfl, rfl⟩, hstep⟩ := hmatch
        obtain ⟨uWord, y2, haw, hp, hbase⟩ := hvSem
        exact ⟨a :: uWord, y2, .cons hstep haw, ⟨y, hxy, hp⟩, hbase⟩
      | start => rw [htv] at hmatch; cases hmatch
      | accept => rw [htv] at hmatch; cases hmatch
      | suffix _ _ => rw [htv] at hmatch; cases hmatch
    | accept =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start <;> rw [htv] at hmatch <;> cases hmatch
    | suffix _ _ =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start <;> rw [htv] at hmatch <;> cases hmatch

private theorem checkSubsetDfa_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) {auto : RoleAuto} (hwfAuto : AutoWf c auto)
    {r : Nat} (hr : r < c.table.roles.size) {nfa : LocalNfaCert} {dfa0 : SubsetDfaCert}
    (hge2 : 2 ≤ nfa.numStates)
    (h0 : ∀ x z, nfaTagSem c i auto r nfa.tags 0 x z ↔ holdsOriented i (c.role r) x z)
    (h1 : ∀ x, nfaTagSem c i auto r nfa.tags 1 x x)
    (heps : ∀ u v, u < nfa.numStates → v ∈ (nfa.eps.getD u #[]).toList →
      ∀ x z, nfaTagSem c i auto r nfa.tags v x z → nfaTagSem c i auto r nfa.tags u x z)
    (htrans : ∀ u a v, u < nfa.numStates → (a, v) ∈ (nfa.trans.getD u #[]).toList →
      ∀ x y z, holdsOriented i (c.role a) x y →
        nfaTagSem c i auto r nfa.tags v y z → nfaTagSem c i auto r nfa.tags u x z)
    (h : checkSubsetDfa auto r nfa dfa0 = true) :
    ∀ w, AutoWord auto (auto.init.getD r 0) w →
    ∀ x z, objPath i (w.map c.role) x z → holdsOriented i (c.role r) x z := by
  unfold checkSubsetDfa at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hmPos, hwf0B⟩, _⟩, ⟨⟨⟨hepsVer, hstartOk⟩, hqAll⟩, hsim⟩⟩ := h
  have hwf0 := checkDfaWf_sound hwf0B
  have hwfA : DfaWf auto := ⟨hwfAuto.stepMemList, hwfAuto.listMemStep⟩
  let epsData := (Array.range nfa.numStates).map fun u => computeEpsDist nfa.numStates nfa.eps u
  have hepsReach : ∀ u v, u < nfa.numStates → v < nfa.numStates →
      ((epsData.getD u (#[], #[])).1.getD v none).isSome = true →
      ∀ x z, nfaTagSem c i auto r nfa.tags v x z → nfaTagSem c i auto r nfa.tags u x z := by
    intro u v huLt hvLt hsome x z hvSem
    have hver := allRangeRA_iff.mp hepsVer u huLt
    cases hd : (epsData.getD u (#[], #[])).1.getD v none with
    | none => rw [hd] at hsome; cases hsome
    | some d =>
      exact verifyEpsParent_sound (P := fun s => nfaTagSem c i auto r nfa.tags s x z)
        hver (fun a b ha hb => heps a b ha hb x z) d v hvLt hd hvSem
  have hdfa0 : ∀ w q, q < dfa0.dfa.numStates → AutoWord dfa0.dfa q w →
      ∀ x z, objPath i (w.map c.role) x z →
      ∃ v ∈ (dfa0.sets.getD q #[]).toList, nfaTagSem c i auto r nfa.tags v x z := by
    intro w
    induction w with
    | nil =>
      intro q hqLt haw x z hp
      cases haw with
      | nil hnull =>
        have hqOk := allRangeRA_iff.mp hqAll q hqLt
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hqOk
        have hmem1 := hqOk.1.resolve_left (by simp [hnull])
        have hxz : x = z := hp
        subst hxz
        exact ⟨1, Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmem1), h1 x⟩
    | cons a rest ih =>
      intro q hqLt haw x z hp
      cases haw with
      | @cons _ _ q' _ hstep haw' =>
        obtain ⟨y, hxy, hp'⟩ := hp
        obtain ⟨hlist, hq'Lt⟩ := hwf0.stepMemList q hqLt a q' hstep
        obtain ⟨v', hv'Mem, hv'Sem⟩ := ih q' hq'Lt haw' y z hp'
        have hqOk := allRangeRA_iff.mp hqAll q hqLt
        simp only [Bool.and_eq_true] at hqOk
        obtain ⟨idx1, hidx1, heq1⟩ := List.getElem_of_mem hlist
        have htrRow := Array.all_eq_true.mp hqOk.2 idx1 hidx1
        have heq1' : (dfa0.dfa.stepList.getD q #[])[idx1] = (a, q') := heq1
        rw [heq1'] at htrRow
        obtain ⟨idx2, hidx2, heq2⟩ := List.getElem_of_mem hv'Mem
        have hv'Ok := Array.all_eq_true.mp htrRow idx2 hidx2
        have heq2' : (dfa0.sets.getD q' #[])[idx2] = v' := heq2
        rw [heq2'] at hv'Ok
        obtain ⟨hv'Lt, hanyC⟩ := Bool.and_eq_true_iff.mp hv'Ok
        obtain ⟨ic, _, hcCond⟩ := Array.any_eq_true.mp hanyC
        rcases hpair : ((_ : Array (Nat × Nat))[ic]) with ⟨iv, it⟩
        rw [hpair] at hcCond
        dsimp only at hcCond
        split at hcCond
        · rename_i hiv
          obtain ⟨hvLt, htrCond⟩ := Bool.and_eq_true_iff.mp hcCond
          split at htrCond
          · rename_i hit
            let v := (dfa0.sets.getD q #[])[iv]
            let tv := (nfa.trans.getD v #[])[it]
            have htCond : tv.1 == a && decide (tv.2 < nfa.numStates) &&
                ((epsData.getD tv.2 (#[], #[])).1.getD v' none).isSome = true := htrCond
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htCond
            have hvIn : v ∈ (dfa0.sets.getD q #[]).toList :=
              Array.mem_toList_iff.mpr (Array.getElem_mem hiv)
            have htvIn : (a, tv.2) ∈ (nfa.trans.getD v #[]).toList := by
              have hm0 : tv ∈ (nfa.trans.getD v #[]).toList :=
                Array.mem_toList_iff.mpr (Array.getElem_mem hit)
              have heqPair : (a, tv.2) = tv := by
                cases htv : tv with
                | mk a' v1 =>
                  rw [htv] at htCond
                  exact congrArg (·, v1) htCond.1.1.symm
              rwa [heqPair]
            have hv1Sem := hepsReach tv.2 v' htCond.1.2 (decide_eq_true_eq.mp hv'Lt) htCond.2 y z hv'Sem
            exact ⟨v, hvIn, htrans v a tv.2 (decide_eq_true_eq.mp hvLt) htvIn x y z hxy hv1Sem⟩
          · cases htrCond
        · cases hcCond
  intro w haw x z hp
  have haw0 := checkSubSimCross_sound hwfA (hwfAuto.initLt r hr) hsim w haw
  obtain ⟨v, hvMem, hvSem⟩ := hdfa0 w 0 hmPos haw0 x z hp
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hvMem
  have hst := Array.all_eq_true.mp hstartOk idx hidx
  have heq' : (dfa0.sets.getD 0 #[])[idx] = v := heq
  rw [heq'] at hst
  obtain ⟨hvLt, hsome⟩ := Bool.and_eq_true_iff.mp hst
  exact (h0 x z).mp (hepsReach 0 v (by omega) (decide_eq_true_eq.mp hvLt) hsome x z hvSem)

/-- Headline soundness theorem for `certifyRoleAutoSound`: a passing certificate guarantees
    that every word accepted from `auto.init[r]` semantically entails `c.role r`. -/
theorem certifyRoleAutoSound_sound {p : Problem} (c : CoreTBox p) (auto : RoleAuto)
    (wit : RoleAutoSoundWitness)
    (h : certifyRoleAutoSound c c.index auto wit = true) : RoleAutoSound c auto := by
  unfold certifyRoleAutoSound at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hwfB, hordSz⟩, hrankSz⟩, _⟩, hord1⟩, hord2⟩, hperRank⟩ := h
  have hwf := checkAutoWf_sound hwfB
  intro dm i hm
  -- Strong induction on rank `k < nRoles`.
  have hbyRank : ∀ k, k < c.table.roles.size →
      let r := wit.order.getD k 0
      ∀ w, AutoWord auto (auto.init.getD r 0) w →
      ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role r) x y := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkLt
      have h1 := allRangeRA_iff.mp hord1 k hkLt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      let r := wit.order.getD k 0
      have hrLt : r < c.table.roles.size := h1.1
      have hchk := allRangeRA_iff.mp hperRank k hkLt
      cases hc : wit.certs.getD r .simple with
      | simple =>
        rw [hc] at hchk
        exact checkSimpleRole_sound c i hm hwf hrLt hchk
      | complex nfa dfa0 =>
        rw [hc] at hchk
        obtain ⟨hnfa, hsub⟩ := Bool.and_eq_true_iff.mp hchk
        have hih' : ∀ b, b < c.table.roles.size → wit.rankOf.getD b k < k →
            ∀ w, AutoWord auto (auto.init.getD b 0) w →
            ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role b) x y := by
          intro b hbLt hkb
          have h2 := allRangeRA_iff.mp hord2 b hbLt
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
          have hkb' : wit.rankOf.getD b c.table.roles.size < k := by
            have heq : wit.rankOf.getD b k = wit.rankOf.getD b c.table.roles.size := by
              simp [Array.getD_eq_getD_getElem?, hrankSz ▸ hbLt]
            rwa [← heq]
          have := ih (wit.rankOf.getD b c.table.roles.size) hkb' h2.1
          have hordEq : wit.order.getD (wit.rankOf.getD b c.table.roles.size) 0 = b := by
            have hlt' : wit.rankOf.getD b c.table.roles.size < wit.order.size := by omega
            have h2r := h2.2
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some] at h2r ⊢
            exact h2r
          rwa [hordEq] at this
        obtain ⟨hge2, h0, h1, heps, htr⟩ := checkLocalNfa_sound c i hm hih' hnfa
        exact checkSubsetDfa_sound c i hwf hrLt hge2 h0 h1 heps htr hsub
  intro r hrLt
  have h2 := allRangeRA_iff.mp hord2 r hrLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  have := hbyRank (wit.rankOf.getD r c.table.roles.size) h2.1
  have hordEq : wit.order.getD (wit.rankOf.getD r c.table.roles.size) 0 = r := by
    have hlt' : wit.rankOf.getD r c.table.roles.size < wit.order.size := by omega
    have h2r := h2.2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some] at h2r ⊢
    exact h2r
  rwa [hordEq] at this

/-- Headline theorem: any `RoleAuto` returned by `buildCertifiedRoleAuto` is both
    complete (`RoleAutoCert`) and semantically sound (`RoleAutoSound`). -/
theorem buildCertifiedRoleAuto_sound {p : Problem} (c : CoreTBox p) {auto : RoleAuto}
    (h : buildCertifiedRoleAuto c c.index = some auto) :
    RoleAutoCert c auto ∧ RoleAutoSound c auto := by
  unfold buildCertifiedRoleAuto at h
  split at h
  · cases h
  · cases hbw : RoleAuto.buildWithWitness c c.index with
    | none => rw [hbw] at h; cases h
    | some aw =>
      rcases aw with ⟨auto', wit'⟩
      rw [hbw] at h
      dsimp only at h
      by_cases hcert : (certifyRoleAuto c auto' && certifyRoleAutoSound c c.index auto' wit') = true
      · rw [ite_eq_left hcert] at h
        cases h
        obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hcert
        exact ⟨certifyRoleAuto_sound c auto hc1, certifyRoleAutoSound_sound c auto wit' hc2⟩
      · rw [ite_eq_right hcert] at h
        cases h

end Sabrina.OWL2.SatGraph
