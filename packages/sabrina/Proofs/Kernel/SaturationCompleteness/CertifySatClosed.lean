import Sabrina.Kernel.SaturationCompleteness.CertifySatClosed
import Proofs.Kernel.SaturationCompleteness.CertifyLabels
import Proofs.Kernel.SaturationCompleteness.TreeChains

/-! Proofs about `Sabrina.Kernel.SaturationCompleteness.CertifySatClosed`. -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

private theorem checkExistSat_sound {existByRole : Std.HashMap Nat (Array (Nat × Nat))}
    {existByRF : Std.HashMap (Nat × Nat) (Array Nat)}
    {r f k : Nat} {srcLL : Array Nat} {srcLab dstLab : Std.HashSet Nat}
    (hiff : ∀ x, x ∈ srcLL.toList ↔ x ∈ srcLab)
    (hfk : (f, k) ∈ (existByRole.getD r #[]).toList)
    (hfkF : k ∈ (existByRF.getD (r, f) #[]).toList)
    (hchk : checkExistSat existByRole existByRF r srcLL srcLab dstLab = true)
    (hf : f ∈ srcLab) : k ∈ dstLab := by
  unfold checkExistSat at hchk
  dsimp only at hchk
  have hne : (existByRole.getD r #[]).isEmpty = false := by
    cases h : (existByRole.getD r #[]).isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp h] at hfk; simp at hfk
  rw [hne, ite_eq_right (by decide)] at hchk
  by_cases hlt : srcLL.size < (existByRole.getD r #[]).size
  · rw [ite_eq_left hlt] at hchk
    have hfLL : f ∈ srcLL.toList := (hiff f).mpr hf
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound (array_all_sound hchk f hfLL) k hfkF)
  · rw [ite_eq_right hlt] at hchk
    have h1 := array_all_sound hchk (f, k) hfk
    rw [Std.HashSet.contains_iff_mem.mpr hf, Bool.not_true, Bool.false_or] at h1
    exact Std.HashSet.contains_iff_mem.mp h1

private theorem certTBox_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {posSet affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable} {rt? : Option RTTable}
    (hpos : checkPosSetClosed c posSet = true)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hrtOk : ∀ a rt, auto? = some a → rt? = some rt → checkRTTable c c.index st crit a rt = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    (h : certTBox c c.index st crit posSet affSet auto? nomTbl rt? = true) :
    (∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList, e.1 ∈ st.labels.getD v {} → e.2 ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ l r, c.table.nodes.getD k .top = .conj l r →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      l ∈ st.labels.getD v {} → r ∈ st.labels.getD v {} → k ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ l r, c.table.nodes.getD k .top = .disj l r →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      (l ∈ st.labels.getD v {} ∨ r ∈ st.labels.getD v {}) → k ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ r f, (c.table.nodes.getD k .top = .some r f ∨ c.table.nodes.getD k .top = .min 1 r f) →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      ((∃ ρ ∈ st.loops.getD v {}, r ∈ (c.index.superRoles.getD ρ #[]).toList ∧ f ∈ st.labels.getD v {}) ∨
       (∃ e ∈ (st.out.getD v #[]).toList, r ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
       ((∃ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList ∧
           r ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList ∧
           f ∈ st.labels.getD u {}) ∧
         ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto v r f) ∨
       (AffectedRole p (c.role r) ∧
         (st.out.getD v #[] ≠ #[] ∨ st.inn.getD v #[] ≠ #[] ∨ ∃ ρ, ρ ∈ st.loops.getD v {}) ∧
         ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto v r f)) →
      Covers c (st.labels.getD v {}) k) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ r, c.table.nodes.getD k .top = .atom (.self r true) →
      ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {} → k ∈ st.labels.getD v {}) ∧
    (∀ k, k < c.table.nodes.size →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      ∀ a, c.table.nodes.getD k .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[k]? = some r ∧ ActiveNode st crit r) := by
  unfold certTBox at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨htoldOk, hposOk⟩, hselfOk⟩, hchainAutoOk⟩, hnodes⟩
  generalize c.tbox.foldl (init := ({} : Std.HashMap Nat (Array Nat))) (fun m e => mapPush m e.1 e.2) = toldMap
    at htoldOk hposOk hchainAutoOk hnodes
  generalize hmapsEq : tboxMaps c.table toldMap posSet affSet = maps at hposOk hchainAutoOk hnodes
  have hvOk : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := parAllRangeC_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tboxTold
    intro v hv e he he1
    have h1 := array_all_sound (hvOk v hv).1.1.1.1 e.1 ((hll v hv e.1).mpr he1)
    simp only [Bool.and_eq_true] at h1
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.1 e.2 (mem_of_contains_array (array_all_sound htoldOk e he)))
  · -- tboxConj
    intro v hv k hklt l r hnd hpt hl hr
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    simp only [hklt, ↓reduceIte, hnd] at hpm
    have h1 := array_all_sound (hvOk v hv).1.1.1.1 l ((hll v hv l).mpr hl)
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 (r, k) (mapArrSet_sound hpm)
    rw [Std.HashSet.contains_iff_mem.mpr hr] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · -- tboxDisj
    intro v hv k hklt l r hnd hpt hlr
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    simp only [hklt, ↓reduceIte, hnd, Bool.and_eq_true] at hpm
    rcases hlr with hl | hr
    · have h1 := array_all_sound (hvOk v hv).1.1.1.1 l ((hll v hv l).mpr hl)
      simp only [Bool.and_eq_true] at h1
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mapArrSet_sound hpm.1))
    · have h1 := array_all_sound (hvOk v hv).1.1.1.1 r ((hll v hv r).mpr hr)
      simp only [Bool.and_eq_true] at h1
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mapArrSet_sound hpm.2))
  · -- tboxExist
    intro v hv k hklt r f hnd hpt hcase
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    have hpm' : ((existNeeds toldMap (innerParts c.table posSet) affSet r k).all fun k =>
          (mapArrSet maps.2.2.1).contains (r, (f, k)) && (maps.2.2.2.1.getD (r, f) #[]).contains k) = true ∧
        (!affSet.contains r || (arrayContainsSetC maps.2.2.2.2).contains (k, r, f)) = true := by
      rcases hnd with hnd | hnd <;> (simp only [hklt, ↓reduceIte, hnd, Bool.and_eq_true] at hpm; exact hpm)
    have hneed : ∀ k' ∈ (existNeeds toldMap (innerParts c.table posSet) affSet r k).toList,
        (f, k') ∈ (maps.2.2.1.getD r #[]).toList ∧ k' ∈ (maps.2.2.2.1.getD (r, f) #[]).toList := fun k' hk' =>
      have h1 := Bool.and_eq_true_iff.mp (array_all_sound hpm'.1 k' hk')
      ⟨mapArrSet_sound h1.1, mem_of_contains_array h1.2⟩
    have hcover := covers_of_existNeeds (lab := st.labels.getD v {}) (affSet := affSet) (r := r) (k := k) hpos htoldOk
    have hrlt : r < c.table.roles.size := by
      have hok := c.wf.nodes k hklt
      have hget : c.table.nodes[k]? = some (c.table.nodes.getD k .top) := by
        simp [Array.getD_eq_getD_getElem?, hklt]
      unfold Table.NodeOK at hok; rw [hget] at hok
      cases hck : c.table.concepts[k]? with
      | none =>
        rcases hnd with hnd | hnd <;> (rw [hnd, hck] at hok; exact absurd hok id)
      | some _ =>
        rcases hnd with hnd | hnd
        · rw [hnd, hck] at hok; obtain ⟨_, _, _, hrr, _, _⟩ := hok; exact Table.lt_of_getElem? hrr
        · rw [hnd, hck] at hok; obtain ⟨_, _, _, hrr, _, _⟩ := hok; exact Table.lt_of_getElem? hrr
    have hchainClose : affSet.contains r = true →
        (st.out.getD v #[] ≠ #[] ∨ st.inn.getD v #[] ≠ #[] ∨ ∃ ρ, ρ ∈ st.loops.getD v {}) →
        (¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto v r f) →
        k ∈ st.labels.getD v {} := by
      intro hrAff hinc hnoAuto
      have hkCh := hpm'.2
      rw [hrAff] at hkCh; simp only [Bool.not_true, Bool.false_or] at hkCh
      have hkrfMem := mem_of_arrayContainsSetC hkCh
      cases hautoEq : auto? with
      | some auto =>
        rw [hautoEq] at hchainAutoOk; dsimp only at hchainAutoOk
        cases hrtEq : rt? with
        | some rt =>
          rw [hrtEq] at hchainAutoOk; dsimp only at hchainAutoOk
          exact Classical.byContradiction fun hkNot =>
            hnoAuto ⟨auto, hauto auto hautoEq, .inr (
              checkTreeChainExistAuto_sound c (hauto auto hautoEq) (hnomTbl auto hautoEq) hll hcoo
                (hrtOk auto rt hautoEq hrtEq) hchainAutoOk hv hrlt hkrfMem hkNot)⟩
        | none =>
          rw [hrtEq] at hchainAutoOk; dsimp only at hchainAutoOk
          exact Classical.byContradiction fun hkNot =>
            hnoAuto ⟨auto, hauto auto hautoEq, .inl (
              checkChainExistAuto_sound c (hauto auto hautoEq) (hnomTbl auto hautoEq) hll hcoo
                hchainAutoOk hv hrlt hkrfMem hkNot)⟩
      | none =>
        have hcr := (hvOk v hv).2
        rw [hautoEq] at hcr; dsimp only at hcr
        have hne : ((st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty) = false := by
          cases h1 : (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true] at h1
            rcases hinc with ho | hi | ⟨ρ, hlo⟩
            · exact absurd (Array.isEmpty_iff.mp h1.1.1) ho
            · exact absurd (Array.isEmpty_iff.mp h1.1.2) hi
            · exact absurd hlo (not_mem_of_hashSet_isEmpty h1.2 ρ)
        rw [hne, Bool.false_or] at hcr
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound hcr (k, r, f) hkrfMem)
    rcases hcase with ⟨ρ, hlo, hsup, hf⟩ | ⟨e, he, hsup, hf⟩ | ⟨⟨ρ, u, hin, hsup, hf⟩, hnoAuto⟩ | ⟨haffR, hinc, hnoAuto⟩
    · have h1 := allHashSet_sound (hvOk v hv).1.1.1.2 ρ hlo
      have h2 := array_all_sound (Bool.and_eq_true_iff.mp h1).2 r hsup
      exact hcover fun k' hk' => checkExistSat_sound (hll v hv) (hneed k' hk').1 (hneed k' hk').2 h2 hf
    · have h1 := array_all_sound (hvOk v hv).1.1.2 e he
      have h2 := array_all_sound h1 r hsup
      exact hcover fun k' hk' =>
        checkExistSat_sound (hll e.target (hactOut v hv e he)) (hneed k' hk').1 (hneed k' hk').2 h2 hf
    · cases hrAff : affSet.contains r with
      | false =>
        have h1 := array_all_sound (array_all_sound (hvOk v hv).1.2 (ρ, u) hin) r hsup
        rw [hrAff, Bool.false_or] at h1
        cases huAct : isActive st crit u with
        | true =>
          rw [huAct, ite_eq_left rfl] at h1
          exact hcover fun k' hk' =>
            checkExistSat_sound (hll u (isActive_iff.mp huAct)) (hneed k' hk').1 (hneed k' hk').2 h1 hf
        | false =>
          rw [huAct, ite_eq_right (by decide)] at h1
          refine hcover fun k' hk' => ?_
          have h2 := array_all_sound h1 (f, k') (hneed k' hk').1
          rw [Std.HashSet.contains_iff_mem.mpr hf] at h2
          simp only [Bool.not_true, Bool.false_or] at h2
          exact Std.HashSet.contains_iff_mem.mp h2
      | true =>
        exact .inl (hchainClose hrAff (.inr (.inl fun hemp => by rw [hemp] at hin; simp at hin)) hnoAuto)
    · have hrAff : affSet.contains r = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hrlt haffR)
      exact .inl (hchainClose hrAff hinc hnoAuto)
  · -- tboxSelf
    intro v hv k hklt r hnd ρ hlk hlo
    have hsm := allRange_sound hselfOk k hklt
    rw [hnd] at hsm; dsimp only at hsm
    rw [hlk] at hsm; dsimp only at hsm
    have h1 := allHashSet_sound (hvOk v hv).1.1.1.2 ρ hlo
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound (Bool.and_eq_true_iff.mp h1).1 k (mem_of_contains_array hsm))
  · -- tboxNomSeeded
    intro k hklt hpt a hnd
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    simp only [hklt, ↓reduceIte, hnd] at hpm
    cases hno : st.nodeOf[k]? with
    | none => rw [hno] at hpm; cases hpm
    | some r =>
      rw [hno] at hpm
      exact ⟨r, rfl, isActive_iff.mp hpm⟩

private theorem certABox_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    (haff : checkAffSetClosed c c.index affSet = true)
    (h : certABox c c.index st crit affSet = true) :
    (∀ ac ∈ (aboxSeeds p).labels,
      ∃ j v l, c.table.lookup (.nom ac.1 true) = some j ∧ st.nodeOf[j]? = some v ∧
        ActiveNode st crit v ∧ c.table.lookup ac.2 = some l ∧ l ∈ st.labels.getD v {}) ∧
    (∀ ab ∈ p.diffInds,
      ∃ ja va jb vb,
        c.table.lookup (.nom ab.1 true) = some ja ∧ st.nodeOf[ja]? = some va ∧ ActiveNode st crit va ∧
        c.table.lookup (.nom ab.2 true) = some jb ∧ st.nodeOf[jb]? = some vb ∧ ActiveNode st crit vb ∧
        jb ∉ st.labels.getD va {}) ∧
    (∀ rab ∈ p.negObjAssertions,
      ¬ AffectedRole p (rab.1, false) ∧
      ∃ ja va jb vb ρ,
        c.table.lookup (.nom rab.2.1 true) = some ja ∧ st.nodeOf[ja]? = some va ∧ ActiveNode st crit va ∧
        c.table.lookup (.nom rab.2.2 true) = some jb ∧ st.nodeOf[jb]? = some vb ∧ ActiveNode st crit vb ∧
        c.table.lookupRole (rab.1, false) = some ρ ∧
        (∀ (jc u : Nat), st.nodeOf[jc]? = some u → ActiveNode st crit u → ja ∈ st.labels.getD u {} →
          ¬ (ρ ∈ st.loops.getD u {} ∧ jb ∈ st.labels.getD u {}) ∧
          ∀ e ∈ (st.out.getD u #[]).toList,
            ¬ (ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ jb ∈ st.labels.getD e.target {})) ∧
        (∀ (jd u : Nat), st.nodeOf[jd]? = some u → ActiveNode st crit u → jb ∈ st.labels.getD u {} →
          ∀ e ∈ (st.out.getD u #[]).toList,
            ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
               ja ∈ st.labels.getD e.target {}))) := by
  unfold certABox at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hlbl, hdiff⟩, hneg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ac hac
    have h1 := List.all_eq_true.mp hlbl ac hac
    cases hlk1 : c.table.lookup (.nom ac.1 true) with
    | none => rw [hlk1] at h1; cases h1
    | some j =>
      cases hlk2 : c.table.lookup ac.2 with
      | none => rw [hlk1, hlk2] at h1; cases h1
      | some l =>
        rw [hlk1, hlk2] at h1; dsimp only at h1
        cases hno : st.nodeOf[j]? with
        | none => rw [hno] at h1; cases h1
        | some v =>
          rw [hno] at h1; dsimp only at h1
          obtain ⟨hvAct, hl⟩ := Bool.and_eq_true_iff.mp h1
          exact ⟨j, v, l, rfl, hno, isActive_iff.mp hvAct, rfl, Std.HashSet.contains_iff_mem.mp hl⟩
  · intro ab hab
    have h1 := List.all_eq_true.mp hdiff ab hab
    cases hlka : c.table.lookup (.nom ab.1 true) with
    | none => rw [hlka] at h1; cases h1
    | some ja =>
      cases hlkb : c.table.lookup (.nom ab.2 true) with
      | none => rw [hlka, hlkb] at h1; cases h1
      | some jb =>
        rw [hlka, hlkb] at h1; dsimp only at h1
        cases hnoa : st.nodeOf[ja]? with
        | none => rw [hnoa] at h1; cases h1
        | some va =>
          cases hnob : st.nodeOf[jb]? with
          | none => rw [hnoa, hnob] at h1; cases h1
          | some vb =>
            rw [hnoa, hnob] at h1; dsimp only at h1
            simp only [Bool.and_eq_true] at h1
            exact ⟨ja, va, jb, vb, rfl, hnoa, isActive_iff.mp h1.1.1, rfl, hnob, isActive_iff.mp h1.1.2,
              fun hmem => by rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; simp at h1⟩
  · intro rab hrab
    rcases Bool.or_eq_true_iff.mp hneg with hemp | hall
    · rw [List.isEmpty_iff.mp hemp] at hrab; simp at hrab
    · have h1 := List.all_eq_true.mp hall rab hrab
      cases hlka : c.table.lookup (.nom rab.2.1 true) with
      | none => rw [hlka] at h1; cases h1
      | some ja =>
        cases hlkb : c.table.lookup (.nom rab.2.2 true) with
        | none => rw [hlka, hlkb] at h1; cases h1
        | some jb =>
          cases hlkρ : c.table.lookupRole (rab.1, false) with
          | none => rw [hlka, hlkb, hlkρ] at h1; cases h1
          | some ρ =>
            rw [hlka, hlkb, hlkρ] at h1; dsimp only at h1
            obtain ⟨hnotAff, h1⟩ := Bool.and_eq_true_iff.mp h1
            have hna : ¬ AffectedRole p (rab.1, false) := by
              intro haffR
              have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlkρ)
              have hρeq : c.role ρ = (rab.1, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hlkρ)
              have hmem := mem_affSet_of_affected c hcore haff hρlt (hρeq.symm ▸ haffR)
              rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnotAff; cases hnotAff
            refine ⟨hna, ?_⟩
            cases hnoa : st.nodeOf[ja]? with
            | none => rw [hnoa] at h1; cases h1
            | some va =>
              cases hnob : st.nodeOf[jb]? with
              | none => rw [hnoa, hnob] at h1; cases h1
              | some vb =>
                rw [hnoa, hnob] at h1; dsimp only at h1
                simp only [Bool.and_eq_true] at h1
                refine ⟨ja, va, jb, vb, ρ, rfl, hnoa, isActive_iff.mp h1.1.1,
                  rfl, hnob, isActive_iff.mp h1.1.2, rfl, ?_, ?_⟩
                · intro jc u hnou huAct hja
                  have h2 := allHashMap_sound h1.2 jc u hnou
                  have huB := isActive_iff.mpr huAct
                  simp only [huB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
                  have h2a := h2.1
                  rw [Std.HashSet.contains_iff_mem.mpr hja] at h2a
                  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2a
                  refine ⟨fun ⟨hlo, hjb⟩ => by
                    rw [Std.HashSet.contains_iff_mem.mpr hlo, Std.HashSet.contains_iff_mem.mpr hjb] at h2a
                    simp at h2a,
                    fun e he ⟨hsup, hjb⟩ => by
                      have h3 := array_all_sound h2a.2 e he
                      have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
                      rw [hc, Std.HashSet.contains_iff_mem.mpr hjb] at h3; cases h3⟩
                · intro jd u hnou huAct hjb e he ⟨hsup, hja⟩
                  have h2 := allHashMap_sound h1.2 jd u hnou
                  have huB := isActive_iff.mpr huAct
                  simp only [huB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
                  have h2b := h2.2
                  rw [Std.HashSet.contains_iff_mem.mpr hjb] at h2b
                  simp only [Bool.not_true, Bool.false_or] at h2b
                  have h3 := array_all_sound h2b e he
                  have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
                  rw [hc, Std.HashSet.contains_iff_mem.mpr hja] at h3; cases h3

private theorem mkUnsupArr_getD (c : CoreTBox p) {k : Nat} (hk : k < c.table.concepts.size) :
    (mkUnsupArr c).getD k true = isUnsupportedAntecedent c.table (k + 1) k := by
  simp [mkUnsupArr, Array.getD_eq_getD_getElem?, hk]

private theorem conjKey_refuted (c : CoreTBox p) {st : State} {v fuel k key : Nat}
    (h : conjKey c (mkUnsupArr c) fuel k = some key) (hmiss : key ∉ st.labels.getD v {}) :
    ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjKey at h
    by_cases h1 : (decide (k < c.table.concepts.size) && !(mkUnsupArr c).getD k true) = true
    · rw [if_pos h1] at h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      have h2 := h1.2
      rw [mkUnsupArr_getD c h1.1] at h2
      exact .posAbsent h1.1 h2 hmiss
    · rw [if_neg h1] at h
      by_cases hkN : k < c.table.nodes.size
      · rw [if_pos hkN] at h
        cases hnd : c.table.nodes.getD k .top with
        | conj l r =>
          rw [hnd] at h; dsimp only at h
          cases hl : conjKey c (mkUnsupArr c) fuel l with
          | some kl =>
            rw [hl] at h; cases h
            exact .conjL hkN hnd (ih hl)
          | none =>
            rw [hl] at h
            exact .conjR hkN hnd (ih h)
        | _ => rw [hnd] at h; cases h
      · rw [if_neg hkN] at h; cases h

private theorem conjRefutedBoolFastD_sound (c : CoreTBox p) {dualArr : Array (Option Nat)}
    (hdual : ∀ k, dualArr.getD k none = c.table.lookup (c.concept k).dual ∨ dualArr.getD k none = none)
    {st : State} {v fuel k : Nat}
    (h : conjRefutedBoolFast c (mkUnsupArr c) dualArr (st.labels.getD v {}) fuel k = true) :
    ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjRefutedBoolFast at h
    by_cases h1 : (decide (k < c.table.concepts.size) && !(mkUnsupArr c).getD k true &&
        !(st.labels.getD v {}).contains k) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      have h2 := h1.1.2
      rw [mkUnsupArr_getD c h1.1.1] at h2
      exact .posAbsent h1.1.1 h2 (fun hm => by rw [Std.HashSet.contains_iff_mem.mpr hm] at h1; cases h1.2)
    · rw [ite_eq_right h1] at h
      by_cases hdualB : containsOpt (st.labels.getD v {}) (dualArr.getD k none) = true
      · cases hlk : dualArr.getD k none with
        | none => rw [hlk] at hdualB; cases hdualB
        | some nk =>
          rw [hlk] at hdualB; dsimp only [containsOpt] at hdualB
          have hlk' : c.table.lookup (c.concept k).dual = some nk := by
            rcases hdual k with heq | hnone
            · exact heq.symm.trans hlk
            · rw [hnone] at hlk; cases hlk
          have hsp := Table.lookup_spec hlk'
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hdualB)
      · rw [ite_eq_right hdualB] at h
        by_cases hkN : k < c.table.nodes.size
        · rw [ite_eq_left hkN] at h
          cases hnd : c.table.nodes.getD k .top with
          | conj l r =>
            rw [hnd] at h; dsimp only at h
            rcases Bool.or_eq_true_iff.mp h with hl | hr
            · exact .conjL hkN hnd (ih hl)
            · exact .conjR hkN hnd (ih hr)
          | _ => rw [hnd] at h; cases h
        · rw [ite_eq_right hkN] at h; cases h

private theorem certTBoxAnteD_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {dualArr : Array (Option Nat)}
    (hdual : ∀ k, dualArr.getD k none = c.table.lookup (c.concept k).dual ∨ dualArr.getD k none = none)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (h : certTBoxAnteD c st crit dualArr = true) :
    ∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList,
      isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 = false ∨
      e.2 ∈ st.labels.getD v {} ∨
      ConjRefuted c st v e.1 := by
  intro v hv e he
  cases hu : isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 with
  | false => exact .inl rfl
  | true =>
    refine .inr ?_
    unfold certTBoxAnteD at h
    dsimp only at h
    have heIn : e ∈ c.tbox.filter fun e => isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 :=
      Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp he, hu⟩
    generalize hU : (c.tbox.filter fun e => isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1) = unsup at h heIn
    have hne : unsup.isEmpty = false := by
      cases hemp : unsup.isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at heIn; simp at heIn
    rw [hne, if_neg (by decide)] at h
    generalize hK : unsup.map (fun e => conjKey c (mkUnsupArr c) (c.table.nodes.size + 1) e.1) = keyOf at h
    generalize hB : ((Array.range keyOf.size).foldl (fun m i => match keyOf[i]! with
        | some k => m.alter k fun o => some ((o.getD #[]).push i)
        | none => m) ({} : Std.HashMap Nat (Array Nat))) = byKey at h
    generalize hN : (Array.range keyOf.size).filter (fun i => keyOf[i]! == none) = noKey at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hidx, hnodes⟩ := h
    have hv1 := parAllRangeC_sound hnodes v hv.1
    rw [isActive_iff.mpr hv, Bool.not_true, if_neg (by decide)] at hv1
    try dsimp only at hv1
    rw [Bool.and_eq_true] at hv1
    obtain ⟨hnoK, hlabs⟩ := hv1
    obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp heIn
    have hentry : ∀ ix ∈ (noKey.toList ++ []), ix = i → e.2 ∈ st.labels.getD v {} ∨ ConjRefuted c st v e.1 := by
      intro ix hix hixi
      subst hixi
      have := array_all_sound hnoK ix (by simpa using hix)
      rw [Array.getElem?_eq_getElem hi, hei] at this
      try dsimp only at this
      rcases Bool.or_eq_true_iff.mp this with hs | hc
      · exact .inl (Std.HashSet.contains_iff_mem.mp hs)
      · exact .inr (conjRefutedBoolFastD_sound c hdual hc)
    have hiK : i < keyOf.size := by rw [← hK, Array.size_map]; exact hi
    have hki := allRange_sound hidx i hiK
    have hkeyEq : keyOf[i]? = some (conjKey c (mkUnsupArr c) (c.table.nodes.size + 1) e.1) := by
      rw [← hK, Array.getElem?_map, Array.getElem?_eq_getElem hi, hei]; rfl
    rw [hkeyEq] at hki
    try dsimp only at hki
    cases hck : conjKey c (mkUnsupArr c) (c.table.nodes.size + 1) e.1 with
    | none =>
      rw [hck] at hki
      exact hentry i (by simpa using mem_of_contains_array hki) rfl
    | some k =>
      rw [hck] at hki
      by_cases hkl : k ∈ st.labels.getD v {}
      · have hkLL := (hll v hv k).mpr hkl
        have hb := array_all_sound hlabs k hkLL
        have := array_all_sound hb i (mem_of_contains_array hki)
        rw [Array.getElem?_eq_getElem hi, hei] at this
        try dsimp only at this
        rcases Bool.or_eq_true_iff.mp this with hs | hc
        · exact .inl (Std.HashSet.contains_iff_mem.mp hs)
        · exact .inr (conjRefutedBoolFastD_sound c hdual hc)
      · exact .inr (conjKey_refuted c hck hkl)

private theorem certTBoxAnte_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (h : certTBoxAnte c st crit = true) :
    ∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList,
      isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 = false ∨
      e.2 ∈ st.labels.getD v {} ∨
      ConjRefuted c st v e.1 :=
  certTBoxAnteD_sound c (fun k => by
    by_cases hk : k < c.table.concepts.size
    · exact .inl (by simp [mkDualArr, Array.getD_eq_getD_getElem?, hk])
    · exact .inr (by simp [mkDualArr, Array.getD_eq_getD_getElem?, hk])) hll h

private theorem certRoleAutoOpt_sound (c : CoreTBox p)
    {auto : RoleAuto} (h : certRoleAutoOpt c c.index = some auto) : RoleAutoCert c auto := by
  unfold certRoleAutoOpt at h
  by_cases hemp : p.chains.isEmpty = true
  · rw [ite_eq_left hemp] at h; cases h
  · rw [ite_eq_right hemp] at h
    cases hb : RoleAuto.build c c.index with
    | none => rw [hb] at h; cases h
    | some a =>
      rw [hb] at h; dsimp only at h
      cases hc : certifyRoleAuto c a with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc] at h; simp only [↓reduceIte] at h
        have ha : a = auto := Option.some.inj h
        subst ha
        exact certifyRoleAuto_sound c a hc

private theorem parAnd5_eq (large : Bool) (f1 f2 f3 f4 f5 : Unit → Bool) :
    parAnd5 large f1 f2 f3 f4 f5 = (f1 () && f2 () && f3 () && f4 () && f5 ()) := by
  unfold parAnd5
  cases large <;> simp [Task.spawn]

/-- Soundness of `certifySatClosedWithVisD` given verified `posSet`, `affSet`, `auto?`, `nomTbl`,
    `ChainAllVisSound`, and `dualArr`. -/
theorem certifySatClosedWithVisD_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    {posSet affSet : Std.HashSet Nat} {auto? : Option RoleAuto} {nomTbl : NomCanonTable}
    {visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    {dualArr : Array (Option Nat)}
    (hdual : ∀ k, k < c.table.concepts.size → dualArr.getD k none = c.table.lookup (c.concept k).dual)
    (hdualOpt : ∀ k, dualArr.getD k none = c.table.lookup (c.concept k).dual ∨ dualArr.getD k none = none)
    (hpos : checkPosSetClosed c posSet = true)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hvisSound : ∀ a, auto? = some a → ChainAllVisSound c st crit a visByPair)
    (h : certifySatClosedWithVisD c st crit posSet affSet auto? nomTbl visByPair dualArr = true) :
    SatClosed c st crit := by
  unfold certifySatClosedWithVisD at h
  dsimp only at h
  rw [parAnd5_eq] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hsn, hed⟩, ⟨hlc, hlb1⟩⟩, hlb2⟩, ⟨hnm, hdt⟩⟩, ⟨⟨⟨htb, hta⟩, hab⟩, hky⟩⟩
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hnoWf, hlabB, hrepL, htopL, hllIff⟩ :=
    certSizesAndNodes_sound c hsn
  obtain ⟨houtWf, hgrpEq, hactOut⟩ := certEdges_sound c hed
  obtain ⟨hlWf, hlUp, hlInv, hlRef, hlIrr, hlAsy, hlDisj, heAsy, heDisj, hgChr, hnChr, hnsChr⟩ :=
    certLoopsAndChars_sound c hcore haff hllIff houtWf hactOut hlc
  obtain ⟨hnoBot, hnoComp, hconj, hdisj, hsome, hmin, hallL, hallO, hallI,
    hselfP, hselfN, hatomV⟩ :=
    certLabelsBasicD_sound c hcore hdual haff hlabB hllIff hactOut hlb1
  obtain ⟨hallCh, hmaxNA, hmaxB, hmaxLD, hmaxOD, hmaxTP⟩ :=
    certLabelsChainMaxNodesD_sound c hcore hdualOpt haff hauto hnomTbl hvisSound hlabB hllIff hactOut hlb2
  obtain ⟨hcoo, hcole, hnegN, hcnt1⟩ := certNominals_sound c hllIff hactOut hnm
  obtain ⟨hdCSP, hdAnte⟩ := certData_sound c hpos hdt
  obtain ⟨htTold, htConj, htDisj, htExist, htSelf, htNom⟩ :=
    certTBox_sound c hcore hpos haff hauto hnomTbl (fun _ _ _ h => by cases h) hllIff hactOut hcoo htb
  have htAnte := certTBoxAnteD_sound c hdualOpt hllIff hta
  obtain ⟨haLbl, haDiff, haNegObj⟩ := certABox_sound c hcore haff hab
  have hkeys := certKeys_sound c hcore haff hky
  exact {
    labelsSize := hs1, labelListSize := hs2, outSize := hs3, innSize := hs4
    loopsSize := hs5, clashedSize := hs6, critSize := hs7, nodeOfWf := hnoWf
    labelInBounds := hlabB, repInLabels := hrepL, topInLabels := htopL, labelListIff := hllIff
    outWf := houtWf, groupTargetEq := hgrpEq, activeOut := hactOut
    loopsWf := hlWf, loopsUpClosed := hlUp, loopsInvClosed := hlInv
    loopsReflexive := hlRef, loopsIrref := hlIrr, loopsAsym := hlAsy, loopsDisj := hlDisj
    edgeAsym := heAsy, edgeDisj := heDisj, groupCharNoConflict := hgChr
    nomEdgeNoChar := hnChr, nonSimpleChar := hnsChr
    noBottom := hnoBot, noComplement := hnoComp, conjClosed := hconj, disjClosed := hdisj
    someClosed := hsome
    minClosed := hmin, allClosedLoop := hallL, allClosedOut := hallO
    allClosedInn := hallI
    allChainClosed := fun v hv j hj ρ' g hnd haff =>
      (hallCh v hv j hj ρ' g hnd haff).imp id (fun h => h.imp (fun ⟨a, hc, ha⟩ => ⟨a, hc, .inl ha⟩) id)
    maxNotAffected := hmaxNA, maxBound := hmaxB, maxLoopDecided := hmaxLD
    maxOutDecided := hmaxOD, maxTightParent := hmaxTP
    selfPosClosed := hselfP, selfNegClosed := hselfN, atomValid := hatomV
    nomCoo := hcoo, nomCoLe := hcole, nomNegHasNode := hnegN, nomTargetCountOne := hcnt1
    dataCSPClosed := hdCSP, dataAnteClosed := hdAnte
    tboxAnteHandled := htAnte, tboxTold := htTold, tboxConj := htConj, tboxDisj := htDisj
    tboxExist := htExist, tboxSelf := htSelf, tboxNomSeeded := htNom
    aboxLabels := haLbl, aboxDiffInds := haDiff, aboxNegObj := haNegObj
    keysClosed := hkeys
  }

/-- Soundness of `certifySatClosedWith` given verified `posSet`, `affSet`, `auto?`, `nomTbl`. -/
theorem certifySatClosedWith_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    {posSet affSet : Std.HashSet Nat} {auto? : Option RoleAuto} {nomTbl : NomCanonTable}
    {visByPair? : Option (Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))}
    (hpos : checkPosSetClosed c posSet = true)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (h : certifySatClosedWith c st crit posSet affSet auto? nomTbl visByPair? = true) :
    SatClosed c st crit := by
  unfold certifySatClosedWith at h
  dsimp only at h
  rw [parAnd5_eq] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hsn, hed⟩, ⟨hlc, hlb1⟩⟩, hlb2⟩, ⟨hnm, hdt⟩⟩, ⟨⟨⟨htb, hta⟩, hab⟩, hky⟩⟩
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hnoWf, hlabB, hrepL, htopL, hllIff⟩ :=
    certSizesAndNodes_sound c hsn
  obtain ⟨houtWf, hgrpEq, hactOut⟩ := certEdges_sound c hed
  obtain ⟨hlWf, hlUp, hlInv, hlRef, hlIrr, hlAsy, hlDisj, heAsy, heDisj, hgChr, hnChr, hnsChr⟩ :=
    certLoopsAndChars_sound c hcore haff hllIff houtWf hactOut hlc
  obtain ⟨hnoBot, hnoComp, hconj, hdisj, hsome, hmin, hallL, hallO, hallI,
    hselfP, hselfN, hatomV⟩ :=
    certLabelsBasic_sound c hcore haff hlabB hllIff hactOut hlb1
  obtain ⟨hallCh, hmaxNA, hmaxB, hmaxLD, hmaxOD, hmaxTP⟩ :=
    certLabelsChainMax_sound c hcore haff hauto hnomTbl hlabB hllIff hactOut hlb2
  obtain ⟨hcoo, hcole, hnegN, hcnt1⟩ := certNominals_sound c hllIff hactOut hnm
  obtain ⟨hdCSP, hdAnte⟩ := certData_sound c hpos hdt
  obtain ⟨htTold, htConj, htDisj, htExist, htSelf, htNom⟩ :=
    certTBox_sound c hcore hpos haff hauto hnomTbl (fun _ _ _ h => by cases h) hllIff hactOut hcoo htb
  have htAnte := certTBoxAnte_sound c hllIff hta
  obtain ⟨haLbl, haDiff, haNegObj⟩ := certABox_sound c hcore haff hab
  have hkeys := certKeys_sound c hcore haff hky
  exact {
    labelsSize := hs1, labelListSize := hs2, outSize := hs3, innSize := hs4
    loopsSize := hs5, clashedSize := hs6, critSize := hs7, nodeOfWf := hnoWf
    labelInBounds := hlabB, repInLabels := hrepL, topInLabels := htopL, labelListIff := hllIff
    outWf := houtWf, groupTargetEq := hgrpEq, activeOut := hactOut
    loopsWf := hlWf, loopsUpClosed := hlUp, loopsInvClosed := hlInv
    loopsReflexive := hlRef, loopsIrref := hlIrr, loopsAsym := hlAsy, loopsDisj := hlDisj
    edgeAsym := heAsy, edgeDisj := heDisj, groupCharNoConflict := hgChr
    nomEdgeNoChar := hnChr, nonSimpleChar := hnsChr
    noBottom := hnoBot, noComplement := hnoComp, conjClosed := hconj, disjClosed := hdisj
    someClosed := hsome
    minClosed := hmin, allClosedLoop := hallL, allClosedOut := hallO
    allClosedInn := hallI
    allChainClosed := fun v hv j hj ρ' g hnd haff =>
      (hallCh v hv j hj ρ' g hnd haff).imp id (fun h => h.imp (fun ⟨a, hc, ha⟩ => ⟨a, hc, .inl ha⟩) id)
    maxNotAffected := hmaxNA, maxBound := hmaxB, maxLoopDecided := hmaxLD
    maxOutDecided := hmaxOD, maxTightParent := hmaxTP
    selfPosClosed := hselfP, selfNegClosed := hselfN, atomValid := hatomV
    nomCoo := hcoo, nomCoLe := hcole, nomNegHasNode := hnegN, nomTargetCountOne := hcnt1
    dataCSPClosed := hdCSP, dataAnteClosed := hdAnte
    tboxAnteHandled := htAnte, tboxTold := htTold, tboxConj := htConj, tboxDisj := htDisj
    tboxExist := htExist, tboxSelf := htSelf, tboxNomSeeded := htNom
    aboxLabels := haLbl, aboxDiffInds := haDiff, aboxNegObj := haNegObj
    keysClosed := hkeys
  }

/-- Soundness of `certifySatClosedTreeWith` given verified `posSet`, `affSet`, `auto`, `nomTbl`, `rt`. -/
theorem certifySatClosedTreeWith_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    {posSet affSet : Std.HashSet Nat} {auto : RoleAuto} {nomTbl : NomCanonTable} {rt : RTTable}
    (hpos : checkPosSetClosed c posSet = true)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : RoleAutoCert c auto)
    (hnomTbl : checkNomCanonTable c st crit nomTbl = true)
    (hrtOk : checkRTTable c c.index st crit auto rt = true)
    (h : certifySatClosedTreeWith c st crit posSet affSet auto nomTbl rt = true) :
    SatClosed c st crit := by
  unfold certifySatClosedTreeWith at h
  dsimp only at h
  rw [parAnd5_eq] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hsn, hed⟩, ⟨hlc, hlb1⟩⟩, ⟨hvisOk, hlb2⟩⟩, ⟨hnm, hdt⟩⟩, ⟨⟨⟨htb, hta⟩, hab⟩, hky⟩⟩
  have hdual : ∀ k, k < c.table.concepts.size → (mkDualArr c).getD k none = c.table.lookup (c.concept k).dual := by
    intro k hk; simp [mkDualArr, Array.getD_eq_getD_getElem?, hk]
  have hdualOpt : ∀ k, (mkDualArr c).getD k none = c.table.lookup (c.concept k).dual ∨ (mkDualArr c).getD k none = none := by
    intro k
    by_cases hk : k < c.table.concepts.size
    · exact .inl (hdual k hk)
    · exact .inr (by simp [mkDualArr, Array.getD_eq_getD_getElem?, hk])
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hnoWf, hlabB, hrepL, htopL, hllIff⟩ :=
    certSizesAndNodes_sound c hsn
  obtain ⟨houtWf, hgrpEq, hactOut⟩ := certEdges_sound c hed
  obtain ⟨hlWf, hlUp, hlInv, hlRef, hlIrr, hlAsy, hlDisj, heAsy, heDisj, hgChr, hnChr, hnsChr⟩ :=
    certLoopsAndChars_sound c hcore haff hllIff houtWf hactOut hlc
  obtain ⟨hnoBot, hnoComp, hconj, hdisj, hsome, hmin, hallL, hallO, hallI,
    hselfP, hselfN, hatomV⟩ :=
    certLabelsBasicD_sound c hcore hdual haff hlabB hllIff hactOut hlb1
  have hvisSound := certTreeChainAllVisOk_sound c hauto hnomTbl hllIff hrtOk hvisOk
  obtain ⟨hallCh, hmaxNA, hmaxB, hmaxLD, hmaxOD, hmaxTP⟩ :=
    certLabelsTreeChainMaxNodesD_sound c hcore hdualOpt haff hauto hnomTbl hvisSound hlabB hllIff hactOut hlb2
  obtain ⟨hcoo, hcole, hnegN, hcnt1⟩ := certNominals_sound c hllIff hactOut hnm
  obtain ⟨hdCSP, hdAnte⟩ := certData_sound c hpos hdt
  obtain ⟨htTold, htConj, htDisj, htExist, htSelf, htNom⟩ :=
    certTBox_sound c hcore hpos haff (fun _ h => Option.some.inj h ▸ hauto)
      (fun _ _ => hnomTbl) (fun _ _ h1 h2 => Option.some.inj h1 ▸ Option.some.inj h2 ▸ hrtOk)
      hllIff hactOut hcoo htb
  have htAnte := certTBoxAnteD_sound c hdualOpt hllIff hta
  obtain ⟨haLbl, haDiff, haNegObj⟩ := certABox_sound c hcore haff hab
  have hkeys := certKeys_sound c hcore haff hky
  exact {
    labelsSize := hs1, labelListSize := hs2, outSize := hs3, innSize := hs4
    loopsSize := hs5, clashedSize := hs6, critSize := hs7, nodeOfWf := hnoWf
    labelInBounds := hlabB, repInLabels := hrepL, topInLabels := htopL, labelListIff := hllIff
    outWf := houtWf, groupTargetEq := hgrpEq, activeOut := hactOut
    loopsWf := hlWf, loopsUpClosed := hlUp, loopsInvClosed := hlInv
    loopsReflexive := hlRef, loopsIrref := hlIrr, loopsAsym := hlAsy, loopsDisj := hlDisj
    edgeAsym := heAsy, edgeDisj := heDisj, groupCharNoConflict := hgChr
    nomEdgeNoChar := hnChr, nonSimpleChar := hnsChr
    noBottom := hnoBot, noComplement := hnoComp, conjClosed := hconj, disjClosed := hdisj
    someClosed := hsome
    minClosed := hmin, allClosedLoop := hallL, allClosedOut := hallO
    allClosedInn := hallI, allChainClosed := hallCh
    maxNotAffected := hmaxNA, maxBound := hmaxB, maxLoopDecided := hmaxLD
    maxOutDecided := hmaxOD, maxTightParent := hmaxTP
    selfPosClosed := hselfP, selfNegClosed := hselfN, atomValid := hatomV
    nomCoo := hcoo, nomCoLe := hcole, nomNegHasNode := hnegN, nomTargetCountOne := hcnt1
    dataCSPClosed := hdCSP, dataAnteClosed := hdAnte
    tboxAnteHandled := htAnte, tboxTold := htTold, tboxConj := htConj, tboxDisj := htDisj
    tboxExist := htExist, tboxSelf := htSelf, tboxNomSeeded := htNom
    aboxLabels := haLbl, aboxDiffInds := haDiff, aboxNegObj := haNegObj
    keysClosed := hkeys
  }

/-- Soundness of the O(|active graph|) closure certifier: whenever `certifySatClosed` returns
    `true` on a core problem, all closure conditions of `SatClosed` hold. -/
theorem certifySatClosed_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosed c st crit = true) : SatClosed c st crit := by
  unfold certifySatClosed at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hpos, haff⟩, hntbl⟩, hrest⟩ := h
  have hauto : ∀ a, certRoleAutoOpt c c.index = some a → RoleAutoCert c a :=
    fun _ ha => certRoleAutoOpt_sound c ha
  cases hautoEq : certRoleAutoOpt c c.index with
  | none =>
    rw [hautoEq] at hntbl hrest
    exact certifySatClosedWith_sound c hcore hpos haff (fun _ ha => by cases ha)
      (fun _ ha => by cases ha) hrest
  | some auto =>
    rw [hautoEq] at hntbl hrest
    dsimp only at hrest
    split at hrest
    · obtain ⟨hrtOk, htree⟩ := Bool.and_eq_true_iff.mp hrest
      exact certifySatClosedTreeWith_sound c hcore hpos haff (hauto auto hautoEq) hntbl hrtOk htree
    · exact certifySatClosedWith_sound c hcore hpos haff
        (fun a ha => Option.some.inj ha ▸ hauto auto hautoEq)
        (fun _ _ => hntbl) hrest

/-- Every active node of a certified graph that passes `rootOkB` can serve as the root of the
    unravelling (the certifier also accepts predecessor witnessing, which a root cannot use). -/
theorem certifySatClosed_rootSomeOk (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosed c st crit = true) :
    ∀ v, ActiveNode st crit v → rootOkB c c.index st crit v = true → RootSomeOk c st crit v := by
  have hcl := certifySatClosed_sound c hcore h
  exact fun v hv hr => rootSomeOk_of_rootOkB hcl.labelListIff hcl.activeOut hv hr

theorem certifySatClosedStrict_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosedStrict c st crit = true) : SatClosed c st crit :=
  certifySatClosed_sound c hcore (Bool.and_eq_true_iff.mp h).1

theorem certifySatClosedStrict_rootSomeOk (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosedStrict c st crit = true) :
    ∀ v, ActiveNode st crit v → RootSomeOk c st crit v := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  intro v hv
  have hr := parAllRangeC_sound h2 v hv.1
  rw [isActive_iff.mpr hv, Bool.not_true, Bool.false_or] at hr
  exact certifySatClosed_rootSomeOk c hcore h1 v hv hr

/-! #### 8.4 Combined soundness & completeness headline theorems -/

private theorem nodeAt_eq_lit_of_concept (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v j : Nat} (hv : ActiveNode st crit v)
    (hj : j ∈ st.labels.getD v {}) {b : IRI} (hcj : c.concept j = .lit b true) :
    c.table.nodes.getD j .top = .lit b true := by
  have hjlt := hcl.labelInBounds v hv j hj
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
  have hok := c.wf.nodes j hjN
  have hgetN : c.table.nodes[j]? = some (c.table.nodes.getD j .top) := by
    simp [Array.getD_eq_getD_getElem?, hjN]
  have hgetC : c.table.concepts[j]? = some (c.concept j) := by
    simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
  unfold Table.NodeOK at hok
  rw [hgetN, hgetC, hcj] at hok
  cases hnd : c.table.nodes.getD j .top with
  | lit b' pos =>
    rw [hnd] at hok
    cases hok; rfl
  | atom c' =>
    rw [hnd] at hok
    have hav := hcl.atomValid v hv j hj c' hnd
    rw [← hok] at hav
    exact absurd hav id
  | top | bottom | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ =>
    rw [hnd] at hok
    simp_all

private theorem subsumers_mem_of_label (c : CoreTBox p) {res : Result}
    (hcl : SatClosed c res.state res.critical) {signature : Std.HashSet IRI}
    {idx v j : Nat} {b : IRI}
    (hno : res.state.nodeOf[idx]? = some v) (hv : ActiveNode res.state res.critical v)
    (hj : j ∈ res.state.labels.getD v {}) (hcj : c.concept j = .lit b true)
    (hsig : b ∈ signature) :
    b ∈ (subsumers c res signature idx).toList := by
  unfold subsumers
  rw [hno]; dsimp only
  have hjLL : j ∈ (res.state.labelList.getD v #[]).toList := (hcl.labelListIff v hv j).mpr hj
  have hnd : c.table.nodes.getD j .top = .lit b true := nodeAt_eq_lit_of_concept c hcl hv hj hcj
  have hstep : ∀ (l : List Nat) (out : Array IRI),
      (b ∈ out.toList ∨ j ∈ l) →
      b ∈ (ForIn.forIn (m := Id) l out fun k __s =>
        match c.table.nodes.getD k .top with
        | .lit a true =>
          if signature.contains a = true then pure (ForInStep.yield (__s.push a))
          else pure (ForInStep.yield __s)
        | _ => pure (ForInStep.yield __s)).run.toList := by
    intro l
    induction l with
    | nil =>
      intro out hor
      rcases hor with h0 | h1
      · exact h0
      · simp at h1
    | cons k rest ih =>
      intro out hor
      simp only [List.forIn_cons]
      have hmono : ∀ (a : Array IRI), (∀ x ∈ out.toList, x ∈ a.toList) →
          (b ∈ out.toList ∨ j ∈ rest) → (b ∈ a.toList ∨ j ∈ rest) :=
        fun a hm h => h.elim (fun h0 => .inl (hm b h0)) .inr
      cases hnk : c.table.nodes.getD k .top with
      | lit a pos =>
        cases pos with
        | false =>
          apply ih out
          rcases hor with h0 | h1
          · exact .inl h0
          · rcases List.mem_cons.mp h1 with rfl | hrest
            · rw [hnd] at hnk; cases hnk
            · exact .inr hrest
        | true =>
          dsimp only
          by_cases hcs : signature.contains a = true
          · rw [ite_eq_left hcs]
            apply ih (out.push a)
            rcases hor with h0 | h1
            · exact .inl (by simp [Array.toList_push, h0])
            · rcases List.mem_cons.mp h1 with rfl | hrest
              · rw [hnd] at hnk; cases hnk
                exact .inl (by simp [Array.toList_push])
              · exact .inr hrest
          · rw [ite_eq_right hcs]
            apply ih out
            rcases hor with h0 | h1
            · exact .inl h0
            · rcases List.mem_cons.mp h1 with rfl | hrest
              · rw [hnd] at hnk; cases hnk
                exact absurd (Std.HashSet.contains_iff_mem.mpr hsig) hcs
              · exact .inr hrest
      | _ =>
        apply ih out
        rcases hor with h0 | h1
        · exact .inl h0
        · rcases List.mem_cons.mp h1 with rfl | hrest
          · rw [hnd] at hnk; cases hnk
          · exact .inr hrest
  rw [← Array.forIn_toList]
  exact hstep (res.state.labelList.getD v #[]).toList #[] (.inr hjLL)

/-- Soundness for `subsumers` given certified saturation facts `SatCheck.SatFactsSound`. -/
theorem satFacts_subsumers_sound (c : CoreTBox p) (i : Interpretation datatypeMap)
    (res : Result) (signature : Std.HashSet IRI)
    (hfacts : SatCheck.SatFactsSound c res.state i)
    {a b : IRI} {idx : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hsub : b ∈ (subsumers c res signature idx).toList) :
    ∀ x, i.classes a x → i.classes b x := by
  intro x hx
  unfold subsumers at hsub
  cases hno : res.state.nodeOf[idx]? with
  | none => rw [hno] at hsub; dsimp only at hsub; simp [Id.run_pure] at hsub
  | some v =>
    rw [hno] at hsub; dsimp only at hsub
    have hidxH : holds i x (c.concept idx) := by
      rw [c.concept_eq_of_getElem? (Table.lookup_spec hlook)]; exact hx
    let P (out : Array IRI) : Prop := ∀ cls ∈ out.toList, i.classes cls x
    have hall : P (do
        let __s ← forIn (res.state.labelList.getD v #[]) #[] fun j __s =>
          match c.table.nodes.getD j .top with
          | .lit a_1 true =>
            if signature.contains a_1 = true then pure (ForInStep.yield (__s.push a_1))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)
        pure __s : Id _).run := by
      apply forIn_array_inv (P := P) (fun _ h => by simp at h)
      intro j hj out hout
      cases hnd : c.table.nodes.getD j .top with
      | lit cls pos =>
        cases pos with
        | false => simp only [Id.run_pure]; exact hout
        | true =>
          by_cases hsig : signature.contains cls = true
          · simp only [hsig, ↓reduceIte, Id.run_pure]
            intro cls' hcls'
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hcls'
            rcases hcls' with h0 | rfl
            · exact hout cls' h0
            · have hjH := hfacts.labelList idx v hno j hj x hidxH
              have hjlt : j < c.table.nodes.size := Classical.byContradiction fun hge => by
                have : c.table.nodes.getD j .top = .top := by
                  simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hge]
                rw [this] at hnd; cases hnd
              have hnode : c.table.nodes[j]? = some (.lit cls' true) := by
                have h1 := Array.getElem?_eq_getElem hjlt
                have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by
                  simp [Array.getD_eq_getD_getElem?, h1]
                exact h1.trans (congrArg some (h2.symm.trans hnd))
              rw [c.concept_of_node_lit hnode] at hjH
              exact hjH
          · dsimp only; rw [ite_eq_right hsig]; simp only [Id.run_pure]; exact hout
      | _ => simp only [Id.run_pure]; exact hout
    exact hall b hsub

/-- End-to-end soundness and completeness for non-critical classes in any certified `Result`. -/
theorem certified_noncritical_subsumers_iff (c : CoreTBox p) (res : Result)
    (signature : Std.HashSet IRI) {a b : IRI} {idx v : Nat}
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound c res.state i)
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c res.state res.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : res.state.nodeOf[idx]? = some v)
    (hact : ActiveNode res.state res.critical v)
    (hcoreB_cls : isCoreClassIRI b = true)
    (hsigB : b ∈ signature) :
    b ∈ (subsumers c res signature idx).toList ↔
      ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x := by
  constructor
  · intro hsub i hm x hx
    exact satFacts_subsumers_sound c i res signature (hfacts i hm) hlook hsub x hx
  · intro hent
    have hcore := certifyCoreProblem_sound c hcoreB
    have hcl := certifySatClosedStrict_sound c hcore hcert
    obtain ⟨_, _, hcomp⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
    have hrep : res.state.rep.getD v 0 = idx :=
      (hcl.nodeOfWf idx v hno).2
    have hconc : c.concept (res.state.rep.getD v 0) = .lit a true := by
      rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
    obtain ⟨j, hj, hcj⟩ := hcomp b hcoreB_cls fun i hm x hx =>
      hent i hm x (by rw [hconc] at hx; exact hx)
    exact subsumers_mem_of_label c hcl hno hact hj hcj hsigB

/-- Every IRI returned by `subsumers` belongs to `signature`. -/
theorem subsumers_mem_signature (c : CoreTBox p) (res : Result)
    (signature : Std.HashSet IRI) (idx : Nat) {b : IRI}
    (hb : b ∈ (subsumers c res signature idx).toList) : b ∈ signature := by
  unfold subsumers at hb
  cases hno : res.state.nodeOf[idx]? with
  | none => rw [hno] at hb; simp at hb
  | some v =>
    rw [hno] at hb; dsimp only at hb
    let P (out : Array IRI) : Prop := ∀ x ∈ out.toList, x ∈ signature
    have hall : P (do
        let __s ← forIn (res.state.labelList.getD v #[]) #[] fun j __s =>
          match c.table.nodes.getD j .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)
        pure __s : Id _).run := by
      apply forIn_array_inv (P := P) (fun _ h => by simp at h)
      intro j _ out hout
      cases c.table.nodes.getD j .top with
      | lit cls pos =>
        cases pos with
        | false => simp only [Id.run_pure]; exact hout
        | true =>
          by_cases hsig : signature.contains cls = true
          · simp only [hsig, ↓reduceIte, Id.run_pure]
            intro x hx
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with h0 | rfl
            · exact hout x h0
            · exact Std.HashSet.contains_iff_mem.mp hsig
          · dsimp only; rw [ite_eq_right hsig]; simp only [Id.run_pure]; exact hout
      | _ => simp only [Id.run_pure]; exact hout
    exact hall b hb

/-- Soundness for clashed named classes given certified saturation facts `SatCheck.SatFactsSound`. -/
theorem satFacts_clashed_unsat (c : CoreTBox p) (i : Interpretation datatypeMap)
    (st : State) (hfacts : SatCheck.SatFactsSound c st i)
    {a : IRI} {idx v : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : st.nodeOf[idx]? = some v)
    (hvlt : v < st.rep.size)
    (hcl : st.clashed.getD v false = true) :
    ∀ x, ¬ i.classes a x := by
  intro x hx
  have hidxH : holds i x (c.concept idx) := by
    rw [c.concept_eq_of_getElem? (Table.lookup_spec hlook)]; exact hx
  exact hfacts.clashed idx v hno hvlt hcl x hidxH

/-- Certified satisfiability of a non-critical, non-clashed named class in any certified `Result`. -/
theorem certified_noncritical_sat (c : CoreTBox p) (res : Result)
    {a : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c res.state res.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : res.state.nodeOf[idx]? = some v)
    (hact : ActiveNode res.state res.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, hholds, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  have hrep : res.state.rep.getD v 0 = idx :=
    (hcl.nodeOfWf idx v hno).2
  rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)] at hholds
  exact ⟨_, hm, _, hholds⟩

/-- Certified ontology satisfiability from any active node in any certified `Result`. -/
theorem certified_sat_of_active (c : CoreTBox p) (res : Result) {v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c res.state res.critical = true)
    (hact : ActiveNode res.state res.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, _, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  exact ⟨_, hm⟩

end Sabrina.OWL2.SatGraph.Verification
