import Sabrina.Kernel.SaturationCompleteness.CertifyLabels

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-- Fast existential closure check: iterates over the source node's `labelList` via `existByRF`
    when it is smaller than `existByRole[r]`, avoiding O(|active| * |existByRole[r]|) scans on
    reflexive roles like `part_of`. -/
@[inline] private def checkExistSat (existByRole : Std.HashMap Nat (Array (Nat × Nat)))
    (existByRF : Std.HashMap (Nat × Nat) (Array Nat))
    (r : Nat) (srcLL : Array Nat) (srcLab dstLab : Std.HashSet Nat) : Bool :=
  let exR := existByRole.getD r #[]
  if exR.isEmpty then true
  else if srcLL.size < exR.size then
    srcLL.all fun f => (existByRF.getD (r, f) #[]).all dstLab.contains
  else
    exR.all fun fk => !srcLab.contains fk.1 || dstLab.contains fk.2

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

/-- Sub-checker 7: all 6 TBox antecedent closure fields of `SatClosed` in O(|active| + |posSet| + |tbox|). -/
private def certTBox (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (posSet affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable) : Bool :=
  let t := c.table
  let toldMap : Std.HashMap Nat (Array Nat) :=
    c.tbox.foldl (init := {}) fun m e => mapPush m e.1 e.2
  let toldMapOk := c.tbox.all fun e => (toldMap.getD e.1 #[]).contains e.2
  let (conjByL, disjByArg, existByRole, existByRF, chainExistTriples) :=
    posSet.fold (init := (({} : Std.HashMap Nat (Array (Nat × Nat))),
        ({} : Std.HashMap Nat (Array Nat)), ({} : Std.HashMap Nat (Array (Nat × Nat))),
        ({} : Std.HashMap (Nat × Nat) (Array Nat)), (#[] : Array (Nat × Nat × Nat))))
      fun (cM, dM, eM, eRF, chE) k =>
        if k < t.nodes.size then
          match t.nodes.getD k .top with
          | .conj l r => (mapPush cM l (r, k), dM, eM, eRF, chE)
          | .disj l r => (cM, mapPush (mapPush dM l k) r k, eM, eRF, chE)
          | .some r f | .min 1 r f =>
            (cM, dM, mapPush eM r (f, k), mapPush eRF (r, f) k, if affSet.contains r then chE.push (k, r, f) else chE)
          | _ => (cM, dM, eM, eRF, chE)
        else (cM, dM, eM, eRF, chE)
  let conjSet := mapArrSet conjByL
  let disjSet := mapArrSet disjByArg
  let existSet := mapArrSet existByRole
  let chExistSet := arrayContainsSetC chainExistTriples
  let posMapsOk := allHashSet posSet fun k =>
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjSet.contains (l, (r, k))
      | .disj l r => disjSet.contains (l, k) && disjSet.contains (r, k)
      | .some r f | .min 1 r f =>
        existSet.contains (r, (f, k)) && (existByRF.getD (r, f) #[]).contains k &&
        (!affSet.contains r || chExistSet.contains (k, r, f))
      | .atom (.nom _ true) =>
        match st.nodeOf[k]? with | some r => isActive st crit r | none => false
      | _ => true
    else true
  let selfByRole : Std.HashMap Nat (Array Nat) := Id.run do
    let mut m : Std.HashMap Nat (Array Nat) := {}
    for k in [0:t.nodes.size] do
      if let .atom (.self r true) := t.nodes.getD k .top then
        if let some ρ := t.lookupRole r then m := mapPush m ρ k
    return m
  let selfMapOk := allRange t.nodes.size fun k =>
    match t.nodes.getD k .top with
    | .atom (.self r true) =>
      match t.lookupRole r with | some ρ => (selfByRole.getD ρ #[]).contains k | none => true
    | _ => true
  let chainAutoOk := match auto? with
    | some auto => checkChainExistAuto ix st crit auto nomTbl chainExistTriples
    | none => true
  let nodesOk := parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      let lblRules := ll.all fun a =>
        (toldMap.getD a #[]).all lab.contains &&
        (conjByL.getD a #[]).all (fun rk => !lab.contains rk.1 || lab.contains rk.2) &&
        (disjByArg.getD a #[]).all lab.contains
      let loopRules := allHashSet loops fun ρ =>
        (selfByRole.getD ρ #[]).all lab.contains &&
        (ix.superRoles.getD ρ #[]).all fun r =>
          checkExistSat existByRole existByRF r ll lab lab
      let outRules := edges.all fun e =>
        let lw := st.labels.getD e.target {}
        let lwLL := st.labelList.getD e.target #[]
        (ix.superRoles.getD e.role #[]).all fun r =>
          checkExistSat existByRole existByRF r lwLL lw lab
      let innRules := inc.all fun p =>
        let lu := st.labels.getD p.2 {}
        let luAct := isActive st crit p.2
        let luLL := st.labelList.getD p.2 #[]
        (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).all fun r =>
          affSet.contains r ||
          if luAct then checkExistSat existByRole existByRF r luLL lu lab
          else (existByRole.getD r #[]).all fun fk => !lu.contains fk.1 || lab.contains fk.2
      let chainRules := match auto? with
        | some _ => true
        | none =>
          (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
          chainExistTriples.all fun krf => lab.contains krf.1
      lblRules && loopRules && outRules && innRules && chainRules
  toldMapOk && posMapsOk && selfMapOk && chainAutoOk && nodesOk

private theorem certTBox_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {posSet affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    (hpos : checkPosSetClosed c posSet = true)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    (h : certTBox c c.index st crit posSet affSet auto? nomTbl = true) :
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
         ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f) ∨
       (AffectedRole p (c.role r) ∧
         (st.out.getD v #[] ≠ #[] ∨ st.inn.getD v #[] ≠ #[] ∨ ∃ ρ, ρ ∈ st.loops.getD v {}) ∧
         ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f)) →
      k ∈ st.labels.getD v {}) ∧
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
  generalize hmapsEq : posSet.fold (init := (({} : Std.HashMap Nat (Array (Nat × Nat))),
      ({} : Std.HashMap Nat (Array Nat)), ({} : Std.HashMap Nat (Array (Nat × Nat))),
      ({} : Std.HashMap (Nat × Nat) (Array Nat)), (#[] : Array (Nat × Nat × Nat))))
    (fun (cM, dM, eM, eRF, chE) k =>
      if k < c.table.nodes.size then
        match c.table.nodes.getD k .top with
        | .conj l r => (mapPush cM l (r, k), dM, eM, eRF, chE)
        | .disj l r => (cM, mapPush (mapPush dM l k) r k, eM, eRF, chE)
        | .some r f | .min 1 r f =>
          (cM, dM, mapPush eM r (f, k), mapPush eRF (r, f) k, if affSet.contains r then chE.push (k, r, f) else chE)
        | _ => (cM, dM, eM, eRF, chE)
      else (cM, dM, eM, eRF, chE)) = maps at hposOk hchainAutoOk hnodes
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
    have hpm' : ((mapArrSet maps.2.2.1).contains (r, (f, k)) = true ∧
        (maps.2.2.2.1.getD (r, f) #[]).contains k = true) ∧
        (!affSet.contains r || (arrayContainsSetC maps.2.2.2.2).contains (k, r, f)) = true := by
      rcases hnd with hnd | hnd <;> (simp only [hklt, ↓reduceIte, hnd, Bool.and_eq_true] at hpm; exact hpm)
    have hfkMem := mapArrSet_sound hpm'.1.1
    have hfkRFMem := mem_of_contains_array hpm'.1.2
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
        (¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f) →
        k ∈ st.labels.getD v {} := by
      intro hrAff hinc hnoAuto
      have hkCh := hpm'.2
      rw [hrAff] at hkCh; simp only [Bool.not_true, Bool.false_or] at hkCh
      have hkrfMem := mem_of_arrayContainsSetC hkCh
      cases hautoEq : auto? with
      | some auto =>
        rw [hautoEq] at hchainAutoOk; dsimp only at hchainAutoOk
        exact Classical.byContradiction fun hkNot =>
          hnoAuto ⟨auto, hauto auto hautoEq,
            checkChainExistAuto_sound c (hauto auto hautoEq) (hnomTbl auto hautoEq) hll hcoo
              hchainAutoOk hv hrlt hkrfMem hkNot⟩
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
      exact checkExistSat_sound (hll v hv) hfkMem hfkRFMem h2 hf
    · have h1 := array_all_sound (hvOk v hv).1.1.2 e he
      have h2 := array_all_sound h1 r hsup
      exact checkExistSat_sound (hll e.target (hactOut v hv e he)) hfkMem hfkRFMem h2 hf
    · cases hrAff : affSet.contains r with
      | false =>
        have h1 := array_all_sound (array_all_sound (hvOk v hv).1.2 (ρ, u) hin) r hsup
        rw [hrAff, Bool.false_or] at h1
        cases huAct : isActive st crit u with
        | true =>
          rw [huAct, ite_eq_left rfl] at h1
          exact checkExistSat_sound (hll u (isActive_iff.mp huAct)) hfkMem hfkRFMem h1 hf
        | false =>
          rw [huAct, ite_eq_right (by decide)] at h1
          have h2 := array_all_sound h1 (f, k) hfkMem
          rw [Std.HashSet.contains_iff_mem.mpr hf] at h2
          simp only [Bool.not_true, Bool.false_or] at h2
          exact Std.HashSet.contains_iff_mem.mp h2
      | true =>
        exact hchainClose hrAff (.inr (.inl fun hemp => by rw [hemp] at hin; simp at hin)) hnoAuto
    · have hrAff : affSet.contains r = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hrlt haffR)
      exact hchainClose hrAff hinc hnoAuto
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

/-- Sub-checker 8: ABox consistency & assertion closure (`aboxLabels`, `aboxDiffInds`, `aboxNegObj`). -/
private def certABox (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) : Bool :=
  let t := c.table
  let labelsOk := (aboxSeeds p).labels.all fun ac =>
    match t.lookup (.nom ac.1 true), t.lookup ac.2 with
    | some j, some l =>
      match st.nodeOf[j]? with
      | some v => isActive st crit v && (st.labels.getD v {}).contains l
      | none => false
    | _, _ => false
  let diffOk := p.diffInds.all fun ab =>
    match t.lookup (.nom ab.1 true), t.lookup (.nom ab.2 true) with
    | some ja, some jb =>
      match st.nodeOf[ja]?, st.nodeOf[jb]? with
      | some va, some vb =>
        isActive st crit va && isActive st crit vb && !(st.labels.getD va {}).contains jb
      | _, _ => false
    | _, _ => false
  let negObjOk := p.negObjAssertions.isEmpty ||
    (p.chains.isEmpty && p.negObjAssertions.all fun rab =>
      match t.lookup (.nom rab.2.1 true), t.lookup (.nom rab.2.2 true), t.lookupRole (rab.1, false) with
      | some ja, some jb, some ρ =>
        match st.nodeOf[ja]?, st.nodeOf[jb]? with
        | some va, some vb =>
          let invρ := ix.inverse.getD ρ ρ
          isActive st crit va && isActive st crit vb &&
          allHashMap st.nodeOf fun _ u =>
            if !isActive st crit u then true
            else
              let lu := st.labels.getD u {}
              let edges := st.out.getD u #[]
              (!lu.contains ja ||
                (!((st.loops.getD u {}).contains ρ && lu.contains jb) &&
                 edges.all fun e =>
                   !((ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains jb))) &&
              (!lu.contains jb ||
                edges.all fun e =>
                  !((ix.superRoles.getD e.role #[]).contains invρ && (st.labels.getD e.target {}).contains ja))
        | _, _ => false
      | _, _, _ => false)
  labelsOk && diffOk && negObjOk

private theorem certABox_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (h : certABox c c.index st crit = true) :
    (∀ ac ∈ (aboxSeeds p).labels,
      ∃ j v l, c.table.lookup (.nom ac.1 true) = some j ∧ st.nodeOf[j]? = some v ∧
        ActiveNode st crit v ∧ c.table.lookup ac.2 = some l ∧ l ∈ st.labels.getD v {}) ∧
    (∀ ab ∈ p.diffInds,
      ∃ ja va jb vb,
        c.table.lookup (.nom ab.1 true) = some ja ∧ st.nodeOf[ja]? = some va ∧ ActiveNode st crit va ∧
        c.table.lookup (.nom ab.2 true) = some jb ∧ st.nodeOf[jb]? = some vb ∧ ActiveNode st crit vb ∧
        jb ∉ st.labels.getD va {}) ∧
    (∀ rab ∈ p.negObjAssertions,
      p.chains = [] ∧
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
    rcases Bool.or_eq_true_iff.mp hneg with hemp | hrest
    · rw [List.isEmpty_iff.mp hemp] at hrab; simp at hrab
    · obtain ⟨hch, hall⟩ := Bool.and_eq_true_iff.mp hrest
      refine ⟨List.isEmpty_iff.mp hch, ?_⟩
      have h1 := List.all_eq_true.mp hall rab hrab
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

/-- Check whether a conjunction antecedent `k` is refuted at `st.labels[v]` (either by an absent
    positive sub-conjunct or by a sub-conjunct whose dual is present in `st.labels[v]`). -/
private def conjRefutedBool (c : CoreTBox p) (st : State) (v : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) &&
       !isUnsupportedAntecedent c.table (k + 1) k &&
       !(st.labels.getD v {}).contains k then true
    else if (match c.table.lookup (c.concept k).dual with
        | some nk => (st.labels.getD v {}).contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedBool c st v fuel l || conjRefutedBool c st v fuel r
      | _ => false
    else false

private theorem conjRefutedBool_sound (c : CoreTBox p) {st : State} {v fuel k : Nat}
    (h : conjRefutedBool c st v fuel k = true) : ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjRefutedBool at h
    by_cases h1 : (decide (k < c.table.concepts.size) &&
        !isUnsupportedAntecedent c.table (k + 1) k &&
        !(st.labels.getD v {}).contains k) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact .posAbsent h1.1.1 h1.1.2 (fun hm => by rw [Std.HashSet.contains_iff_mem.mpr hm] at h1; cases h1.2)
    · rw [ite_eq_right h1] at h
      by_cases hdual : (match c.table.lookup (c.concept k).dual with
          | some nk => (st.labels.getD v {}).contains nk
          | none => false) = true
      · cases hlk : c.table.lookup (c.concept k).dual with
        | none => rw [hlk] at hdual; cases hdual
        | some nk =>
          rw [hlk] at hdual
          have hsp := Table.lookup_spec hlk
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hdual)
      · rw [ite_eq_right hdual] at h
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

/-- `conjRefutedBool` with per-concept unsupported flags and dual ids precomputed. -/
private def conjRefutedBoolFast (c : CoreTBox p) (unsupArr : Array Bool)
    (dualArr : Array (Option Nat)) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) && !unsupArr.getD k true && !lab.contains k then true
    else if (match dualArr.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedBoolFast c unsupArr dualArr lab fuel l ||
          conjRefutedBoolFast c unsupArr dualArr lab fuel r
      | _ => false
    else false

private def mkUnsupArr (c : CoreTBox p) : Array Bool :=
  Array.ofFn (n := c.table.concepts.size) fun i => isUnsupportedAntecedent c.table (i.1 + 1) i.1

private def mkDualArr (c : CoreTBox p) : Array (Option Nat) :=
  Array.ofFn (n := c.table.concepts.size) fun i => c.table.lookup (c.concept i.1).dual

private theorem mkUnsupArr_getD (c : CoreTBox p) {k : Nat} (hk : k < c.table.concepts.size) :
    (mkUnsupArr c).getD k true = isUnsupportedAntecedent c.table (k + 1) k := by
  simp [mkUnsupArr, Array.getD_eq_getD_getElem?, hk]

private theorem mkDualArr_getD (c : CoreTBox p) {k nk : Nat}
    (h : (mkDualArr c).getD k none = some nk) :
    c.table.lookup (c.concept k).dual = some nk := by
  unfold mkDualArr at h
  by_cases hk : k < c.table.concepts.size
  · simpa [Array.getD_eq_getD_getElem?, hk] using h
  · simp [Array.getD_eq_getD_getElem?, hk] at h

private theorem conjRefutedBoolFast_sound (c : CoreTBox p) {st : State} {v fuel k : Nat}
    (h : conjRefutedBoolFast c (mkUnsupArr c) (mkDualArr c) (st.labels.getD v {}) fuel k = true) :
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
      by_cases hdual : (match (mkDualArr c).getD k none with
          | some nk => (st.labels.getD v {}).contains nk
          | none => false) = true
      · cases hlk : (mkDualArr c).getD k none with
        | none => rw [hlk] at hdual; cases hdual
        | some nk =>
          rw [hlk] at hdual
          have hsp := Table.lookup_spec (mkDualArr_getD c hlk)
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hdual)
      · rw [ite_eq_right hdual] at h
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

/-- A supported positive conjunct of `k` (descending through conjunctions): wherever it is
    missing, `k` is refuted. -/
private def conjKey (c : CoreTBox p) (ua : Array Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) && !ua.getD k true then some k
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r =>
        match conjKey c ua fuel l with
        | some key => some key
        | none => conjKey c ua fuel r
      | _ => none
    else none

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

/-- Sub-checker 7b: `tboxAnteHandled` (non-positive TBox antecedents are either satisfied
    by their RHS or refuted by a missing positive conjunct on every active node). Antecedents are
    bucketed by their `conjKey`; a node only examines the buckets of its own labels (any other
    keyed antecedent misses its key there) plus the keyless antecedents. -/
private def certTBoxAnte (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let t := c.table
  let unsup : Array (Nat × Nat) :=
    c.tbox.filter fun e => isUnsupportedAntecedent t (t.nodes.size + 1) e.1
  if unsup.isEmpty then true
  else
    let ua := mkUnsupArr c
    let da := mkDualArr c
    let keyOf : Array (Option Nat) := unsup.map fun e => conjKey c ua (t.nodes.size + 1) e.1
    let byKey : Std.HashMap Nat (Array Nat) :=
      (Array.range keyOf.size).foldl (fun m i => match keyOf[i]! with
        | some k => m.alter k fun o => some ((o.getD #[]).push i)
        | none => m) {}
    let noKey : Array Nat := (Array.range keyOf.size).filter fun i => keyOf[i]! == none
    let indexOk := allRange keyOf.size fun i =>
      match keyOf[i]? with
      | some (some k) => (byKey.getD k #[]).contains i
      | some none => noKey.contains i
      | none => true
    indexOk &&
    parAllRangeC st.rep.size fun v =>
      if !isActive st crit v then true
      else
        let lab := st.labels.getD v {}
        let entryOk := fun (i : Nat) =>
          match unsup[i]? with
          | none => true
          | some e => lab.contains e.2 || conjRefutedBoolFast c ua da lab (t.nodes.size + 1) e.1
        noKey.all entryOk &&
        (st.labelList.getD v #[]).all fun k => (byKey.getD k #[]).all entryOk

private theorem certTBoxAnte_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (h : certTBoxAnte c st crit = true) :
    ∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList,
      isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 = false ∨
      e.2 ∈ st.labels.getD v {} ∨
      ConjRefuted c st v e.1 := by
  intro v hv e he
  cases hu : isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 with
  | false => exact .inl rfl
  | true =>
    refine .inr ?_
    unfold certTBoxAnte at h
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
      · exact .inr (conjRefutedBoolFast_sound c hc)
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
        · exact .inr (conjRefutedBoolFast_sound c hc)
      · exact .inr (conjKey_refuted c hck hkl)

private def certRoleAutoOpt (c : CoreTBox p) (ix : CoreTBox.Index) : Option RoleAuto :=
  if p.chains.isEmpty then none
  else
    match RoleAuto.build c ix with
    | some auto => if certifyRoleAuto c auto then some auto else none
    | none => none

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

private def parAnd5 (large : Bool) (f1 f2 f3 f4 f5 : Unit → Bool) : Bool :=
  if !large then f1 () && f2 () && f3 () && f4 () && f5 ()
  else
    let t1 := Task.spawn f1
    let t2 := Task.spawn f2
    let t3 := Task.spawn f3
    let t4 := Task.spawn f4
    let t5 := Task.spawn f5
    t1.get && t2.get && t3.get && t4.get && t5.get

private theorem parAnd5_eq (large : Bool) (f1 f2 f3 f4 f5 : Unit → Bool) :
    parAnd5 large f1 f2 f3 f4 f5 = (f1 () && f2 () && f3 () && f4 () && f5 ()) := by
  unfold parAnd5
  cases large <;> simp [Task.spawn]

/-- Executable O(|active graph|) verifier for `SatClosed c st crit` reusing precomputed
    `posSet`, `affSet`, `auto?`, `nomTbl`, and an externally verified `visByPair` (skipping the
    duplicate `certLabelsChainMaxVisOk` pass). -/
def certifySatClosedWithVis (c : CoreTBox p) (st : State) (crit : Array Bool)
    (posSet : Std.HashSet Nat) (affSet : Std.HashSet Nat)
    (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) : Bool :=
  let ix := c.index
  parAnd5 (decide (st.rep.size ≥ 2048))
    (fun () =>
      certSizesAndNodes c st crit &&
      certEdges c st crit)
    (fun () =>
      certLoopsAndChars c ix st crit affSet &&
      certLabelsBasic c ix st crit affSet)
    (fun () =>
      certLabelsChainMaxNodes c ix st crit affSet auto? nomTbl visByPair)
    (fun () =>
      certNominals c ix st crit &&
      certData c st crit posSet)
    (fun () =>
      certTBox c ix st crit posSet affSet auto? nomTbl &&
      certTBoxAnte c st crit &&
      certABox c ix st crit)

/-- Executable O(|active graph|) verifier for `SatClosed c st crit` reusing precomputed
    `posSet`, `affSet`, `auto?`, `nomTbl`, and optional `visByPair?` (verified by the caller).
    On large graphs (`st.rep.size ≥ 2048`), independent closure checks run concurrently via
    `Task.spawn` (kernel-definitionally equal to the sequential conjunction). -/
def certifySatClosedWith (c : CoreTBox p) (st : State) (crit : Array Bool)
    (posSet : Std.HashSet Nat) (affSet : Std.HashSet Nat)
    (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair? : Option (Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) := none) : Bool :=
  let ix := c.index
  parAnd5 (decide (st.rep.size ≥ 2048))
    (fun () =>
      certSizesAndNodes c st crit &&
      certEdges c st crit)
    (fun () =>
      certLoopsAndChars c ix st crit affSet &&
      certLabelsBasic c ix st crit affSet)
    (fun () =>
      certLabelsChainMax c ix st crit affSet auto? nomTbl visByPair?)
    (fun () =>
      certNominals c ix st crit &&
      certData c st crit posSet)
    (fun () =>
      certTBox c ix st crit posSet affSet auto? nomTbl &&
      certTBoxAnte c st crit &&
      certABox c ix st crit)

/-- Executable O(|active graph|) verifier for `SatClosed c st crit`.
    On large graphs (`st.rep.size ≥ 2048`), independent closure checks run concurrently via
    `Task.spawn` (kernel-definitionally equal to the sequential conjunction). -/
def certifySatClosed (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let ix := c.index
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl : NomCanonTable :=
    match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  let nomTblOk :=
    match auto? with
    | some _ => checkNomCanonTable c st crit nomTbl
    | none => true
  checkPosSetClosed c posSet &&
  checkAffSetClosed c ix affSet &&
  nomTblOk &&
  certifySatClosedWith c st crit posSet affSet auto? nomTbl none

/-- Diagnostic only (no proof uses it): the individual checks of `certifySatClosed`, by name. -/
def certifySatClosedParts (c : CoreTBox p) (st : State) (crit : Array Bool) : List (String × Bool) :=
  let ix := c.index
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl : NomCanonTable :=
    match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  [("posSet", checkPosSetClosed c posSet), ("affSet", checkAffSetClosed c ix affSet),
   ("sizesAndNodes", certSizesAndNodes c st crit), ("edges", certEdges c st crit),
   ("loopsAndChars", certLoopsAndChars c ix st crit affSet),
   ("labelsBasic", certLabelsBasic c ix st crit affSet),
   ("nomTbl", match auto? with | some _ => checkNomCanonTable c st crit nomTbl | none => true),
   ("labelsChainMax", certLabelsChainMax c ix st crit affSet auto? nomTbl),
   ("nominals", certNominals c ix st crit), ("data", certData c st crit posSet),
   ("tbox", certTBox c ix st crit posSet affSet auto? nomTbl),
   ("tboxAnte", certTBoxAnte c st crit), ("abox", certABox c ix st crit)]

/-- Diagnostic only (no proof uses it): report why `certLabelsChainMax` fails. -/
def certLabelsChainMaxFailures (c : CoreTBox p) (st : State) (crit : Array Bool)
    (limit : Nat := 10) : Array (Nat × String) := Id.run do
  let ix := c.index
  let t := c.table
  let n := st.rep.size
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl := match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  let visByPair := match auto? with
    | some auto => buildChainAllVis c ix st crit affSet auto nomTbl
    | none => {}
  let mut out : Array (Nat × String) := #[]
  if let some auto := auto? then
    for (pg, vis) in visByPair do
      if out.size ≥ limit then break
      let g := pg.2
      for (u, q) in vis do
        if out.size ≥ limit then break
        if auto.nullable.getD q false && !(st.labels.getD u {}).contains g then
          out := out.push (u, s!"visOk nullable g={g} q={q} rho={pg.1}")
  let tightList : Array (Array (Nat × Nat)) := Id.run do
    let mut res : Array (Array (Nat × Nat)) := Array.replicate n #[]
    for w in [0:n] do
      if isActive st crit w then
        let mut ts : Array (Nat × Nat) := #[]
        for j in st.labelList.getD w #[] do
          if let .max m s d := t.nodes.getD j .top then
            if mergeCandidates c ix st w s d == m then
              ts := ts.push (s, d)
        if !ts.isEmpty then res := res.set! w ts
    return res
  let decidedAt (w d : Nat) : Bool :=
    let lw := st.labels.getD w {}
    lw.contains d || match t.lookup (c.concept d).dual with
      | some nd => lw.contains nd
      | none => false
  for v in [0:n] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    let edges := st.out.getD v #[]
    let loops := st.loops.getD v {}
    for j in st.labelList.getD v #[] do
      if out.size ≥ limit then break
      match t.nodes.getD j .top with
      | .all ρ' g =>
        if affSet.contains ρ' && !(edges.isEmpty && (st.inn.getD v #[]).isEmpty && loops.isEmpty) then
          if let some auto := auto? then
            let cv := nomTbl.canonArr.getD v v
            let q0 := auto.init.getD ρ' 0
            if auto.nullable.getD q0 false && !(st.labels.getD cv {}).contains g then
              out := out.push (v, s!"chainAll nullable cv={cv} rho={ρ'} g={g}")
      | .max m s d =>
        if affSet.contains s then
          out := out.push (v, s!"max affected s={s}")
        else if mergeCandidates c ix st v s d > m then
          out := out.push (v, s!"max bound mc={mergeCandidates c ix st v s d} > m={m} s={s} d={d}")
        else if loops.contains s && !decidedAt v d then
          out := out.push (v, s!"max loop undecided s={s} d={d}")
        else if edges.any (fun e => (ix.superRoles.getD e.role #[]).contains s && !decidedAt e.target d) then
          out := out.push (v, s!"max edge undecided s={s} d={d}")
      | _ => pure ()
    for e in edges do
      if out.size ≥ limit then break
      if !hasPosNomArr c st e.target then
        for (s, d) in tightList.getD e.target #[] do
          if (ix.superRoles.getD e.role #[]).contains (ix.inverse.getD s s) then
            let ok := !lab.contains d && match t.lookup (c.concept d).dual with
              | some nd => lab.contains nd
              | none => false
            if !ok then
              out := out.push (v, s!"tightParent e.role={e.role} target={e.target} s={s} d={d}")
  return out

/-- Diagnostic only (no proof uses it): mirrors `certTBox` and lists failures as
    `(node, label, rule)`; node `0` with a global rule name reports a failed global check. -/
def certTBoxFailures (c : CoreTBox p) (st : State) (crit : Array Bool) (limit : Nat := 20) :
    Array (Nat × Nat × String) := Id.run do
  let ix := c.index
  let t := c.table
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let toldMap : Std.HashMap Nat (Array Nat) :=
    c.tbox.foldl (init := {}) fun m e => mapPush m e.1 e.2
  let mut conjByL : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut disjByArg : Std.HashMap Nat (Array Nat) := {}
  let mut existByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut chainK : Array Nat := #[]
  let mut out : Array (Nat × Nat × String) := #[]
  for k in posSet.toArray do
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjByL := mapPush conjByL l (r, k)
      | .disj l r => disjByArg := mapPush (mapPush disjByArg l k) r k
      | .some r f | .min 1 r f =>
        existByRole := mapPush existByRole r (f, k)
        if affSet.contains r then chainK := chainK.push k
      | .atom (.nom _ true) =>
        let ok := match st.nodeOf[k]? with | some r => isActive st crit r | none => false
        if !ok then out := out.push (0, k, "posNom_inactive")
      | _ => pure ()
  if let some auto := auto? then
    let nomTbl := buildNomCanonTable c st crit
    let triples := chainK.filterMap fun k => match t.nodes.getD k .top with
      | .some r f | .min 1 r f => some (k, r, f) | _ => none
    if !checkChainExistAuto ix st crit auto nomTbl triples then out := out.push (0, 0, "chainAuto")
  for v in [0:st.rep.size] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    for a in st.labelList.getD v #[] do
      for b in toldMap.getD a #[] do
        if !lab.contains b then out := out.push (v, b, s!"told from {a}")
      for (r, k) in conjByL.getD a #[] do
        if lab.contains r && !lab.contains k then out := out.push (v, k, s!"conj {a} {r}")
      for k in disjByArg.getD a #[] do
        if !lab.contains k then out := out.push (v, k, s!"disj from {a}")
    for e in st.out.getD v #[] do
      let lw := st.labels.getD e.target {}
      for r in ix.superRoles.getD e.role #[] do
        for (f, k) in existByRole.getD r #[] do
          if lw.contains f && !lab.contains k then
            out := out.push (v, k, s!"out exist via edge role {e.role} to {e.target} filler {f}")
    for (ρ, u) in st.inn.getD v #[] do
      let lu := st.labels.getD u {}
      for r in ix.superRoles.getD (ix.inverse.getD ρ ρ) #[] do
        if affSet.contains r then continue
        for (f, k) in existByRole.getD r #[] do
          if lu.contains f && !lab.contains k then
            out := out.push (v, k, s!"inn exist via pred {u} role {ρ} filler {f}")
    for ρ in (st.loops.getD v {}).toArray do
      for r in ix.superRoles.getD ρ #[] do
        for (f, k) in existByRole.getD r #[] do
          if lab.contains f && !lab.contains k then out := out.push (v, k, s!"loop role {ρ}")
  return out.extract 0 limit

/-- Soundness of `certifySatClosedWithVis` given verified `posSet`, `affSet`, `auto?`, `nomTbl`,
    and `ChainAllVisSound`. -/
theorem certifySatClosedWithVis_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    {posSet affSet : Std.HashSet Nat} {auto? : Option RoleAuto} {nomTbl : NomCanonTable}
    {visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    (hpos : checkPosSetClosed c posSet = true)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hvisSound : ∀ a, auto? = some a → ChainAllVisSound c st crit a visByPair)
    (h : certifySatClosedWithVis c st crit posSet affSet auto? nomTbl visByPair = true) :
    SatClosed c st crit := by
  unfold certifySatClosedWithVis at h
  dsimp only at h
  rw [parAnd5_eq] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hsn, hed⟩, ⟨hlc, hlb1⟩⟩, hlb2⟩, ⟨hnm, hdt⟩⟩, ⟨⟨htb, hta⟩, hab⟩⟩
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hnoWf, hlabB, hrepL, htopL, hllIff⟩ :=
    certSizesAndNodes_sound c hsn
  obtain ⟨houtWf, hgrpEq, hactOut⟩ := certEdges_sound c hed
  obtain ⟨hlWf, hlUp, hlInv, hlRef, hlIrr, hlAsy, hlDisj, heAsy, heDisj, hgChr, hnChr, hnsChr⟩ :=
    certLoopsAndChars_sound c hcore haff hllIff houtWf hactOut hlc
  obtain ⟨hnoBot, hnoComp, hconj, hdisj, hsome, hmin, hallL, hallO, hallI,
    hselfP, hselfN, hatomV⟩ :=
    certLabelsBasic_sound c hcore haff hlabB hllIff hactOut hlb1
  obtain ⟨hallCh, hmaxNA, hmaxB, hmaxLD, hmaxOD, hmaxTP⟩ :=
    certLabelsChainMaxNodes_sound c hcore haff hauto hnomTbl hvisSound hlabB hllIff hactOut hlb2
  obtain ⟨hcoo, hcole, hnegN, hcnt1⟩ := certNominals_sound c hllIff hactOut hnm
  obtain ⟨hdCSP, hdAnte⟩ := certData_sound c hpos hdt
  obtain ⟨htTold, htConj, htDisj, htExist, htSelf, htNom⟩ :=
    certTBox_sound c hcore hpos haff hauto hnomTbl hllIff hactOut hcoo htb
  have htAnte := certTBoxAnte_sound c hllIff hta
  obtain ⟨haLbl, haDiff, haNegObj⟩ := certABox_sound c hab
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
  rcases h with ⟨⟨⟨⟨⟨hsn, hed⟩, ⟨hlc, hlb1⟩⟩, hlb2⟩, ⟨hnm, hdt⟩⟩, ⟨⟨htb, hta⟩, hab⟩⟩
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
    certTBox_sound c hcore hpos haff hauto hnomTbl hllIff hactOut hcoo htb
  have htAnte := certTBoxAnte_sound c hllIff hta
  obtain ⟨haLbl, haDiff, haNegObj⟩ := certABox_sound c hab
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
  }

/-- Soundness of the O(|active graph|) closure certifier: whenever `certifySatClosed` returns
    `true` on a core problem, all closure conditions of `SatClosed` hold. -/
theorem certifySatClosed_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosed c st crit = true) : SatClosed c st crit := by
  unfold certifySatClosed at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hpos, haff⟩, hntbl⟩, hcoreW⟩ := h
  have hauto : ∀ a, certRoleAutoOpt c c.index = some a → RoleAutoCert c a :=
    fun _ ha => certRoleAutoOpt_sound c ha
  have hnomTbl : ∀ a, certRoleAutoOpt c c.index = some a →
      checkNomCanonTable c st crit
        (match certRoleAutoOpt c c.index with
          | some _ => buildNomCanonTable c st crit
          | none => { canonArr := #[], members := #[] }) = true := by
    intro a ha; rw [ha] at hntbl ⊢; exact hntbl
  exact certifySatClosedWith_sound c hcore hpos haff hauto hnomTbl hcoreW

/-- Every active node of a certified graph that passes `rootOkB` can serve as the root of the
    unravelling (the certifier also accepts predecessor witnessing, which a root cannot use). -/
theorem certifySatClosed_rootSomeOk (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosed c st crit = true) :
    ∀ v, ActiveNode st crit v → rootOkB c c.index st crit v = true → RootSomeOk c st crit v := by
  have hcl := certifySatClosed_sound c hcore h
  exact fun v hv hr => rootSomeOk_of_rootOkB hcl.labelListIff hcl.activeOut hv hr

/-- `certifySatClosed` plus the root condition at every active node: the certifier of the plain
    saturation paths, where any active node may be the root of the unravelling. -/
def certifySatClosedStrict (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  certifySatClosed c st crit &&
  let ix := c.index
  parAllRangeC st.rep.size fun v => !isActive st crit v || rootOkB c ix st crit v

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

private theorem statusWithPaths_state' (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (st : State) :
    (statusWithPaths c ix paths st).state = st := by
  unfold statusWithPaths
  dsimp only
  let P (r : Result) : Prop := r.state = st
  refine id_bind_const' (P := P) (fun _ => id_bind_const' (P := P) (fun _ =>
    id_bind_const' (P := P) (fun _ => id_bind_const' (P := P) (fun _ => ?_))))
  rfl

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

/-- Soundness for `runWithABox` subsumers (mirrors `run_subsumers_sound`). -/
theorem runWithABox_subsumers_sound (c : CoreTBox p) (i : Interpretation datatypeMap)
    (hm : p.Models i) (classes : List IRI) (signature : Std.HashSet IRI)
    {a b : IRI} {idx : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hsub : b ∈ (subsumers c (runWithABox c classes (aboxSeeds p)).2.1 signature idx).toList) :
    ∀ x, i.classes a x → i.classes b x := by
  intro x hx
  unfold runWithABox at hsub
  dsimp only at hsub
  let Pex (me : Bool × Array (Nat × Nat)) : Prop :=
    ∀ sl ∈ me.2.toList, ∀ y, holds i y (c.concept sl.1) → holds i y (c.concept sl.2)
  let Q (res : Array (IRI × Option Nat) × Result × ABoxStatus) : Prop :=
    b ∈ (subsumers c res.2.1 signature idx).toList → i.classes b x
  suffices hQ : Q (runWithABox c classes (aboxSeeds p)) from hQ hsub
  unfold runWithABox; dsimp only
  refine id_bind_inv Pex Q ?_ ?_
  · apply forIn_list_inv (P := Pex) (fun _ h => by simp at h)
    intro ac hac ⟨miss, ex⟩ hex
    cases h1 : c.table.lookup (.nom ac.1 true) with
    | none => simp only [Id.run_pure]; exact hex
    | some n =>
      cases h2 : c.table.lookup ac.2 with
      | none => simp only [Id.run_pure]; exact hex
      | some l =>
        simp only [Id.run_pure]
        intro sl hsl y hy
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
        rcases hsl with h0 | rfl
        · exact hex sl h0 y hy
        · rw [c.concept_eq_of_getElem? (Table.lookup_spec h1)] at hy
          rw [c.concept_eq_of_getElem? (Table.lookup_spec h2)]
          have hyEq : y = i.individuals ac.1 := hy
          rw [hyEq]
          exact aboxSeeds_labels_sound i hm hac
  · intro ⟨missing, extra⟩ hextra
    obtain ⟨spec⟩ := pathConsequences_sound c i hm
    have hsat := saturateWithPaths_sound c i hm spec
      (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
       (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
      extra hextra
    generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
        (Relevance.build c c.index)
        (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
         (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
        extra = st at hsat
    have hresOk : Q (classes.toArray.map (fun a => (a, c.table.lookup (.lit a true))),
        statusWithPaths c c.index (PathConsequences.build c c.index) st, {}) := by
      intro hsub'
      unfold subsumers at hsub'
      rw [statusWithPaths_state'] at hsub'
      cases hno : st.nodeOf[idx]? with
      | none => rw [hno] at hsub'; dsimp only at hsub'; simp [Id.run_pure] at hsub'
      | some v =>
        rw [hno] at hsub'; dsimp only at hsub'
        obtain ⟨sc, hs⟩ := hsat
        obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound idx v hno
        have hprem : nodePremise c i st.rep sc v x := by
          refine ⟨?_, by simp [hvsc]⟩
          rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
          exact hx
        let P (out : Array IRI) : Prop := ∀ cls ∈ out.toList, i.classes cls x
        have hall : P (do
            let __s ← forIn (st.labelList.getD v #[]) #[] fun j __s =>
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
                · have hjH := hs.labelListSound hvlt hj x hprem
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
        exact hall b hsub'
    refine id_bind_const' (P := Q) fun _ =>
      id_bind_const' (P := Q) fun _ => ?_
    by_cases hne : (!p.negObjAssertions.isEmpty) = true
    · rw [ite_eq_left hne]
      refine id_bind_const' (P := Q) fun _ => ?_
      split <;> exact hresOk
    · rw [ite_eq_right hne]
      split <;> exact hresOk

/-- Certified satisfiability of a non-critical, non-clashed named class in `run`. -/
theorem certified_run_noncritical_sat (c : CoreTBox p) (classes : List IRI)
    {a : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (run c classes).2.state (run c classes).2.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (run c classes).2.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (run c classes).2.state (run c classes).2.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, hholds, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  have hrep : (run c classes).2.state.rep.getD v 0 = idx := (hcl.nodeOfWf idx v hno).2
  rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)] at hholds
  exact ⟨_, hm, _, hholds⟩

/-- End-to-end soundness and completeness for non-critical classes in `run`:
    for a certified saturated graph, a core named class `b ∈ signature` is returned by
    `subsumers` for `a` iff `a ⊑ b` holds in every model of `p`. -/
theorem certified_run_noncritical_subsumers_iff (c : CoreTBox p) (classes : List IRI)
    (signature : Std.HashSet IRI) {a b : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (run c classes).2.state (run c classes).2.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (run c classes).2.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (run c classes).2.state (run c classes).2.critical v)
    (hcoreB_cls : isCoreClassIRI b = true)
    (hsigB : b ∈ signature) :
    b ∈ (subsumers c (run c classes).2 signature idx).toList ↔
      ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x := by
  constructor
  · intro hsub i hm x hx
    exact run_subsumers_sound c i hm classes signature hlook hsub x hx
  · intro hent
    have hcore := certifyCoreProblem_sound c hcoreB
    have hcl := certifySatClosedStrict_sound c hcore hcert
    obtain ⟨_, _, hcomp⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
    have hrep : (run c classes).2.state.rep.getD v 0 = idx := (hcl.nodeOfWf idx v hno).2
    have hconc : c.concept ((run c classes).2.state.rep.getD v 0) = .lit a true := by
      rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
    obtain ⟨j, hj, hcj⟩ := hcomp b hcoreB_cls fun i hm x hx =>
      hent i hm x (by rw [hconc] at hx; exact hx)
    exact subsumers_mem_of_label c hcl hno hact hj hcj hsigB

/-- End-to-end soundness and completeness for non-critical classes in `runWithABox`. -/
theorem certified_runWithABox_noncritical_subsumers_iff (c : CoreTBox p) (classes : List IRI)
    (signature : Std.HashSet IRI) {a b : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (runWithABox c classes (aboxSeeds p)).2.1.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical v)
    (hcoreB_cls : isCoreClassIRI b = true)
    (hsigB : b ∈ signature) :
    b ∈ (subsumers c (runWithABox c classes (aboxSeeds p)).2.1 signature idx).toList ↔
      ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x := by
  constructor
  · intro hsub i hm x hx
    exact runWithABox_subsumers_sound c i hm classes signature hlook hsub x hx
  · intro hent
    have hcore := certifyCoreProblem_sound c hcoreB
    have hcl := certifySatClosedStrict_sound c hcore hcert
    obtain ⟨_, _, hcomp⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
    have hrep : (runWithABox c classes (aboxSeeds p)).2.1.state.rep.getD v 0 = idx :=
      (hcl.nodeOfWf idx v hno).2
    have hconc : c.concept ((runWithABox c classes (aboxSeeds p)).2.1.state.rep.getD v 0) = .lit a true := by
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

/-- Soundness for clashed named classes in `runWithABox`. -/
theorem runWithABox_clashed_unsat (c : CoreTBox p) (i : Interpretation datatypeMap)
    (hm : p.Models i) (classes : List IRI) {a : IRI} {idx v : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (runWithABox c classes (aboxSeeds p)).2.1.state.nodeOf[idx]? = some v)
    (hcl : (runWithABox c classes (aboxSeeds p)).2.1.state.clashed.getD v false = true) :
    ∀ x, ¬ i.classes a x := by
  intro x hx
  let Pex (me : Bool × Array (Nat × Nat)) : Prop :=
    ∀ sl ∈ me.2.toList, ∀ y, holds i y (c.concept sl.1) → holds i y (c.concept sl.2)
  let Q (res : Array (IRI × Option Nat) × Result × ABoxStatus) : Prop :=
    res.2.1.state.nodeOf[idx]? = some v → res.2.1.state.clashed.getD v false = true → False
  suffices hQ : Q (runWithABox c classes (aboxSeeds p)) from hQ hno hcl
  unfold runWithABox; dsimp only
  refine id_bind_inv Pex Q ?_ ?_
  · apply forIn_list_inv (P := Pex) (fun _ h => by simp at h)
    intro ac hac ⟨miss, ex⟩ hex
    cases h1 : c.table.lookup (.nom ac.1 true) with
    | none => simp only [Id.run_pure]; exact hex
    | some n =>
      cases h2 : c.table.lookup ac.2 with
      | none => simp only [Id.run_pure]; exact hex
      | some l =>
        simp only [Id.run_pure]
        intro sl hsl y hy
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
        rcases hsl with h0 | rfl
        · exact hex sl h0 y hy
        · rw [c.concept_eq_of_getElem? (Table.lookup_spec h1)] at hy
          rw [c.concept_eq_of_getElem? (Table.lookup_spec h2)]
          have hyEq : y = i.individuals ac.1 := hy
          rw [hyEq]
          exact aboxSeeds_labels_sound i hm hac
  · intro ⟨missing, extra⟩ hextra
    obtain ⟨spec⟩ := pathConsequences_sound c i hm
    have hsat := saturateWithPaths_sound c i hm spec
      (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
       (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
      extra hextra
    generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
        (Relevance.build c c.index)
        (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
         (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
        extra = st at hsat
    have hresOk : Q (classes.toArray.map (fun a => (a, c.table.lookup (.lit a true))),
        statusWithPaths c c.index (PathConsequences.build c c.index) st, {}) := by
      intro hno' hcl'
      rw [statusWithPaths_state'] at hno' hcl'
      obtain ⟨sc, hs⟩ := hsat
      obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound idx v hno'
      have hprem : nodePremise c i st.rep sc v x := by
        refine ⟨?_, by simp [hvsc]⟩
        rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
        exact hx
      exact hs.clashedSound v hvlt hcl' x hprem
    refine id_bind_const' (P := Q) fun _ =>
      id_bind_const' (P := Q) fun _ => ?_
    by_cases hne : (!p.negObjAssertions.isEmpty) = true
    · rw [ite_eq_left hne]
      refine id_bind_const' (P := Q) fun _ => ?_
      split <;> exact hresOk
    · rw [ite_eq_right hne]
      split <;> exact hresOk

/-- Certified satisfiability of a non-critical, non-clashed named class in `runWithABox`. -/
theorem certified_runWithABox_noncritical_sat (c : CoreTBox p) (classes : List IRI)
    {a : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (runWithABox c classes (aboxSeeds p)).2.1.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, hholds, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  have hrep : (runWithABox c classes (aboxSeeds p)).2.1.state.rep.getD v 0 = idx :=
    (hcl.nodeOfWf idx v hno).2
  rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)] at hholds
  exact ⟨_, hm, _, hholds⟩

/-- Certified ontology satisfiability from any active node in `runWithABox`. -/
theorem certified_runWithABox_sat_of_active (c : CoreTBox p) (classes : List IRI) {v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical = true)
    (hact : ActiveNode (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, _, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  exact ⟨_, hm⟩


end Sabrina.OWL2.SatGraph.Verification
