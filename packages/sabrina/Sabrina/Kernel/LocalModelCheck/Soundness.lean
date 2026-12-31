import Sabrina.Kernel.LocalModelCheck.Checker
import Proofs.Calculi.Saturation.RoleAuto
import Proofs.Frontend.Preprocess.Interned
import Proofs.Kernel.LocalModelCheck.CertCtx
import Proofs.Kernel.LocalModelCheck.Checker
import Proofs.Kernel.LocalModelCheck.Graph
import Proofs.Kernel.LocalModelCheck.SoundnessHelpers
import Proofs.Kernel.SatHelpers
import Proofs.Kernel.SaturationCompleteness.CertifyCore
import Proofs.Kernel.SaturationCompleteness.ClosedRel
import Proofs.Kernel.SaturationCompleteness.ModelTheorem
import Proofs.Kernel.SaturationCompleteness.UnravelDomain

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

set_option maxHeartbeats 800000 in
/-- Soundness of `checkLocalModel`: a passing local model grafted onto a certified saturation
    context yields a `SatClosed` completion graph. -/
theorem checkLocalModel_satClosed_root (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    SatClosed c (graftState st g) (graftCrit crit g) ∧
    ∀ u, u < g.rep.size → g.mayLean allowPred u = false →
      RootSomeOk c (graftState st g) (graftCrit crit g) (st.rep.size + u) := by
  -- 1. Unpack `certLocalCertCtx`
  have hcl : SatClosed c st crit := certLocalCertCtx_satClosed c hcore hctx
  unfold certLocalCertCtx at hctx
  simp only [parAnd2_eq, Bool.and_eq_true] at hctx
  obtain ⟨_hsatOk,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hposOk, haffOk⟩, hautoOk⟩, htopOk⟩, hnonSimpleOk⟩, htoldOk⟩, hposMapsOk⟩, hselfMapOk⟩, hunsupOk⟩, hcharsOk⟩,
    ⟨⟨hstNomCanonOk, hstNodesOk⟩, ⟨hvisOk, hceOk⟩⟩⟩ := hctx
  obtain ⟨⟨htopOk1, _hdualSz⟩, hdualOk⟩ := htopOk
  have htopEq : ctx.topOpt = c.table.lookup .top := beq_iff_eq.mp htopOk1
  have hdualEq : ∀ k, k < c.table.concepts.size → ctx.dualOf.getD k none = c.table.lookup (c.concept k).dual :=
    fun k hk => beq_iff_eq.mp (parAllRangeC_sound hdualOk k hk)
  have hautoCert : ∀ auto, ctx.auto? = some auto → RoleAutoCert c auto := by
    intro auto ha; rw [ha] at hautoOk; exact certifyRoleAuto_sound c auto hautoOk
  -- 2. Unpack `checkLocalModel`
  unfold checkLocalModel at hg
  dsimp only at hg
  have hmPos : g.rep.size ≠ 0 := by
    intro hz; rw [hz] at hg; simp at hg
  rw [ite_eq_right (by simp [hmPos])] at hg
  -- Name the local `let`-bindings from `checkLocalModel`
  let locInn := buildLocalInn g
  let locTbl : LocalCanonTable := match ctx.auto? with
    | some _ => buildLocalCanonTable c st crit g
    | none => { canonArr := #[], members := #[] }
  let locTight := buildLocalTight c c.index st g
  let locAllVis : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) :=
    match ctx.auto? with
    | some auto => buildLocalAllVis c c.index ctx g locInn locTbl auto
    | none => {}
  have ⟨hg0, hkeysOk⟩ := Bool.and_eq_true_iff.mp hg
  have ⟨hg1, hnodesOk⟩ := Bool.and_eq_true_iff.mp hg0
  have ⟨hg2, hchainExistOk⟩ := Bool.and_eq_true_iff.mp hg1
  have ⟨hg3, hchainAllOk⟩ := Bool.and_eq_true_iff.mp hg2
  have ⟨hg4, hlocCanonOk⟩ := Bool.and_eq_true_iff.mp hg3
  have ⟨hg5, hlocInnOk⟩ := Bool.and_eq_true_iff.mp hg4
  have ⟨hsizesOk, hnomOvOk⟩ := Bool.and_eq_true_iff.mp hg5
  have ⟨hsizesOk, hpredOk⟩ := Bool.and_eq_true_iff.mp hsizesOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hsizesOk
  obtain ⟨⟨⟨hglabS, hgllS⟩, hgoutS⟩, hgloS⟩ := hsizesOk
  obtain ⟨hlocInnFwd, hlocInnBwd⟩ := Bool.and_eq_true_iff.mp hlocInnOk
  -- Useful projection helpers for `graftState`
  let n := st.rep.size
  let m := g.rep.size
  have hrep_lt : ∀ v, v < n → (graftState st g).rep.getD v 0 = st.rep.getD v 0 := fun v hv =>
    array_getD_append_left hv
  have hrep_ge : ∀ u, u < m → (graftState st g).rep.getD (n + u) 0 = g.rep.getD u 0 := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by omega), Nat.add_sub_cancel_left]
  have hlab_lt : ∀ v, v < n → (graftState st g).labels.getD v {} = st.labels.getD v {} := fun v hv =>
    array_getD_append_left (hcl.labelsSize.symm ▸ hv)
  have hlab_ge : ∀ u, u < m → (graftState st g).labels.getD (n + u) {} = g.labels.getD u {} := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.labelsSize]; omega) (by rw [hcl.labelsSize, hglabS]; omega),
        hcl.labelsSize, Nat.add_sub_cancel_left]
  have hll_lt : ∀ v, v < n → (graftState st g).labelList.getD v #[] = st.labelList.getD v #[] := fun v hv =>
    array_getD_append_left (hcl.labelListSize.symm ▸ hv)
  have hll_ge : ∀ u, u < m → (graftState st g).labelList.getD (n + u) #[] = g.labelList.getD u #[] := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.labelListSize]; omega) (by rw [hcl.labelListSize, hgllS]; omega),
        hcl.labelListSize, Nat.add_sub_cancel_left]
  have hout_lt : ∀ v, v < n → (graftState st g).out.getD v #[] = st.out.getD v #[] := fun v hv =>
    array_getD_append_left (hcl.outSize.symm ▸ hv)
  have hout_ge : ∀ u, u < m → (graftState st g).out.getD (n + u) #[] =
      (g.out.getD u #[]).map (toWitnessEdge n) := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.outSize]; omega) (by rw [hcl.outSize, Array.size_map, hgoutS]; omega),
        hcl.outSize, Nat.add_sub_cancel_left]
    have hu1 : u < g.out.size := hgoutS.symm ▸ hu
    have huM : u < (g.out.map (·.map (toWitnessEdge n))).size := by simp [hu1]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu1]
    simp
  have hlo_lt : ∀ v, v < n → (graftState st g).loops.getD v {} = st.loops.getD v {} := fun v hv =>
    array_getD_append_left (hcl.loopsSize.symm ▸ hv)
  have hlo_ge : ∀ u, u < m → (graftState st g).loops.getD (n + u) {} = g.loops.getD u {} := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.loopsSize]; omega) (by rw [hcl.loopsSize, hgloS]; omega),
        hcl.loopsSize, Nat.add_sub_cancel_left]
  have hact_iff : ∀ w, ActiveNode (graftState st g) (graftCrit crit g) w ↔
      (w < n ∧ ActiveNode st crit w ∧ isDeactivated g w = false) ∨
      (n ≤ w ∧ w < n + m) :=
    fun _ => activeNode_graft_iff hcl.clashedSize hcl.critSize
  -- Helper: split an active node `w` into `w < n` (active in `st`) or `w = n + u` (`u < m`)
  have hlocEdgeTgt : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      match e.target with
      | .localNode u' => u' < m ∧ (e.role, u) ∈ (locInn.getD u' #[]).toList
      | .satNode v => ActiveNode st crit v ∧ isDeactivated g v = false := by
    intro u hu e he
    have h1 := array_all_sound (parAllRangeC_sound hlocInnFwd u hu) e he
    cases ht : e.target with
    | localNode u' =>
      rw [ht] at h1
      obtain ⟨hlt, hmem⟩ := Bool.and_eq_true_iff.mp h1
      exact ⟨decide_eq_true_eq.mp hlt, checkLocInnMem_sound hmem⟩
    | satNode v =>
      rw [ht] at h1
      obtain ⟨hact, hnotDeact⟩ := Bool.and_eq_true_iff.mp h1
      exact ⟨isActiveB_iff.mp hact, by simpa using hnotDeact⟩
  have hlocEdgeBounds : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      match e.target with
      | .localNode u' => u' < m ∧ (e.role, u) ∈ (locInn.getD u' #[]).toList
      | .satNode v => v < n := by
    intro u hu e he
    have h1 := hlocEdgeTgt u hu e he
    cases ht : e.target with
    | localNode u' => rw [ht] at h1; exact h1
    | satNode v => rw [ht] at h1; exact h1.1.1
  have htargetLab : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      (graftState st g).labels.getD (resolveTarget n e.target) {} =
      match e.target with
      | .localNode u' => g.labels.getD u' {}
      | .satNode v => st.labels.getD v {} := by
    intro u hu e he
    have hb := hlocEdgeBounds u hu e he
    cases ht : e.target with
    | localNode u' => rw [ht] at hb; simp only [resolveTarget]; exact hlab_ge u' hb.1
    | satNode v => rw [ht] at hb; simp only [resolveTarget]; exact hlab_lt v hb
  -- Extract per-node `nodesOk` for `u < m` (splitting only the top-level 5 `&&`s)
  have hnodeU : ∀ u, u < m → _ := fun u hu =>
    let h0 := parAllRangeC_sound hnodesOk u hu
    let h1 := Bool.and_eq_true_iff.mp h0
    let h2 := Bool.and_eq_true_iff.mp h1.1
    let h3 := Bool.and_eq_true_iff.mp h2.1
    let h4 := Bool.and_eq_true_iff.mp h3.1
    let h5 := Bool.and_eq_true_iff.mp h4.1
    And.intro (And.intro (And.intro (And.intro (And.intro h5.1 h5.2) h4.2) h3.2) h2.2) h1.2
  -- Label sync on local node `u < m`
  have hlocSync : ∀ u, u < m →
      (∀ j, j ∈ (g.labelList.getD u #[]).toList ↔ j ∈ g.labels.getD u {}) ∧
      (∀ j ∈ g.labels.getD u {}, j < c.table.concepts.size) ∧
      g.rep.getD u 0 ∈ g.labels.getD u {} ∧
      (∀ j, c.table.lookup .top = some j → j ∈ g.labels.getD u {}) := by
    intro u hu
    have hsync := (hnodeU u hu).1.1.1.1.1
    simp only [Bool.and_eq_true] at hsync
    obtain ⟨⟨⟨hllAll, hlabAll⟩, hrepIn⟩, htopIn⟩ := hsync
    have hiff : ∀ j, j ∈ (g.labelList.getD u #[]).toList ↔ j ∈ g.labels.getD u {} := by
      intro j
      constructor
      · intro hj
        exact Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (array_all_sound hllAll j hj)).1
      · intro hj
        exact checkLabSubLL_sound hlabAll j hj
    refine ⟨hiff, ?_, Std.HashSet.contains_iff_mem.mp hrepIn, ?_⟩
    · intro j hj
      exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (array_all_sound hllAll j ((hiff j).mpr hj))).2
    · intro j hj
      rw [htopEq, hj] at htopIn
      exact Std.HashSet.contains_iff_mem.mp htopIn
  -- `stNodesOk` helper for active `v < n`
  have hstNodeV : ∀ v, ActiveNode st crit v →
      ctx.stHasNom.getD v false = hasPosNomList c (st.labelList.getD v #[]) ∧
      (ctx.stIsolated.getD v false = true →
        st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∧
      (∀ pair ∈ (st.inn.getD v #[]).toList,
        pair.2 < n ∧
        ∀ r ∈ (c.index.superRoles.getD (c.index.inverse.getD pair.1 pair.1) #[]).toList,
          ctx.affSet.contains r = true ∨
          ∀ f k, (f, k) ∈ (ctx.existByRole.getD r #[]).toList →
            k ∈ (ctx.existByRoleFiller.getD (r, f) #[]).toList →
            f ∈ st.labels.getD pair.2 {} → k ∈ st.labels.getD v {}) ∧
      (st.labelList.getD v #[]).all (fun j =>
        match c.table.nodes.getD j .top with
        | .max cnt s d =>
          mergeCandidates c c.index st v s d != cnt || (ctx.tightList.getD v #[]).contains (s, d)
        | .all ρ' g' =>
          if !ctx.affSet.contains ρ' then true
          else
            ctx.hasActiveChainAll &&
            match ctx.auto? with
            | none => false
            | some auto =>
              let cv := ctx.stCanonArr.getD v v
              let q0 := auto.init.getD ρ' 0
              let vis := ctx.visByPair.getD (ρ', g') {}
              checkArrMemSorted ltPair2 ctx.stChainAlls cv (ρ', g') &&
              (!auto.nullable.getD q0 false || (st.labels.getD cv {}).contains g') &&
              ((ctx.stIsolated.getD v false && !ctx.stHasNom.getD v false) ||
               allStCanonGraphSteps c.index st crit ctx cv fun a u' =>
                 !(isActive st crit u' && ctx.stCanonArr.getD u' u' == u') ||
                 match (auto.step.getD q0 {})[a]? with
                 | some q' => vis.contains (u', q')
                 | none => true)
        | _ => true) = true := by
    intro v hv
    have hv1 := parAllRangeC_sound hstNodesOk v hv.1
    rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at hv1
    simp only [Bool.and_eq_true, beq_iff_eq] at hv1
    obtain ⟨⟨⟨⟨⟨_, hnom⟩, hiso⟩, hinn⟩, _hov⟩, hlab⟩ := hv1
    refine ⟨hnom, ?_, ?_, hlab⟩
    · intro hi
      rw [hi] at hiso; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hiso
      exact ⟨Array.isEmpty_iff.mp hiso.1.1, Array.isEmpty_iff.mp hiso.1.2,
        not_mem_of_hashSet_isEmpty hiso.2⟩
    · intro pair hp
      have hp1 := Bool.and_eq_true_iff.mp (array_all_sound hinn pair hp)
      refine ⟨decide_eq_true_eq.mp hp1.1, fun r hr => ?_⟩
      rcases Bool.or_eq_true_iff.mp (array_all_sound hp1.2 r hr) with haff | hall
      · exact .inl haff
      · refine .inr fun f k hfk hfkF hfW => ?_
        have hne : (ctx.existByRole.getD r #[]).isEmpty = false := by
          cases h : (ctx.existByRole.getD r #[]).isEmpty with
          | false => rfl
          | true => rw [Array.isEmpty_iff.mp h] at hfk; simp at hfk
        rw [hne, ite_eq_right (by decide)] at hall
        by_cases hlt : isActive st crit pair.2 = true ∧ decide ((st.labelList.getD pair.2 #[]).size < (ctx.existByRole.getD r #[]).size) = true
        · rw [ite_eq_left hlt] at hall
          have hact := isActiveB_iff.mp hlt.1
          have hfLL := (hcl.labelListIff pair.2 hact f).mpr hfW
          exact Std.HashSet.contains_iff_mem.mp (array_all_sound (array_all_sound hall f hfLL) k hfkF)
        · rw [ite_eq_right hlt] at hall
          have h2 := array_all_sound hall (f, k) hfk
          rw [Std.HashSet.contains_iff_mem.mpr hfW, Bool.not_true, Bool.false_or] at h2
          exact Std.HashSet.contains_iff_mem.mp h2
  have hstOvInfo : ∀ v, ActiveNode st crit v →
      (∀ j ∈ (st.labelList.getD v #[]).toList, ∀ a r,
        c.table.nodes.getD j .top = .atom (.nom a true) →
        st.nodeOf[j]? = some r → r ≠ v → v ∈ (ctx.stNomUsers.getD r #[]).toList) ∧
      (ctx.stNoActiveInn.getD v false = true →
        ∀ pair ∈ (st.inn.getD v #[]).toList, pair.2 = v ∨ ¬ ActiveNode st crit pair.2) := by
    intro v hv
    have hv1 := parAllRangeC_sound hstNodesOk v hv.1
    rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at hv1
    simp only [Bool.and_eq_true] at hv1
    obtain ⟨hnomRef, hnoInn⟩ := hv1.1.2
    refine ⟨?_, ?_⟩
    · intro j hj a r hnd hno hne
      have h1 := array_all_sound hnomRef j hj
      rw [hnd] at h1; dsimp only at h1; rw [hno] at h1; dsimp only at h1
      rw [beq_eq_false_iff_ne.mpr hne, Bool.false_or] at h1
      split at h1
      · next rs hrs =>
        have hinv : ∀ (m : Std.HashMap Nat (Std.HashSet Nat)),
            (∀ k s, m[k]? = some s → ∀ x ∈ s, x ∈ (ctx.stNomUsers.getD k #[]).toList) →
            ∀ k s, (ctx.stNomUsers.fold (init := m) fun m r us =>
              if us.size > 16 then m.insert r (arrayContainsSet us) else m)[k]? = some s →
            ∀ x ∈ s, x ∈ (ctx.stNomUsers.getD k #[]).toList := by
          intro m hm
          rw [Std.HashMap.fold_eq_foldl_toList]
          have hstep : ∀ (xs : List (Nat × Array Nat)) (acc : Std.HashMap Nat (Std.HashSet Nat)),
              (∀ p ∈ xs, p.2 = ctx.stNomUsers.getD p.1 #[]) →
              (∀ k s, acc[k]? = some s → ∀ x ∈ s, x ∈ (ctx.stNomUsers.getD k #[]).toList) →
              ∀ k s, (xs.foldl (fun m p => if p.2.size > 16 then m.insert p.1 (arrayContainsSet p.2) else m) acc)[k]? = some s →
              ∀ x ∈ s, x ∈ (ctx.stNomUsers.getD k #[]).toList := by
            intro xs
            induction xs with
            | nil => intro acc _ hacc; exact hacc
            | cons p ps ih =>
              intro acc hps hacc
              apply ih
              · intro q hq; exact hps q (List.mem_cons_of_mem _ hq)
              · intro k s hk x hx
                dsimp only at hk
                split at hk
                · by_cases hkp : p.1 = k
                  · subst hkp
                    rw [Std.HashMap.getElem?_insert_self] at hk
                    cases hk
                    have := mem_of_arrayContainsSet (Std.HashSet.contains_iff_mem.mpr hx)
                    rw [hps p (List.mem_cons_self ..)] at this
                    exact this
                  · rw [Std.HashMap.getElem?_insert, if_neg (by simpa using hkp)] at hk
                    exact hacc k s hk x hx
                · exact hacc k s hk x hx
          apply hstep
          · intro p hp
            have hget : ctx.stNomUsers[p.1]? = some p.2 :=
              Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
            simp [Std.HashMap.getD_eq_getD_getElem?, hget]
          · exact hm
        exact hinv {} (by intro k s hk; simp at hk) r rs hrs v (Std.HashSet.contains_iff_mem.mp h1)
      · exact mem_of_contains_array h1
    · intro hni
      rw [hni, Bool.not_true, Bool.false_or] at hnoInn
      intro pair hp
      rcases Bool.or_eq_true_iff.mp (array_all_sound hnoInn pair hp) with heq | hnotA
      · exact .inl (beq_iff_eq.mp heq)
      · exact .inr fun ha => by rw [isActiveB_iff.mpr ha] at hnotA; cases hnotA
  obtain ⟨hnomDeactOk, hnomOvListOk⟩ := Bool.and_eq_true_iff.mp hnomOvOk
  have hdeactEntry : ∀ v, v ∈ g.nomDeact.toList →
      ActiveNode st crit v ∧
      (∀ pair ∈ (st.inn.getD v #[]).toList, pair.2 = v ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true) ∧
      isPosNomConcept c (st.rep.getD v 0) = false := by
    intro v hv
    have h1 := array_all_sound hnomDeactOk v hv
    simp only [Bool.and_eq_true] at h1
    refine ⟨isActiveB_iff.mp h1.1.1, fun pair hp => ?_, by simpa using h1.2⟩
    rcases Bool.or_eq_true_iff.mp (array_all_sound h1.1.2 pair hp) with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with heq | hnotA
      · exact .inl (beq_iff_eq.mp heq)
      · exact .inr (.inl fun ha => by rw [isActiveB_iff.mpr ha] at hnotA; cases hnotA)
    · exact .inr (.inr h3)
  have hovEntry : ∀ r u, overrideLookup g.nomOverrides r = some u →
      ActiveNode st crit r ∧
      (∀ pair ∈ (st.inn.getD r #[]).toList, pair.2 = r ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true) ∧
      (∀ w ∈ (ctx.stNomUsers.getD r #[]).toList, isDeactivated g w = true) ∧
      u < m ∧
      g.rep.getD u 0 = st.rep.getD r 0 ∧
      (∀ k ∈ st.labels.getD r {}, k ∈ g.labels.getD u {}) ∧
      (∀ ab ∈ ctx.diffIndIds.toList, ¬ (ab.1 ∈ g.labels.getD u {} ∧ ab.2 ∈ g.labels.getD u {})) ∧
      (∀ rja ∈ ctx.negObjIds.toList,
        (rja.2.1 ∈ g.labels.getD u {} →
          ¬ (rja.1 ∈ g.loops.getD u {} ∧ rja.2.2 ∈ g.labels.getD u {}) ∧
          ∀ e ∈ (g.out.getD u #[]).toList,
            ¬ (rja.1 ∈ (c.index.superRoles.getD e.role #[]).toList ∧
               rja.2.2 ∈ (graftState st g).labels.getD (resolveTarget n e.target) {})) ∧
        (rja.2.2 ∈ g.labels.getD u {} →
          ∀ e ∈ (g.out.getD u #[]).toList,
            ¬ (c.index.inverse.getD rja.1 rja.1 ∈ (c.index.superRoles.getD e.role #[]).toList ∧
               rja.2.1 ∈ (graftState st g).labels.getD (resolveTarget n e.target) {}))) := by
    intro r u hlk
    have hmem := overrideLookup_mem hlk
    have h1 := array_all_sound hnomOvListOk (r, u) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨hrActB, hnoInn⟩, husers⟩, hult⟩, hrepEq⟩, hsub⟩, hdiff⟩, hneg⟩ := h1
    have hrAct := isActiveB_iff.mp hrActB
    refine ⟨hrAct, ?_, (fun w hw => array_all_sound husers w hw), hult, hrepEq, ?_, ?_, ?_⟩
    · intro pair hp
      rcases Bool.or_eq_true_iff.mp (array_all_sound hnoInn pair hp) with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with heq | hnotA
        · exact .inl (beq_iff_eq.mp heq)
        · exact .inr (.inl fun ha => by rw [isActiveB_iff.mpr ha] at hnotA; cases hnotA)
      · exact .inr (.inr h3)
    · intro k hk
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hsub k ((hcl.labelListIff r hrAct k).mpr hk))
    · intro ab hab ⟨h1', h2'⟩
      have hd := array_all_sound hdiff ab hab
      rw [Std.HashSet.contains_iff_mem.mpr h1', Std.HashSet.contains_iff_mem.mpr h2'] at hd; cases hd
    · intro rja hrja
      have hn := Bool.and_eq_true_iff.mp (array_all_sound hneg rja hrja)
      refine ⟨fun hja => ?_, fun hjb => ?_⟩
      · have hna := hn.1
        rw [Std.HashSet.contains_iff_mem.mpr hja, Bool.not_true, Bool.false_or] at hna
        obtain ⟨hlo, hout⟩ := Bool.and_eq_true_iff.mp hna
        refine ⟨(fun ⟨h1', h2'⟩ => by
          rw [Std.HashSet.contains_iff_mem.mpr h1', Std.HashSet.contains_iff_mem.mpr h2'] at hlo; cases hlo),
          fun e he ⟨h1', h2'⟩ => ?_⟩
        have he1 := array_all_sound hout e he
        rw [htargetLab u hult e he] at h2'
        cases ht : e.target <;> simp only [ht] at h2' he1 <;>
          (rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1'),
               Std.HashSet.contains_iff_mem.mpr h2'] at he1; cases he1)
      · have hnb := hn.2
        rw [Std.HashSet.contains_iff_mem.mpr hjb, Bool.not_true, Bool.false_or] at hnb
        intro e he ⟨h1', h2'⟩
        have he1 := array_all_sound hnb e he
        rw [htargetLab u hult e he] at h2'
        cases ht : e.target <;> simp only [ht] at h2' he1 <;>
          (rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1'),
               Std.HashSet.contains_iff_mem.mpr h2'] at he1; cases he1)
  have hnotDeact_of_nomNode : ∀ {j r a},
      st.nodeOf[j]? = some r → c.table.nodes.getD j .top = .atom (.nom a true) →
      overrideLookup g.nomOverrides r = none → isDeactivated g r = false := by
    intro j r a hno hnd hov
    simp only [isDeactivated, isOverridden, hov, Option.isSome_none, Bool.false_or]
    cases hcont : g.nomDeact.contains r with
    | false => rfl
    | true =>
      exfalso
      have hpos := (hdeactEntry r (mem_of_contains_array hcont)).2.2
      have hrep := (hcl.nodeOfWf j r hno).2
      rw [hrep] at hpos
      simp [isPosNomConcept, hnd] at hpos
  have hnotDeact_of_nomLookup : ∀ {j r a},
      st.nodeOf[j]? = some r → c.table.lookup (.nom a true) = some j →
      overrideLookup g.nomOverrides r = none → isDeactivated g r = false := by
    intro j r a hno hlk hov
    simp only [isDeactivated, isOverridden, hov, Option.isSome_none, Bool.false_or]
    cases hcont : g.nomDeact.contains r with
    | false => rfl
    | true =>
      exfalso
      have hpos := (hdeactEntry r (mem_of_contains_array hcont)).2.2
      have hrep := (hcl.nodeOfWf j r hno).2
      have hcpt := Table.lookup_spec hlk
      rw [hrep] at hpos
      simp [isPosNomConcept, hcpt] at hpos
  have hstHasNom_iff : ∀ v, ActiveNode st crit v →
      (ctx.stHasNom.getD v false = true ↔ hasPosNom c st v) := by
    intro v hv
    rw [(hstNodeV v hv).1]
    exact hasPosNomList_iff c (hcl.labelListIff v hv)
  have htargetNom_iff : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      ((match e.target with
        | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
        | .satNode v => ctx.stHasNom.getD v false) = true ↔
       hasPosNom c (graftState st g) (resolveTarget n e.target)) := by
    intro u hu e he
    have ht := hlocEdgeTgt u hu e he
    cases hte : e.target with
    | localNode u' =>
      rw [hte] at ht; simp only [resolveTarget]
      rw [hasPosNom_graft_ge c hcl.labelsSize hglabS ht.1]
      exact hasPosNomList_iff c (hlocSync u' ht.1).1
    | satNode v =>
      rw [hte] at ht; simp only [resolveTarget]
      rw [hasPosNom_graft_lt c hcl.labelsSize ht.1.1]
      exact hstHasNom_iff v ht.1
  -- Helper: `hasNonSimpleChar = true` whenever any non-simple characteristic holds
  have hnonSimple_true :
      ((∃ r ∈ p.chars.irreflexive, AffectedRole p (r, false)) ∨
       (∃ r ∈ p.chars.asymmetric, AffectedRole p (r, false)) ∨
       (∃ rs ∈ p.chars.disjoint, AffectedRole p rs.1 ∨ AffectedRole p rs.2) ∨
       (∃ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos ∧
         (pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)) ∧ AffectedRole p r)) →
      ctx.hasNonSimpleChar = true := by
    intro hns
    cases hflag : ctx.hasNonSimpleChar with
    | true => rfl
    | false =>
      rw [hflag, Bool.false_or] at hnonSimpleOk
      simp only [Bool.and_eq_true] at hnonSimpleOk
      obtain ⟨⟨⟨hirr, hasy⟩, hdisj⟩, hself⟩ := hnonSimpleOk
      exfalso
      rcases hns with ⟨r, hr, haff⟩ | ⟨r, hr, haff⟩ | ⟨rs, hrs, haff | haff⟩ | ⟨r, pos, ⟨k, hk, hck, hpos⟩, haff⟩
      · have h1 := List.all_eq_true.mp hirr r hr
        cases hlk : c.table.lookupRole (r, false) with
        | none => rw [hlk] at h1; cases h1
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1) (heq.symm ▸ haff)
      · have h1 := List.all_eq_true.mp hasy r hr
        cases hlk : c.table.lookupRole (r, false) with
        | none => rw [hlk] at h1; cases h1
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1) (heq.symm ▸ haff)
      · have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hdisj rs hrs)
        cases hlk : c.table.lookupRole rs.1 with
        | none => rw [hlk] at h1; cases h1.1
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1.1) (heq.symm ▸ haff)
      · have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hdisj rs hrs)
        cases hlk : c.table.lookupRole rs.2 with
        | none => rw [hlk] at h1; cases h1.2
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1.2) (heq.symm ▸ haff)
      · have hcc := hcore.conceptsCore k hk
        rw [hck] at hcc
        obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp hcc.2
        have hspec := Table.lookupRole_spec hlk
        have hlt := Table.lt_of_getElem? hspec
        have heq := c.role_eq_of_getElem? hspec
        cases hm : ctx.affSet.contains ρ with
        | false =>
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simp [hm]) (heq.symm ▸ haff)
        | true =>
          rw [selfCharAffected_of hk hck hpos hlk hm] at hself
          cases hself
  -- Helper: `charsOk` unpack
  obtain ⟨⟨⟨⟨⟨⟨hchAsy, hchDisj⟩, hchIrr⟩, hchRef⟩, hchSelf⟩, hchDiff⟩, hchNegObj⟩ := hcharsOk
  -- Helper: `decidedAt` soundness
  have hdecided_sound : ∀ {lab : Std.HashSet Nat} {d : Nat},
      d < c.table.concepts.size →
      (lab.contains d || match ctx.dualOf.getD d none with
        | some nd => lab.contains nd | none => false) = true →
      d ∈ lab ∨ ∃ nd ∈ lab, c.concept nd = (c.concept d).dual := by
    intro lab d hdlt h
    rw [hdualEq d hdlt] at h
    rcases Bool.or_eq_true_iff.mp h with hd | hnd
    · exact .inl (Std.HashSet.contains_iff_mem.mp hd)
    · cases hlk : c.table.lookup (c.concept d).dual with
      | none => rw [hlk] at hnd; cases hnd
      | some nd =>
        rw [hlk] at hnd
        exact .inr ⟨nd, Std.HashSet.contains_iff_mem.mp hnd,
          c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
  have hgraftLabelListIff : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v → ∀ j,
      j ∈ ((graftState st g).labelList.getD v #[]).toList ↔ j ∈ (graftState st g).labels.getD v {} := by
    intro v hv j
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
    · rw [hll_lt v hvlt, hlab_lt v hvlt]; exact hcl.labelListIff v hvSt j
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hll_ge u hu, hlab_ge u hu]; exact (hlocSync u hu).1 j
  have hgraftNomCoo : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ j ∈ (graftState st g).labels.getD v {}, ∀ a,
        c.table.nodes.getD j .top = .atom (.nom a true) →
        ∃ r, (graftState st g).nodeOf[j]? = some r ∧
          ActiveNode (graftState st g) (graftCrit crit g) r ∧
          (∀ k, k ∈ (graftState st g).labels.getD v {} ↔ k ∈ (graftState st g).labels.getD r {}) := by
    intro v hv j hj a hnd
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNotDeact⟩ | ⟨hge, hlt⟩
    · rw [hlab_lt v hvlt] at hj
      obtain ⟨r, hno, hrAct, hiff⟩ := hcl.nomCoo v hvSt j hj a hnd
      have hrNotOv : overrideLookup g.nomOverrides r = none := by
        cases hov : overrideLookup g.nomOverrides r with
        | none => rfl
        | some u =>
          exfalso
          obtain ⟨_, _, husers, _⟩ := hovEntry r u hov
          by_cases heq : r = v
          · subst heq
            have : isDeactivated g r = true := by simp [isDeactivated, isOverridden, hov]
            rw [this] at hvNotDeact; cases hvNotDeact
          · have href := (hstOvInfo v hvSt).1 j ((hcl.labelListIff v hvSt j).mpr hj) a r hnd hno heq
            have := husers v href
            rw [this] at hvNotDeact; cases hvNotDeact
      have hno' : (graftState st g).nodeOf[j]? = some r := by
        simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hrNotOv]
      refine ⟨r, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomNode hno hnd hrNotOv⟩), fun k => ?_⟩
      rw [hlab_lt v hvlt, hlab_lt r hrAct.1]; exact hiff k
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hlab_ge u hu] at hj
      have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
      simp only [Bool.and_eq_true] at h1
      have hn := h1.2; rw [hnd] at hn
      cases hno : st.nodeOf[j]? with
      | none => rw [hno] at hn; cases hn
      | some r =>
        rw [hno] at hn; dsimp only at hn
        cases hov : overrideLookup g.nomOverrides r with
        | some u_r =>
          rw [hov] at hn; dsimp only at hn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
          have hu_rLt := hn.1
          have hno' : (graftState st g).nodeOf[j]? = some (n + u_r) := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
          refine ⟨n + u_r, hno', (hact_iff (n + u_r)).mpr (.inr ⟨by omega, by omega⟩), fun k => ?_⟩
          rw [hlab_ge u hu, hlab_ge u_r hu_rLt]
          rcases Bool.or_eq_true_iff.mp hn.2 with heqU | hbi
          · have huEq := beq_iff_eq.mp heqU; subst huEq; exact Iff.rfl
          · obtain ⟨hsub1, hsub2⟩ := Bool.and_eq_true_iff.mp hbi
            constructor
            · intro hk
              exact Std.HashSet.contains_iff_mem.mp (array_all_sound hsub1 k ((hlocSync u hu).1 k |>.mpr hk))
            · intro hk
              exact Std.HashSet.contains_iff_mem.mp (array_all_sound hsub2 k ((hlocSync u_r hu_rLt).1 k |>.mpr hk))
        | none =>
          rw [hov] at hn; dsimp only at hn
          simp only [Bool.and_eq_true] at hn
          have hrAct := isActiveB_iff.mp hn.1.1
          have hno' : (graftState st g).nodeOf[j]? = some r := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
          refine ⟨r, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomNode hno hnd hov⟩), fun k => ?_⟩
          rw [hlab_ge u hu, hlab_lt r hrAct.1]
          constructor
          · intro hk
            exact Std.HashSet.contains_iff_mem.mp (array_all_sound hn.1.2 k ((hlocSync u hu).1 k |>.mpr hk))
          · intro hk
            exact Std.HashSet.contains_iff_mem.mp (array_all_sound hn.2 k ((hcl.labelListIff r hrAct k).mpr hk))
  -- Nominal-collapse lemmas for `graftState st g` (used whenever `ctx.auto? = some auto`).
  have hstNomCanon : ∀ auto, ctx.auto? = some auto →
      (∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v) ∧
      (∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList) := by
    intro auto ha
    have h1 := hstNomCanonOk; rw [ha] at h1
    exact checkNomCanonTable_sound c h1
  have hcanonGraftLt : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = canonNom c st crit v := by
    intro v hvSt hvNd
    refine canonNom_graft_lt c hcl.clashedSize hcl.critSize hcl.labelListSize hcl.nodeOfWf hvSt.1 ?_
    intro j hj hjlt a hca r hno
    have hjLab : j ∈ st.labels.getD v {} := (hcl.labelListIff v hvSt j).mp hj
    have hnd : c.table.nodes.getD j .top = .atom (.nom a true) := by
      have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
      have hok := c.wf.nodes j hjN
      unfold Table.NodeOK at hok
      rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
      have hcj : c.table.concepts[j] = .nom a true := by
        simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
      rw [hcj] at hok
      cases hn : c.table.nodes[j] <;> simp [hn] at hok
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
      all_goals obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
    have hrNotOv : overrideLookup g.nomOverrides r = none := by
      cases hov : overrideLookup g.nomOverrides r with
      | none => rfl
      | some u =>
        exfalso
        obtain ⟨_, _, husers, _⟩ := hovEntry r u hov
        by_cases heq : r = v
        · subst heq
          have : isDeactivated g r = true := by simp [isDeactivated, isOverridden, hov]
          rw [this] at hvNd; cases hvNd
        · have href := (hstOvInfo v hvSt).1 j hj a r hnd hno heq
          have := husers v href
          rw [this] at hvNd; cases hvNd
    exact ⟨hrNotOv, hnotDeact_of_nomNode hno hnd hrNotOv⟩
  have hstCanGraft : ∀ auto, ctx.auto? = some auto →
      ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = ctx.stCanonArr.getD v v ∧
      ctx.stCanonArr.getD v v < n := by
    intro auto ha v hvSt hvNd
    have hcan := (hstNomCanon auto ha).1 v hvSt
    have hspec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo hvSt
    exact ⟨(hcanonGraftLt v hvSt hvNd).trans hcan.symm, hcan ▸ hspec.1.1⟩
  have hlocCanGraft : ∀ auto, ctx.auto? = some auto →
      ∀ u, u < m →
      canonNom c (graftState st g) (graftCrit crit g) (n + u) =
        resolveTarget n (locTbl.canonArr.getD u (.localNode u)) ∧
      (∀ u', locTbl.canonArr.getD u (.localNode u) = .localNode u' →
        u' < m ∧ u ∈ (locTbl.members.getD u' #[]).toList) ∧
      (∀ r, locTbl.canonArr.getD u (.localNode u) = .satNode r → r < n) := by
    intro auto ha u hu
    have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, ha]
    have h1 := hlocCanonOk; rw [ha] at h1
    have h2 := parAllRangeC_sound h1 u hu
    obtain ⟨heqB, hcase⟩ := Bool.and_eq_true_iff.mp h2
    have heq : locTbl.canonArr.getD u (.localNode u) = localCanon c st crit g u := by
      rw [hlocTblEq]; exact beq_iff_eq.mp heqB
    refine ⟨?_, ?_, ?_⟩
    · rw [heq]; exact (resolveTarget_localCanon c hcl.clashedSize hcl.critSize hcl.labelListSize hgllS hcl.nodeOfWf hu).symm
    · intro u' hu'
      rw [heq] at hu'; rw [hu'] at hcase
      obtain ⟨hlt, hmem⟩ := Bool.and_eq_true_iff.mp hcase
      exact ⟨decide_eq_true_eq.mp hlt, by rw [hlocTblEq]; exact mem_of_contains_array hmem⟩
    · intro r hr
      rw [heq] at hr; rw [hr] at hcase
      exact (isActiveB_iff.mp (Bool.and_eq_true_iff.mp hcase).1).1
  have htargetCanEq : ∀ auto, ctx.auto? = some auto →
      ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      canonNom c (graftState st g) (graftCrit crit g) (resolveTarget n e.target) =
        resolveTarget n (targetCanon ctx locTbl e.target) := by
    intro auto ha u hu e he
    have hb := hlocEdgeTgt u hu e he
    cases ht : e.target with
    | satNode v =>
      rw [ht] at hb
      simp only [resolveTarget, targetCanon]
      exact (hstCanGraft auto ha v hb.1 hb.2).1
    | localNode u₀ =>
      rw [ht] at hb
      simp only [resolveTarget, targetCanon]
      exact (hlocCanGraft auto ha u₀ hb.1).1
  -- Helper: build `AutoAllClosed` on `graftState st g` when `ctx.auto? = some auto`
  have hAutoAllClosed : ∀ (auto : RoleAuto), ctx.auto? = some auto →
      ∀ (ρ' g' : Nat),
      ∀ v,
      (auto.nullable.getD (auto.init.getD ρ' 0) false = true →
        g' ∈ (graftState st g).labels.getD (canonNom c (graftState st g) (graftCrit crit g) v) {}) →
      (∀ a w', ActiveNode (graftState st g) (graftCrit crit g) w' →
        canonNom c (graftState st g) (graftCrit crit g) w' = w' →
        CanonGraphStep c (graftState st g) (graftCrit crit g)
          (canonNom c (graftState st g) (graftCrit crit g) v) a w' →
        ∀ q', (auto.step.getD (auto.init.getD ρ' 0) {})[a]? = some q' →
        (w' < n ∧ (w', q') ∈ ctx.visByPair.getD (ρ', g') {}) ∨
        (∃ u' < m, w' = n + u' ∧ (u', q') ∈ locAllVis.getD (ρ', g') {})) →
      AutoAllClosed c (graftState st g) (graftCrit crit g) auto v ρ' g' := by
    intro auto hautoEq ρ' g' v hvNull hvStep
    have hchAll := hchainAllOk
    have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
    have hlocVisEq : locAllVis = buildLocalAllVis c c.index ctx g locInn locTbl auto := by
      simp only [locAllVis, hautoEq]
    rw [hautoEq] at hchAll
    obtain ⟨hlocVisOk, hgraftStepOk⟩ := Bool.and_eq_true_iff.mp hchAll
    rw [← hlocTblEq] at hlocVisOk hgraftStepOk
    obtain ⟨hstCanEq, hstMem⟩ := hstNomCanon auto hautoEq
    have hstVisClosed : ∀ u q, (u, q) ∈ ctx.visByPair.getD (ρ', g') {} →
        ActiveNode st crit u ∧
        canonNom c st crit u = u ∧
        (g' < ctx.visNodeStrideG ∧ q < ctx.visNodeStrideQ ∧
          packVisNode ctx.visNodeStrideG ctx.visNodeStrideQ ρ' g' q ∈ (ctx.visByNode.getD u #[]).toList) ∧
        (auto.nullable.getD q false = true → g' ∈ st.labels.getD u {}) ∧
        (∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
          CanonGraphStep c st crit u a u' →
          ∀ q', (auto.step.getD q {})[a]? = some q' → (u', q') ∈ ctx.visByPair.getD (ρ', g') {}) := by
      intro u q huq
      obtain ⟨stVis, hget, hmem⟩ := mem_getD_hashMap_hashSet huq
      cases hha : ctx.hasActiveChainAll with
      | false =>
        rw [hha] at hvisOk; simp only [Bool.not_false, ↓reduceIte] at hvisOk
        have hfalse := allHashMap_sound hvisOk (ρ', g') stVis hget
        cases hfalse
      | true =>
        rw [hha] at hvisOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hautoEq] at hvisOk
        have h1 := allHashSet_sound (parAllHashMap_sound hvisOk (ρ', g') stVis hget) (u, q) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have huAct := isActiveB_iff.mp h1.1.1.1.1.1.1
        have huCan : canonNom c st crit u = u := (hstCanEq u huAct).symm.trans (beq_iff_eq.mp h1.1.1.1.1.1.2)
        refine ⟨huAct, huCan, ⟨h1.1.1.1.1.2, h1.1.1.1.2, checkArrMemSorted_sound h1.1.1.2⟩, ?_, ?_⟩
        · intro hnull
          rw [hnull] at h1; exact Std.HashSet.contains_iff_mem.mp (by simpa using h1.1.2)
        · intro a u' hu'Act hu'Can hstep q' hq'
          have hst1 := allStCanonGraphSteps_sound c hstCanEq hstMem h1.2 hstep
          rw [isActiveB_iff.mpr hu'Act, hstCanEq u' hu'Act, hu'Can, beq_self_eq_true,
            Bool.and_self, Bool.not_true, Bool.false_or, hq'] at hst1
          rw [Std.HashMap.getD_eq_getD_getElem?, hget]
          exact Std.HashSet.contains_iff_mem.mp hst1
    refine ⟨fun w q =>
      (w = canonNom c (graftState st g) (graftCrit crit g) v ∧ q = auto.init.getD ρ' 0) ∨
      (w < n ∧ (w, q) ∈ ctx.visByPair.getD (ρ', g') {}) ∨
      (∃ u < m, w = n + u ∧ (u, q) ∈ locAllVis.getD (ρ', g') {}),
      .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · -- nullable → g' ∈ labels
      intro w q hR hnull
      rcases hR with ⟨rfl, rfl⟩ | ⟨hwlt, hmem⟩ | ⟨u, hu, rfl, hmem⟩
      · exact hvNull hnull
      · have ⟨_, _, _, huNull, _⟩ := hstVisClosed w q hmem
        rw [hlab_lt w hwlt]; exact huNull hnull
      · rw [hlocVisEq] at hmem
        obtain ⟨lvis, hget, hmem'⟩ := mem_getD_hashMap_hashSet hmem
        have h1 := allHashSet_sound (parAllHashMapIf_sound hlocVisOk (ρ', g') lvis hget) (u, q) hmem'
        simp only [Bool.and_eq_true] at h1
        rw [hnull] at h1
        rw [hlab_ge u hu]
        exact Std.HashSet.contains_iff_mem.mp (by simpa using h1.1.2)
    · -- CanonGraphStep closure
      intro w q hR a w' hw'Act hw'Can hstep q' hq'
      rcases hR with ⟨rfl, rfl⟩ | ⟨hwlt, hmem⟩ | ⟨u, hu, rfl, hmem⟩
      · exact .inr (hvStep a w' hw'Act hw'Can hstep q' hq')
      · -- `w < n` and `(w, q) ∈ stVis`
        have ⟨hwAct, hwCan, hvisNode, _, hwStStep⟩ := hstVisClosed w q hmem
        rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨x, ρ_in, hxAct, hxCan, hin, rfl⟩
        · rw [hlo_lt w' hwlt] at hlo
          exact .inr (.inl ⟨hwlt, hwStStep a w' hwAct hwCan (.inl ⟨rfl, hlo⟩) q' hq'⟩)
        · rw [hout_lt w hwlt] at he
          rcases (hact_iff e.target).mp htAct with ⟨_, htSt, htNd⟩ | ⟨hge, _⟩
          · have hcanEq := hcanonGraftLt e.target htSt htNd
            have hspec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo htSt
            rw [hcanEq]
            exact .inr (.inl ⟨hspec.1.1, hwStStep e.role (canonNom c st crit e.target) hspec.1 hspec.2.2.2
              (.inr (.inl ⟨e, he, htSt, rfl, rfl⟩)) q' hq'⟩)
          · have := (hcl.activeOut w hwAct e he).1; omega
        · rcases (hact_iff x).mp hxAct with ⟨hxlt, hxSt, hxNd⟩ | ⟨hge, hlt⟩
          · have hxCanSt : canonNom c st crit x = w := (hcanonGraftLt x hxSt hxNd).symm.trans hxCan
            simp only [graftState] at hin
            rw [mem_graftInn_lt hxlt] at hin
            rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
            · have hw'lt : w' < n := ((hstNodeV x hxSt).2.2.1 (ρ_in, w') hinSt).1
              rcases (hact_iff w').mp hw'Act with ⟨_, hw'St, hw'Nd⟩ | ⟨hge', _⟩
              · have hw'CanSt : canonNom c st crit w' = w' := (hcanonGraftLt w' hw'St hw'Nd).symm.trans hw'Can
                exact .inr (.inl ⟨hw'lt, hwStStep (c.index.inverse.getD ρ_in ρ_in) w' hw'St hw'CanSt
                  (.inr (.inr ⟨x, ρ_in, hxSt, hxCanSt, hinSt, rfl⟩)) q' hq'⟩)
              · omega
            · have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
              have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
              subst hpair1; subst hpair2
              have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                rw [hcu.1] at hw'Can
                cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                | satNode r =>
                  have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                | localNode u1 =>
                  rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                  have : u1 = u₀ := by omega
                  rw [this]
              have htgCan : targetCanon ctx locTbl e.target = .satNode w := by
                have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                rw [hres, hxCan] at h1
                cases hte : targetCanon ctx locTbl e.target with
                | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
              have hg0 := parAllRangeC_sound hgraftStepOk u₀ hu₀
              simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
              have hg1 := array_all_sound hg0 e he
              rw [htgCan] at hg1
              have hg2 := (Bool.and_eq_true_iff.mp hg1).2
              have hg3 := array_all_sound hg2 (packVisNode ctx.visNodeStrideG ctx.visNodeStrideQ ρ' g' q) hvisNode.2.2
              rw [unpackVisNode_packVisNode hvisNode.1 hvisNode.2.1] at hg3
              dsimp only at hg3
              rw [hq'] at hg3
              exact .inr (.inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg3⟩)
          · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < m, x = n + u_x := ⟨x - n, by omega, by omega⟩
            simp only [graftState] at hin
            rw [mem_graftInn_ge hu_x] at hin
            obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
            have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
            have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
            subst hpair1; subst hpair2
            have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
              have hcu := hlocCanGraft auto hautoEq u₀ hu₀
              rw [hcu.1] at hw'Can
              cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
              | satNode r =>
                have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
              | localNode u1 =>
                rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                have : u1 = u₀ := by omega
                rw [this]
            have htgCan : targetCanon ctx locTbl e.target = .satNode w := by
              have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
              rw [hres, hxCan] at h1
              cases hte : targetCanon ctx locTbl e.target with
              | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
              | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
            have hg0 := parAllRangeC_sound hgraftStepOk u₀ hu₀
            simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
            have hg1 := array_all_sound hg0 e he
            rw [htgCan] at hg1
            have hg2 := (Bool.and_eq_true_iff.mp hg1).2
            have hg3 := array_all_sound hg2 (packVisNode ctx.visNodeStrideG ctx.visNodeStrideQ ρ' g' q) hvisNode.2.2
            rw [unpackVisNode_packVisNode hvisNode.1 hvisNode.2.1] at hg3
            dsimp only at hg3
            rw [hq'] at hg3
            exact .inr (.inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg3⟩)
      · -- `w = n + u` and `(u, q) ∈ lvis`
        rw [hlocVisEq] at hmem
        obtain ⟨lvis, hget, hmem'⟩ := mem_getD_hashMap_hashSet hmem
        have h1 := allHashSet_sound (parAllHashMapIf_sound hlocVisOk (ρ', g') lvis hget) (u, q) hmem'
        simp only [Bool.and_eq_true] at h1
        obtain ⟨tgt, hres, hstepOk, hsatLt⟩ := allLocalCanonGraphSteps_sound c hcl.clashedSize hcl.critSize
          hcl.outSize hgoutS hcl.loopsSize hgloS hu hlocEdgeTgt
          (hstCanGraft auto hautoEq) (hlocCanGraft auto hautoEq) h1.2 hstep
        rw [hq'] at hstepOk
        cases hte : tgt with
        | localNode u' =>
          rw [hte] at hres hstepOk; simp only [resolveTarget] at hres
          subst hres
          have hu'lt : u' < m := by
            rcases (hact_iff (n + u')).mp hw'Act with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
          have hu'Can : locTbl.canonArr.getD u' (.localNode u') = .localNode u' := by
            have hcu := hlocCanGraft auto hautoEq u' hu'lt
            rw [hcu.1] at hw'Can
            cases hte2 : locTbl.canonArr.getD u' (.localNode u') with
            | satNode r =>
              have := hcu.2.2 r hte2; rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can; omega
            | localNode u1 =>
              rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can
              have : u1 = u' := by omega
              rw [this]
          dsimp only at hstepOk
          rw [hu'Can, bne_self_eq_false, Bool.false_or] at hstepOk
          have hmemU' : (u', q') ∈ locAllVis.getD (ρ', g') {} := by
            rw [hlocVisEq, Std.HashMap.getD_eq_getD_getElem?, hget]
            exact Std.HashSet.contains_iff_mem.mp hstepOk
          exact .inr (.inr ⟨u', hu'lt, rfl, hmemU'⟩)
        | satNode v' =>
          rw [hte] at hres hstepOk; simp only [resolveTarget] at hres
          subst hres
          exact .inr (.inl ⟨hsatLt v' hte, Std.HashSet.contains_iff_mem.mp hstepOk⟩)
  -- Helper: build `AutoExistClosed` on `graftState st g` when `(k, r, f) ∈ ctx.chainExistTriples` and `k ∉ labels[v]`
  have hAutoExistClosed : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ k r f, (k, r, f) ∈ ctx.chainExistTriples.toList →
      r < c.table.roles.size →
      k ∉ (graftState st g).labels.getD v {} →
      ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c (graftState st g) (graftCrit crit g) auto v r f := by
    intro v hv k r f htrMem hrlt hkNotMem
    have hceNonEmpty : ctx.chainExistTriples.isEmpty = false := by
      cases hemp : ctx.chainExistTriples.isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at htrMem; simp at htrMem
    rw [hceNonEmpty, ite_eq_right (by decide)] at hceOk hchainExistOk
    cases hautoEq : ctx.auto? with
    | none => rw [hautoEq] at hceOk; cases hceOk
    | some auto =>
      rw [hautoEq] at hceOk hchainExistOk
      have hcert := hautoCert auto hautoEq
      obtain ⟨hstCanEq, hstMem⟩ := hstNomCanon auto hautoEq
      simp only [Bool.and_eq_true] at hceOk
      obtain ⟨⟨⟨⟨⟨⟨hreachOk, haccMapOk⟩, hinitMapOk⟩, hrevStepOk⟩, hwitBaseOk⟩,
        hwitStepOk⟩, hwitInitOk⟩ := hceOk
      let locWit := buildLocalChainExist c.index ctx g locInn locTbl auto
      have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
      simp only [Bool.and_eq_true] at hchainExistOk
      obtain ⟨⟨⟨hlocBaseOk, hgraftInOk⟩, hlocWitStepOk⟩, hlocWitInitOk⟩ := hchainExistOk
      rw [← hlocTblEq] at hlocBaseOk hgraftInOk hlocWitStepOk hlocWitInitOk
      have hrReach := Bool.and_eq_true_iff.mp (array_all_sound hreachOk (k, r, f) htrMem)
      have hinitInR : auto.init.getD r 0 ∈ ctx.reachByRole.getD r {} :=
        Std.HashSet.contains_iff_mem.mp hrReach.1
      have hrStepClosed : ∀ q ∈ ctx.reachByRole.getD r {},
          q ∈ ctx.relStates ∧ ∀ aq ∈ (auto.stepList.getD q #[]).toList, aq.2 ∈ ctx.reachByRole.getD r {} := by
        intro q hq
        have h1 := Bool.and_eq_true_iff.mp (allHashSet_sound hrReach.2 q hq)
        exact ⟨Std.HashSet.contains_iff_mem.mp h1.1,
          fun aq haq => Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 aq haq)⟩
      have hreachInfo : ∀ q, AutoReach auto (auto.init.getD r 0) q →
          q ∈ ctx.reachByRole.getD r {} ∧ q ∈ ctx.relStates ∧ q < auto.numStates :=
        fun _ h => autoReach_reachByRole c hcert.wf hrlt hinitInR hrStepClosed h
      have hkInitAF : k ∈ (ctx.initToChainAntesF.getD (auto.init.getD r 0, f) #[]).toList :=
        mem_of_contains_array (array_all_sound hinitMapOk (k, r, f) htrMem)
      refine ⟨auto, hcert,
        fun w q =>
          (w < n ∧ f ∈ ctx.witnessedAt.getD (w, q) {}) ∨
          (∃ u < m, w = n + u ∧ f ∈ locWit.getD (u, q) {}),
        ?_, ?_, ?_⟩
      · -- `¬ B (canonNom v) (auto.init.getD r 0)`
        have hcvSpec := canonNom_spec_of_nomCoo c hgraftLabelListIff hgraftNomCoo hv
        have hkNotCv : k ∉ (graftState st g).labels.getD (canonNom c (graftState st g) (graftCrit crit g) v) {} :=
          fun hk => hkNotMem ((hcvSpec.2.2.1 k).mpr hk)
        rintro (⟨hcvlt, hwit⟩ | ⟨u, hu, hcvEq, hwit⟩)
        · have hcvSt : ActiveNode st crit (canonNom c (graftState st g) (graftCrit crit g) v) := by
            rcases (hact_iff _).mp hcvSpec.1 with ⟨_, h, _⟩ | ⟨hge, _⟩
            · exact h
            · omega
          obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          have h1 := parAllHashMap_sound hwitInitOk (canonNom c (graftState st g) (graftCrit crit g) v, auto.init.getD r 0) fs hget
          rw [isActiveB_iff.mpr hcvSt, Bool.not_true, Bool.false_or] at h1
          have h2 := allHashSet_sound h1 f hfMem
          have hkMem := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hkInitAF)
          rw [hlab_lt _ hcvlt] at hkNotCv
          exact hkNotCv hkMem
        · obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          have h1 := allHashMap_sound hlocWitInitOk (u, auto.init.getD r 0) fs hget
          rw [decide_eq_true hu, Bool.not_true, Bool.false_or] at h1
          have h2 := allHashSet_sound h1 f hfMem
          have hkMem := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hkInitAF)
          rw [hcvEq, hlab_ge u hu] at hkNotCv
          exact hkNotCv hkMem
      · -- Accepting state with filler `f`
        intro w q hwAct hwCan hreach hnull hfMem
        have ⟨hqR, _, _⟩ := hreachInfo q hreach
        have hacc := allHashSet_sound (array_all_sound haccMapOk (k, r, f) htrMem) q hqR
        rw [hnull, Bool.not_true, Bool.false_or] at hacc
        have hqAcc : q ∈ (ctx.accStatesForFiller.getD f #[]).toList := mem_of_contains_array hacc
        rcases (hact_iff w).mp hwAct with ⟨hwlt, hwSt, hwNd⟩ | ⟨hge, hlt⟩
        · rw [hlab_lt w hwlt] at hfMem
          have hwCanSt : ctx.stCanonArr.getD w w = w :=
            (hstCanEq w hwSt).trans ((hcanonGraftLt w hwSt hwNd).symm.trans hwCan)
          have h1 := parAllRangeC_sound hwitBaseOk w hwlt
          rw [isActiveB_iff.mpr hwSt, hwCanSt] at h1
          simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
          have h2 := array_all_sound h1 f ((hcl.labelListIff w hwSt f).mpr hfMem)
          have h3 := array_all_sound h2 q hqAcc
          exact .inl ⟨hwlt, Std.HashSet.contains_iff_mem.mp h3⟩
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, w = n + u := ⟨w - n, by omega, by omega⟩
          rw [hlab_ge u hu] at hfMem
          have huCan : locTbl.canonArr.getD u (.localNode u) = .localNode u := by
            have hcu := hlocCanGraft auto hautoEq u hu
            rw [hcu.1] at hwCan
            cases hte : locTbl.canonArr.getD u (.localNode u) with
            | satNode r0 =>
              have := hcu.2.2 r0 hte; rw [hte] at hwCan; simp only [resolveTarget] at hwCan; omega
            | localNode u1 =>
              rw [hte] at hwCan; simp only [resolveTarget] at hwCan
              have : u1 = u := by omega
              rw [this]
          have h1 := allRange_sound hlocBaseOk u hu
          simp only [huCan, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1
          have h2 := array_all_sound h1 f ((hlocSync u hu).1 f |>.mpr hfMem)
          have h3 := array_all_sound h2 q hqAcc
          exact .inr ⟨u, hu, rfl, Std.HashSet.contains_iff_mem.mp h3⟩
      · -- Backward step closure
        intro w w' a q q' hwAct hwCan hw'Act hw'Can hreach hstep hautoStep hBw'
        have ⟨_, hqRel, hqlt⟩ := hreachInfo q hreach
        have hqInRev : q ∈ ((ctx.revStepMap.getD q' {}).getD a #[]).toList := by
          have ⟨hmemL, _⟩ := hcert.wf.stepMemList q hqlt a q' hautoStep
          exact mem_of_contains_array (array_all_sound (allRange_sound hrevStepOk q hqlt) (a, q') hmemL)
        rcases hBw' with ⟨hw'lt, hwit⟩ | ⟨u', hu', rfl, hwit⟩
        · -- `w' < n` and `f ∈ ctx.witnessedAt[(w', q')]`
          have ⟨hw'St, hw'Nd⟩ : ActiveNode st crit w' ∧ isDeactivated g w' = false := by
            rcases (hact_iff w').mp hw'Act with ⟨_, h1, h2⟩ | ⟨hge, _⟩
            · exact ⟨h1, h2⟩
            · omega
          have hw'CanSt : canonNom c st crit w' = w' := (hcanonGraftLt w' hw'St hw'Nd).symm.trans hw'Can
          obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          rcases hstep with ⟨rfl, hlo⟩ | ⟨x, hxAct, hxCan, hin⟩ | ⟨e, he, htAct, htCan, rfl⟩
          · rw [hlo_lt w hw'lt] at hlo
            have h1 := allStCanonRevGraphSteps_sound c hstCanEq hstMem
              (parAllHashMap_sound hwitStepOk (w, q') fs hget) (.inl ⟨rfl, hlo⟩)
            rw [isActiveB_iff.mpr hw'St, hstCanEq w hw'St, hw'CanSt, beq_self_eq_true,
              Bool.and_self, Bool.not_true, Bool.false_or] at h1
            have h2 := allHashSet_sound (array_all_sound h1 q hqInRev) f hfMem
            exact .inl ⟨hw'lt, Std.HashSet.contains_iff_mem.mp h2⟩
          · rcases (hact_iff x).mp hxAct with ⟨hxlt, hxSt, hxNd⟩ | ⟨hge, hlt⟩
            · have hxCanSt : canonNom c st crit x = w' := (hcanonGraftLt x hxSt hxNd).symm.trans hxCan
              simp only [graftState] at hin
              rw [mem_graftInn_lt hxlt] at hin
              rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
              · have hwlt : w < n := ((hstNodeV x hxSt).2.2.1 (a, w) hinSt).1
                rcases (hact_iff w).mp hwAct with ⟨_, hwSt, hwNd⟩ | ⟨hge', _⟩
                · have hwCanSt : canonNom c st crit w = w := (hcanonGraftLt w hwSt hwNd).symm.trans hwCan
                  have h1 := allStCanonRevGraphSteps_sound c hstCanEq hstMem
                    (parAllHashMap_sound hwitStepOk (w', q') fs hget) (.inr (.inl ⟨x, hxSt, hxCanSt, hinSt⟩))
                  rw [isActiveB_iff.mpr hwSt, hstCanEq w hwSt, hwCanSt, beq_self_eq_true,
                    Bool.and_self, Bool.not_true, Bool.false_or] at h1
                  have h2 := allHashSet_sound (array_all_sound h1 q hqInRev) f hfMem
                  exact .inl ⟨hwlt, Std.HashSet.contains_iff_mem.mp h2⟩
                · omega
              · have hpair1 : a = e.role := (Prod.mk.inj hpair).1
                have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
                subst hpair1; subst hpair2
                have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                  have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                  rw [hcu.1] at hwCan
                  cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                  | satNode r0 =>
                    have := hcu.2.2 r0 hte; rw [hte] at hwCan; simp only [resolveTarget] at hwCan; omega
                  | localNode u1 =>
                    rw [hte] at hwCan; simp only [resolveTarget] at hwCan
                    have : u1 = u₀ := by omega
                    rw [this]
                have htgCan : targetCanon ctx locTbl e.target = .satNode w' := by
                  have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                  rw [hres, hxCan] at h1
                  cases hte : targetCanon ctx locTbl e.target with
                  | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                  | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
                have h0 := allRange_sound hgraftInOk u₀ hu₀
                simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h0
                have h1 := array_all_sound h0 e he
                rw [htgCan] at h1
                have h2 := allHashSet_sound h1 q hqRel
                rw [hautoStep] at h2
                have h3 := allHashSet_sound h2 f hwit
                exact .inr ⟨u₀, hu₀, rfl, Std.HashSet.contains_iff_mem.mp h3⟩
            · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < m, x = n + u_x := ⟨x - n, by omega, by omega⟩
              simp only [graftState] at hin
              rw [mem_graftInn_ge hu_x] at hin
              obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
              have hpair1 : a = e.role := (Prod.mk.inj hpair).1
              have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
              subst hpair1; subst hpair2
              have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                rw [hcu.1] at hwCan
                cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                | satNode r0 =>
                  have := hcu.2.2 r0 hte; rw [hte] at hwCan; simp only [resolveTarget] at hwCan; omega
                | localNode u1 =>
                  rw [hte] at hwCan; simp only [resolveTarget] at hwCan
                  have : u1 = u₀ := by omega
                  rw [this]
              have htgCan : targetCanon ctx locTbl e.target = .satNode w' := by
                have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                rw [hres, hxCan] at h1
                cases hte : targetCanon ctx locTbl e.target with
                | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
              have h0 := allRange_sound hgraftInOk u₀ hu₀
              simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h0
              have h1 := array_all_sound h0 e he
              rw [htgCan] at h1
              have h2 := allHashSet_sound h1 q hqRel
              rw [hautoStep] at h2
              have h3 := allHashSet_sound h2 f hwit
              exact .inr ⟨u₀, hu₀, rfl, Std.HashSet.contains_iff_mem.mp h3⟩
          · rw [hout_lt w' hw'lt] at he
            rcases (hact_iff e.target).mp htAct with ⟨_, htSt, htNd⟩ | ⟨hge, _⟩
            · have htCanSt : canonNom c st crit e.target = w := (hcanonGraftLt e.target htSt htNd).symm.trans htCan
              have hspec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo htSt
              have hwSt : ActiveNode st crit w := htCanSt ▸ hspec.1
              have hwCanSt : canonNom c st crit w = w := htCanSt ▸ hspec.2.2.2
              have h1 := allStCanonRevGraphSteps_sound c hstCanEq hstMem
                (parAllHashMap_sound hwitStepOk (w', q') fs hget) (.inr (.inr ⟨e, he, htSt, htCanSt, rfl⟩))
              rw [isActiveB_iff.mpr hwSt, hstCanEq w hwSt, hwCanSt, beq_self_eq_true,
                Bool.and_self, Bool.not_true, Bool.false_or] at h1
              have h2 := allHashSet_sound (array_all_sound h1 q hqInRev) f hfMem
              exact .inl ⟨hwSt.1, Std.HashSet.contains_iff_mem.mp h2⟩
            · have := (hcl.activeOut w' hw'St e he).1; omega
        · -- `w' = n + u'` and `f ∈ locWit[(u', q')]`
          obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          obtain ⟨tgt, hres, hstepOk, hsatLt⟩ := allLocalCanonRevGraphSteps_sound c hcl.clashedSize hcl.critSize
            hcl.outSize hgoutS hcl.loopsSize hgloS hu' hlocEdgeTgt
            (hstCanGraft auto hautoEq) (hlocCanGraft auto hautoEq)
            (allHashMap_sound hlocWitStepOk (u', q') fs hget) hstep
          cases hte : tgt with
          | localNode u =>
            rw [hte] at hres hstepOk; simp only [resolveTarget] at hres; subst hres
            have hu : u < m := by
              rcases (hact_iff (n + u)).mp hwAct with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
            have huCan : locTbl.canonArr.getD u (.localNode u) = .localNode u := by
              have hcu := hlocCanGraft auto hautoEq u hu
              rw [hcu.1] at hwCan
              cases hte2 : locTbl.canonArr.getD u (.localNode u) with
              | satNode r0 =>
                have := hcu.2.2 r0 hte2; rw [hte2] at hwCan; simp only [resolveTarget] at hwCan; omega
              | localNode u1 =>
                rw [hte2] at hwCan; simp only [resolveTarget] at hwCan
                have : u1 = u := by omega
                rw [this]
            dsimp only at hstepOk
            rw [huCan, bne_self_eq_false, Bool.false_or] at hstepOk
            have h1 := allHashSet_sound (array_all_sound hstepOk q hqInRev) f hfMem
            exact .inr ⟨u, hu, rfl, Std.HashSet.contains_iff_mem.mp h1⟩
          | satNode v0 =>
            rw [hte] at hres hstepOk; simp only [resolveTarget] at hres; subst hres
            have h1 := allHashSet_sound (array_all_sound hstepOk q hqInRev) f hfMem
            exact .inl ⟨hsatLt v0 hte, Std.HashSet.contains_iff_mem.mp h1⟩
  -- An active local parent exists whenever `locInn[u]` is non-empty
  have hlocParent : ∀ u, u < m → (!(locInn.getD u #[]).isEmpty) = true →
      ∃ ρ' w, (ρ', w) ∈ ((graftState st g).inn.getD (n + u) #[]).toList ∧
        ActiveNode (graftState st g) (graftCrit crit g) w := by
    intro u hu hne
    have hne' : (locInn.getD u #[]).toList ≠ [] := by
      intro hnil
      have : (locInn.getD u #[]) = #[] := array_eq_empty_of_toList_nil hnil
      rw [this] at hne; simp at hne
    obtain ⟨rp, hrp⟩ := List.exists_mem_of_ne_nil _ hne'
    have hb := array_all_sound (parAllRangeC_sound hlocInnBwd u hu) rp hrp
    obtain ⟨hlt, hany⟩ := Bool.and_eq_true_iff.mp hb
    have hlt' : rp.2 < m := decide_eq_true_eq.mp hlt
    obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hany
    obtain ⟨hrole, htgt⟩ := Bool.and_eq_true_iff.mp hec
    have he₀ : (g.out.getD rp.2 #[])[idx] ∈ (g.out.getD rp.2 #[]).toList :=
      Array.mem_def.mp (Array.getElem_mem hidx)
    refine ⟨rp.1, n + rp.2, ?_, (hact_iff _).mpr (.inr ⟨by omega, by omega⟩)⟩
    simp only [graftState]
    rw [mem_graftInn_ge hu]
    refine ⟨rp.2, hlt', _, he₀, ?_, ?_⟩
    · rw [beq_iff_eq.mp htgt]; rfl
    · rw [beq_iff_eq.mp hrole]
  -- Saturation nodes failing `rootOkB` are listed in `ctx.stPredSet` ...
  have hpredMem : ∀ v, ActiveNode st crit v → rootOkB c c.index st crit v = false → v ∈ ctx.stPredSet := by
    intro v hv hr
    have hv1 := parAllRangeC_sound hstNodesOk v hv.1
    rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at hv1
    simp only [Bool.and_eq_true] at hv1
    have h1 := hv1.1.1.1.1.1
    rw [hr, Bool.false_or] at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  -- ... and keep predecessor witnessing in the grafted graph (`predOk`).
  have hpredXfer : ∀ v, v < n → ActiveNode st crit v → isDeactivated g v = false →
      rootOkB c c.index st crit v = false → ∀ ρ f, PredSome c st crit v ρ f →
      PredSome c (graftState st g) (graftCrit crit g) v ρ f := by
    intro v hvlt hvSt hvNd hr ρ f hps
    obtain ⟨hnn, _, hall⟩ := hps
    have h1 := allHashSet_sound hpredOk v (hpredMem v hvSt hr)
    rw [hvNd, Bool.false_or] at h1
    obtain ⟨hno, hex⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex
    obtain ⟨hqa, hqnd⟩ := Bool.and_eq_true_iff.mp hcond
    have hq : (st.inn.getD v #[])[idx] ∈ (st.inn.getD v #[]).toList :=
      Array.mem_def.mp (Array.getElem_mem hidx)
    have hqAct := isActiveB_iff.mp hqa
    refine ⟨fun h => hnn ((hasPosNom_graft_lt c hcl.labelsSize hvlt).mp h),
      ⟨(st.inn.getD v #[])[idx].1, (st.inn.getD v #[])[idx].2, ?_,
        (hact_iff _).mpr (.inl ⟨hqAct.1, hqAct, by simpa using hqnd⟩)⟩, ?_⟩
    · simp only [graftState]; rw [mem_graftInn_lt hvlt]; exact .inl hq
    · intro ρ' w hin hwAct
      simp only [graftState] at hin
      rw [mem_graftInn_lt hvlt] at hin
      rcases hin with hin | ⟨u, hu, e, he, hres, _⟩
      · have hwlt : w < n := ((hstNodeV v hvSt).2.2.1 (ρ', w) hin).1
        rcases (hact_iff w).mp hwAct with ⟨_, hwSt, _⟩ | ⟨hge, _⟩
        · rcases hall ρ' w hin hwSt with ⟨hf, hsup | hgrp⟩
          · exact ⟨by rw [hlab_lt w hwlt]; exact hf, .inl hsup⟩
          · refine ⟨by rw [hlab_lt w hwlt]; exact hf, .inr fun e he ht => ?_⟩
            rw [hout_lt w hwlt] at he
            obtain ⟨e', he', hge', hcnt', hsup'⟩ := hgrp e he ht
            exact ⟨e', by rw [hout_lt w hwlt]; exact he', hge', hcnt', hsup'⟩
        · omega
      · exfalso
        have hu' : u < g.out.size := hgoutS ▸ hu
        have hgo : g.out.getD u #[] ∈ g.out.toList := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu', Option.getD_some]
          exact Array.mem_def.mp (Array.getElem_mem hu')
        have h2 := array_all_sound (array_all_sound hno _ hgo) e he
        rw [hres] at h2; simp at h2
  have hpredMinXfer : ∀ v, v < n → ActiveNode st crit v → isDeactivated g v = false →
      rootOkB c c.index st crit v = false → ∀ cnt ρ f, PredMin c st crit v cnt ρ f →
      PredMin c (graftState st g) (graftCrit crit g) v cnt ρ f := by
    intro v hvlt hvSt hvNd hr cnt ρ f ⟨hps, hrest⟩
    refine ⟨hpredXfer v hvlt hvSt hvNd hr ρ f hps, ?_⟩
    rcases hrest with hle | ⟨e, he, hsup, hf, hnn, hcnt⟩
    · exact .inl hle
    · have htlt := (hcl.outWf v hvSt e he).1
      exact .inr ⟨e, by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf,
        fun h => hnn ((hasPosNom_graft_lt c hcl.labelsSize htlt).mp h), hcnt⟩
  -- Generalized `someClosed` / `minClosed` (predecessor witnessing never at local node `0`)
  have hsomeGen : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ j ∈ (graftState st g).labels.getD v {}, ∀ ρ f, c.table.nodes.getD j .top = .some ρ f →
      (((ρ ∈ (graftState st g).loops.getD v {} ∧ f ∈ (graftState st g).labels.getD v {}) ∨
        ∃ e ∈ ((graftState st g).out.getD v #[]).toList,
          ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ (graftState st g).labels.getD e.target {}) ∨
       ((v < n ∨ ∃ u, v = n + u ∧ g.mayLean allowPred u = true) ∧ PredSome c (graftState st g) (graftCrit crit g) v ρ f)) := by
    intro v hv j hj ρ f hnd
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
    · rw [hlab_lt v hvlt] at hj
      have hsrc : ((ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
          ∃ e ∈ (st.out.getD v #[]).toList,
            ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
          (rootOkB c c.index st crit v = false ∧ PredSome c st crit v ρ f) := by
        cases hr : rootOkB c c.index st crit v with
        | true => exact .inl ((rootSomeOk_of_rootOkB hcl.labelListIff hcl.activeOut hvSt hr).1 j hj ρ f hnd)
        | false =>
          rcases hcl.someClosed v hvSt j hj ρ f hnd with h | h | h
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr ⟨rfl, h⟩
      rcases hsrc with hsrc | ⟨hr, hps⟩
      rotate_left
      · exact .inr ⟨.inl hvlt, hpredXfer v hvlt hvSt hvNd hr ρ f hps⟩
      rcases hsrc with ⟨hlo, hf⟩ | ⟨e, he, hsup, hf⟩
      · exact .inl (.inl ⟨by rw [hlo_lt v hvlt]; exact hlo, by rw [hlab_lt v hvlt]; exact hf⟩)
      · have htlt := (hcl.outWf v hvSt e he).1
        exact .inl (.inr ⟨e, by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf⟩)
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hlab_ge u hu] at hj
      have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
      simp only [Bool.and_eq_true] at h1
      have hn := h1.2; rw [hnd] at hn
      rcases Bool.or_eq_true_iff.mp hn with hrest | hpred
      rotate_left
      · obtain ⟨⟨⟨hap, hnoNomB⟩, hincNe⟩, hincAll⟩ := by
          simpa only [Bool.and_eq_true] using hpred
        refine .inr ⟨.inr ⟨u, rfl, hap⟩, fun hnomU => ?_,
          hlocParent u hu hincNe, ?_⟩
        · have h1 := (hasPosNomList_iff c (hlocSync u hu).1).mpr
            ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnomU)
          rw [h1] at hnoNomB; cases hnoNomB
        · intro ρ' w hin _
          simp only [graftState] at hin
          rw [mem_graftInn_ge hu] at hin
          obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
          have hpair1 : ρ' = e.role := (Prod.mk.inj hpair).1
          have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
          subst hpair1; subst hpair2
          have htb := hlocEdgeBounds u₀ hu₀ e he
          have hinc : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
            cases hte : e.target with
            | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
            | localNode u' =>
              rw [hte] at htb hres; simp only [resolveTarget] at hres
              have : u' = u := by omega
              subst this; exact htb.2
          unfold checkLocalPredSome at hincAll
          have hi := array_all_sound hincAll (e.role, u₀) hinc
          obtain ⟨hf, hsupOr⟩ := Bool.and_eq_true_iff.mp hi
          refine ⟨by rw [hlab_ge u₀ hu₀]; exact Std.HashSet.contains_iff_mem.mp hf, ?_⟩
          rcases Bool.or_eq_true_iff.mp hsupOr with hsup | hgrpAll
          · exact .inl (mem_of_contains_array hsup)
          · refine .inr fun eG heG htG => ?_
            rw [hout_ge u₀ hu₀, Array.toList_map] at heG
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp heG
            have h0 := array_all_sound hgrpAll e0 he0
            have ht0 : e0.target = .localNode u := by
              cases hte0 : e0.target with
              | satNode v' =>
                have hltV := hlocEdgeBounds u₀ hu₀ e0 he0
                rw [hte0] at hltV
                simp only [toWitnessEdge, resolveTarget, hte0] at htG; omega
              | localNode u' =>
                simp only [toWitnessEdge, resolveTarget, hte0] at htG
                have : u' = u := by omega
                subst this; rfl
            rw [ht0] at h0; simp only [bne_self_eq_false, Bool.false_or] at h0
            obtain ⟨idx', hidx', hec'⟩ := Array.any_eq_true.mp h0
            have he0' : (g.out.getD u₀ #[])[idx'] ∈ (g.out.getD u₀ #[]).toList :=
              Array.mem_def.mp (Array.getElem_mem hidx')
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hec'
            refine ⟨toWitnessEdge n (g.out.getD u₀ #[])[idx'], ?_, hec'.1.1, hec'.1.2, mem_of_contains_array hec'.2⟩
            rw [hout_ge u₀ hu₀, Array.toList_map]; exact List.mem_map_of_mem he0'
      rcases Bool.or_eq_true_iff.mp hrest with hlo | hex
      · obtain ⟨hl, hf⟩ := Bool.and_eq_true_iff.mp hlo
        exact .inl (.inl ⟨by rw [hlo_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hl,
                    by rw [hlab_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hf⟩)
      · obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hex
        have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
          Array.mem_def.mp (Array.getElem_mem hidx)
        obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hec
        refine .inl (.inr ⟨toWitnessEdge n (g.out.getD u #[])[idx], ?_, mem_of_contains_array hsup, ?_⟩)
        · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
        · simp only [toWitnessEdge]; rw [htargetLab u hu _ he₀]; exact Std.HashSet.contains_iff_mem.mp hf
  have hminGen : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ j ∈ (graftState st g).labels.getD v {}, ∀ cnt ρ f, c.table.nodes.getD j .top = .min cnt ρ f → cnt ≥ 1 →
      (MinOld c (graftState st g) (graftCrit crit g) v cnt ρ f ∨
        ((v < n ∨ ∃ u, v = n + u ∧ g.mayLean allowPred u = true) ∧ PredMin c (graftState st g) (graftCrit crit g) v cnt ρ f)) := by
    intro v hv j hj cnt ρ f hnd hge1
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
    · rw [hlab_lt v hvlt] at hj
      have hsrc : MinOld c st crit v cnt ρ f ∨ (rootOkB c c.index st crit v = false ∧ PredMin c st crit v cnt ρ f) := by
        cases hr : rootOkB c c.index st crit v with
        | true => exact .inl ((rootSomeOk_of_rootOkB hcl.labelListIff hcl.activeOut hvSt hr).2 j hj cnt ρ f hnd hge1)
        | false => exact (hcl.minClosed v hvSt j hj cnt ρ f hnd hge1).imp id (fun h => ⟨rfl, h⟩)
      rcases hsrc with hsrc | ⟨hr, hpm⟩
      rotate_left
      · exact .inr ⟨.inl hvlt, hpredMinXfer v hvlt hvSt hvNd hr cnt ρ f hpm⟩
      refine .inl ?_
      rcases hsrc with
        ⟨rfl, hlo, hf⟩ | ⟨rfl, e, he, hsup, hf⟩ | ⟨e, he, hr, hf, hcnt⟩ |
        ⟨es, esNom, hndG, hesOk, hndN, hesNomOk, hsum⟩
      · exact .inl ⟨rfl, by rw [hlo_lt v hvlt]; exact hlo, by rw [hlab_lt v hvlt]; exact hf⟩
      · have htlt := (hcl.outWf v hvSt e he).1
        exact .inr (.inl ⟨rfl, e, by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf⟩)
      · exact .inr (.inr (.inl ⟨e, by rw [hout_lt v hvlt]; exact he, hr, hf, hcnt⟩))
      · refine .inr (.inr (.inr ⟨es, esNom, hndG, fun e heEs => ?_, ?_, fun e heEs => ?_, hsum⟩))
        · obtain ⟨he, hsup, hf, hnom⟩ := hesOk e heEs
          have htlt := (hcl.outWf v hvSt e he).1
          refine ⟨by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf, ?_⟩
          intro hnomG
          exact hnom ((hasPosNom_graft_lt c hcl.labelsSize htlt).mp hnomG)
        · have hmapEq : esNom.map (fun e => canonNom c (graftState st g) (graftCrit crit g) e.target) =
              esNom.map (fun e => canonNom c st crit e.target) := by
            refine List.map_congr_left fun e heEs => ?_
            obtain ⟨he, _, _, _⟩ := hesNomOk e heEs
            have hactT := hcl.activeOut v hvSt e he
            have hndT : isDeactivated g e.target = false := by
              cases hd : isDeactivated g e.target with
              | false => rfl
              | true =>
                exfalso
                have hni : ∀ pair ∈ (st.inn.getD e.target #[]).toList,
                    pair.2 = e.target ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true := by
                  unfold isDeactivated at hd
                  rcases Bool.or_eq_true_iff.mp hd with hovB | hcont
                  · unfold isOverridden at hovB
                    cases hov : overrideLookup g.nomOverrides e.target with
                    | none => rw [hov] at hovB; cases hovB
                    | some u => exact (hovEntry e.target u hov).2.1
                  · exact (hdeactEntry e.target (mem_of_contains_array hcont)).2.1
                have hinn := (hcl.outWf v hvSt e he).2.2.2.1
                rcases hni (e.role, v) hinn with hvEq | hnotAct | hvDeact
                · dsimp only at hvEq
                  rw [hvEq, hd] at hvNd; cases hvNd
                · exact hnotAct hvSt
                · dsimp only at hvDeact
                  rw [hvDeact] at hvNd; cases hvNd
            exact hcanonGraftLt e.target hactT hndT
          rw [hmapEq]; exact hndN
        · obtain ⟨he, hsup, hf, hnom⟩ := hesNomOk e heEs
          have htlt := (hcl.outWf v hvSt e he).1
          exact ⟨by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf,
            (hasPosNom_graft_lt c hcl.labelsSize htlt).mpr hnom⟩
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hlab_ge u hu] at hj
      have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
      simp only [Bool.and_eq_true] at h1
      have hn := h1.2; rw [hnd] at hn; unfold checkLocalMinWitness at hn; dsimp only at hn
      rw [ite_eq_right (by simp; omega)] at hn
      rcases Bool.or_eq_true_iff.mp hn with hn | hpredM
      rotate_left
      · obtain ⟨⟨⟨⟨hap, hnoNomB⟩, hincNe⟩, hincAll⟩, hedgeB⟩ := by
          simpa only [Bool.and_eq_true] using hpredM
        refine .inr ⟨.inr ⟨u, rfl, hap⟩, ⟨fun hnomU => ?_,
          hlocParent u hu hincNe, ?_⟩, ?_⟩
        · have h1 := (hasPosNomList_iff c (hlocSync u hu).1).mpr
            ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnomU)
          rw [h1] at hnoNomB; cases hnoNomB
        · intro ρ' w hin _
          simp only [graftState] at hin
          rw [mem_graftInn_ge hu] at hin
          obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
          have hpair1 : ρ' = e.role := (Prod.mk.inj hpair).1
          have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
          subst hpair1; subst hpair2
          have htb := hlocEdgeBounds u₀ hu₀ e he
          have hinc : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
            cases hte : e.target with
            | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
            | localNode u' =>
              rw [hte] at htb hres; simp only [resolveTarget] at hres
              have : u' = u := by omega
              subst this; exact htb.2
          unfold checkLocalPredSome at hincAll
          have hi := array_all_sound hincAll (e.role, u₀) hinc
          obtain ⟨hf, hsupOr⟩ := Bool.and_eq_true_iff.mp hi
          refine ⟨by rw [hlab_ge u₀ hu₀]; exact Std.HashSet.contains_iff_mem.mp hf, ?_⟩
          rcases Bool.or_eq_true_iff.mp hsupOr with hsup | hgrpAll
          · exact .inl (mem_of_contains_array hsup)
          · refine .inr fun eG heG htG => ?_
            rw [hout_ge u₀ hu₀, Array.toList_map] at heG
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp heG
            have h0 := array_all_sound hgrpAll e0 he0
            have ht0 : e0.target = .localNode u := by
              cases hte0 : e0.target with
              | satNode v' =>
                have hltV := hlocEdgeBounds u₀ hu₀ e0 he0
                rw [hte0] at hltV
                simp only [toWitnessEdge, resolveTarget, hte0] at htG; omega
              | localNode u' =>
                simp only [toWitnessEdge, resolveTarget, hte0] at htG
                have : u' = u := by omega
                subst this; rfl
            rw [ht0] at h0; simp only [bne_self_eq_false, Bool.false_or] at h0
            obtain ⟨idx', hidx', hec'⟩ := Array.any_eq_true.mp h0
            have he0' : (g.out.getD u₀ #[])[idx'] ∈ (g.out.getD u₀ #[]).toList :=
              Array.mem_def.mp (Array.getElem_mem hidx')
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hec'
            refine ⟨toWitnessEdge n (g.out.getD u₀ #[])[idx'], ?_, hec'.1.1, hec'.1.2, mem_of_contains_array hec'.2⟩
            rw [hout_ge u₀ hu₀, Array.toList_map]; exact List.mem_map_of_mem he0'
        · rcases Bool.or_eq_true_iff.mp hedgeB with hle | hex
          · exact .inl (decide_eq_true_eq.mp hle)
          · obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hex
            have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
              Array.mem_def.mp (Array.getElem_mem hidx)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hec
            obtain ⟨⟨⟨hnomT, hsup⟩, hf⟩, hcnt⟩ := hec
            refine .inr ⟨toWitnessEdge n (g.out.getD u #[])[idx], ?_, mem_of_contains_array hsup, ?_, ?_, hcnt⟩
            · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
            · simp only [toWitnessEdge]; rw [htargetLab u hu _ he₀]; exact Std.HashSet.contains_iff_mem.mp hf
            · intro hnomG
              have htrue := (htargetNom_iff u hu _ he₀).mpr hnomG
              cases ht : (g.out.getD u #[])[idx].target <;> simp only [ht, localTargetHasNom] at htrue hnomT <;>
                (rw [htrue] at hnomT; cases hnomT)
      refine .inl ?_
      rcases Bool.or_eq_true_iff.mp hn with h123 | h4
      · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
        · rcases Bool.or_eq_true_iff.mp h12 with hlo | hex
          · simp only [Bool.and_eq_true, beq_iff_eq] at hlo
            exact .inl ⟨hlo.1.1, by rw [hlo_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hlo.1.2,
                        by rw [hlab_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hlo.2⟩
          · obtain ⟨hc1, hex⟩ := Bool.and_eq_true_iff.mp hex
            obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hex
            have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
              Array.mem_def.mp (Array.getElem_mem hidx)
            obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hec
            refine .inr (.inl ⟨beq_iff_eq.mp hc1, toWitnessEdge n (g.out.getD u #[])[idx], ?_,
              mem_of_contains_array hsup, ?_⟩)
            · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
            · simp only [toWitnessEdge]; rw [htargetLab u hu _ he₀]; exact Std.HashSet.contains_iff_mem.mp hf
        · obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp h3
          have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
            Array.mem_def.mp (Array.getElem_mem hidx)
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hec
          refine .inr (.inr (.inl ⟨toWitnessEdge n (g.out.getD u #[])[idx], ?_, hec.1.1, hec.1.2, hec.2⟩))
          rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
      · let okE : LocalEdge → Bool := fun e =>
          !(match e.target with
            | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
            | .satNode v' => ctx.stHasNom.getD v' false) &&
          (c.index.superRoles.getD e.role #[]).contains ρ &&
          (match e.target with
           | .localNode u' => g.labels.getD u' {}
           | .satNode v' => st.labels.getD v' {}).contains f
        let keyNom : LocalEdge → Nat := fun e => match e.target with
          | .localNode u' => resolveTarget n (localCanon c st crit g u')
          | .satNode v' => canonNom c st crit v'
        let okNom : LocalEdge → Bool := fun e =>
          (match e.target with
            | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
            | .satNode v' => ctx.stHasNom.getD v' false) &&
          (c.index.superRoles.getD e.role #[]).contains ρ &&
          (match e.target with
           | .localNode u' => g.labels.getD u' {}
           | .satNode v' => st.labels.getD v' {}).contains f
        let rawEs := collectMinWitnesses [] okE (g.out.getD u #[]).toList
        let rawNomEs := collectMinNomWitnesses [] keyNom okNom (g.out.getD u #[]).toList
        have hsumRaw : rawEs.foldl (fun acc e => acc + e.count) 0 + rawNomEs.length ≥ cnt :=
          decide_eq_true_eq.mp h4
        obtain ⟨hndRaw, hmemRaw⟩ := collectMinWitnesses_spec okE (g.out.getD u #[]).toList []
        obtain ⟨hndNomRaw, hmemNomRaw⟩ := collectMinNomWitnesses_spec keyNom okNom (g.out.getD u #[]).toList []
        refine .inr (.inr (.inr ⟨rawEs.map (toWitnessEdge n), rawNomEs.map (toWitnessEdge n),
          ?_, ?_, ?_, ?_, ?_⟩))
        · rw [List.map_map]; exact hndRaw
        · intro e he
          obtain ⟨e₀, he₀Raw, rfl⟩ := List.mem_map.mp he
          obtain ⟨he₀, hok₀, _⟩ := hmemRaw e₀ he₀Raw
          simp only [okE, Bool.and_eq_true] at hok₀
          refine ⟨?_, mem_of_contains_array hok₀.1.2, ?_, ?_⟩
          · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
          · simp only [toWitnessEdge]; rw [htargetLab u hu e₀ he₀]; exact Std.HashSet.contains_iff_mem.mp hok₀.2
          · intro hnomG
            have htrue := (htargetNom_iff u hu e₀ he₀).mpr hnomG
            rw [htrue] at hok₀; cases hok₀.1.1
        · rw [List.map_map]
          have hmapEq : rawNomEs.map ((fun e => canonNom c (graftState st g) (graftCrit crit g) e.target) ∘ toWitnessEdge n) =
              rawNomEs.map keyNom := by
            refine List.map_congr_left fun e₀ he₀Raw => ?_
            obtain ⟨he₀, _, _⟩ := hmemNomRaw e₀ he₀Raw
            simp only [Function.comp, toWitnessEdge, keyNom]
            cases htgt : e₀.target with
            | localNode u' =>
              have ht := hlocEdgeTgt u hu e₀ he₀
              rw [htgt] at ht
              exact (resolveTarget_localCanon c hcl.clashedSize hcl.critSize hcl.labelListSize hgllS hcl.nodeOfWf ht.1).symm
            | satNode v' =>
              have ht := hlocEdgeTgt u hu e₀ he₀
              rw [htgt] at ht
              exact hcanonGraftLt v' ht.1 ht.2
          rw [hmapEq]; exact hndNomRaw
        · intro e he
          obtain ⟨e₀, he₀Raw, rfl⟩ := List.mem_map.mp he
          obtain ⟨he₀, hok₀, _⟩ := hmemNomRaw e₀ he₀Raw
          simp only [okNom, Bool.and_eq_true] at hok₀
          refine ⟨?_, mem_of_contains_array hok₀.1.2, ?_, ?_⟩
          · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
          · simp only [toWitnessEdge]; rw [htargetLab u hu e₀ he₀]; exact Std.HashSet.contains_iff_mem.mp hok₀.2
          · exact (htargetNom_iff u hu e₀ he₀).mp hok₀.1.1
        · rw [List.foldl_map, List.length_map]; exact hsumRaw
  -- 3. Construct `SatClosed c (graftState st g) (graftCrit crit g)`
  refine ⟨{
    labelsSize := by simp [graftState, hcl.labelsSize, hglabS]
    labelListSize := by simp [graftState, hcl.labelListSize, hgllS]
    outSize := by simp [graftState, hcl.outSize, hgoutS]
    innSize := by simp [graftState, graftInn]
    loopsSize := by simp [graftState, hcl.loopsSize, hgloS]
    clashedSize := by simp [graftState, hcl.clashedSize]
    critSize := by simp [graftCrit, graftState, hcl.critSize]
    nodeOfWf := by
      intro k v hno
      simp only [graftState, graftNodeOf_getElem?, Option.map_eq_some_iff] at hno
      obtain ⟨v0, hno0, rfl⟩ := hno
      obtain ⟨hvlt, hrep⟩ := hcl.nodeOfWf k v0 hno0
      cases hov : overrideLookup g.nomOverrides v0 with
      | none =>
        exact ⟨by simp [graftState]; omega, (hrep_lt v0 hvlt).trans hrep⟩
      | some u =>
        obtain ⟨_, _, _, hult, hrepEq, _⟩ := hovEntry v0 u hov
        exact ⟨by simp [graftState]; omega, (hrep_ge u hult).trans (hrepEq.trans hrep)⟩
    labelInBounds := by
      intro v hv j hj
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.labelInBounds v hvSt j hj
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj; exact (hlocSync u hu).2.1 j hj
    repInLabels := by
      intro v hv
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hrep_lt v hvlt, hlab_lt v hvlt]; exact hcl.repInLabels v hvSt
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hrep_ge u hu, hlab_ge u hu]; exact (hlocSync u hu).2.2.1
    topInLabels := by
      intro v hv j hj
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt]; exact hcl.topInLabels v hvSt j hj
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu]; exact (hlocSync u hu).2.2.2 j hj
    labelListIff := hgraftLabelListIff
    outWf := by
      intro v hv e he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he
        obtain ⟨htlt, hrlt, hcnt, hinn, hfil⟩ := hcl.outWf v hvSt e he
        refine ⟨by simp [graftState]; omega, hrlt, hcnt, ?_, ?_⟩
        · simp only [graftState]; exact (mem_graftInn_lt htlt).mpr (.inl hinn)
        · rw [hlab_lt e.target htlt]; exact hfil
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hedges := (hnodeU u hu).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        have he1 := array_all_sound hedges.1.1 e₀ he₀
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he1
        have htb := hlocEdgeBounds u hu e₀ he₀
        have htlt : resolveTarget n e₀.target < (graftState st g).rep.size := by
          simp only [graftState, Array.size_append]
          cases hte : e₀.target with
          | localNode u' => rw [hte] at htb; simp only [resolveTarget]; omega
          | satNode v' => rw [hte] at htb; simp only [resolveTarget]; omega
        refine ⟨htlt, he1.1.1.1.1.1, he1.1.1.1.1.2, ?_, ?_⟩
        · simp only [graftState, toWitnessEdge]
          cases hte : e₀.target with
          | localNode u' =>
            rw [hte] at htb
            simp only [resolveTarget]
            exact (mem_graftInn_ge htb.1).mpr ⟨u, hu, e₀, he₀, by simp [hte, resolveTarget], rfl⟩
          | satNode v' =>
            rw [hte] at htb
            simp only [resolveTarget]
            exact (mem_graftInn_lt htb).mpr (.inr ⟨u, hu, e₀, he₀, by simp [hte, resolveTarget], rfl⟩)
        · simp only [toWitnessEdge]
          rw [htargetLab u hu e₀ he₀]
          exact Std.HashSet.contains_iff_mem.mp he1.1.1.1.2
    groupTargetEq := by
      intro v hv e₁ he₁ e₂ he₂ hgrp
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he₁ he₂
        exact hcl.groupTargetEq v hvSt e₁ he₁ e₂ he₂ hgrp
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he₁ he₂
        obtain ⟨a₁, ha₁, rfl⟩ := he₁
        obtain ⟨a₂, ha₂, rfl⟩ := he₂
        have hedges := (hnodeU u hu).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        have h1 := array_all_sound (array_all_sound hedges.1.2 a₁ ha₁) a₂ ha₂
        simp only [toWitnessEdge] at hgrp ⊢
        rw [hgrp, bne_self_eq_false, Bool.false_or] at h1
        rw [beq_iff_eq.mp h1]
    activeOut := by
      intro v hv e he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNotDeact⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he
        have ha := hcl.activeOut v hvSt e he
        have htNotDeact : isDeactivated g e.target = false := by
          cases hd : isDeactivated g e.target with
          | false => rfl
          | true =>
            exfalso
            have hni : ∀ pair ∈ (st.inn.getD e.target #[]).toList,
                pair.2 = e.target ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true := by
              unfold isDeactivated at hd
              rcases Bool.or_eq_true_iff.mp hd with hovB | hcont
              · unfold isOverridden at hovB
                cases hov : overrideLookup g.nomOverrides e.target with
                | none => rw [hov] at hovB; cases hovB
                | some u => exact (hovEntry e.target u hov).2.1
              · exact (hdeactEntry e.target (mem_of_contains_array hcont)).2.1
            have hinn := (hcl.outWf v hvSt e he).2.2.2.1
            rcases hni (e.role, v) hinn with hvEq | hnotAct | hvDeact
            · dsimp only at hvEq
              rw [hvEq, hd] at hvNotDeact; cases hvNotDeact
            · exact hnotAct hvSt
            · dsimp only at hvDeact
              rw [hvDeact] at hvNotDeact; cases hvNotDeact
        exact (hact_iff e.target).mpr (.inl ⟨ha.1, ha, htNotDeact⟩)
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have ht := hlocEdgeTgt u hu e₀ he₀
        simp only [toWitnessEdge]
        cases hte : e₀.target with
        | localNode u' =>
          rw [hte] at ht; simp only [resolveTarget]
          exact (hact_iff (n + u')).mpr (.inr ⟨by omega, by omega⟩)
        | satNode v' =>
          rw [hte] at ht; simp only [resolveTarget]
          exact (hact_iff v').mpr (.inl ⟨ht.1.1, ht.1, ht.2⟩)
    loopsWf := by
      intro v hv ρ hρ
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hρ; exact hcl.loopsWf v hvSt ρ hρ
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hρ
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := allHashSet_sound hlo.1.1.1.1.1.1.2 ρ hρ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.1.1
    loopsUpClosed := by
      intro v hv ρ hρ s hs
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hρ ⊢; exact hcl.loopsUpClosed v hvSt ρ hρ s hs
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hρ ⊢
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := allHashSet_sound hlo.1.1.1.1.1.1.2 ρ hρ
        simp only [Bool.and_eq_true] at h1
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.2 s hs)
    loopsInvClosed := by
      intro v hv ρ hρ
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hρ ⊢; exact hcl.loopsInvClosed v hvSt ρ hρ
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hρ ⊢
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := allHashSet_sound hlo.1.1.1.1.1.1.2 ρ hρ
        simp only [Bool.and_eq_true] at h1
        exact Std.HashSet.contains_iff_mem.mp h1.2
    loopsReflexive := by
      intro v hv r hr ρ hlk
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt]; exact hcl.loopsReflexive v hvSt r hr ρ hlk
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu]
        have hch := List.all_eq_true.mp hchRef r hr
        rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound hlo.1.1.1.1.1.2 ρ (mem_of_contains_array hch))
    loopsIrref := by
      intro v hv r hr ρ hlk hmem
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hmem; exact hcl.loopsIrref v hvSt r hr ρ hlk hmem
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hmem
        have hch := List.all_eq_true.mp hchIrr r hr
        rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := array_all_sound hlo.1.1.1.1.2 ρ (mem_of_contains_array hch)
        rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
    loopsAsym := by
      intro v hv r hr ρ hlk hmem
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hmem; exact hcl.loopsAsym v hvSt r hr ρ hlk hmem
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hmem
        have hch := List.all_eq_true.mp hchAsy r hr
        rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := array_all_sound hlo.1.1.1.2 ρ (mem_of_contains_array hch)
        rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
    loopsDisj := by
      intro v hv rs hrs a b hlka hlkb ⟨ha, hb⟩
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at ha hb; exact hcl.loopsDisj v hvSt rs hrs a b hlka hlkb ⟨ha, hb⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at ha hb
        have hch := List.all_eq_true.mp hchDisj rs hrs
        rw [hlka, hlkb] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := array_all_sound hlo.1.1.2 (a, b) (mem_of_contains_array hch)
        rw [Std.HashSet.contains_iff_mem.mpr ha, Std.HashSet.contains_iff_mem.mpr hb] at h1; cases h1
    edgeAsym := by
      intro v hv e he r hr ρ hlk ⟨h1, h2⟩
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he; exact hcl.edgeAsym v hvSt e he r hr ρ hlk ⟨h1, h2⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hch := List.all_eq_true.mp hchAsy r hr; rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have he1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (array_all_sound hlo.1.2 e₀ he₀)).1).1
        have h3 := array_all_sound he1.1 ρ (mem_of_contains_array hch)
        simp only [toWitnessEdge] at h1 h2
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
            Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at h3
        cases h3
    edgeDisj := by
      intro v hv e he rs hrs a b hlka hlkb
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he; exact hcl.edgeDisj v hvSt e he rs hrs a b hlka hlkb
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hch := List.all_eq_true.mp hchDisj rs hrs; rw [hlka, hlkb] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have he1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (array_all_sound hlo.1.2 e₀ he₀)).1).1
        have h3 := Bool.and_eq_true_iff.mp (array_all_sound he1.2 (a, b) (mem_of_contains_array hch))
        simp only [toWitnessEdge]
        constructor
        · rintro ⟨h1, h2⟩
          have hc := h3.1
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
              Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc; cases hc
        · rintro ⟨h1, h2⟩
          have hc := h3.2
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
              Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc; cases hc
    groupCharNoConflict := by
      intro v hv e₁ he₁ e₂ he₂ hgrp hne
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he₁ he₂
        exact hcl.groupCharNoConflict v hvSt e₁ he₁ e₂ he₂ hgrp hne
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he₁ he₂
        obtain ⟨a₁, ha₁, rfl⟩ := he₁
        obtain ⟨a₂, ha₂, rfl⟩ := he₂
        have haNe : a₁ ≠ a₂ := fun heq => hne (congrArg (toWitnessEdge n) heq)
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have hg1 := array_all_sound (array_all_sound hlo.2 a₁ ha₁) a₂ ha₂
        simp only [toWitnessEdge] at hgrp ⊢
        rw [hgrp, bne_self_eq_false, beq_eq_false_iff_ne.mpr haNe, Bool.false_or, Bool.false_or] at hg1
        obtain ⟨hgAsy, hgDisj⟩ := Bool.and_eq_true_iff.mp hg1
        refine ⟨?_, ?_⟩
        · intro r hr ρ hlk ⟨h1, h2⟩
          have hch := List.all_eq_true.mp hchAsy r hr; rw [hlk] at hch
          have hc := array_all_sound hgAsy ρ (mem_of_contains_array hch)
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
              Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc; cases hc
        · intro rs hrs a b hlka hlkb
          have hch := List.all_eq_true.mp hchDisj rs hrs; rw [hlka, hlkb] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hgDisj (a, b) (mem_of_contains_array hch))
          constructor
          · rintro ⟨h1, h2⟩
            have hc1 := hc.1
            rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
                Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc1; cases hc1
          · rintro ⟨h1, h2⟩
            have hc2 := hc.2
            rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
                Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc2; cases hc2
    nomEdgeNoChar := by
      have hnotDeactOut : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
          ∀ e ∈ (st.out.getD v #[]).toList, isDeactivated g e.target = false := by
        intro v hvSt hvNotDeact e he
        have ha := hcl.activeOut v hvSt e he
        cases hd : isDeactivated g e.target with
        | false => rfl
        | true =>
          exfalso
          have hni : ∀ pair ∈ (st.inn.getD e.target #[]).toList,
              pair.2 = e.target ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true := by
            unfold isDeactivated at hd
            rcases Bool.or_eq_true_iff.mp hd with hovB | hcont
            · unfold isOverridden at hovB
              cases hov : overrideLookup g.nomOverrides e.target with
              | none => rw [hov] at hovB; cases hovB
              | some u => exact (hovEntry e.target u hov).2.1
            · exact (hdeactEntry e.target (mem_of_contains_array hcont)).2.1
          have hinn := (hcl.outWf v hvSt e he).2.2.2.1
          rcases hni (e.role, v) hinn with hvEq | hnotAct | hvDeact
          · dsimp only at hvEq; rw [hvEq, hd] at hvNotDeact; cases hvNotDeact
          · exact hnotAct hvSt
          · dsimp only at hvDeact; rw [hvDeact] at hvNotDeact; cases hvNotDeact
      have hlocNoChar : ∀ u (hu : u < m) (e₀ : LocalEdge), e₀ ∈ (g.out.getD u #[]).toList →
          (hasPosNom c (graftState st g) (resolveTarget n e₀.target) ∨
            (hasPosNom c (graftState st g) (n + u) ∧ (match e₀.target with | .satNode _ => true | .localNode _ => false) = true)) →
          (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
            ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList) ∧
          (∀ rs ∈ p.chars.disjoint, ∀ a b,
            c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
            a ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            b ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD a a ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD b b ∉ (c.index.superRoles.getD e₀.role #[]).toList) ∧
          (hasPosNom c (graftState st g) (n + u) →
            canonNom c (graftState st g) (graftCrit crit g) (n + u) =
              canonNom c (graftState st g) (graftCrit crit g) (resolveTarget n e₀.target) →
          (∀ r ∈ p.chars.irreflexive, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
            ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList) ∧
          (∀ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos) →
            ∀ ρ, c.table.lookupRole r = some ρ →
            ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList)) := by
        intro u hu e₀ he₀ hcond
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have hedge := Bool.and_eq_true_iff.mp (array_all_sound hlo.1.2 e₀ he₀)
        have hsc := hedge.2
        have hnc := (Bool.and_eq_true_iff.mp hedge.1).2
        have hflag : ((match e₀.target with
            | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
            | .satNode v' => ctx.stHasNom.getD v' false) ||
            (hasPosNomList c (g.labelList.getD u #[]) &&
              match e₀.target with | .satNode _ => true | .localNode _ => false)) = true := by
          rcases hcond with hnomT | ⟨hnomU, hsat⟩
          · rw [(htargetNom_iff u hu e₀ he₀).mpr hnomT]; rfl
          · have huB : hasPosNomList c (g.labelList.getD u #[]) = true :=
              (hasPosNomList_iff c (hlocSync u hu).1).mpr ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnomU)
            rw [huB, hsat]; simp
        have hnc := (Bool.or_eq_true_iff.mp hnc).resolve_left (by
          cases ht : e₀.target <;> simp only [ht] at hflag ⊢ <;> (rw [hflag]; simp))
        simp only [Bool.and_eq_true] at hnc
        obtain ⟨hncA, hncD⟩ := hnc
        refine ⟨?_, ?_, fun hnomU hcanE => ?_⟩
        rotate_left 2
        have huB : hasPosNomList c (g.labelList.getD u #[]) = true :=
          (hasPosNomList_iff c (hlocSync u hu).1).mpr ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnomU)
        have hsc := (Bool.or_eq_true_iff.mp hsc).resolve_left (by
          rw [Bool.or_eq_true, not_or]
          refine ⟨?_, ?_⟩
          · cases ht : e₀.target <;> simp only [ht] at hflag ⊢ <;> (rw [hflag]; simp)
          · rw [huB]
            cases ht : e₀.target with
            | satNode _ => simp
            | localNode u' =>
              have hu' := hlocEdgeTgt u hu e₀ he₀; rw [ht] at hu'
              rw [ht] at hcanE; simp only [resolveTarget] at hcanE
              dsimp only
              rw [resolveTarget_localCanon c hcl.clashedSize hcl.critSize hcl.labelListSize hgllS hcl.nodeOfWf hu,
                  resolveTarget_localCanon c hcl.clashedSize hcl.critSize hcl.labelListSize hgllS hcl.nodeOfWf hu'.1]
              have hcanE' : canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u) =
                  canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u') := hcanE
              simp [hcanE'])
        simp only [Bool.and_eq_true] at hsc
        obtain ⟨hncI, hncS⟩ := hsc
        refine ⟨?_, ?_⟩
        rotate_left 2
        · intro r hr ρ hlk
          have hch := List.all_eq_true.mp hchAsy r hr; rw [hlk] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hncA ρ (mem_of_contains_array hch))
          exact ⟨not_mem_of_not_contains_array hc.1, not_mem_of_not_contains_array hc.2⟩
        · intro rs hrs a b hlka hlkb
          have hch := List.all_eq_true.mp hchDisj rs hrs; rw [hlka, hlkb] at hch
          have hc := array_all_sound hncD (a, b) (mem_of_contains_array hch)
          simp only [Bool.and_eq_true] at hc
          exact ⟨not_mem_of_not_contains_array hc.1.1.1, not_mem_of_not_contains_array hc.1.1.2,
                 not_mem_of_not_contains_array hc.1.2, not_mem_of_not_contains_array hc.2⟩
        · intro r hr ρ hlk
          have hch := List.all_eq_true.mp hchIrr r hr; rw [hlk] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hncI ρ (mem_of_contains_array hch))
          exact ⟨not_mem_of_not_contains_array hc.1, not_mem_of_not_contains_array hc.2⟩
        · intro r pos ⟨k, hklt, hck⟩ ρ hlk
          have hch := allRange_sound hchSelf k hklt; rw [hck] at hch; dsimp only at hch; rw [hlk] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hncS ρ (mem_of_contains_array hch))
          exact ⟨not_mem_of_not_contains_array hc.1, not_mem_of_not_contains_array hc.2⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv e he hnomV hnomT hcanEq
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
        · rw [hout_lt v hvlt] at he
          have htSt := hcl.activeOut v hvSt e he
          have htNd := hnotDeactOut v hvSt hvNd e he
          have hcanSt : canonNom c st crit v = canonNom c st crit e.target := by
            rw [← hcanonGraftLt v hvSt hvNd, ← hcanonGraftLt e.target htSt htNd]; exact hcanEq
          exact hcl.nomEdgeNoChar.1 v hvSt e he
            ((hasPosNom_graft_lt c hcl.labelsSize hvlt).mp hnomV)
            ((hasPosNom_graft_lt c hcl.labelsSize htSt.1).mp hnomT) hcanSt
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          have h := hlocNoChar u hu e₀ he₀ (.inl hnomT)
          exact ⟨h.1, h.2.1, (h.2.2 hnomV hcanEq).1, (h.2.2 hnomV hcanEq).2⟩
      · intro v hv e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
        · rw [hout_lt v hvlt] at he₁ he₂
          have ht1St := hcl.activeOut v hvSt e₁ he₁
          have ht2St := hcl.activeOut v hvSt e₂ he₂
          have ht1Nd := hnotDeactOut v hvSt hvNd e₁ he₁
          have ht2Nd := hnotDeactOut v hvSt hvNd e₂ he₂
          have hcanSt : canonNom c st crit e₁.target = canonNom c st crit e₂.target := by
            rw [← hcanonGraftLt e₁.target ht1St ht1Nd, ← hcanonGraftLt e₂.target ht2St ht2Nd]; exact hcanEq
          exact hcl.nomEdgeNoChar.2.1 v hvSt e₁ he₁ e₂ he₂
            ((hasPosNom_graft_lt c hcl.labelsSize ht1St.1).mp hnom₁)
            ((hasPosNom_graft_lt c hcl.labelsSize ht2St.1).mp hnom₂) hcanSt
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hout_ge u hu, Array.toList_map, List.mem_map] at he₁
          obtain ⟨e₀, he₀, rfl⟩ := he₁
          have hnc := hlocNoChar u hu e₀ he₀ (.inl hnom₁)
          exact ⟨fun r hr ρ hlk ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).1 h1,
            fun rs hrs a b hlka hlkb =>
              ⟨fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h1,
               fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h1⟩⟩
      · intro v hv e he hnomE u hu hnomU hcanEq e_in he_in htgt
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
        · rcases (hact_iff u).mp hu with ⟨hult, huSt, huNd⟩ | ⟨huge, hult'⟩
          · rw [hout_lt v hvlt] at he
            rw [hout_lt u hult] at he_in
            have htSt := hcl.activeOut v hvSt e he
            have htNd := hnotDeactOut v hvSt hvNd e he
            have hcanSt : canonNom c st crit u = canonNom c st crit e.target := by
              rw [← hcanonGraftLt u huSt huNd, ← hcanonGraftLt e.target htSt htNd]; exact hcanEq
            exact hcl.nomEdgeNoChar.2.2.1 v hvSt e he
              ((hasPosNom_graft_lt c hcl.labelsSize htSt.1).mp hnomE)
              u huSt ((hasPosNom_graft_lt c hcl.labelsSize hult).mp hnomU) hcanSt e_in he_in htgt
          · obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀ < m, u = n + u₀ := ⟨u - n, by omega, by omega⟩
            rw [hout_ge u₀ hu₀, Array.toList_map, List.mem_map] at he_in
            obtain ⟨e₀, he₀, rfl⟩ := he_in
            have hsat : (match e₀.target with | .satNode _ => true | .localNode _ => false) = true := by
              cases htg : e₀.target with
              | satNode _ => rfl
              | localNode u' =>
                simp only [toWitnessEdge, htg, resolveTarget] at htgt
                omega
            have hnc := hlocNoChar u₀ hu₀ e₀ he₀ (.inr ⟨hnomU, hsat⟩)
            exact ⟨fun r hr ρ hlk =>
                ⟨fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).1 h1,
                 fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).2 h1⟩,
              fun rs hrs a b hlka hlkb =>
                ⟨fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h1,
                 fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h1,
                 fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.1 h1,
                 fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.2 h1⟩⟩
        · obtain ⟨v₀, hv₀, rfl⟩ : ∃ v₀ < m, v = n + v₀ := ⟨v - n, by omega, by omega⟩
          rw [hout_ge v₀ hv₀, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          have hnc := hlocNoChar v₀ hv₀ e₀ he₀ (.inl hnomE)
          exact ⟨fun r hr ρ hlk =>
              ⟨fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).1 h2,
               fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).2 h2⟩,
            fun rs hrs a b hlka hlkb =>
              ⟨fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.2 h2,
               fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.1 h2,
               fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h2,
               fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h2⟩⟩
      · intro v₁ hv₁ hnomV₁ e₁ he₁ hnomT₁ v₂ hv₂ hnomV₂ e₂ he₂ hnomT₂ hcan1 hcan2
        rcases (hact_iff v₁).mp hv₁ with ⟨hv1lt, hv1St, hv1Nd⟩ | ⟨hge1, hlt1⟩
        · rcases (hact_iff v₂).mp hv₂ with ⟨hv2lt, hv2St, hv2Nd⟩ | ⟨hge2, hlt2⟩
          · rw [hout_lt v₁ hv1lt] at he₁
            rw [hout_lt v₂ hv2lt] at he₂
            have ht1St := hcl.activeOut v₁ hv1St e₁ he₁
            have ht2St := hcl.activeOut v₂ hv2St e₂ he₂
            have ht1Nd := hnotDeactOut v₁ hv1St hv1Nd e₁ he₁
            have ht2Nd := hnotDeactOut v₂ hv2St hv2Nd e₂ he₂
            have hcan1St : canonNom c st crit v₁ = canonNom c st crit e₂.target := by
              rw [← hcanonGraftLt v₁ hv1St hv1Nd, ← hcanonGraftLt e₂.target ht2St ht2Nd]; exact hcan1
            have hcan2St : canonNom c st crit e₁.target = canonNom c st crit v₂ := by
              rw [← hcanonGraftLt e₁.target ht1St ht1Nd, ← hcanonGraftLt v₂ hv2St hv2Nd]; exact hcan2
            exact hcl.nomEdgeNoChar.2.2.2
              v₁ hv1St ((hasPosNom_graft_lt c hcl.labelsSize hv1lt).mp hnomV₁)
              e₁ he₁ ((hasPosNom_graft_lt c hcl.labelsSize ht1St.1).mp hnomT₁)
              v₂ hv2St ((hasPosNom_graft_lt c hcl.labelsSize hv2lt).mp hnomV₂)
              e₂ he₂ ((hasPosNom_graft_lt c hcl.labelsSize ht2St.1).mp hnomT₂)
              hcan1St hcan2St
          · obtain ⟨u₂, hu₂, rfl⟩ : ∃ u₂ < m, v₂ = n + u₂ := ⟨v₂ - n, by omega, by omega⟩
            rw [hout_ge u₂ hu₂, Array.toList_map, List.mem_map] at he₂
            obtain ⟨e₀, he₀, rfl⟩ := he₂
            have hnc := hlocNoChar u₂ hu₂ e₀ he₀ (.inl hnomT₂)
            exact ⟨fun r hr ρ hlk =>
                ⟨fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).1 h2,
                 fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).2 h2⟩,
              fun rs hrs a b hlka hlkb =>
                ⟨fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.2 h2,
                 fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.1 h2⟩⟩
        · obtain ⟨u₁, hu₁, rfl⟩ : ∃ u₁ < m, v₁ = n + u₁ := ⟨v₁ - n, by omega, by omega⟩
          rw [hout_ge u₁ hu₁, Array.toList_map, List.mem_map] at he₁
          obtain ⟨e₀, he₀, rfl⟩ := he₁
          have hnc := hlocNoChar u₁ hu₁ e₀ he₀ (.inl hnomT₁)
          exact ⟨fun r hr ρ hlk =>
              ⟨fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).1 h1,
               fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).2 h1⟩,
            fun rs hrs a b hlka hlkb =>
              ⟨fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h1,
               fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h1⟩⟩
    nonSimpleChar := by
      intro v hv hns
      have hflag := hnonSimple_true hns
      have hnoLocalOut : ∀ u, u < m → g.out.getD u #[] = #[] := by
        intro u hu
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := hlo.1.1.1.1.1.1.1
        rw [hflag, Bool.not_true, Bool.false_or] at h1
        simp only [Bool.and_eq_true] at h1
        exact Array.isEmpty_iff.mp h1.1.1
      have hnoExtraInn : ∀ w, graftExtraInn st.rep.size g w = #[] := by
        intro w
        apply array_eq_empty_of_toList_nil
        cases hlst : (graftExtraInn st.rep.size g w).toList with
        | nil => rfl
        | cons pair _ =>
          have hmem : pair ∈ (graftExtraInn st.rep.size g w).toList := by rw [hlst]; exact List.mem_cons_self ..
          obtain ⟨u, hu, e, he, _, _⟩ := mem_graftExtraInn_iff.mp hmem
          rw [hnoLocalOut u hu] at he; simp at he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · obtain ⟨ho, hi, hlp⟩ := hcl.nonSimpleChar v hvSt hns
        refine ⟨(hout_lt v hvlt).trans ho, ?_, ?_⟩
        · simp only [graftState]
          have hltI : v < (graftInn st g).size := by simp [graftInn]; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltI]
          simp only [graftInn, Array.getElem_ofFn, show v < st.rep.size from hvlt, ↓reduceIte,
            hi, hnoExtraInn v, Array.empty_append, Option.getD_some]
        · rw [hlo_lt v hvlt]; exact hlp
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := hlo.1.1.1.1.1.1.1
        rw [hflag, Bool.not_true, Bool.false_or] at h1
        simp only [Bool.and_eq_true] at h1
        refine ⟨?_, ?_, ?_⟩
        · rw [hout_ge u hu, hnoLocalOut u hu]; simp
        · simp only [graftState]
          have hltI : n + u < (graftInn st g).size := by simp [graftInn]; omega
          have hgeI : ¬ n + u < st.rep.size := by omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltI]
          simp only [graftInn, Array.getElem_ofFn, hgeI, ↓reduceIte, hnoExtraInn (n + u), Option.getD_some]
        · rw [hlo_ge u hu]; exact not_mem_of_hashSet_isEmpty h1.2
    noBottom := by
      intro v hv j hj
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.noBottom v hvSt j hj
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        intro hbot
        have hjlt := (hlocSync u hu).2.1 j hj
        have hcj : c.table.concepts[j]'hjlt = .bottom := by
          have : c.concept j = c.table.concepts[j]'hjlt := by
            simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
          exact this.symm.trans hbot
        have hlk : c.table.lookup .bottom = some j := by
          rw [← hcj]; exact hcore.canon.lookupComplete j hjlt
        have hnb := h1.1.1
        rw [hlk] at hnb; simp at hnb
    noComplement := by
      intro v hv j hj k hk
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj hk; exact hcl.noComplement v hvSt j hj k hk
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj hk
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        intro hdual
        have hklt := (hlocSync u hu).2.1 k hk
        have hck : c.table.concepts[k]'hklt = (c.concept j).dual := by
          have : c.concept k = c.table.concepts[k]'hklt := by
            simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hklt]
          exact this.symm.trans hdual
        have hlk : c.table.lookup (c.concept j).dual = some k := by
          rw [← hck]; exact hcore.canon.lookupComplete k hklt
        have hjlt := (hlocSync u hu).2.1 j hj
        have hnc := h1.1.2
        rw [hdualEq j hjlt, hlk] at hnc; dsimp only at hnc
        rw [Std.HashSet.contains_iff_mem.mpr hk] at hnc; cases hnc
    conjClosed := by
      intro v hv j hj l r hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; exact hcl.conjClosed v hvSt j hj l r hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hn
        exact ⟨Std.HashSet.contains_iff_mem.mp hl, Std.HashSet.contains_iff_mem.mp hr⟩
    disjClosed := by
      intro v hv j hj l r hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; exact hcl.disjClosed v hvSt j hj l r hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        exact Bool.or_eq_true_iff.mp hn
    someClosed := fun v hv j hj ρ f hnd =>
      (hsomeGen v hv j hj ρ f hnd).elim (fun h => h.elim .inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h.2))
    minClosed := fun v hv j hj cnt ρ f hnd hge1 => (hminGen v hv j hj cnt ρ f hnd hge1).imp id (·.2)
    allClosedLoop := by
      intro v hv j hj ρ' g' hnd hlo
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; rw [hlo_lt v hvlt] at hlo
        exact hcl.allClosedLoop v hvSt j hj ρ' g' hnd hlo
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢; rw [hlo_ge u hu] at hlo
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hl := hn.1.1.1
        rw [Std.HashSet.contains_iff_mem.mpr hlo, Bool.not_true, Bool.false_or] at hl
        exact Std.HashSet.contains_iff_mem.mp hl
    allClosedOut := by
      intro v hv j hj ρ' g' hnd e he hsup
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hout_lt v hvlt] at he
        have htlt := (hcl.outWf v hvSt e he).1
        rw [hlab_lt e.target htlt]
        exact hcl.allClosedOut v hvSt j hj ρ' g' hnd e he hsup
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have ho := array_all_sound hn.1.1.2 e₀ he₀
        simp only [toWitnessEdge] at hsup ⊢
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at ho
        rw [htargetLab u hu e₀ he₀]
        exact ho
    allClosedInn := by
      intro v hv j hj ρ' g' hnd ρ w hin hsup
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        simp only [graftState] at hin
        rw [mem_graftInn_lt hvlt] at hin
        rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
        · have hwlt : w < n := ((hstNodeV v hvSt).2.2.1 (ρ, w) hinSt).1
          rw [hlab_lt w hwlt]
          exact hcl.allClosedInn v hvSt j hj ρ' g' hnd ρ w hinSt hsup
        · have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
          have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
          subst hpair1; subst hpair2
          have htg : e.target = .satNode v := by
            cases hte : e.target with
            | localNode u' => rw [hte] at hres; simp only [resolveTarget] at hres; omega
            | satNode v' => rw [hte] at hres; simp only [resolveTarget] at hres; rw [hres]
          have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
          simp only [Bool.and_eq_true] at hedges
          have he1 := array_all_sound hedges.1.1 e he
          simp only [Bool.and_eq_true] at he1
          have hgr := he1.2; rw [htg] at hgr
          simp only [Bool.and_eq_true] at hgr
          have hall := array_all_sound hgr.1.1 j ((hcl.labelListIff v hvSt j).mpr hj)
          rw [hnd] at hall; dsimp only at hall
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at hall
          rw [hlab_ge u₀ hu₀]
          exact Std.HashSet.contains_iff_mem.mp hall
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        simp only [graftState] at hin
        rw [mem_graftInn_ge hu] at hin
        obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
        have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
        have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
        subst hpair1; subst hpair2
        have htb := hlocEdgeBounds u₀ hu₀ e he
        have hinc : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
          cases hte : e.target with
          | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
          | localNode u' =>
            rw [hte] at htb hres; simp only [resolveTarget] at hres
            have : u' = u := by omega
            subst this; exact htb.2
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hi := array_all_sound hn.1.2 (e.role, u₀) hinc
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at hi
        rw [hlab_ge u₀ hu₀]
        exact Std.HashSet.contains_iff_mem.mp hi
    allChainClosed := by
      intro v hv j hj ρ' g' hnd haffR
      have hρ'lt : ρ' < c.table.roles.size := by
        have hjlt : j < c.table.concepts.size := by
          rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
          · rw [hlab_lt v hvlt] at hj; exact hcl.labelInBounds v hvSt j hj
          · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
            rw [hlab_ge u hu] at hj; exact (hlocSync u hu).2.1 j hj
        exact node_all_role_lt c hjlt hnd
      have hρ'Aff : ctx.affSet.contains ρ' = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haffOk hρ'lt haffR)
      -- Reusable helper for any active non-deactivated sat node `v0 < n` carrying `j ∈ st.labels[v0]`.
      have hSatAllClosed : ∀ (v0 : Nat), ActiveNode st crit v0 → isDeactivated g v0 = false →
          j ∈ st.labels.getD v0 {} →
          ∃ auto, RoleAutoCert c auto ∧
            AutoAllClosed c (graftState st g) (graftCrit crit g) auto v0 ρ' g' := by
        intro v0 hv0St hv0Nd hj0
        have hstAll := array_all_sound (hstNodeV v0 hv0St).2.2.2 j ((hcl.labelListIff v0 hv0St j).mpr hj0)
        rw [hnd] at hstAll; dsimp only at hstAll
        rw [hρ'Aff, Bool.not_true, ite_eq_right (by decide)] at hstAll
        obtain ⟨_, hautoBranch⟩ := Bool.and_eq_true_iff.mp hstAll
        cases hautoEq : ctx.auto? with
        | none => rw [hautoEq] at hautoBranch; cases hautoBranch
        | some auto =>
          rw [hautoEq] at hautoBranch
          have hcert := hautoCert auto hautoEq
          obtain ⟨hstCanEq, hstMem⟩ := hstNomCanon auto hautoEq
          have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
          have hgraftStepOk := (Bool.and_eq_true_iff.mp (by
            have h := hchainAllOk; rw [hautoEq] at h; exact h)).2
          rw [← hlocTblEq] at hgraftStepOk
          have hlocVisEq : locAllVis = buildLocalAllVis c c.index ctx g locInn locTbl auto := by
            simp only [locAllVis, hautoEq]
          simp only [Bool.and_eq_true] at hautoBranch
          obtain ⟨⟨hpairSt, hnullB⟩, hisoOrStep⟩ := hautoBranch
          have hcvEq : canonNom c (graftState st g) (graftCrit crit g) v0 = canonNom c st crit v0 :=
            hcanonGraftLt v0 hv0St hv0Nd
          have hcvArr : ctx.stCanonArr.getD v0 v0 = canonNom c st crit v0 := hstCanEq v0 hv0St
          have hcvSpec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo hv0St
          have hcvlt : canonNom c st crit v0 < n := hcvSpec.1.1
          rw [hcvArr] at hpairSt hnullB hisoOrStep
          have hstCA : (ρ', g') ∈ (ctx.stChainAlls.getD (canonNom c st crit v0) #[]).toList :=
            checkArrMemSorted_sound hpairSt
          refine ⟨auto, hcert, hAutoAllClosed auto hautoEq ρ' g' v0 ?_ ?_⟩
          · intro hnull
            rw [hcvEq, hlab_lt _ hcvlt]
            rw [hnull, Bool.not_true, Bool.false_or] at hnullB
            exact Std.HashSet.contains_iff_mem.mp hnullB
          · intro a w' hw'Act hw'Can hstep q' hq'
            rw [hcvEq] at hstep
            have hstBranch : ∀ hstStep : CanonGraphStep c st crit (canonNom c st crit v0) a w',
                ActiveNode st crit w' → canonNom c st crit w' = w' →
                (w' < n ∧ (w', q') ∈ ctx.visByPair.getD (ρ', g') {}) := by
              intro hstStep hw'St hw'CanSt
              rcases Bool.or_eq_true_iff.mp hisoOrStep with hisoNoNom | hstepB
              · exfalso
                obtain ⟨hisoB, hnoNomB⟩ := Bool.and_eq_true_iff.mp hisoNoNom
                obtain ⟨ho, hi, hlp⟩ := (hstNodeV v0 hv0St).2.1 hisoB
                have hnoNomV : ¬ hasPosNom c st v0 := fun hnom => by
                  have hnb := (hstHasNom_iff v0 hv0St).mpr hnom
                  rw [hnb] at hnoNomB; cases hnoNomB
                have hcanSelf : canonNom c st crit v0 = v0 :=
                  canonNom_eq_self_of_noNom c (hcl.labelListIff v0 hv0St) hnoNomV
                rw [hcanSelf] at hstStep
                rcases hstStep with ⟨_, hlo⟩ | ⟨e, he, _, _, _⟩ | ⟨x, ρ_in, hxSt, hxCan, hin, _⟩
                · exact hlp a hlo
                · rw [ho] at he; simp at he
                · have hnoX : ¬ hasPosNom c st x := fun hnomX => by
                    have h1 := (canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo hxSt).2.1.mp hnomX
                    rw [hxCan] at h1; exact hnoNomV h1
                  have hxEq : x = v0 := (canonNom_eq_self_of_noNom c (hcl.labelListIff x hxSt) hnoX).symm.trans hxCan
                  rw [hxEq, hi] at hin; simp at hin
              · have h1 := allStCanonGraphSteps_sound c hstCanEq hstMem hstepB hstStep
                rw [isActiveB_iff.mpr hw'St, hstCanEq w' hw'St, hw'CanSt, beq_self_eq_true,
                  Bool.and_self, Bool.not_true, Bool.false_or, hq'] at h1
                exact ⟨hw'St.1, Std.HashSet.contains_iff_mem.mp h1⟩
            rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨x, ρ_in, hxAct, hxCan, hin, rfl⟩
            · rw [hlo_lt _ hcvlt] at hlo
              exact .inl (hstBranch (.inl ⟨rfl, hlo⟩) hcvSpec.1 hcvSpec.2.2.2)
            · rw [hout_lt _ hcvlt] at he
              rcases (hact_iff e.target).mp htAct with ⟨_, htSt, htNd⟩ | ⟨hge, _⟩
              · have hcanEq := hcanonGraftLt e.target htSt htNd
                have htSpec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo htSt
                exact .inl (hstBranch (.inr (.inl ⟨e, he, htSt, rfl, hcanEq.symm⟩))
                  (hcanEq.symm ▸ htSpec.1) (hcanEq.symm ▸ htSpec.2.2.2))
              · have := (hcl.activeOut _ hcvSpec.1 e he).1; omega
            · rcases (hact_iff x).mp hxAct with ⟨hxlt, hxSt, hxNd⟩ | ⟨hge, hlt⟩
              · have hxCanSt : canonNom c st crit x = canonNom c st crit v0 :=
                  (hcanonGraftLt x hxSt hxNd).symm.trans hxCan
                simp only [graftState] at hin
                rw [mem_graftInn_lt hxlt] at hin
                rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
                · have hw'lt : w' < n := ((hstNodeV x hxSt).2.2.1 (ρ_in, w') hinSt).1
                  rcases (hact_iff w').mp hw'Act with ⟨_, hw'St, hw'Nd⟩ | ⟨hge', _⟩
                  · have hw'CanSt : canonNom c st crit w' = w' := (hcanonGraftLt w' hw'St hw'Nd).symm.trans hw'Can
                    exact .inl (hstBranch (.inr (.inr ⟨x, ρ_in, hxSt, hxCanSt, hinSt, rfl⟩)) hw'St hw'CanSt)
                  · omega
                · have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
                  have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
                  subst hpair1; subst hpair2
                  have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                    have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                    rw [hcu.1] at hw'Can
                    cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                    | satNode r =>
                      have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                    | localNode u1 =>
                      rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                      have : u1 = u₀ := by omega
                      rw [this]
                  have htgCan : targetCanon ctx locTbl e.target = .satNode (canonNom c st crit v0) := by
                    have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                    rw [hres, hxCan] at h1
                    cases hte : targetCanon ctx locTbl e.target with
                    | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                    | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
                  have hg0 := parAllRangeC_sound hgraftStepOk u₀ hu₀
                  simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
                  have hg1 := array_all_sound hg0 e he
                  rw [htgCan] at hg1
                  have hg2 := array_all_sound (Bool.and_eq_true_iff.mp hg1).1 (ρ', g') hstCA
                  rw [hq'] at hg2; dsimp only at hg2
                  exact .inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg2⟩
              · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < m, x = n + u_x := ⟨x - n, by omega, by omega⟩
                simp only [graftState] at hin
                rw [mem_graftInn_ge hu_x] at hin
                obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
                have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
                have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
                subst hpair1; subst hpair2
                have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                  have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                  rw [hcu.1] at hw'Can
                  cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                  | satNode r =>
                    have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                  | localNode u1 =>
                    rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                    have : u1 = u₀ := by omega
                    rw [this]
                have htgCan : targetCanon ctx locTbl e.target = .satNode (canonNom c st crit v0) := by
                  have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                  rw [hres, hxCan] at h1
                  cases hte : targetCanon ctx locTbl e.target with
                  | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                  | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
                have hg0 := parAllRangeC_sound hgraftStepOk u₀ hu₀
                simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
                have hg1 := array_all_sound hg0 e he
                rw [htgCan] at hg1
                have hg2 := array_all_sound (Bool.and_eq_true_iff.mp hg1).1 (ρ', g') hstCA
                rw [hq'] at hg2; dsimp only at hg2
                exact .inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg2⟩
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        obtain ⟨auto, hcert, hclA⟩ := hSatAllClosed v hvSt hvNd hj
        exact .inr (.inl ⟨auto, hcert, .inl hclA⟩)
      · -- `v = n + u`
        obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        have hch := (Bool.and_eq_true_iff.mp hn).2
        rw [hρ'Aff, Bool.not_true, Bool.false_or] at hch
        rcases Bool.or_eq_true_iff.mp hch with hiso | hautoBranch
        · simp only [Bool.and_eq_true] at hiso
          refine .inl ⟨?_, ?_, ?_⟩
          · rw [hout_ge u hu, Array.isEmpty_iff.mp hiso.1.1]; simp
          · apply array_eq_empty_of_toList_nil
            cases hlst : ((graftState st g).inn.getD (n + u) #[]).toList with
            | nil => rfl
            | cons pair _ =>
              have hmem : pair ∈ ((graftState st g).inn.getD (n + u) #[]).toList := by
                rw [hlst]; exact List.mem_cons_self ..
              simp only [graftState] at hmem
              rw [mem_graftInn_ge hu] at hmem
              obtain ⟨u₀, hu₀, e, he, hres, _⟩ := hmem
              have htb := hlocEdgeBounds u₀ hu₀ e he
              cases hte : e.target with
              | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
              | localNode u' =>
                rw [hte] at htb hres; simp only [resolveTarget] at hres
                have : u' = u := by omega
                subst this
                have hmemI := htb.2
                rw [Array.isEmpty_iff.mp hiso.1.2] at hmemI; simp at hmemI
          · rw [hlo_ge u hu]; exact not_mem_of_hashSet_isEmpty hiso.2
        · cases hautoEq : ctx.auto? with
          | none => rw [hautoEq] at hautoBranch; cases hautoBranch
          | some auto =>
            rw [hautoEq] at hautoBranch
            have hcu := hlocCanGraft auto hautoEq u hu
            cases hcanU : locTbl.canonArr.getD u (.localNode u) with
            | satNode cv =>
              have hcanEq : canonNom c (graftState st g) (graftCrit crit g) (n + u) = cv := by
                rw [hcu.1, hcanU]; rfl
              have hcvSpec := canonNom_spec_of_nomCoo c hgraftLabelListIff hgraftNomCoo hv
              rw [hcanEq] at hcvSpec
              have hcvlt : cv < n := hcu.2.2 cv hcanU
              rcases (hact_iff cv).mp hcvSpec.1 with ⟨_, hcvSt, hcvNd⟩ | ⟨hge', _⟩
              · have hjCv : j ∈ st.labels.getD cv {} := by
                  rw [← hlab_lt cv hcvlt]
                  exact (hcvSpec.2.2.1 j).mp (by rw [hlab_ge u hu]; exact hj)
                obtain ⟨auto2, hcert2, hclCv⟩ := hSatAllClosed cv hcvSt hcvNd hjCv
                have hcvIdem : canonNom c (graftState st g) (graftCrit crit g) cv = cv := hcvSpec.2.2.2
                refine .inr (.inl ⟨auto2, hcert2, .inl ?_⟩)
                unfold AutoAllClosed at hclCv ⊢
                rwa [hcanEq, ← hcvIdem]
              · omega
            | localNode cu =>
              have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
              dsimp only at hautoBranch
              rw [← hlocTblEq] at hautoBranch
              rw [hcanU] at hautoBranch
              simp only [Bool.and_eq_true] at hautoBranch
              obtain ⟨hnullB, hstepB⟩ := hautoBranch
              have hcuLt : cu < m := (hcu.2.1 cu hcanU).1
              have hcanEq : canonNom c (graftState st g) (graftCrit crit g) (n + u) = n + cu := by
                rw [hcu.1, hcanU]; rfl
              refine .inr (.inl ⟨auto, hautoCert auto hautoEq, .inl (
                hAutoAllClosed auto hautoEq ρ' g' (n + u) ?_ ?_)⟩)
              · intro hnull
                rw [hnull, Bool.not_true, Bool.false_or] at hnullB
                rw [hcanEq, hlab_ge cu hcuLt]; exact Std.HashSet.contains_iff_mem.mp hnullB
              · intro a w' hw'Act hw'Can hstep q' hq'
                rw [hcanEq] at hstep
                obtain ⟨tgt, hres, hok, hsatLt⟩ := allLocalCanonGraphSteps_sound c hcl.clashedSize hcl.critSize
                  hcl.outSize hgoutS hcl.loopsSize hgloS hcuLt hlocEdgeTgt
                  (hstCanGraft auto hautoEq) (hlocCanGraft auto hautoEq) hstepB hstep
                rw [hq'] at hok; dsimp only at hok
                cases hte : tgt with
                | localNode u' =>
                  rw [hte] at hres hok; simp only [resolveTarget] at hres; subst hres
                  dsimp only at hok
                  have hu' : u' < m := by
                    rcases (hact_iff (n + u')).mp hw'Act with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
                  have hu'Can : locTbl.canonArr.getD u' (.localNode u') = .localNode u' := by
                    have hcu' := hlocCanGraft auto hautoEq u' hu'
                    rw [hcu'.1] at hw'Can
                    cases hte2 : locTbl.canonArr.getD u' (.localNode u') with
                    | satNode r =>
                      have := hcu'.2.2 r hte2; rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                    | localNode u1 =>
                      rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can
                      have : u1 = u' := by omega
                      rw [this]
                  rw [hu'Can, bne_self_eq_false, Bool.false_or] at hok
                  have hlocVisEq : locAllVis = buildLocalAllVis c c.index ctx g locInn locTbl auto := by
                    simp only [locAllVis, hautoEq]
                  exact .inr ⟨u', hu', rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hok⟩
                | satNode v' =>
                  rw [hte] at hres hok; simp only [resolveTarget] at hres; subst hres
                  dsimp only at hok
                  exact .inl ⟨hsatLt v' hte, Std.HashSet.contains_iff_mem.mp hok⟩
    maxNotAffected := by
      intro v hv j hj cnt s d hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.maxNotAffected v hvSt j hj cnt s d hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hn
        exact not_affected_of_not_mem_affSet c hcore haffOk hn.1.1.1.1.1.1 hn.1.1.1.1.1.2
    maxBound := by
      intro v hv j hj cnt s d hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        rw [mergeCandidates_graft_lt c hcl.labelsSize hcl.loopsSize hcl.outSize hvlt
            (fun e he => (hcl.outWf v hvSt e he).1)]
        exact hcl.maxBound v hvSt j hj cnt s d hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
        rw [← localMergeCandidates_eq c hcl.labelsSize hglabS hcl.loopsSize hgloS hcl.outSize hgoutS hu
            (fun e he => by
              have hb := hlocEdgeBounds u hu e he
              cases hte : e.target with
              | localNode u' => rw [hte] at hb; exact hb.1
              | satNode v' => rw [hte] at hb; exact hb)]
        exact hn.1.1.1.1.2
    maxLoopDecided := by
      intro v hv j hj cnt s d hnd hlo
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; rw [hlo_lt v hvlt] at hlo
        exact hcl.maxLoopDecided v hvSt j hj cnt s d hnd hlo
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢; rw [hlo_ge u hu] at hlo
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hd := hn.1.1.1.2
        rw [Std.HashSet.contains_iff_mem.mpr hlo, Bool.not_true, Bool.false_or] at hd
        exact hdecided_sound (node_max_filler_lt c ((hlocSync u hu).2.1 j hj) hnd) hd
    maxOutDecided := by
      intro v hv j hj cnt s d hnd e he hsup
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hout_lt v hvlt] at he
        have htlt := (hcl.outWf v hvSt e he).1
        rw [hlab_lt e.target htlt]
        exact hcl.maxOutDecided v hvSt j hj cnt s d hnd e he hsup
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hd := array_all_sound hn.1.1.2 e₀ he₀
        simp only [toWitnessEdge] at hsup ⊢
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at hd
        rw [htargetLab u hu e₀ he₀]
        exact hdecided_sound (node_max_filler_lt c ((hlocSync u hu).2.1 j hj) hnd) hd
    maxTightParent := by
      intro u hu e he hnoNom j hj cnt s d hnd hmc hsup
      rcases (hact_iff u).mp hu with ⟨ult, uSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt u ult] at he
        have htAct := hcl.activeOut u uSt e he
        rw [hlab_lt e.target htAct.1] at hj
        rw [mergeCandidates_graft_lt c hcl.labelsSize hcl.loopsSize hcl.outSize htAct.1
            (fun e' he' => (hcl.outWf e.target htAct e' he').1)] at hmc
        rw [hlab_lt u ult]
        exact hcl.maxTightParent u uSt e he
          (fun hn => hnoNom ((hasPosNom_graft_lt c hcl.labelsSize htAct.1).mpr hn))
          j hj cnt s d hnd hmc hsup
      · obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀ < m, u = n + u₀ := ⟨u - n, by omega, by omega⟩
        rw [hout_ge u₀ hu₀, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have ht := hlocEdgeTgt u₀ hu₀ e₀ he₀
        have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        simp only [toWitnessEdge] at hj hmc hsup
        rw [hlab_ge u₀ hu₀]
        cases hte : e₀.target with
        | satNode v' =>
          rw [hte] at ht hj hmc; simp only [resolveTarget] at hj hmc
          rw [hlab_lt v' ht.1.1] at hj
          rw [mergeCandidates_graft_lt c hcl.labelsSize hcl.loopsSize hcl.outSize ht.1.1
              (fun e' he' => (hcl.outWf v' ht.1 e' he').1)] at hmc
          have hstM := array_all_sound (hstNodeV v' ht.1).2.2.2 j ((hcl.labelListIff v' ht.1 j).mpr hj)
          rw [hnd] at hstM; dsimp only at hstM
          rw [hmc, bne_self_eq_false, Bool.false_or] at hstM
          have hsd : (s, d) ∈ (ctx.tightList.getD v' #[]).toList := mem_of_contains_array hstM
          have he1 := array_all_sound hedges.1.1 e₀ he₀
          simp only [Bool.and_eq_true] at he1
          have hgr := he1.2; rw [hte] at hgr
          simp only [Bool.and_eq_true] at hgr
          have htp := array_all_sound hgr.2 (s, d) hsd
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at htp
          obtain ⟨hnotD, hndE⟩ := Bool.and_eq_true_iff.mp htp
          refine ⟨(fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hnotD; cases hnotD), ?_⟩
          rw [hdualEq d (node_max_filler_lt c (hcl.labelInBounds v' ht.1 j hj) hnd)] at hndE
          cases hlk : c.table.lookup (c.concept d).dual with
          | none => rw [hlk] at hndE; cases hndE
          | some nd =>
            rw [hlk] at hndE
            exact ⟨nd, Std.HashSet.contains_iff_mem.mp hndE, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
        | localNode u' =>
          rw [hte] at ht hj hmc; simp only [resolveTarget] at hj hmc
          rw [hlab_ge u' ht.1] at hj
          rw [← localMergeCandidates_eq c hcl.labelsSize hglabS hcl.loopsSize hgloS hcl.outSize hgoutS ht.1
              (fun e' he' => by
                have hb := hlocEdgeBounds u' ht.1 e' he'
                cases hte' : e'.target with
                | localNode u'' => rw [hte'] at hb; exact hb.1
                | satNode v'' => rw [hte'] at hb; exact hb)] at hmc
          have h1 := array_all_sound (hnodeU u' ht.1).1.1.2 j ((hlocSync u' ht.1).1 j |>.mpr hj)
          simp only [Bool.and_eq_true] at h1
          have hn := h1.2; rw [hnd] at hn
          simp only [Bool.and_eq_true] at hn
          have htg := hn.1.2
          rw [hmc, bne_self_eq_false, Bool.false_or] at htg
          have hsd : (s, d) ∈ (locTight.getD u' #[]).toList := mem_of_contains_array htg
          have htp0 := (Bool.or_eq_true_iff.mp (array_all_sound hedges.2 e₀ he₀)).resolve_left
            fun hn => hnoNom ((htargetNom_iff u₀ hu₀ e₀ he₀).mp hn)
          rw [hte] at htp0
          have htp := array_all_sound htp0 (s, d) hsd
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at htp
          obtain ⟨hnotD, hndE⟩ := Bool.and_eq_true_iff.mp htp
          refine ⟨(fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hnotD; cases hnotD), ?_⟩
          rw [hdualEq d (node_max_filler_lt c ((hlocSync u' ht.1).2.1 j hj) hnd)] at hndE
          cases hlk : c.table.lookup (c.concept d).dual with
          | none => rw [hlk] at hndE; cases hndE
          | some nd =>
            rw [hlk] at hndE
            exact ⟨nd, Std.HashSet.contains_iff_mem.mp hndE, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
    selfPosClosed := by
      intro v hv j hj r hnd ρ hlk
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hlo_lt v hvlt]
        exact hcl.selfPosClosed v hvSt j hj r hnd ρ hlk
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj; rw [hlo_ge u hu]
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn; dsimp only at hn; rw [hlk] at hn
        exact Std.HashSet.contains_iff_mem.mp hn
    selfNegClosed := by
      intro v hv j hj r hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hlo_lt v hvlt]
        exact hcl.selfNegClosed v hvSt j hj r hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj; rw [hlo_ge u hu]
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn; dsimp only at hn
        cases hlk : c.table.lookupRole r with
        | none => rw [hlk] at hn; cases hn
        | some ρ₀ =>
          rw [hlk] at hn
          obtain ⟨hnaff, hnlo⟩ := Bool.and_eq_true_iff.mp hn
          have hspec := Table.lookupRole_spec hlk
          have hρlt := Table.lt_of_getElem? hspec
          have hreq := c.role_eq_of_getElem? hspec
          refine ⟨by rw [← hreq]; exact not_affected_of_not_mem_affSet c hcore haffOk hρlt (by simpa using hnaff), ?_⟩
          intro ρ hlk' hmem
          have heq : ρ₀ = ρ := Option.some.inj hlk'
          subst heq
          rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnlo; cases hnlo
    atomValid := by
      intro v hv j hj cpt hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.atomValid v hvSt j hj cpt hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        cases cpt <;> simp at hn ⊢
    nomCoo := hgraftNomCoo
    nomCoLe := by
      intro v hv hnom j hj cnt s d hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNotDeact⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        have hnomSt := (hasPosNom_graft_lt c hcl.labelsSize hvlt).mp hnom
        have hinnSt := hcl.nomCoLe v hvSt hnomSt j hj cnt s d hnd
        intro ρ w hwAct hin hsup
        simp only [graftState] at hin
        rw [mem_graftInn_lt hvlt] at hin
        rcases hin with hin0 | ⟨u₀, hu₀, e, he, hres, hpair⟩
        · have hwlt : w < n := ((hstNodeV v hvSt).2.2.1 (ρ, w) hin0).1
          have hwSt : ActiveNode st crit w := by
            rcases (hact_iff w).mp hwAct with ⟨_, h, _⟩ | ⟨hge, _⟩
            · exact h
            · omega
          rcases hinnSt ρ w hwSt hin0 hsup with
            ⟨nd, hndW, hndEq⟩ | ⟨hwNom, r, hrAct, ⟨j0, hj0, a0, hnd0, hno0⟩, hminC, hloopOrOut⟩
          · exact .inl ⟨nd, (hlab_lt w hwlt).symm ▸ hndW, hndEq⟩
          · have hrNotOv : overrideLookup g.nomOverrides r = none := by
              cases hov : overrideLookup g.nomOverrides r with
              | none => rfl
              | some u =>
                exfalso
                obtain ⟨_, _, husers, _⟩ := hovEntry r u hov
                by_cases heq : r = v
                · subst heq
                  have : isDeactivated g r = true := by simp [isDeactivated, isOverridden, hov]
                  rw [this] at hvNotDeact; cases hvNotDeact
                · have href := (hstOvInfo v hvSt).1 j0 ((hcl.labelListIff v hvSt j0).mpr hj0) a0 r hnd0 hno0 heq
                  have := husers v href
                  rw [this] at hvNotDeact; cases hvNotDeact
            have hrActG : ActiveNode (graftState st g) (graftCrit crit g) r :=
              (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomNode hno0 hnd0 hrNotOv⟩)
            refine .inr ⟨(hasPosNom_graft_lt c hcl.labelsSize hwlt).mpr hwNom, r, hrActG,
              ⟨j0, (hlab_lt v hvlt).symm ▸ hj0, a0, hnd0, by
                simp only [graftState, graftNodeOf_getElem?, hno0, Option.map_some, hrNotOv]⟩,
              ?_, ?_⟩
            · intro jn hjn a r' hndN hnoN
              rw [hlab_lt v hvlt] at hjn
              simp only [graftState, graftNodeOf_getElem?] at hnoN
              cases hno0' : st.nodeOf[jn]? with
              | none => rw [hno0'] at hnoN; simp at hnoN
              | some r0 =>
                rw [hno0'] at hnoN
                have hle := hminC jn hjn a r0 hndN hno0'
                cases hov : overrideLookup g.nomOverrides r0 with
                | none =>
                  rw [Option.map_some, hov] at hnoN
                  have hrEq : r0 = r' := Option.some.inj hnoN
                  omega
                | some uOv =>
                  rw [Option.map_some, hov] at hnoN
                  have hrEq : n + uOv = r' := Option.some.inj hnoN
                  have hrlt : r < n := hrAct.1
                  omega
            · rcases hloopOrOut with ⟨hsLoop, huEqOrNom⟩ | ⟨e', he', hsup', htgt'⟩
              · refine .inl ⟨by rw [hlo_lt r hrAct.1]; exact hsLoop, ?_⟩
                rcases huEqOrNom with heq | ⟨jn, hjnW, an, hndJn, hjnR⟩
                · exact .inl heq
                · exact .inr ⟨jn, (hlab_lt w hwlt).symm ▸ hjnW, an, hndJn, (hlab_lt r hrAct.1).symm ▸ hjnR⟩
              · have he'lt : e'.target < n := (hcl.outWf r hrAct e' he').1
                refine .inr ⟨e', by rw [hout_lt r hrAct.1]; exact he', hsup', ?_⟩
                rcases htgt' with heq | ⟨jn, hjnW, an, hndJn, hjnT⟩
                · exact .inl heq
                · exact .inr ⟨jn, (hlab_lt w hwlt).symm ▸ hjnW, an, hndJn, (hlab_lt e'.target he'lt).symm ▸ hjnT⟩
        · have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
          have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
          subst hpair1; subst hpair2
          have htg : e.target = .satNode v := by
            cases hte : e.target with
            | localNode u' => rw [hte] at hres; simp only [resolveTarget] at hres; omega
            | satNode v' => rw [hte] at hres; simp only [resolveTarget] at hres; rw [hres]
          have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
          simp only [Bool.and_eq_true] at hedges
          have he1 := array_all_sound hedges.1.1 e he
          simp only [Bool.and_eq_true] at he1
          have hgr := he1.2; rw [htg] at hgr
          simp only [Bool.and_eq_true] at hgr
          have hmx := array_all_sound hgr.1.1 j ((hcl.labelListIff v hvSt j).mpr hj)
          rw [hnd] at hmx; dsimp only at hmx
          rw [(hstHasNom_iff v hvSt).mpr hnomSt, Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)] at hmx
          simp only [Bool.not_true, Bool.false_or] at hmx
          rw [hdualEq d (node_max_filler_lt c (hcl.labelInBounds v hvSt j hj) hnd)] at hmx
          cases hlk : c.table.lookup (c.concept d).dual with
          | none => rw [hlk] at hmx; cases hmx
          | some nd =>
            rw [hlk] at hmx
            exact .inl ⟨nd, (hlab_ge u₀ hu₀).symm ▸ Std.HashSet.contains_iff_mem.mp hmx,
              c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        have hnc := (Bool.and_eq_true_iff.mp hn).2
        have hnomB : hasPosNomList c (g.labelList.getD u #[]) = true :=
          (hasPosNomList_iff c (hlocSync u hu).1).mpr ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnom)
        rw [hnomB, Bool.not_true, Bool.false_or] at hnc
        intro ρ w hwAct hin hsup
        simp only [graftState] at hin
        rw [mem_graftInn_ge hu] at hin
        obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
        have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
        subst hpair1
        have htb := hlocEdgeBounds u₀ hu₀ e he
        have hmemI : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
          cases hte : e.target with
          | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
          | localNode u' =>
            rw [hte] at htb hres; simp only [resolveTarget] at hres
            have : u' = u := by omega
            subst this; exact htb.2
        have hi := array_all_sound hnc (e.role, u₀) hmemI
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at hi
        have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
        subst hpair2
        rcases Bool.or_eq_true_iff.mp hi with hdualOk | hpb
        · rw [hdualEq d (node_max_filler_lt c ((hlocSync u hu).2.1 j hj) hnd)] at hdualOk
          cases hlk : c.table.lookup (c.concept d).dual with
          | none => rw [hlk] at hdualOk; cases hdualOk
          | some nd =>
            rw [hlk] at hdualOk
            exact .inl ⟨nd, (hlab_ge u₀ hu₀).symm ▸ Std.HashSet.contains_iff_mem.mp hdualOk,
              c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
        · -- An edge from another individual that `u` points back at.
          simp only [pointsBack, Bool.and_eq_true] at hpb
          obtain ⟨⟨⟨hwNom, hback⟩, hown⟩, hfirst⟩ := hpb
          obtain ⟨e', he', hs'⟩ := Array.any_eq_true'.mp hback
          obtain ⟨hs1, hs2⟩ := Bool.and_eq_true_iff.mp hs'
          obtain ⟨j0, hj0, hown0⟩ := Array.any_eq_true'.mp hown
          refine .inr ⟨(hasPosNom_graft_ge c hcl.labelsSize hglabS hu₀).mpr ((hasPosNomList_iff c (hlocSync u₀ hu₀).1).mp hwNom),
            n + u, hv, ?_, ?_, .inr ⟨toWitnessEdge n e', ?_, Array.mem_def.mp (Array.contains_iff_mem.mp hs1), .inl ?_⟩⟩
          · have hj0L := (hlocSync u hu).1 j0 |>.mp (Array.mem_def.mp hj0)
            split at hown0
            · rename_i a0 hnd0
              refine ⟨j0, (hlab_ge u hu).symm ▸ hj0L, a0, hnd0, ?_⟩
              cases hno : st.nodeOf[j0]? with
              | none => rw [hno] at hown0; simp at hown0
              | some r0 =>
                rw [hno] at hown0
                have hov : overrideLookup g.nomOverrides r0 = some u := by simpa using hown0
                simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
            · simp at hown0
          · intro jn hjn a r' hndN hnoN
            rw [hlab_ge u hu] at hjn
            have hle := array_all_sound hfirst jn ((hlocSync u hu).1 jn |>.mpr hjn)
            rw [hndN] at hle
            simp only [graftState, graftNodeOf_getElem?] at hnoN
            cases hno : st.nodeOf[jn]? with
            | none => rw [hno] at hnoN; simp at hnoN
            | some r0 =>
              rw [hno] at hnoN hle
              cases hov : overrideLookup g.nomOverrides r0 with
              | none => simp [hov] at hle
              | some uOv =>
                rw [Option.map_some, hov] at hnoN
                have hrEq : n + uOv = r' := Option.some.inj hnoN
                have hle' : u ≤ uOv := by simpa [hov] using hle
                omega
          · rw [hout_ge u hu, Array.toList_map, List.mem_map]
            exact ⟨e', Array.mem_def.mp he', rfl⟩
          · have ht : e'.target = .localNode u₀ := by simpa using hs2
            simp only [toWitnessEdge, ht, resolveTarget]
    nomNegHasNode := by
      intro v hv j hj a hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        obtain ⟨jpos, r, hlk, hno, hrAct⟩ := hcl.nomNegHasNode v hvSt j hj a hnd
        cases hov : overrideLookup g.nomOverrides r with
        | none =>
          have hno' : (graftState st g).nodeOf[jpos]? = some r := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
          exact ⟨jpos, r, hlk, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomLookup hno hlk hov⟩)⟩
        | some u =>
          obtain ⟨_, _, _, hult, _⟩ := hovEntry r u hov
          have hno' : (graftState st g).nodeOf[jpos]? = some (n + u) := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
          exact ⟨jpos, n + u, hlk, hno', (hact_iff (n + u)).mpr (.inr ⟨by omega, by omega⟩)⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn; dsimp only at hn
        cases hlk : c.table.lookup (.nom a true) with
        | none => rw [hlk] at hn; cases hn
        | some jpos =>
          rw [hlk] at hn; dsimp only at hn
          cases hno : st.nodeOf[jpos]? with
          | none => rw [hno] at hn; cases hn
          | some r =>
            rw [hno] at hn; dsimp only at hn
            cases hov : overrideLookup g.nomOverrides r with
            | some u_r =>
              rw [hov] at hn; dsimp only at hn
              have hu_rLt := decide_eq_true_eq.mp hn
              have hno' : (graftState st g).nodeOf[jpos]? = some (n + u_r) := by
                simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
              exact ⟨jpos, n + u_r, rfl, hno', (hact_iff (n + u_r)).mpr (.inr ⟨by omega, by omega⟩)⟩
            | none =>
              rw [hov] at hn; dsimp only at hn
              have hrAct := isActiveB_iff.mp hn
              have hno' : (graftState st g).nodeOf[jpos]? = some r := by
                simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
              exact ⟨jpos, r, rfl, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomLookup hno hlk hov⟩)⟩
    nomTargetCountOne := by
      intro v hv e he hnom
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he
        have htlt := (hcl.outWf v hvSt e he).1
        exact hcl.nomTargetCountOne v hvSt e he ((hasPosNom_graft_lt c hcl.labelsSize htlt).mp hnom)
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hedges := (hnodeU u hu).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        have he1 := array_all_sound hedges.1.1 e₀ he₀
        simp only [Bool.and_eq_true] at he1
        have hnc := he1.1.1.2
        have hnc := (Bool.or_eq_true_iff.mp hnc).resolve_left (by
          have htrue := (htargetNom_iff u hu e₀ he₀).mpr hnom
          cases ht : e₀.target <;> simp only [ht, localTargetHasNom] at htrue ⊢ <;> (rw [htrue]; simp))
        exact decide_eq_true_eq.mp hnc
    dataCSPClosed := by
      intro v hv hne
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [nodeData_graft_lt c.table hcl.labelListSize hvlt] at hne ⊢
        exact hcl.dataCSPClosed v hvSt hne
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [nodeData_graft_ge c.table hcl.labelListSize hgllS hu] at hne ⊢
        have hdt := (hnodeU u hu).1.2
        have hneB : (localNodeData c.table g u).isEmpty = false := by
          cases h : localNodeData c.table g u with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        rw [hneB, ite_eq_right (by decide)] at hdt
        simp only [Bool.and_eq_true] at hdt
        exact ⟨hdt.1.1, hdt.1.2⟩
    dataAnteClosed := by
      intro v hv k hklt hpt hdt hkNot
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hkNot
        rw [nodeData_graft_lt c.table hcl.labelListSize hvlt]
        exact hcl.dataAnteClosed v hvSt k hklt hpt hdt hkNot
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hkNot
        rw [nodeData_graft_ge c.table hcl.labelListSize hgllS hu]
        by_cases hne0 : localNodeData c.table g u = []
        · exact .inl fun d hd => by rw [hne0] at hd; cases hd
        have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
        have hpm := (Bool.and_eq_true_iff.mp (parAllHashSet_sound hposMapsOk k hkPos)).2
        rw [decide_eq_true hklt, hdt, Bool.and_true, Bool.not_true, Bool.false_or] at hpm
        have hdtU := (hnodeU u hu).1.2
        have hneB : (localNodeData c.table g u).isEmpty = false := by
          cases h : localNodeData c.table g u with
          | nil => exact absurd h hne0
          | cons _ _ => rfl
        rw [hneB, ite_eq_right (by decide)] at hdtU
        have ha1 := array_all_sound (Bool.and_eq_true_iff.mp hdtU).2 k (mem_of_arrayContainsSet hpm)
        have hnotC : (g.labels.getD u {}).contains k = false := by
          cases hc : (g.labels.getD u {}).contains k with
          | false => rfl
          | true => exact absurd (Std.HashSet.contains_iff_mem.mp hc) hkNot
        rw [hnotC, Bool.false_or] at ha1
        rcases Bool.or_eq_true_iff.mp ha1 with hsr | hall
        · exact .inr hsr
        · refine .inl fun d hd low hlow => ?_
          have ha2 := List.all_eq_true.mp hall d hd
          rw [hlow] at ha2
          exact beq_iff_eq.mp ha2
    tboxAnteHandled := by
      intro v hv e he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rcases hcl.tboxAnteHandled v hvSt e he with h1 | h2 | h3
        · exact .inl h1
        · exact .inr (.inl (by rw [hlab_lt v hvlt]; exact h2))
        · exact .inr (.inr (conjRefuted_graft_lt c hcl.labelsSize hvlt h3))
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        cases huB : isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 with
        | false => exact .inl rfl
        | true =>
          have hu1 := array_all_sound hunsupOk e he
          rw [huB, Bool.not_true, Bool.false_or] at hu1
          have htb := (hnodeU u hu).2
          simp only [Bool.and_eq_true] at htb
          have h1 := array_all_sound htb.2 e (mem_of_arrayContainsSet hu1)
          rcases Bool.or_eq_true_iff.mp h1 with h2 | h3
          · exact .inr (.inl (by rw [hlab_ge u hu]; exact Std.HashSet.contains_iff_mem.mp h2))
          · exact .inr (.inr (conjRefutedLocalD_sound c hdualEq (by rw [hlab_ge u hu]; exact h3)))
    tboxTold := by
      intro v hv e he he1
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at he1 ⊢; exact hcl.tboxTold v hvSt e he he1
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at he1 ⊢
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        have h1 := array_all_sound htb.1.1.1.1 e.1 ((hlocSync u hu).1 e.1 |>.mpr he1)
        simp only [Bool.and_eq_true] at h1
        have ht1 := array_all_sound htoldOk e he
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.1 e.2 (mem_of_contains_array ht1))
    tboxConj := by
      intro v hv k hklt l r hnd hpt hl hr
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hl hr ⊢; exact hcl.tboxConj v hvSt k hklt l r hnd hpt hl hr
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hl hr ⊢
        have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
        have hpm := (Bool.and_eq_true_iff.mp (parAllHashSet_sound hposMapsOk k hkPos)).1
        simp only [hklt, ↓reduceIte, hnd] at hpm
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        have h1 := array_all_sound htb.1.1.1.1 l ((hlocSync u hu).1 l |>.mpr hl)
        simp only [Bool.and_eq_true] at h1
        have h2 := array_all_sound h1.1.2 (r, k) (mem_of_contains_array hpm)
        rw [Std.HashSet.contains_iff_mem.mpr hr, Bool.not_true, Bool.false_or] at h2
        exact Std.HashSet.contains_iff_mem.mp h2
    tboxDisj := by
      intro v hv k hklt l r hnd hpt hlr
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hlr ⊢; exact hcl.tboxDisj v hvSt k hklt l r hnd hpt hlr
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hlr ⊢
        have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
        have hpm := (Bool.and_eq_true_iff.mp (parAllHashSet_sound hposMapsOk k hkPos)).1
        simp only [hklt, ↓reduceIte, hnd] at hpm
        obtain ⟨hpl, hpr⟩ := Bool.and_eq_true_iff.mp hpm
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        rcases hlr with hl | hr
        · have h1 := array_all_sound htb.1.1.1.1 l ((hlocSync u hu).1 l |>.mpr hl)
          simp only [Bool.and_eq_true] at h1
          exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mem_of_contains_array hpl))
        · have h1 := array_all_sound htb.1.1.1.1 r ((hlocSync u hu).1 r |>.mpr hr)
          simp only [Bool.and_eq_true] at h1
          exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mem_of_contains_array hpr))
    tboxExist := by
      intro v hv k hklt r f hnd hpt hcond
      have hrlt : r < c.table.roles.size := node_exist_role_lt c hklt hnd
      have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
      have hpm0 := (Bool.and_eq_true_iff.mp (parAllHashSet_sound hposMapsOk k hkPos)).1
      have hpm : ((existNeeds ctx.toldMap (innerParts c.table ctx.posSet) ctx.affSet r k).all fun k =>
            ((Array.ofFn (n := c.table.roles.size) fun r => arrayContainsSet (ctx.existByRole.getD r.1 #[])).getD r {}).contains (f, k) &&
            (ctx.existByRoleFiller.getD (r, f) #[]).contains k) = true ∧
          (!ctx.affSet.contains r || (arrayContainsSet ctx.chainExistTriples).contains (k, r, f)) = true := by
        rcases hnd with hnd | hnd <;>
          (simp only [hklt, ↓reduceIte, hnd, Bool.and_eq_true] at hpm0; exact hpm0)
      have hneed : ∀ k' ∈ (existNeeds ctx.toldMap (innerParts c.table ctx.posSet) ctx.affSet r k).toList,
          (f, k') ∈ (ctx.existByRole.getD r #[]).toList ∧ k' ∈ (ctx.existByRoleFiller.getD (r, f) #[]).toList := by
        intro k' hk'
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (array_all_sound hpm.1 k' hk')
        simp [Array.getD, hrlt] at h1
        exact ⟨mem_of_arrayContainsSet h1, mem_of_contains_array h2⟩
      have hcover := fun lab => covers_of_existNeeds (lab := lab) (affSet := ctx.affSet) (r := r) (k := k) hposOk htoldOk
      rcases hcond with ⟨ρ, hρ, hsup, hf⟩ | ⟨e, he, hsup, hf⟩ | ⟨⟨ρ, w, hin, hsup, hfW⟩, hnoAuto⟩ | ⟨haffR, _, hnoAuto⟩
      · -- Loop disjunct
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
        · rw [hlo_lt v hvlt] at hρ; rw [hlab_lt v hvlt] at hf ⊢
          exact hcl.tboxExist v hvSt k hklt r f hnd hpt (.inl ⟨ρ, hρ, hsup, hf⟩)
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hlo_ge u hu] at hρ; rw [hlab_ge u hu] at hf ⊢
          have htb := (hnodeU u hu).2
          simp only [Bool.and_eq_true] at htb
          have h1 := (Bool.and_eq_true_iff.mp (allHashSet_sound htb.1.1.1.2 ρ hρ)).2
          exact hcover _ fun k' hk' => checkExistFast_sound (array_all_sound h1 r hsup) (hlocSync u hu).1 (hneed k' hk').1 (hneed k' hk').2 hf
      · -- Outgoing edge disjunct
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
        · rw [hout_lt v hvlt] at he
          have htlt := (hcl.outWf v hvSt e he).1
          rw [hlab_lt e.target htlt] at hf
          rw [hlab_lt v hvlt]
          exact hcl.tboxExist v hvSt k hklt r f hnd hpt (.inr (.inl ⟨e, he, hsup, hf⟩))
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          simp only [toWitnessEdge] at hsup hf
          rw [htargetLab u hu e₀ he₀] at hf
          rw [hlab_ge u hu]
          have htb := (hnodeU u hu).2
          simp only [Bool.and_eq_true] at htb
          have h1 := array_all_sound (array_all_sound htb.1.1.2 e₀ he₀) r hsup
          have htgIff : ∀ j, j ∈ (match e₀.target with
              | .localNode u' => g.labelList.getD u' #[]
              | .satNode v' => st.labelList.getD v' #[]).toList ↔
              j ∈ (match e₀.target with
              | .localNode u' => g.labels.getD u' {}
              | .satNode v' => st.labels.getD v' {}) := by
            have htbE := hlocEdgeTgt u hu e₀ he₀
            cases hte : e₀.target with
            | localNode u' => rw [hte] at htbE; exact (hlocSync u' htbE.1).1
            | satNode v' => rw [hte] at htbE; exact hcl.labelListIff v' htbE.1
          exact hcover _ fun k' hk' => checkExistFast_sound h1 htgIff (hneed k' hk').1 (hneed k' hk').2 hf
      · -- Incoming edge disjunct
        cases hrAff : ctx.affSet.contains r with
        | true =>
          have htr := hpm.2; rw [hrAff, Bool.not_true, Bool.false_or] at htr
          exact .inl <| Classical.byContradiction fun hkNot =>
            let ⟨auto, hcert, hclE⟩ := hAutoExistClosed v hv k r f (mem_of_arrayContainsSet htr) hrlt hkNot
            hnoAuto ⟨auto, hcert, .inl hclE⟩
        | false =>
          rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
          · simp only [graftState] at hin
            rw [mem_graftInn_lt hvlt] at hin
            rw [hlab_lt v hvlt]
            rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
            · have hwlt : w < n := ((hstNodeV v hvSt).2.2.1 (ρ, w) hinSt).1
              rw [hlab_lt w hwlt] at hfW
              rcases ((hstNodeV v hvSt).2.2.1 (ρ, w) hinSt).2 r hsup with haffT | hall
              · rw [hrAff] at haffT; cases haffT
              · exact hcover _ fun k' hk' => hall f k' (hneed k' hk').1 (hneed k' hk').2 hfW
            · have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
              have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
              subst hpair1; subst hpair2
              rw [hlab_ge u₀ hu₀] at hfW
              have htg : e.target = .satNode v := by
                cases hte : e.target with
                | localNode u' => rw [hte] at hres; simp only [resolveTarget] at hres; omega
                | satNode v' => rw [hte] at hres; simp only [resolveTarget] at hres; rw [hres]
              have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
              simp only [Bool.and_eq_true] at hedges
              have he1 := array_all_sound hedges.1.1 e he
              simp only [Bool.and_eq_true] at he1
              have hgr := he1.2; rw [htg] at hgr
              simp only [Bool.and_eq_true] at hgr
              have hi := array_all_sound hgr.1.2 r hsup
              rw [hrAff, Bool.false_or] at hi
              exact hcover _ fun k' hk' => checkExistFast_sound hi (hlocSync u₀ hu₀).1 (hneed k' hk').1 (hneed k' hk').2 hfW
          · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
            simp only [graftState] at hin
            rw [mem_graftInn_ge hu] at hin
            obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
            have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
            have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
            subst hpair1; subst hpair2
            rw [hlab_ge u₀ hu₀] at hfW
            have htbB := hlocEdgeBounds u₀ hu₀ e he
            have hmemI : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
              cases hte : e.target with
              | satNode v' => rw [hte] at htbB hres; simp only [resolveTarget] at hres; omega
              | localNode u' =>
                rw [hte] at htbB hres; simp only [resolveTarget] at hres
                have : u' = u := by omega
                subst this; exact htbB.2
            have htb := (hnodeU u hu).2
            simp only [Bool.and_eq_true] at htb
            have hi := array_all_sound (array_all_sound htb.1.2 (e.role, u₀) hmemI) r hsup
            rw [hrAff, Bool.false_or] at hi
            rw [hlab_ge u hu]
            exact hcover _ fun k' hk' => checkExistFast_sound hi (hlocSync u₀ hu₀).1 (hneed k' hk').1 (hneed k' hk').2 hfW
      · -- Affected role disjunct
        have hrAff : ctx.affSet.contains r = true :=
          Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haffOk hrlt haffR)
        have htr := hpm.2; rw [hrAff, Bool.not_true, Bool.false_or] at htr
        exact .inl <| Classical.byContradiction fun hkNot =>
          let ⟨auto, hcert, hclE⟩ := hAutoExistClosed v hv k r f (mem_of_arrayContainsSet htr) hrlt hkNot
          hnoAuto ⟨auto, hcert, .inl hclE⟩
    tboxSelf := by
      intro v hv k hklt r hnd ρ hlk hlo
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hlo; rw [hlab_lt v hvlt]
        exact hcl.tboxSelf v hvSt k hklt r hnd ρ hlk hlo
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hlo; rw [hlab_ge u hu]
        have hsm := allRange_sound hselfMapOk k hklt
        rw [hnd] at hsm; dsimp only at hsm; rw [hlk] at hsm
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        have h1 := (Bool.and_eq_true_iff.mp (allHashSet_sound htb.1.1.1.2 ρ hlo)).1
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1 k (mem_of_contains_array hsm))
    tboxNomSeeded := by
      intro k hklt hpt a hnd
      obtain ⟨r, hno, hrAct⟩ := hcl.tboxNomSeeded k hklt hpt a hnd
      cases hov : overrideLookup g.nomOverrides r with
      | none =>
        have hno' : (graftState st g).nodeOf[k]? = some r := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
        exact ⟨r, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomNode hno hnd hov⟩)⟩
      | some u =>
        obtain ⟨_, _, _, hult, _⟩ := hovEntry r u hov
        have hno' : (graftState st g).nodeOf[k]? = some (n + u) := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
        exact ⟨n + u, hno', (hact_iff (n + u)).mpr (.inr ⟨by omega, by omega⟩)⟩
    aboxLabels := by
      intro ac hac
      obtain ⟨j, v, l, hlk, hno, hvAct, hlkl, hlmem⟩ := hcl.aboxLabels ac hac
      cases hov : overrideLookup g.nomOverrides v with
      | none =>
        have hno' : (graftState st g).nodeOf[j]? = some v := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
        exact ⟨j, v, l, hlk, hno', (hact_iff v).mpr (.inl ⟨hvAct.1, hvAct, hnotDeact_of_nomLookup hno hlk hov⟩),
          hlkl, by rw [hlab_lt v hvAct.1]; exact hlmem⟩
      | some u =>
        obtain ⟨_, _, _, hult, _, hsub, _⟩ := hovEntry v u hov
        have hno' : (graftState st g).nodeOf[j]? = some (n + u) := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
        exact ⟨j, n + u, l, hlk, hno', (hact_iff (n + u)).mpr (.inr ⟨by omega, by omega⟩),
          hlkl, by rw [hlab_ge u hult]; exact hsub l hlmem⟩
    aboxDiffInds := by
      intro ab hab
      obtain ⟨ja, va, jb, vb, hlka, hnoa, hva, hlkb, hnob, hvb, hnot⟩ := hcl.aboxDiffInds ab hab
      have hvbMap : ∃ vb', (graftState st g).nodeOf[jb]? = some vb' ∧
          ActiveNode (graftState st g) (graftCrit crit g) vb' := by
        cases hovB : overrideLookup g.nomOverrides vb with
        | none =>
          exact ⟨vb, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB],
            (hact_iff vb).mpr (.inl ⟨hvb.1, hvb, hnotDeact_of_nomLookup hnob hlkb hovB⟩)⟩
        | some ub =>
          obtain ⟨_, _, _, hublt, _⟩ := hovEntry vb ub hovB
          exact ⟨n + ub, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB]; rfl,
            (hact_iff (n + ub)).mpr (.inr ⟨by omega, by omega⟩)⟩
      obtain ⟨vb', hnob', hvb'⟩ := hvbMap
      cases hovA : overrideLookup g.nomOverrides va with
      | none =>
        have hnoa' : (graftState st g).nodeOf[ja]? = some va := by
          simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA]
        exact ⟨ja, va, jb, vb', hlka, hnoa', (hact_iff va).mpr (.inl ⟨hva.1, hva, hnotDeact_of_nomLookup hnoa hlka hovA⟩),
          hlkb, hnob', hvb', by rw [hlab_lt va hva.1]; exact hnot⟩
      | some ua =>
        obtain ⟨_, _, _, hualt, _, hsub, hdiff, _⟩ := hovEntry va ua hovA
        have hnoa' : (graftState st g).nodeOf[ja]? = some (n + ua) := by
          simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA]; rfl
        have hdMem : (ja, jb) ∈ ctx.diffIndIds.toList := by
          have h1 := List.all_eq_true.mp hchDiff ab hab
          rw [hlka, hlkb] at h1
          exact mem_of_arrayContainsSet h1
        have hjaInUa : ja ∈ g.labels.getD ua {} := by
          have hrep := (hcl.nodeOfWf ja va hnoa).2
          have hjaVa : ja ∈ st.labels.getD va {} := hrep ▸ hcl.repInLabels va hva
          exact hsub ja hjaVa
        refine ⟨ja, n + ua, jb, vb', hlka, hnoa', (hact_iff (n + ua)).mpr (.inr ⟨by omega, by omega⟩),
          hlkb, hnob', hvb', ?_⟩
        rw [hlab_ge ua hualt]
        intro hjb
        exact hdiff (ja, jb) hdMem ⟨hjaInUa, hjb⟩
    aboxNegObj := by
      intro rab hrab
      obtain ⟨hch, ja, va, jb, vb, ρ, hlka, hnoa, hva, hlkb, hnob, hvb, hlkρ, hfwd, hrev⟩ :=
        hcl.aboxNegObj rab hrab
      have hvaMap : ∃ va', (graftState st g).nodeOf[ja]? = some va' ∧
          ActiveNode (graftState st g) (graftCrit crit g) va' := by
        cases hovA : overrideLookup g.nomOverrides va with
        | none =>
          exact ⟨va, by simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA],
            (hact_iff va).mpr (.inl ⟨hva.1, hva, hnotDeact_of_nomLookup hnoa hlka hovA⟩)⟩
        | some ua =>
          obtain ⟨_, _, _, hualt, _⟩ := hovEntry va ua hovA
          exact ⟨n + ua, by simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA]; rfl,
            (hact_iff (n + ua)).mpr (.inr ⟨by omega, by omega⟩)⟩
      have hvbMap : ∃ vb', (graftState st g).nodeOf[jb]? = some vb' ∧
          ActiveNode (graftState st g) (graftCrit crit g) vb' := by
        cases hovB : overrideLookup g.nomOverrides vb with
        | none =>
          exact ⟨vb, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB],
            (hact_iff vb).mpr (.inl ⟨hvb.1, hvb, hnotDeact_of_nomLookup hnob hlkb hovB⟩)⟩
        | some ub =>
          obtain ⟨_, _, _, hublt, _⟩ := hovEntry vb ub hovB
          exact ⟨n + ub, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB]; rfl,
            (hact_iff (n + ub)).mpr (.inr ⟨by omega, by omega⟩)⟩
      obtain ⟨va', hnoa', hva'⟩ := hvaMap
      obtain ⟨vb', hnob', hvb'⟩ := hvbMap
      have hnegMem : (ρ, ja, jb) ∈ ctx.negObjIds.toList := by
        have h1 := List.all_eq_true.mp hchNegObj rab hrab
        rw [hlkρ, hlka, hlkb] at h1
        exact mem_of_contains_array h1
      refine ⟨hch, ja, va', jb, vb', ρ, hlka, hnoa', hva', hlkb, hnob', hvb', hlkρ, ?_, ?_⟩
      · intro jc u hno huAct hja
        simp only [graftState, graftNodeOf_getElem?, Option.map_eq_some_iff] at hno
        obtain ⟨u0, hno0, rfl⟩ := hno
        have hu0lt := (hcl.nodeOfWf jc u0 hno0).1
        cases hov : overrideLookup g.nomOverrides u0 with
        | none =>
          simp only [hov] at huAct hja ⊢
          have huSt : ActiveNode st crit u0 := by
            rcases (hact_iff u0).mp huAct with ⟨_, h, _⟩ | ⟨hge, _⟩
            · exact h
            · omega
          rw [hlab_lt u0 hu0lt] at hja
          obtain ⟨hlo, hout⟩ := hfwd jc u0 hno0 huSt hja
          refine ⟨by rw [hlo_lt u0 hu0lt, hlab_lt u0 hu0lt]; exact hlo, ?_⟩
          intro e he
          rw [hout_lt u0 hu0lt] at he
          have htlt := (hcl.outWf u0 huSt e he).1
          rw [hlab_lt e.target htlt]
          exact hout e he
        | some uL =>
          simp only [hov] at huAct hja ⊢
          obtain ⟨_, _, _, huLlt, _, _, _, hneg⟩ := hovEntry u0 uL hov
          rw [hlab_ge uL huLlt] at hja
          obtain ⟨hlo, hout⟩ := (hneg (ρ, ja, jb) hnegMem).1 hja
          refine ⟨by rw [hlo_ge uL huLlt, hlab_ge uL huLlt]; exact hlo, ?_⟩
          intro e he
          rw [hout_ge uL huLlt, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          exact hout e₀ he₀
      · intro jd u hno huAct hjb
        simp only [graftState, graftNodeOf_getElem?, Option.map_eq_some_iff] at hno
        obtain ⟨u0, hno0, rfl⟩ := hno
        have hu0lt := (hcl.nodeOfWf jd u0 hno0).1
        cases hov : overrideLookup g.nomOverrides u0 with
        | none =>
          simp only [hov] at huAct hjb ⊢
          have huSt : ActiveNode st crit u0 := by
            rcases (hact_iff u0).mp huAct with ⟨_, h, _⟩ | ⟨hge, _⟩
            · exact h
            · omega
          rw [hlab_lt u0 hu0lt] at hjb
          intro e he
          rw [hout_lt u0 hu0lt] at he
          have htlt := (hcl.outWf u0 huSt e he).1
          rw [hlab_lt e.target htlt]
          exact hrev jd u0 hno0 huSt hjb e he
        | some uL =>
          simp only [hov] at huAct hjb ⊢
          obtain ⟨_, _, _, huLlt, _, _, _, hneg⟩ := hovEntry u0 uL hov
          rw [hlab_ge uL huLlt] at hjb
          have hout := (hneg (ρ, ja, jb) hnegMem).2 hjb
          intro e he
          rw [hout_ge uL huLlt, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          exact hout e₀ he₀
    keysClosed := by
      intro k hk u v hu hv hne
      have hneKeys : p.keys.isEmpty = false := by
        cases hpk : p.keys with
        | nil => rw [hpk] at hk; cases hk
        | cons _ _ => rfl
      rw [hneKeys, Bool.false_or] at hkeysOk
      unfold checkLocalKeys at hkeysOk
      rw [hneKeys] at hkeysOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hkeysOk
      have hkOk := List.all_eq_true.mp hkeysOk k hk
      have hsolLt : ∀ w < n, nodeDataSol c (graftState st g) w = nodeDataSol c st w := by
        intro w hwlt
        unfold nodeDataSol
        rw [nodeData_graft_lt c.table hcl.labelListSize hwlt]
      have hsolGe : ∀ u₀ < m, nodeDataSol c (graftState st g) (n + u₀) = localNodeDataSol c g u₀ := by
        intro u₀ hu₀
        unfold nodeDataSol localNodeDataSol
        rw [nodeData_graft_ge c.table hcl.labelListSize hgllS hu₀]
      split at hkOk
      · rename_i hObj
        right; right; right
        obtain ⟨r, hrMem, hrOk⟩ := List.any_eq_true.mp hObj
        cases hlk : c.table.lookupRole r with
        | none => rw [hlk] at hrOk; cases hrOk
        | some ρ =>
          rw [hlk] at hrOk
          obtain ⟨h12, hlocNo⟩ := Bool.and_eq_true_iff.mp hrOk
          obtain ⟨hnaff, hstNo⟩ := Bool.and_eq_true_iff.mp h12
          have hspec := Table.lookupRole_spec hlk
          have hρlt := Table.lt_of_getElem? hspec
          have hreq := c.role_eq_of_getElem? hspec
          refine ⟨r, hrMem, by rw [← hreq]; exact not_affected_of_not_mem_affSet c hcore haffOk hρlt (by simpa using hnaff),
            ρ, hlk, fun w hw => ?_⟩
          rcases (hact_iff w).mp hw with ⟨hwlt, hwSt, _⟩ | ⟨hwge, hwlt⟩
          · rw [hlo_lt w hwlt, hout_lt w hwlt]
            exact noRoleAnywhere_sound hstNo w hwSt
          · obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀ < m, w = n + u₀ := ⟨w - n, by omega, by omega⟩
            rw [hlo_ge u₀ hu₀, hout_ge u₀ hu₀]
            have hl1 := allRange_sound hlocNo u₀ hu₀
            obtain ⟨hlo, hout⟩ := Bool.and_eq_true_iff.mp hl1
            refine ⟨fun hmem => (by rw [Std.HashSet.contains_iff_mem.mpr hmem] at hlo; cases hlo), fun e he => ?_⟩
            rw [Array.toList_map, List.mem_map] at he
            obtain ⟨e₀, he₀, rfl⟩ := he
            have hl2 := array_all_sound hout e₀ he₀
            obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hl2
            exact ⟨fun hmem => (by simp only [toWitnessEdge] at hmem; rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hmem)] at ha; cases ha),
                   fun hmem => (by simp only [toWitnessEdge] at hmem; rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hmem)] at hb; cases hb)⟩
      · simp only [Bool.and_eq_true] at hkOk
        obtain ⟨⟨⟨⟨hstCov, hlocCov⟩, hstSt⟩, hstLoc⟩, hlocLoc⟩ := hkOk
        have hstRuled : ∀ w < n, (
            (match c.table.lookup k.cls.dual with
             | some nd => (st.labels.getD w {}).contains nd
             | none => false) ||
            k.dataProps.any fun dp =>
              (nodeData c.table st w).isEmpty ||
              !(nodeDataSol c st w).any fun e => e.1 == dp && e.2.1 == 0) = true →
            (∃ nd ∈ (graftState st g).labels.getD w {}, c.concept nd = k.cls.dual) ∨
            (∃ dp ∈ k.dataProps, ∀ val : Value, (dp, 0, val) ∉ nodeDataSol c (graftState st g) w) := by
          intro w hwlt hwR
          rcases Bool.or_eq_true_iff.mp hwR with hcls | hdpAny
          · left
            cases hlk : c.table.lookup k.cls.dual with
            | none => rw [hlk] at hcls; cases hcls
            | some nd =>
              rw [hlk] at hcls
              exact ⟨nd, (hlab_lt w hwlt).symm ▸ Std.HashSet.contains_iff_mem.mp hcls,
                c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
          · right
            obtain ⟨dp, hdpMem, hdpOk⟩ := List.any_eq_true.mp hdpAny
            refine ⟨dp, hdpMem, fun val hval => ?_⟩
            rw [hsolLt w hwlt] at hval
            rcases Bool.or_eq_true_iff.mp hdpOk with hempty | hnoEdge
            · simp only [nodeDataSol, hempty, ↓reduceIte, List.not_mem_nil] at hval
            · have hany : (nodeDataSol c st w).any (fun e => e.1 == dp && e.2.1 == 0) = true :=
                List.any_eq_true.mpr ⟨(dp, 0, val), hval, by simp⟩
              rw [hany] at hnoEdge; cases hnoEdge
        have hlocRuled : ∀ u₀ < m, (
            (match c.table.lookup k.cls.dual with
             | some nd => (g.labels.getD u₀ {}).contains nd
             | none => false) ||
            k.dataProps.any fun dp =>
              (localNodeData c.table g u₀).isEmpty ||
              !(localNodeDataSol c g u₀).any fun e => e.1 == dp && e.2.1 == 0) = true →
            (∃ nd ∈ (graftState st g).labels.getD (n + u₀) {}, c.concept nd = k.cls.dual) ∨
            (∃ dp ∈ k.dataProps, ∀ val : Value, (dp, 0, val) ∉ nodeDataSol c (graftState st g) (n + u₀)) := by
          intro u₀ hu₀ huR
          rcases Bool.or_eq_true_iff.mp huR with hcls | hdpAny
          · left
            cases hlk : c.table.lookup k.cls.dual with
            | none => rw [hlk] at hcls; cases hcls
            | some nd =>
              rw [hlk] at hcls
              exact ⟨nd, (hlab_ge u₀ hu₀).symm ▸ Std.HashSet.contains_iff_mem.mp hcls,
                c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
          · right
            obtain ⟨dp, hdpMem, hdpOk⟩ := List.any_eq_true.mp hdpAny
            refine ⟨dp, hdpMem, fun val hval => ?_⟩
            rw [hsolGe u₀ hu₀] at hval
            rcases Bool.or_eq_true_iff.mp hdpOk with hempty | hnoEdge
            · simp only [localNodeDataSol, hempty, ↓reduceIte, List.not_mem_nil] at hval
            · have hany : (localNodeDataSol c g u₀).any (fun e => e.1 == dp && e.2.1 == 0) = true :=
                List.any_eq_true.mpr ⟨(dp, 0, val), hval, by simp⟩
              rw [hany] at hnoEdge; cases hnoEdge
        rcases (hact_iff u).mp hu with ⟨hult, huSt, huNd⟩ | ⟨huge, hult⟩ <;>
          rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hvge, hvlt⟩
        · have hu1 := allRange_sound hstCov u hult
          rw [isActiveB_iff.mpr huSt, huNd] at hu1; simp only [Bool.not_true, Bool.false_or] at hu1
          rcases Bool.or_eq_true_iff.mp hu1 with huC | huR
          · have hv1 := allRange_sound hstCov v hvlt
            rw [isActiveB_iff.mpr hvSt, hvNd] at hv1; simp only [Bool.not_true, Bool.false_or] at hv1
            rcases Bool.or_eq_true_iff.mp hv1 with hvC | hvR
            · have hp := array_all_sound (array_all_sound hstSt u (mem_of_arrayContainsSetC huC)) v (mem_of_arrayContainsSetC hvC)
              rw [beq_false_of_ne hne, Bool.false_or] at hp
              obtain ⟨dp, hdpMem, hdisj⟩ := List.any_eq_true.mp hp
              exact .inr (.inr (.inl ⟨dp, hdpMem, fun val ⟨h1, h2⟩ =>
                dataEdgesDisjoint_sound hdisj val ⟨hsolLt u hult ▸ h1, hsolLt v hvlt ▸ h2⟩⟩))
            · rcases hstRuled v hvlt hvR with hc | ⟨dp, hdp, hno⟩
              · exact .inr (.inl hc)
              · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.2⟩))
          · rcases hstRuled u hult huR with hc | ⟨dp, hdp, hno⟩
            · exact .inl hc
            · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.1⟩))
        · obtain ⟨v₀, hv₀, rfl⟩ : ∃ v₀ < m, v = n + v₀ := ⟨v - n, by omega, by omega⟩
          have hu1 := allRange_sound hstCov u hult
          rw [isActiveB_iff.mpr huSt, huNd] at hu1; simp only [Bool.not_true, Bool.false_or] at hu1
          rcases Bool.or_eq_true_iff.mp hu1 with huC | huR
          · rcases Bool.or_eq_true_iff.mp (allRange_sound hlocCov v₀ hv₀) with hvC | hvR
            · have hp := array_all_sound (array_all_sound hstLoc u (mem_of_arrayContainsSetC huC)) v₀ (mem_of_arrayContainsSetC hvC)
              obtain ⟨dp, hdpMem, hdisj⟩ := List.any_eq_true.mp hp
              exact .inr (.inr (.inl ⟨dp, hdpMem, fun val ⟨h1, h2⟩ =>
                dataEdgesDisjoint_sound hdisj val ⟨hsolLt u hult ▸ h1, hsolGe v₀ hv₀ ▸ h2⟩⟩))
            · rcases hlocRuled v₀ hv₀ hvR with hc | ⟨dp, hdp, hno⟩
              · exact .inr (.inl hc)
              · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.2⟩))
          · rcases hstRuled u hult huR with hc | ⟨dp, hdp, hno⟩
            · exact .inl hc
            · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.1⟩))
        · obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀ < m, u = n + u₀ := ⟨u - n, by omega, by omega⟩
          have hv1 := allRange_sound hstCov v hvlt
          rw [isActiveB_iff.mpr hvSt, hvNd] at hv1; simp only [Bool.not_true, Bool.false_or] at hv1
          rcases Bool.or_eq_true_iff.mp (allRange_sound hlocCov u₀ hu₀) with huC | huR
          · rcases Bool.or_eq_true_iff.mp hv1 with hvC | hvR
            · have hp := array_all_sound (array_all_sound hstLoc v (mem_of_arrayContainsSetC hvC)) u₀ (mem_of_arrayContainsSetC huC)
              obtain ⟨dp, hdpMem, hdisj⟩ := List.any_eq_true.mp hp
              exact .inr (.inr (.inl ⟨dp, hdpMem, fun val ⟨h1, h2⟩ =>
                dataEdgesDisjoint_sound hdisj val ⟨hsolLt v hvlt ▸ h2, hsolGe u₀ hu₀ ▸ h1⟩⟩))
            · rcases hstRuled v hvlt hvR with hc | ⟨dp, hdp, hno⟩
              · exact .inr (.inl hc)
              · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.2⟩))
          · rcases hlocRuled u₀ hu₀ huR with hc | ⟨dp, hdp, hno⟩
            · exact .inl hc
            · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.1⟩))
        · obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀ < m, u = n + u₀ := ⟨u - n, by omega, by omega⟩
          obtain ⟨v₀, hv₀, rfl⟩ : ∃ v₀ < m, v = n + v₀ := ⟨v - n, by omega, by omega⟩
          have hne0 : u₀ ≠ v₀ := by omega
          rcases Bool.or_eq_true_iff.mp (allRange_sound hlocCov u₀ hu₀) with huC | huR
          · rcases Bool.or_eq_true_iff.mp (allRange_sound hlocCov v₀ hv₀) with hvC | hvR
            · have hp := array_all_sound (array_all_sound hlocLoc u₀ (mem_of_arrayContainsSetC huC)) v₀ (mem_of_arrayContainsSetC hvC)
              rw [beq_false_of_ne hne0, Bool.false_or] at hp
              obtain ⟨dp, hdpMem, hdisj⟩ := List.any_eq_true.mp hp
              exact .inr (.inr (.inl ⟨dp, hdpMem, fun val ⟨h1, h2⟩ =>
                dataEdgesDisjoint_sound hdisj val ⟨hsolGe u₀ hu₀ ▸ h1, hsolGe v₀ hv₀ ▸ h2⟩⟩))
            · rcases hlocRuled v₀ hv₀ hvR with hc | ⟨dp, hdp, hno⟩
              · exact .inr (.inl hc)
              · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.2⟩))
          · rcases hlocRuled u₀ hu₀ huR with hc | ⟨dp, hdp, hno⟩
            · exact .inl hc
            · exact .inr (.inr (.inl ⟨dp, hdp, fun val h => hno val h.1⟩))
  }, ?_⟩
  -- Root condition at the nodes that never count a predecessor as a witness
  intro u hu hnp
  have hv0 : ActiveNode (graftState st g) (graftCrit crit g) (n + u) :=
    (hact_iff _).mpr (.inr ⟨by omega, by omega⟩)
  have hnot : ¬ (n + u < n ∨ ∃ u', n + u = n + u' ∧ g.mayLean allowPred u' = true) := by
    rintro (hlt | ⟨u', hu', hap⟩)
    · omega
    · obtain rfl : u = u' := by omega
      rw [hnp] at hap; cases hap
  exact ⟨fun j hj ρ f hnd => (hsomeGen _ hv0 j hj ρ f hnd).resolve_right (fun h => hnot h.1),
    fun j hj cnt ρ f hnd hc => (hminGen _ hv0 j hj cnt ρ f hnd hc).resolve_right (fun h => hnot h.1)⟩

end Sabrina.OWL2.SatGraph.Coupled
