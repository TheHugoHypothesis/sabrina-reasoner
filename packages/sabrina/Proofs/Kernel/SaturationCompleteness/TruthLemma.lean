import Sabrina.Kernel.SaturationCompleteness.Cardinality
import Proofs.Kernel.SaturationCompleteness.Cardinality

/-! ### 6. Truth Lemma (`unravel_holds_label`) -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

private theorem nodeData_mem_of_label (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) {j : Nat}
    (hj : j ∈ st.labels.getD v {}) (hdata : isDataConcept (c.concept j) = true) :
    c.concept j ∈ nodeData c.table st v := by
  unfold nodeData
  have hjl : j ∈ (st.labelList.getD v #[]).toList := (hcl.labelListIff v hv j).mpr hj
  have hjlt := hcl.labelInBounds v hv j hj
  have hcj : c.table.concepts[j]? = some (c.concept j) := by
    rw [Array.getElem?_eq_getElem hjlt]
    simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
  exact List.mem_filterMap.mpr ⟨j, hjl, by simp [hcj, Option.filter, hdata]⟩

theorem unravel_data_sol {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {x : UnravelObj c st crit v₀ hcl} (hne : nodeData c.table st (objProj x) ≠ []) :
    let ds := nodeData c.table st (objProj x)
    let csp := mkSubjectsDataCSP p [(0, ds)] []
    csp.isSROIQD = true ∧
    solveDataCSP csp = some (nodeDataSol c st (objProj x)) ∧
    ∀ dp, isCoreDataPropIRI dp = true → ∀ y : (unravelInterp c st crit v₀ hcl hv₀).Data,
      (unravelInterp c st crit v₀ hcl hv₀).dataProperties dp x y ↔
      solEdge (nodeDataSol c st (objProj x)) (unravelInterp c st crit v₀ hcl hv₀) dp 0 y := by
  have ⟨hsroiqd, his⟩ := hcl.dataCSPClosed _ x.2.active hne
  have his' : (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).isSome = true := his
  have hempty : (nodeData c.table st (objProj x)).isEmpty = false := by
    cases h : nodeData c.table st (objProj x) with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  cases hsol : solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []) with
  | none => rw [hsol] at his'; simp at his'
  | some sol =>
    have hsolEq : nodeDataSol c st (objProj x) = sol := by
      simp [nodeDataSol, hempty, hsol]
    refine ⟨hsroiqd, by rw [hsolEq]; exact hsol, ?_⟩
    intro dp hdp y
    have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
      unfold isCoreDataPropIRI at hdp
      simp only [Bool.and_eq_true, bne_iff_ne] at hdp
      exact hdp
    simp [unravelInterp, solEdge, hnt, hnb]
    exact Iff.rfl

theorem unravel_ind_eq_of_lookup {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {a : Individual} {j r : Nat}
    (hlk : c.table.lookup (.nom a true) = some j)
    (hno : st.nodeOf[j]? = some r)
    (hrAct : ActiveNode st crit r) :
    ∃ (hnomR : hasPosNom c st r),
      (unravelInd c st crit v₀ hcl hv₀ a).val = .nom (nomCanon c st crit r hcl hrAct hnomR) := by
  classical
  have hex : ∃ j' r', c.table.lookup (.nom a true) = some j' ∧ st.nodeOf[j']? = some r' ∧ ActiveNode st crit r' :=
    ⟨j, r, hlk, hno, hrAct⟩
  have hnomR : hasPosNom c st r := by
    have hjlt : j < c.table.concepts.size := Table.lt_of_getElem? (Table.lookup_spec hlk)
    have hjMem : j ∈ st.labels.getD r {} := by
      have hrep := (hcl.nodeOfWf j r hno).2
      rw [← hrep]; exact hcl.repInLabels r hrAct
    exact ⟨j, hjMem, hjlt, a, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
  refine ⟨hnomR, ?_⟩
  unfold unravelInd
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hjEq : Classical.choose hex = j := Option.some.inj (hspec.1.symm.trans hlk)
  have hrEq : Classical.choose (Classical.choose_spec hex) = r := by
    have hno' : st.nodeOf[Classical.choose hex]? = some r := hjEq.symm ▸ hno
    exact Option.some.inj (hspec.2.1.symm.trans hno')
  congr 1
  exact nomCanon_eq_of_labels_iff c hcl _ _ _ _ (fun k => by rw [hrEq])

private theorem unravel_holds_of_labeledAlternative {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {hv₀ : ActiveNode st crit v₀}
    {x : UnravelObj c st crit v₀ hcl} {D J : Nat}
    (ih : ∀ k, k < c.table.concepts.size →
      objQuantDepth (c.concept k) ≤ D → k < J →
      k ∈ st.labels.getD (objProj x) {} →
      holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k)) :
    ∀ fuel k, k < c.table.concepts.size →
      objQuantDepth (c.concept k) ≤ D → k < J →
      labeledAlternative c.table (st.labels.getD (objProj x) {}) fuel k = true →
      holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hd hkj hlab
    unfold labeledAlternative at hlab
    exact ih k hk hd hkj (Std.HashSet.contains_iff_mem.mp hlab)
  | succ fuel ihf =>
    intro k hk hd hkj hlab
    unfold labeledAlternative at hlab
    rcases Bool.or_eq_true_iff.mp hlab with hmem | hmatch
    · exact ih k hk hd hkj (Std.HashSet.contains_iff_mem.mp hmem)
    · have hkN : k < c.table.nodes.size := c.wf.size ▸ hk
      have hok := c.wf.nodes k hkN
      unfold Table.NodeOK at hok
      rw [Array.getElem?_eq_getElem hkN, Array.getElem?_eq_getElem hk] at hok
      rw [Array.getElem?_eq_getElem hkN] at hmatch
      cases hnk : c.table.nodes[k] with
      | disj l r =>
        rw [hnk] at hok hmatch
        obtain ⟨hlk, hrk, cl, cr, hclGet, hcrGet, hckEq⟩ := hok
        have hlt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
        have hrt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
        have hcleq : c.concept l = cl := c.concept_eq_of_getElem? hclGet
        have hcreq : c.concept r = cr := c.concept_eq_of_getElem? hcrGet
        have hck : c.concept k = .disj (c.concept l) (c.concept r) := by
          have : c.concept k = c.table.concepts[k] := by
            simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hk]
          rw [this, hckEq, hcleq, hcreq]
        rw [hck] at hd ⊢
        simp only [objQuantDepth] at hd
        rcases Bool.or_eq_true_iff.mp hmatch with hl | hr
        · exact .inl (ihf l hlt (Nat.le_trans (Nat.le_max_left ..) hd) (Nat.lt_trans hlk hkj) hl)
        · exact .inr (ihf r hrt (Nat.le_trans (Nat.le_max_right ..) hd) (Nat.lt_trans hrk hkj) hr)
      | top | bottom | lit _ _ | conj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ | atom _ =>
        rw [hnk] at hmatch; simp at hmatch

/-- Truth Lemma: every label `j` recorded at an active unravelled object `x` holds at `x`
    in `unravelInterp`. -/
theorem unravel_holds_label {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀) :
    ∀ j, j < c.table.concepts.size →
      ∀ x : UnravelObj c st crit v₀ hcl,
        j ∈ st.labels.getD (objProj x) {} →
        holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept j) := by
  suffices hstrong : ∀ D, ∀ j, j < c.table.concepts.size → objQuantDepth (c.concept j) ≤ D →
      ∀ x : UnravelObj c st crit v₀ hcl, j ∈ st.labels.getD (objProj x) {} →
      holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept j) by
    intro j hj x hx
    exact hstrong (objQuantDepth (c.concept j)) j hj (Nat.le_refl _) x hx
  intro D
  induction D using Nat.strongRecOn with
  | ind D ihD =>
    intro j
    induction j using Nat.strongRecOn with
    | ind j ihJ =>
      intro hjlt hdep x hj
      have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
      have hok := c.wf.nodes j hjN
      unfold Table.NodeOK at hok
      rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
      have hcjGet : c.concept j = c.table.concepts[j] := by
        simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
      have hndGet : c.table.nodes.getD j .top = c.table.nodes[j] := by
        simp [Array.getD_eq_getD_getElem?, hjN]
      cases hnj : c.table.nodes[j] with
      | top =>
        rw [hnj] at hok; rw [hcjGet, hok]; trivial
      | bottom =>
        rw [hnj] at hok
        exact absurd (hcjGet.trans hok) (hcl.noBottom _ x.2.active j hj)
      | lit a pos =>
        rw [hnj] at hok
        have hca : c.concept j = .lit a pos := hcjGet.trans hok
        have hcc := hcore.conceptsCore j hjlt
        rw [hca] at hcc
        have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
          unfold isCoreClassIRI at hcc
          simp only [Bool.and_eq_true, bne_iff_ne] at hcc
          exact hcc
        rw [hca]
        cases pos with
        | true =>
          simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
          exact ⟨j, hj, hca⟩
        | false =>
          simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
          rintro ⟨j', hj', hca'⟩
          exact hcl.noComplement _ x.2.active j hj j' hj' (by rw [hca, hca']; rfl)
      | conj l r =>
        rw [hnj] at hok hndGet
        obtain ⟨hlj, hrj, cl, cr, hclGet, hcrGet, hcjEq⟩ := hok
        have hlt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
        have hrt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
        have hcleq : c.concept l = cl := c.concept_eq_of_getElem? hclGet
        have hcreq : c.concept r = cr := c.concept_eq_of_getElem? hcrGet
        have hcj : c.concept j = .conj (c.concept l) (c.concept r) := by
          rw [hcjGet, hcjEq, hcleq, hcreq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        obtain ⟨hlMem, hrMem⟩ := hcl.conjClosed _ x.2.active j hj l r hndGet
        exact ⟨ihJ l hlj hlt (Nat.le_trans (Nat.le_max_left ..) hdep) x hlMem,
               ihJ r hrj hrt (Nat.le_trans (Nat.le_max_right ..) hdep) x hrMem⟩
      | disj l r =>
        rw [hnj] at hok hndGet
        obtain ⟨hlj, hrj, cl, cr, hclGet, hcrGet, hcjEq⟩ := hok
        have hlt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
        have hrt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
        have hcleq : c.concept l = cl := c.concept_eq_of_getElem? hclGet
        have hcreq : c.concept r = cr := c.concept_eq_of_getElem? hcrGet
        have hcj : c.concept j = .disj (c.concept l) (c.concept r) := by
          rw [hcjGet, hcjEq, hcleq, hcreq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hihJ : ∀ k, k < c.table.concepts.size → objQuantDepth (c.concept k) ≤ D → k < j →
            k ∈ st.labels.getD (objProj x) {} →
            holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) :=
          fun k hk hd hkj hmem => ihJ k hkj hk hd x hmem
        rcases hcl.disjClosed _ x.2.active j hj l r hndGet with hl | hr
        · exact .inl (unravel_holds_of_labeledAlternative hihJ _ l hlt
            (Nat.le_trans (Nat.le_max_left ..) hdep) hlj hl)
        · exact .inr (unravel_holds_of_labeledAlternative hihJ _ r hrt
            (Nat.le_trans (Nat.le_max_right ..) hdep) hrj hr)
      | some ρ f =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cf, hrrGet, hcfGet, hcjEq⟩ := hok
        have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
        have hreq : c.role ρ = rr := c.role_eq_of_getElem? hrrGet
        have hfeq : c.concept f = cf := c.concept_eq_of_getElem? hcfGet
        have hcj : c.concept j = .some (c.role ρ) (c.concept f) := by
          rw [hcjGet, hcjEq, hreq, hfeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore ρ hρlt
        have hcases : (ρ ∈ st.loops.getD (objProj x) {} ∧ f ∈ st.labels.getD (objProj x) {}) ∨
            (∃ e ∈ (st.out.getD (objProj x) #[]).toList,
              ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
            (∃ (P : UnravelObj c st crit v₀ hcl) (e : WitnessEdge),
              e ∈ (st.out.getD (objProj P) #[]).toList ∧
              (∃ k, x.val = .child P.val e.group k e.target ∧ k < e.count) ∧
              ρ ∈ (c.index.superRoles.getD (c.index.inverse.getD e.role e.role) #[]).toList ∧
              f ∈ st.labels.getD (objProj P) {}) := by
          rcases hcl.someClosed _ x.2.active j hj ρ f hndGet with hA | hB | ⟨hnoNom, _, hpred⟩
          · exact .inl hA
          · exact .inr (.inl hB)
          · obtain ⟨xv, hxv⟩ := x
            cases hxv with
            | root _ _ => exact (hroot.1 j hj ρ f hndGet).elim .inl (fun h => .inr (.inl h))
            | nom r _ hnom _ => exact absurd hnom hnoNom
            | child hp _ hedge =>
              obtain ⟨e, he, hg, ht, hk⟩ := hedge
              have hinn := (hcl.outWf _ hp.active e he).2.2.2.1
              rw [ht] at hinn
              obtain ⟨hfP, hsup | hgrp⟩ := hpred e.role _ hinn hp.active
              · exact .inr (.inr ⟨⟨_, hp⟩, e, he, ⟨_, by subst hg ht; rfl, hk⟩, hsup, hfP⟩)
              · obtain ⟨e', he', hge, hcnt, hsup'⟩ := hgrp e he ht
                have ht' := hcl.groupTargetEq _ hp.active e he e' he' hge.symm
                exact .inr (.inr ⟨⟨_, hp⟩, e', he', ⟨_, by subst hg ht; dsimp only; rw [hge, ht'], Nat.lt_of_lt_of_le hk hcnt⟩, hsup', hfP⟩)
        rcases hcases with ⟨hloop, hfMem⟩ | ⟨e, he, hsup, hfMem⟩ | ⟨P, e, he, ⟨k, hxeq, hk⟩, hsup, hfMem⟩
        rotate_left 2
        · have hwf := hcl.outWf _ P.2.active e he
          have hinv := c.index_inverse_sound hwf.2.1
          have hinvRole : c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) := by
            have h2 := hinv.2
            change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
            exact h2
          have hraw : rawRel c st crit v₀ hcl (flipRole (c.role e.role)) x P :=
            .inr (.inr (.inl ⟨e.group, k, e.target, hxeq, e, he, rfl, hk, by rw [flipRole_flip]⟩))
          have hsub : RoleSubStar p (flipRole (c.role e.role)) (c.role ρ) :=
            hinvRole ▸ roleSubStar_of_superRoles c hsup
          have hclRel := ClosedRel.of_roleSubStar hsub (.base hraw)
          exact ⟨P, (holdsOriented_unravel_iff hcl hv₀ hrcore x P).mpr hclRel,
            ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) P hfMem⟩
        · refine ⟨x, (holdsOriented_unravel_iff hcl hv₀ hrcore x x).mpr (.base (.inl ⟨rfl, ρ, hloop, rfl⟩)),
            ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) x hfMem⟩
        · by_cases hnomE : hasPosNom c st e.target
          · have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
            let y : UnravelObj c st crit v₀ hcl :=
              ⟨.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE),
                .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
            have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
              .inr (.inr (.inr (.inl ⟨_, rfl, e, he, ⟨hnomE, rfl⟩, rfl⟩)))
            have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
            exact ⟨y, (holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
              ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y ((hsp.2.2 f).mp hfMem)⟩
          · have hcnt := (hcl.outWf _ x.2.active e he).2.2.1
            let y : UnravelObj c st crit v₀ hcl :=
              ⟨.child x.val e.group 0 e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, by omega⟩⟩
            have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
              .inr (.inl ⟨e.group, 0, e.target, rfl, e, he, rfl, by omega, rfl⟩)
            have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
            exact ⟨y, (holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
              ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y hfMem⟩
      | all ρ' g =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cg, hrrGet, hcgGet, hcjEq⟩ := hok
        have hρlt : ρ' < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hglt : g < c.table.concepts.size := Table.lt_of_getElem? hcgGet
        have hreq : c.role ρ' = rr := c.role_eq_of_getElem? hrrGet
        have hgeq : c.concept g = cg := c.concept_eq_of_getElem? hcgGet
        have hcj : c.concept j = .all (c.role ρ') (c.concept g) := by
          rw [hcjGet, hcjEq, hreq, hgeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore ρ' hρlt
        intro y hrel
        have hclRel := (holdsOriented_unravel_iff hcl hv₀ hrcore x y).mp hrel
        have hgLab := unravel_all_closed hcore hj hndGet hclRel
        exact unravel_holds_of_labeledAlternative
          (D := objQuantDepth (c.concept g)) (J := g + 1)
          (fun k hk hd _ hmem => ihD (objQuantDepth (c.concept k)) (by omega) k hk (Nat.le_refl _) y hmem)
          _ g hglt (Nat.le_refl _) (Nat.lt_succ_self g) hgLab
      | min n ρ f =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cf, hrrGet, hcfGet, hcjEq⟩ := hok
        have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
        have hreq : c.role ρ = rr := c.role_eq_of_getElem? hrrGet
        have hfeq : c.concept f = cf := c.concept_eq_of_getElem? hcfGet
        have hcj : c.concept j = .min n (c.role ρ) (c.concept f) := by
          rw [hcjGet, hcjEq, hreq, hfeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore ρ hρlt
        cases n with
        | zero => exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
        | succ m' =>
          have hcases : MinOld c st crit (objProj x) (m' + 1) ρ f ∨
              ((∃ (P : UnravelObj c st crit v₀ hcl) (e : WitnessEdge),
                e ∈ (st.out.getD (objProj P) #[]).toList ∧
                (∃ k, x.val = .child P.val e.group k e.target ∧ k < e.count) ∧
                ρ ∈ (c.index.superRoles.getD (c.index.inverse.getD e.role e.role) #[]).toList ∧
                f ∈ st.labels.getD (objProj P) {}) ∧
              (m' + 1 ≤ 1 ∨ ∃ e ∈ (st.out.getD (objProj x) #[]).toList,
                ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {} ∧
                ¬ hasPosNom c st e.target ∧ m' + 1 ≤ e.count + 1)) := by
            rcases hcl.minClosed _ x.2.active j hj (m' + 1) ρ f hndGet (by omega) with
              hold | ⟨⟨hnoNom, _, hpred⟩, hrest⟩
            · exact .inl hold
            · obtain ⟨xv, hxv⟩ := x
              cases hxv with
              | root _ _ => exact .inl (hroot.2 j hj (m' + 1) ρ f hndGet (by omega))
              | nom r _ hnom _ => exact absurd hnom hnoNom
              | child hp _ hedge =>
                obtain ⟨e, he, hg, ht, hk⟩ := hedge
                have hinn := (hcl.outWf _ hp.active e he).2.2.2.1
                rw [ht] at hinn
                obtain ⟨hfP, hsup | hgrp⟩ := hpred e.role _ hinn hp.active
                · exact .inr ⟨⟨⟨_, hp⟩, e, he, ⟨_, by subst hg ht; rfl, hk⟩, hsup, hfP⟩, hrest⟩
                · obtain ⟨e', he', hge, hcnt, hsup'⟩ := hgrp e he ht
                  have ht' := hcl.groupTargetEq _ hp.active e he e' he' hge.symm
                  exact .inr ⟨⟨⟨_, hp⟩, e', he', ⟨_, by subst hg ht; dsimp only; rw [hge, ht'], Nat.lt_of_lt_of_le hk hcnt⟩, hsup', hfP⟩, hrest⟩
          rcases hcases with
            (⟨hn1, hloop, hfMem⟩ | ⟨hn1, e, he, hsup, hfMem⟩ | ⟨e, he, herole, hefil, hecnt⟩ |
              ⟨es, esNom, hgrpNd, hesOk, hnomNd, hesNomOk, hsum⟩) |
            ⟨⟨P, eP, heP, ⟨kP, hxeq, hkP⟩, hsupP, hfP⟩, hrest⟩
          rotate_right
          · -- Predecessor witness `P` plus `m'` tree children along a single out-edge
            have hwf := hcl.outWf _ P.2.active eP heP
            have hinv := c.index_inverse_sound hwf.2.1
            have hinvRole : c.role (c.index.inverse.getD eP.role eP.role) = flipRole (c.role eP.role) := by
              have h2 := hinv.2
              change c.role (c.index.inverse.getD eP.role eP.role) = flipRole (c.role eP.role) at h2
              exact h2
            have hrawP : rawRel c st crit v₀ hcl (flipRole (c.role eP.role)) x P :=
              .inr (.inr (.inl ⟨eP.group, kP, eP.target, hxeq, eP, heP, rfl, hkP, by rw [flipRole_flip]⟩))
            have hsubP : RoleSubStar p (flipRole (c.role eP.role)) (c.role ρ) :=
              hinvRole ▸ roleSubStar_of_superRoles c hsupP
            have hrelP := (holdsOriented_unravel_iff hcl hv₀ hrcore x P).mpr
              (ClosedRel.of_roleSubStar hsubP (.base hrawP))
            have hholdsP := ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) P hfP
            rcases hrest with hle1 | ⟨e2, he2, hsup2, hf2, hnom2, hcnt2⟩
            · have hm0 : m' = 0 := by omega
              subst hm0
              refine ⟨[P], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun y hy => ?_⟩
              rw [List.mem_singleton.mp hy]
              exact ⟨hrelP, hholdsP⟩
            · let mkChild : {k : Nat // k ∈ List.range m'} → UnravelObj c st crit v₀ hcl :=
                fun ⟨k, hk⟩ =>
                  have hklt : k < e2.count := by have := List.mem_range.mp hk; omega
                  ⟨.child x.val e2.group k e2.target, .child x.2 hnom2 ⟨e2, he2, rfl, rfl, hklt⟩⟩
              let ys := (List.range m').attach.map mkChild
              have hysLen : ys.length = m' := by
                dsimp only [ys]
                rw [List.length_map, List.length_attach, List.length_range]
              have hndAtt : (List.range m').attach.Nodup := by
                have haux : ∀ {α : Type} (l : List α), l.Nodup → l.attach.Nodup := by
                  intro α l hl
                  induction l with
                  | nil => exact List.nodup_nil
                  | cons a tl ih =>
                    obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hl
                    simp only [List.attach_cons]
                    refine List.nodup_cons.mpr ⟨?_, list_nodup_map_inj
                      (f := fun (x : {y // y ∈ tl}) => (⟨x.1, List.mem_cons_of_mem _ x.2⟩ : {y // y ∈ a :: tl}))
                      (fun x₁ x₂ h => Subtype.ext (by injection h)) (ih hnt)⟩
                    intro hm
                    obtain ⟨⟨b, hb⟩, _, heq⟩ := List.mem_map.mp hm
                    have hba : b = a := congrArg Subtype.val heq
                    exact hna (hba ▸ hb)
                exact haux _ List.nodup_range
              have hysNd : ys.Nodup := by
                refine list_nodup_map_inj ?_ hndAtt
                intro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
                have hval := congrArg Subtype.val heq
                dsimp only [mkChild] at hval
                injection hval with _ _ hkEq _
                exact Subtype.ext hkEq
              have hPnot : P ∉ ys := by
                intro hP
                obtain ⟨⟨k, hk⟩, _, hyEq⟩ := List.mem_map.mp hP
                have hval := congrArg Subtype.val hyEq
                dsimp only [mkChild] at hval
                exact RawObj.child_not_mutual hval.symm hxeq
              refine ⟨P :: ys, (List.length_cons (a := P) (as := ys)).trans (congrArg (· + 1) hysLen), List.nodup_cons.mpr ⟨hPnot, hysNd⟩, fun y hy => ?_⟩
              rcases List.mem_cons.mp hy with rfl | hyIn
              · exact ⟨hrelP, hholdsP⟩
              · obtain ⟨⟨k, hk⟩, _, rfl⟩ := List.mem_map.mp hyIn
                have hklt : k < e2.count := by have := List.mem_range.mp hk; omega
                have hraw : rawRel c st crit v₀ hcl (c.role e2.role) x (mkChild ⟨k, hk⟩) :=
                  .inr (.inl ⟨e2.group, k, e2.target, rfl, e2, he2, rfl, hklt, rfl⟩)
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x _).mpr
                    (ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup2) (.base hraw)),
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) _ hf2⟩
          · have hm0 : m' = 0 := by omega
            subst hm0
            refine ⟨[x], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x x).mpr (.base (.inl ⟨rfl, ρ, hloop, rfl⟩)),
              ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) x hfMem⟩
          · have hm0 : m' = 0 := by omega
            subst hm0
            by_cases hnomE : hasPosNom c st e.target
            · have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
              let y : UnravelObj c st crit v₀ hcl :=
                ⟨.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE),
                  .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
              have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                .inr (.inr (.inr (.inl ⟨_, rfl, e, he, ⟨hnomE, rfl⟩, rfl⟩)))
              have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
              refine ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => ?_⟩
              rw [List.mem_singleton.mp hz]
              exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y ((hsp.2.2 f).mp hfMem)⟩
            · have hcnt := (hcl.outWf _ x.2.active e he).2.2.1
              let y : UnravelObj c st crit v₀ hcl :=
                ⟨.child x.val e.group 0 e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, by omega⟩⟩
              have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                .inr (.inl ⟨e.group, 0, e.target, rfl, e, he, rfl, by omega, rfl⟩)
              have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
              refine ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => ?_⟩
              rw [List.mem_singleton.mp hz]
              exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y hfMem⟩
          · have hfMem : f ∈ st.labels.getD e.target {} := hefil ▸ (hcl.outWf _ x.2.active e he).2.2.2.2
            by_cases hnomE : hasPosNom c st e.target
            · have hle1 := hcl.nomTargetCountOne _ x.2.active e he hnomE
              have hm0 : m' = 0 := by omega
              subst hm0
              have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
              let y : UnravelObj c st crit v₀ hcl :=
                ⟨.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE),
                  .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
              have hraw : rawRel c st crit v₀ hcl (c.role ρ) x y :=
                .inr (.inr (.inr (.inl ⟨_, rfl, e, he, ⟨hnomE, rfl⟩, by rw [herole]⟩)))
              refine ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => ?_⟩
              rw [List.mem_singleton.mp hz]
              exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr (.base hraw),
                ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y ((hsp.2.2 f).mp hfMem)⟩
            · -- Construct `m' + 1` distinct tree children `child x.val e.group k e.target` for `0 ≤ k < m' + 1`
              let mkChild : {k : Nat // k ∈ List.range (m' + 1)} → UnravelObj c st crit v₀ hcl :=
                fun ⟨k, hk⟩ =>
                  have hklt : k < e.count := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hecnt
                  ⟨.child x.val e.group k e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, hklt⟩⟩
              let ys := (List.range (m' + 1)).attach.map mkChild
              have hysLen : ys.length = m' + 1 := by
                dsimp only [ys]
                rw [List.length_map, List.length_attach, List.length_range]
              refine ⟨ys, hysLen, ?_, ?_⟩
              · have hndAtt : (List.range (m' + 1)).attach.Nodup := by
                  have haux : ∀ {α : Type} (l : List α), l.Nodup → l.attach.Nodup := by
                    intro α l hl
                    induction l with
                    | nil => exact List.nodup_nil
                    | cons a tl ih =>
                      obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hl
                      simp only [List.attach_cons]
                      refine List.nodup_cons.mpr ⟨?_, list_nodup_map_inj
                        (f := fun (x : {y // y ∈ tl}) => (⟨x.1, List.mem_cons_of_mem _ x.2⟩ : {y // y ∈ a :: tl}))
                        (fun x₁ x₂ h => Subtype.ext (by injection h)) (ih hnt)⟩
                      intro hm
                      obtain ⟨⟨b, hb⟩, _, heq⟩ := List.mem_map.mp hm
                      have hba : b = a := congrArg Subtype.val heq
                      exact hna (hba ▸ hb)
                  exact haux _ List.nodup_range
                refine list_nodup_map_inj ?_ hndAtt
                intro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
                have hval := congrArg Subtype.val heq
                dsimp only [mkChild] at hval
                injection hval with _ _ hkEq _
                exact Subtype.ext hkEq
              · intro y hy
                obtain ⟨⟨k, hk⟩, _, rfl⟩ := List.mem_map.mp hy
                have hklt : k < e.count := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hecnt
                have hraw : rawRel c st crit v₀ hcl (c.role ρ) x (mkChild ⟨k, hk⟩) :=
                  .inr (.inl ⟨e.group, k, e.target, rfl, e, he, rfl, hklt, by rw [herole]⟩)
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x _).mpr (.base hraw),
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) _ hfMem⟩
          · -- Distinct edge groups `es` with non-nominal targets: build `∑ e.count ≥ m' + 1` tree children and take `m' + 1`
            have hfoldAdd : ∀ (l : List WitnessEdge) (a : Nat),
                l.foldl (fun acc e => acc + e.count) a = a + l.foldl (fun acc e => acc + e.count) 0 := by
              intro l
              induction l with
              | nil => intro a; simp
              | cons e tl ih =>
                intro a
                simp only [List.foldl_cons, Nat.zero_add]
                rw [ih (a + e.count), ih e.count]
                omega
            have hattachNd : ∀ {α : Type} (l : List α), l.Nodup → l.attach.Nodup := by
              intro α l hl
              induction l with
              | nil => exact List.nodup_nil
              | cons a tl ih =>
                obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hl
                simp only [List.attach_cons]
                refine List.nodup_cons.mpr ⟨?_, list_nodup_map_inj
                  (f := fun (z : {y // y ∈ tl}) => (⟨z.1, List.mem_cons_of_mem _ z.2⟩ : {y // y ∈ a :: tl}))
                  (fun z₁ z₂ h => Subtype.ext (by injection h)) (ih hnt)⟩
                intro hm
                obtain ⟨⟨b, hb⟩, _, heq⟩ := List.mem_map.mp hm
                have hba : b = a := congrArg Subtype.val heq
                exact hna (hba ▸ hb)
            have hbuild : ∀ (l : List WitnessEdge),
                (l.map (·.group)).Nodup →
                (∀ e ∈ l, e ∈ (st.out.getD (rawProj v₀ x.val) #[]).toList ∧
                  ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
                  f ∈ st.labels.getD e.target {} ∧
                  ¬ hasPosNom c st e.target) →
                ∃ ys : List (UnravelObj c st crit v₀ hcl),
                  ys.length = l.foldl (fun acc e => acc + e.count) 0 ∧
                  ys.Nodup ∧
                  (∀ y ∈ ys, ∃ e ∈ l, ∃ k < e.count, y.val = .child x.val e.group k e.target) := by
              intro l
              induction l with
              | nil =>
                intro _ _
                exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
              | cons e tl ih =>
                intro hnd hokL
                simp only [List.map_cons] at hnd
                obtain ⟨hnotIn, hndTl⟩ := List.nodup_cons.mp hnd
                obtain ⟨he, hsup, hfMem, hnomE⟩ := hokL e (List.mem_cons_self ..)
                obtain ⟨ys2, hlen2, hnd2, hmem2⟩ := ih hndTl (fun e' he' => hokL e' (List.mem_cons_of_mem _ he'))
                let mkChild : {k : Nat // k ∈ List.range e.count} → UnravelObj c st crit v₀ hcl :=
                  fun ⟨k, hk⟩ =>
                    ⟨.child x.val e.group k e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, List.mem_range.mp hk⟩⟩
                let ys1 := (List.range e.count).attach.map mkChild
                have hlen1 : ys1.length = e.count := by
                  simp only [ys1, List.length_map, List.length_attach, List.length_range]
                have hnd1 : ys1.Nodup := by
                  refine list_nodup_map_inj ?_ (hattachNd _ List.nodup_range)
                  intro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
                  have hval := congrArg Subtype.val heq
                  dsimp only [mkChild] at hval
                  injection hval with _ _ hkEq _
                  exact Subtype.ext hkEq
                refine ⟨ys1 ++ ys2, ?_, ?_, ?_⟩
                · rw [List.length_append, hlen1, hlen2]
                  simp only [List.foldl_cons, Nat.zero_add]
                  rw [hfoldAdd tl e.count]
                · refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
                  intro y1 hy1 y2 hy2 heq
                  subst heq
                  obtain ⟨⟨k1, _⟩, _, rfl⟩ := List.mem_map.mp hy1
                  obtain ⟨e', he', k2, _, hval2⟩ := hmem2 _ hy2
                  dsimp only [mkChild] at hval2
                  injection hval2 with _ hgrpEq _ _
                  exact hnotIn (List.mem_map.mpr ⟨e', he', hgrpEq.symm⟩)
                · intro y hy
                  rcases List.mem_append.mp hy with hy1 | hy2
                  · obtain ⟨⟨k, hk⟩, _, rfl⟩ := List.mem_map.mp hy1
                    exact ⟨e, List.mem_cons_self .., k, List.mem_range.mp hk, rfl⟩
                  · obtain ⟨e', he', k, hk, hval⟩ := hmem2 y hy2
                    exact ⟨e', List.mem_cons_of_mem _ he', k, hk, hval⟩
            obtain ⟨ysNonNom, hlen1, hnd1, hmem1⟩ := hbuild es hgrpNd hesOk
            have hbuildNom : ∀ (l : List WitnessEdge),
                (l.map (fun e => canonNom c st crit e.target)).Nodup →
                (∀ e ∈ l, e ∈ (st.out.getD (rawProj v₀ x.val) #[]).toList ∧
                  ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
                  f ∈ st.labels.getD e.target {} ∧
                  hasPosNom c st e.target) →
                ∃ ys : List (UnravelObj c st crit v₀ hcl),
                  ys.length = l.length ∧
                  ys.Nodup ∧
                  (∀ y ∈ ys, ∃ e ∈ l, ∃ (hnomE : hasPosNom c st e.target) (he : e ∈ (st.out.getD (rawProj v₀ x.val) #[]).toList),
                    y.val = .nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE)) := by
              intro l
              induction l with
              | nil =>
                intro _ _
                exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
              | cons e tl ih =>
                intro hnd hokL
                simp only [List.map_cons] at hnd
                obtain ⟨hnotIn, hndTl⟩ := List.nodup_cons.mp hnd
                obtain ⟨he, hsup, hfMem, hnomE⟩ := hokL e (List.mem_cons_self ..)
                obtain ⟨ys2, hlen2, hnd2, hmem2⟩ := ih hndTl (fun e' he' => hokL e' (List.mem_cons_of_mem _ he'))
                have hactE := hcl.activeOut _ x.2.active e he
                have hsp := nomCanon_spec c hcl hactE hnomE
                let y0 : UnravelObj c st crit v₀ hcl :=
                  ⟨.nom (nomCanon c st crit e.target hcl hactE hnomE),
                    .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
                refine ⟨y0 :: ys2, by simp [hlen2], ?_, ?_⟩
                · refine List.nodup_cons.mpr ⟨?_, hnd2⟩
                  intro hm
                  obtain ⟨e', he', hnomE', heE', hval'⟩ := hmem2 y0 hm
                  have hnc : nomCanon c st crit e.target hcl hactE hnomE =
                      nomCanon c st crit e'.target hcl (hcl.activeOut _ x.2.active e' heE') hnomE' := by
                    dsimp only [y0] at hval'; injection hval'
                  have hcEq : canonNom c st crit e.target = canonNom c st crit e'.target := by
                    rw [canonNom_eq_nomCanon c hcl hactE hnomE,
                        canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e' heE') hnomE', hnc]
                  exact hnotIn (List.mem_map.mpr ⟨e', he', hcEq.symm⟩)
                · intro y hy
                  rcases List.mem_cons.mp hy with rfl | htl
                  · exact ⟨e, List.mem_cons_self .., hnomE, he, rfl⟩
                  · obtain ⟨e', he', hnomE', heE', hval'⟩ := hmem2 y htl
                    exact ⟨e', List.mem_cons_of_mem _ he', hnomE', heE', hval'⟩
            obtain ⟨ysNom, hlen2, hnd2, hmem2⟩ := hbuildNom esNom hnomNd hesNomOk
            let ys := ysNonNom ++ ysNom
            have hysLen : ys.length = (es.foldl (fun acc e => acc + e.count) 0) + esNom.length := by
              simp only [ys, List.length_append, hlen1, hlen2]
            have hysNd : ys.Nodup := by
              refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
              intro y1 hy1 y2 hy2 heq
              subst heq
              obtain ⟨_, _, _, _, hval1⟩ := hmem1 y1 hy1
              obtain ⟨_, _, _, _, hval2⟩ := hmem2 y1 hy2
              rw [hval1] at hval2
              cases hval2
            have hle : m' + 1 ≤ ys.length := by omega
            refine ⟨ys.take (m' + 1), ?_, ?_, ?_⟩
            · exact (List.length_take).trans (Nat.min_eq_left hle)
            · exact hysNd.take
            · intro y hy
              rcases List.mem_append.mp (List.mem_of_mem_take hy) with hy1 | hy2
              · obtain ⟨e, heEs, k, hklt, hval⟩ := hmem1 y hy1
                obtain ⟨he, hsup, hfMem, _⟩ := hesOk e heEs
                have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                  .inr (.inl ⟨e.group, k, e.target, hval, e, he, rfl, hklt, rfl⟩)
                have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
                have hnode : objProj y = e.target := by change rawProj v₀ y.val = e.target; rw [hval]; rfl
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y (by rw [hnode]; exact hfMem)⟩
              · obtain ⟨e, heEs, hnomE, he, hval⟩ := hmem2 y hy2
                obtain ⟨_, hsup, hfMem, _⟩ := hesNomOk e heEs
                have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
                have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                  .inr (.inr (.inr (.inl ⟨_, hval, e, he, ⟨hnomE, rfl⟩, rfl⟩)))
                have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
                have hnode : objProj y = nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE := by
                  change rawProj v₀ y.val = _; rw [hval]; rfl
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y
                    (by rw [hnode]; exact (hsp.2.2 f).mp hfMem)⟩
      | max m s d =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cd, hrrGet, hcdGet, hcjEq⟩ := hok
        have hslt : s < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hdlt : d < c.table.concepts.size := Table.lt_of_getElem? hcdGet
        have hreq : c.role s = rr := c.role_eq_of_getElem? hrrGet
        have hdeq : c.concept d = cd := c.concept_eq_of_getElem? hcdGet
        have hcj : c.concept j = .max m (c.role s) (c.concept d) := by
          rw [hcjGet, hcjEq, hreq, hdeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore s hslt
        have hih_nd : ∀ y : UnravelObj c st crit v₀ hcl,
            (∃ nd ∈ st.labels.getD (objProj y) {}, c.concept nd = (c.concept d).dual) →
            ¬ holds (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d) := by
          rintro y ⟨nd, hndMem, hndEq⟩
          have hndlt := hcl.labelInBounds _ y.2.active nd hndMem
          have hndDep : objQuantDepth (c.concept nd) < D := by
            rw [hndEq, objQuantDepth_dual]; omega
          have hholdsNd := ihD (objQuantDepth (c.concept nd)) hndDep nd hndlt (Nat.le_refl _) y hndMem
          rw [hndEq] at hholdsNd
          exact (holds_dual (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d)).mp hholdsNd
        have hnot := unravel_atMost hcl hcore hv₀ hj hndGet hih_nd
        intro hat
        apply hnot
        obtain ⟨ys, hyl, hynd, hyq⟩ := hat
        exact ⟨ys, hyl, hynd, fun y hy =>
          let ⟨hr, hd⟩ := hyq y hy
          ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mp hr, hd⟩⟩
      | atom c' =>
        rw [hnj] at hok hndGet
        have hcj : c.concept j = c' := hcjGet.trans hok
        have hcc := hcore.conceptsCore j hjlt
        rw [hcj] at hcc ⊢
        cases c' with
        | top => trivial
        | bottom => exact absurd hcj (hcl.noBottom _ x.2.active j hj)
        | lit a pos =>
          dsimp only at hcc
          have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
            unfold isCoreClassIRI at hcc
            simp only [Bool.and_eq_true, bne_iff_ne] at hcc
            exact hcc
          cases pos with
          | true =>
            simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
            exact ⟨j, hj, hcj⟩
          | false =>
            simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
            rintro ⟨j', hj', hca'⟩
            exact hcl.noComplement _ x.2.active j hj j' hj' (by rw [hcj, hca']; rfl)
        | self r pos =>
          dsimp only at hcc
          cases pos with
          | true =>
            cases hlk : c.table.lookupRole r with
            | none => rw [hlk] at hcc; simp at hcc
            | some ρ =>
              have hloop := hcl.selfPosClosed _ x.2.active j hj r hndGet ρ hlk
              have hreq : c.role ρ = r := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
              exact (holdsOriented_unravel_iff hcl hv₀ hcc.1 x x).mpr (.base (.inl ⟨rfl, ρ, hloop, hreq⟩))
          | false =>
            intro hrel
            exact unravel_self_neg hcore hj hndGet ((holdsOriented_unravel_iff hcl hv₀ hcc.1 x x).mp hrel)
        | nom a pos =>
          cases pos with
          | true =>
            have hlk : c.table.lookup (.nom a true) = some j := by
              have hlc := hcore.canon.lookupComplete j hjlt
              have : c.table.concepts[j] = .nom a true := hcjGet.symm.trans hcj
              rwa [this] at hlc
            obtain ⟨r, hno, hrAct, hlabEq⟩ := hcl.nomCoo _ x.2.active j hj a hndGet
            obtain ⟨hnomR, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlk hno hrAct
            have hnomX : hasPosNom c st (objProj x) := ⟨j, hj, hjlt, a, hcj⟩
            obtain ⟨rnom, hxNom⟩ := (x.2.hasPosNom_iff).mp hnomX
            have hproj : objProj x = rnom := by simp [objProj, hxNom, rawProj]
            have hrnomAct : ActiveNode st crit rnom := hproj ▸ x.2.active
            have hrnomNom : hasPosNom c st rnom := hproj ▸ hnomX
            have hxCan : nomCanon c st crit rnom hcl hrnomAct hrnomNom = rnom := by
              have hv := x.2; rw [hxNom] at hv
              cases hv with | nom _ _ _ hc => exact hc
            apply Subtype.ext
            change x.val = (unravelInd c st crit v₀ hcl hv₀ a).val
            rw [hindVal, hxNom]
            congr 1
            have hcr := nomCanon_eq_of_labels_iff c hcl hrAct x.2.active hnomR hnomX
              (fun k => (hlabEq k).symm)
            have h1 := nomCanon_eq_of_labels_iff c hcl x.2.active hrnomAct hnomX hrnomNom
              (fun k => by simp [hxNom, rawProj])
            exact (hcr.trans (h1.trans hxCan)).symm
          | false =>
            obtain ⟨jpos, r, hlkPos, hnoPos, hrAct⟩ := hcl.nomNegHasNode _ x.2.active j hj a hndGet
            obtain ⟨hnomR, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkPos hnoPos hrAct
            intro heq
            change x = unravelInd c st crit v₀ hcl hv₀ a at heq
            have hjposR : jpos ∈ st.labels.getD r {} := by
              have hrep := (hcl.nodeOfWf jpos r hnoPos).2
              rw [← hrep]; exact hcl.repInLabels r hrAct
            have hsp := nomCanon_spec c hcl hrAct hnomR
            have hjposX : jpos ∈ st.labels.getD (objProj x) {} := by
              have hxVal : x.val = .nom (nomCanon c st crit r hcl hrAct hnomR) :=
                (congrArg Subtype.val heq).trans hindVal
              simp only [objProj, hxVal, rawProj]
              exact (hsp.2.2 jpos).mp hjposR
            have hcpos : c.concept jpos = .nom a true := c.concept_eq_of_getElem? (Table.lookup_spec hlkPos)
            exact hcl.noComplement _ x.2.active j hj jpos hjposX (by rw [hcj, hcpos]; rfl)
        | dataSome dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataSome dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hl := (Bool.and_eq_true_iff.mp hsroiqd).1
            have hL : ⟨0, dp, dr, 1⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).lowers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .dataSome dp dr, hmemDs, rfl⟩
            exact List.all_eq_true.mp hl _ hL
          obtain ⟨y, hse, hdY⟩ := solEdge_holds_dataSome hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk
          exact ⟨y, (hdpIff dp hcc y).mpr hse, hdY⟩
        | dataAll dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataAll dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hu := (Bool.and_eq_true_iff.mp hsroiqd).2
            have hU : ⟨0, dp, .complement dr, 0⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).uppers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_append, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .inl (.inl ⟨.dataAll dp dr, hmemDs, rfl⟩)⟩
            exact List.all_eq_true.mp hu _ hU
          intro y hy
          exact solEdge_holds_dataAll hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk y ((hdpIff dp hcc y).mp hy)
        | dataValue dp lit pos =>
          dsimp only at hcc
          have hmemDs : Concept.dataValue dp lit pos ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          cases pos with
          | true =>
            have hlitOk : (decodeLiteral lit).isSome = true := by
              have hl := (Bool.and_eq_true_iff.mp hsroiqd).1
              have hL : ⟨0, dp, .oneOf [lit], 1⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).lowers := by
                simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_filterMap]
                exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .dataValue dp lit true, hmemDs, rfl⟩
              have h1 := List.all_eq_true.mp hl _ hL
              simpa [DataRange.isSROIQD, isExactAtomicDataRange] using h1
            exact (hdpIff dp hcc _).mpr
              (solEdge_holds_dataValue_true hsol (unravelInterp c st crit v₀ hcl hv₀)
                (List.mem_cons_self ..) hmemDs hlitOk)
          | false =>
            have hlitOk : (decodeLiteral lit).isSome = true := by
              have hu := (Bool.and_eq_true_iff.mp hsroiqd).2
              have hU : ⟨0, dp, .oneOf [lit], 0⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).uppers := by
                simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_append, List.mem_filterMap]
                exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .inl (.inl ⟨.dataValue dp lit false, hmemDs, rfl⟩)⟩
              have h1 := List.all_eq_true.mp hu _ hU
              simpa [DataRange.isSROIQD, isExactAtomicDataRange] using h1
            intro hy
            exact solEdge_holds_dataValue_false hsol (unravelInterp c st crit v₀ hcl hv₀)
              (List.mem_cons_self ..) hmemDs hlitOk ((hdpIff dp hcc _).mp hy)
        | dataMin n dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataMin n dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hl := (Bool.and_eq_true_iff.mp hsroiqd).1
            have hL : ⟨0, dp, dr, n⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).lowers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .dataMin n dp dr, hmemDs, rfl⟩
            exact List.all_eq_true.mp hl _ hL
          obtain ⟨ys, hyl, hynd, hyq⟩ := solEdge_holds_dataMin hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk
          exact ⟨ys, hyl, hynd, fun y hy =>
            let ⟨hse, hdY⟩ := hyq y hy
            ⟨(hdpIff dp hcc y).mpr hse, hdY⟩⟩
        | dataMax m dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataMax m dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hu := (Bool.and_eq_true_iff.mp hsroiqd).2
            have hU : ⟨0, dp, dr, m⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).uppers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_append, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .inl (.inl ⟨.dataMax m dp dr, hmemDs, rfl⟩)⟩
            exact List.all_eq_true.mp hu _ hU
          have hnot := solEdge_holds_dataMax hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk
          rintro ⟨ys, hyl, hynd, hyq⟩
          exact hnot ⟨ys, hyl, hynd, fun y hy =>
            let ⟨hdpY, hdY⟩ := hyq y hy
            ⟨(hdpIff dp hcc y).mp hdpY, hdY⟩⟩
        | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ =>
          exact False.elim (hcl.atomValid _ x.2.active j hj _ hndGet)

end Sabrina.OWL2.SatGraph.Verification
