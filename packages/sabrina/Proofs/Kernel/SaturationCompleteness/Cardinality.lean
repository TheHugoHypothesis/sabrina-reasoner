import Sabrina.Kernel.SaturationCompleteness.Cardinality
import Proofs.Kernel.SaturationCompleteness.ClosedRel

/-! Proofs about `Sabrina.Kernel.SaturationCompleteness.Cardinality`. -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

theorem roleSubStar_of_superRoles (c : CoreTBox p) {ρ s : Nat}
    (h : s ∈ (c.index.superRoles.getD ρ #[]).toList) :
    RoleSubStar p (c.role ρ) (c.role s) :=
  c.index_superRoles_rel (RoleSubStar p) RoleSubStar.refl
    (fun h1 h2 => h1.trans h2)
    (fun hmem => .step (.refl _) hmem)
    (fun hmem => .stepConv (.refl _) (by simpa [flipRole_flip] using hmem))
    h

theorem objQuantDepth_dual : ∀ c : Concept, objQuantDepth c.dual = objQuantDepth c
  | .top | .bottom | .lit .. | .nom .. | .self ..
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMax .. => by
    simp [Concept.dual, objQuantDepth]
  | .dataMin n dp d => by cases n <;> simp [Concept.dual, objQuantDepth]
  | .conj a b => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual a, objQuantDepth_dual b]
  | .disj a b => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual a, objQuantDepth_dual b]
  | .some r c => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual c]
  | .all r c => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual c]
  | .min n r c => by
    cases n <;> simp [Concept.dual, objQuantDepth]
  | .max n r c => by
    simp [Concept.dual, objQuantDepth]

private theorem forIn_list_yield_eq_foldl {α β : Type} (xs : List α) (init : β) (f : α → β → β) :
    (forIn (m := Id) xs init fun a b => pure (.yield (f a b))) =
      xs.foldl (fun b a => f a b) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [forIn, List.forIn'_cons, Pure.pure, Bind.bind, List.foldl_cons]
    exact ih (f a init)

theorem list_nodup_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (hnd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hndr⟩
    intro hm
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    exact hna (hinj b a hfab ▸ hb)

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem mergeCandidates_map_spec (c : CoreTBox p) (st : State) (v s d : Nat) :
    let groups : Std.HashMap Nat Nat := (st.out.getD v #[]).foldl (init := {}) fun groups edge =>
      if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
        groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
      else groups
    let self := if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0
    mergeCandidates c c.index st v s d =
      self + groups.toArray.toList.foldl (fun n entry => n + entry.2) 0 ∧
    (∀ e ∈ (st.out.getD v #[]).toList,
      (c.index.superRoles.getD e.role #[]).contains s = true →
      (st.labels.getD e.target {}).contains d = true →
      ∃ cnt, groups[e.group]? = some cnt ∧ e.count ≤ cnt) ∧
    (∀ g cnt, groups[g]? = some cnt →
      ∃ e ∈ (st.out.getD v #[]).toList,
        e.group = g ∧ (c.index.superRoles.getD e.role #[]).contains s = true ∧
        (st.labels.getD e.target {}).contains d = true ∧ e.count ≤ cnt) := by
  have heqMC :
      mergeCandidates c c.index st v s d =
        (if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0) +
        ((st.out.getD v #[]).foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
          if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
            groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
          else groups).toArray.toList.foldl (fun n entry => n + entry.2) 0 := by
    unfold mergeCandidates
    simp only [Id.run, Pure.pure, Bind.bind, ← Array.foldl_toList]
    rw [← Array.forIn_toList]
    have hstep :
        (forIn (m := Id) (st.out.getD v #[]).toList ({} : Std.HashMap Nat Nat) fun edge __s =>
          if ((c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d) = true then
            ForInStep.yield (__s.alter edge.group fun old => some (max edge.count (old.getD 0)))
          else ForInStep.yield __s) =
        (st.out.getD v #[]).toList.foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
          if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
            groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
          else groups := by
      have hite : (fun (edge : WitnessEdge) (__s : Std.HashMap Nat Nat) =>
            if ((c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d) = true then
              ForInStep.yield (__s.alter edge.group fun old => some (max edge.count (old.getD 0)))
            else ForInStep.yield __s) =
          (fun edge __s => pure (f := Id) (ForInStep.yield (
            if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
              __s.alter edge.group (fun old => some (max edge.count (old.getD 0)))
            else __s))) := by
        funext edge __s; split <;> rfl
      rw [hite]
      exact forIn_list_yield_eq_foldl ..
    rw [hstep]
    exact foldl_add_shift Prod.snd _ _
  have hfold : ∀ (es : List WitnessEdge) (m : Std.HashMap Nat Nat),
      (∀ (g cnt : Nat), m[g]? = some cnt →
        ∃ e ∈ (st.out.getD v #[]).toList,
          e.group = g ∧ (c.index.superRoles.getD e.role #[]).contains s = true ∧
          (st.labels.getD e.target {}).contains d = true ∧ e.count ≤ cnt) →
      (∀ e ∈ es, e ∈ (st.out.getD v #[]).toList) →
      let m' := es.foldl (init := m) fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups
      (∀ (g cnt : Nat), m[g]? = some cnt → ∃ cnt', m'[g]? = some cnt' ∧ cnt ≤ cnt') ∧
      (∀ e ∈ es, (c.index.superRoles.getD e.role #[]).contains s = true →
        (st.labels.getD e.target {}).contains d = true →
        ∃ cnt, m'[e.group]? = some cnt ∧ e.count ≤ cnt) ∧
      (∀ (g cnt : Nat), m'[g]? = some cnt →
        ∃ e ∈ (st.out.getD v #[]).toList,
          e.group = g ∧ (c.index.superRoles.getD e.role #[]).contains s = true ∧
          (st.labels.getD e.target {}).contains d = true ∧ e.count ≤ cnt) := by
    intro es
    induction es with
    | nil =>
      intro m hm _
      exact ⟨fun g cnt h => ⟨cnt, h, Nat.le_refl _⟩, fun _ h => by simp at h, hm⟩
    | cons e rest ih =>
      intro m hm hsub
      simp only [List.foldl_cons]
      have heMem := hsub e (List.mem_cons_self ..)
      have hrestSub : ∀ e' ∈ rest, e' ∈ (st.out.getD v #[]).toList :=
        fun e' h => hsub e' (List.mem_cons_of_mem _ h)
      by_cases hcond : ((c.index.superRoles.getD e.role #[]).contains s &&
          (st.labels.getD e.target {}).contains d) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp hcond
        let m1 := m.alter e.group (fun old => some (max e.count (old.getD 0)))
        have hm1_get : ∀ g, m1[g]? =
            if g == e.group then some (max e.count (m[e.group]?.getD 0)) else m[g]? := by
          intro g
          dsimp only [m1]
          rw [Std.HashMap.getElem?_alter]
          by_cases hge : e.group == g
          · have heq : e.group = g := by simpa using hge
            subst heq
            simp
          · have hne : e.group ≠ g := by simpa using hge
            have hge' : (g == e.group) = false := beq_false_of_ne (Ne.symm hne)
            simp [hge, hge']
        have hm1_inv : ∀ g cnt, m1[g]? = some cnt →
            ∃ e' ∈ (st.out.getD v #[]).toList,
              e'.group = g ∧ (c.index.superRoles.getD e'.role #[]).contains s = true ∧
              (st.labels.getD e'.target {}).contains d = true ∧ e'.count ≤ cnt := by
          intro g cnt hget
          rw [hm1_get] at hget
          by_cases hge : g = e.group
          · subst hge
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            exact ⟨e, heMem, rfl, hs, hd, hget ▸ Nat.le_max_left ..⟩
          · have hbf : (g == e.group) = false := beq_false_of_ne hge
            rw [hbf] at hget; simp only [Bool.false_eq_true, ↓reduceIte] at hget
            exact hm g cnt hget
        obtain ⟨hmono, hrestE, hinv⟩ := ih m1 hm1_inv hrestSub
        refine ⟨?_, ?_, hinv⟩
        · intro g cnt hg
          by_cases hge : g = e.group
          · subst hge
            have h1 : m1[e.group]? = some (max e.count (m[e.group]?.getD 0)) := by simp [hm1_get]
            obtain ⟨cnt', hcnt', hle⟩ := hmono e.group _ h1
            rw [hg, Option.getD_some] at hle
            exact ⟨cnt', hcnt', Nat.le_trans (Nat.le_max_right ..) hle⟩
          · have h1 : m1[g]? = some cnt := by
              rw [hm1_get, beq_false_of_ne hge]; exact hg
            exact hmono g cnt h1
        · intro e' he' hs' hd'
          rcases List.mem_cons.mp he' with rfl | hmemR
          · have h1 : m1[e'.group]? = some (max e'.count (m[e'.group]?.getD 0)) := by simp [hm1_get]
            obtain ⟨cnt', hcnt', hle⟩ := hmono e'.group _ h1
            exact ⟨cnt', hcnt', Nat.le_trans (Nat.le_max_left ..) hle⟩
          · exact hrestE e' hmemR hs' hd'
      · have hcf : ((c.index.superRoles.getD e.role #[]).contains s &&
            (st.labels.getD e.target {}).contains d) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmono, hrestE, hinv⟩ := ih m hm hrestSub
        refine ⟨hmono, ?_, hinv⟩
        intro e' he' hs' hd'
        rcases List.mem_cons.mp he' with rfl | hmemR
        · exact absurd (Bool.and_eq_true_iff.mpr ⟨hs', hd'⟩) hcond
        · exact hrestE e' hmemR hs' hd'
  have hmain := hfold (st.out.getD v #[]).toList {} (fun _ _ h => by simp at h) (fun _ h => h)
  refine ⟨heqMC, ?_, ?_⟩
  · simpa [← Array.foldl_toList] using hmain.2.1
  · simpa [← Array.foldl_toList] using hmain.2.2

theorem unravel_atMost {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    {x : UnravelObj c st crit v₀ hcl} {j m s d : Nat}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .max m s d)
    (ih_nd : ∀ y : UnravelObj c st crit v₀ hcl,
      (∃ nd ∈ st.labels.getD (objProj y) {}, c.concept nd = (c.concept d).dual) →
      ¬ holds (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d)) :
    ¬ AtLeast (m + 1) (fun y =>
      ClosedRel c st crit v₀ hcl (c.role s) x y ∧
      holds (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d)) := by
  classical
  rintro ⟨xs, hlen, hndXs, hqual⟩
  have hna := hcl.maxNotAffected _ x.2.active j hj m s d hnd
  have hslt : s < c.table.roles.size := by
    have hjlt := hcl.labelInBounds _ x.2.active j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .max m s d := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    obtain ⟨_, rr, _, hrr, _, _⟩ := hok
    exact Table.lt_of_getElem? hrr
  have hinvS := c.index_inverse_sound hslt
  -- Unified upper bound `U := U_parent ++ U_self ++ U_groups` (covers both nominal and non-nominal `x`).
  · have hmcBound := hcl.maxBound _ x.2.active j hj m s d hnd
    have ⟨hmcEq, hmcMem, hmcOrig⟩ := mergeCandidates_map_spec c st (objProj x) s d
    let groups : Std.HashMap Nat Nat := (st.out.getD (objProj x) #[]).foldl (init := {}) fun groups edge =>
      if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
        groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
      else groups
    let groupObjs (entry : Nat × Nat) : List RawObj :=
      if h : ∃ e ∈ (st.out.getD (objProj x) #[]).toList, e.group = entry.1 then
        let e := Classical.choose h
        let he := (Classical.choose_spec h).1
        if hnomE : hasPosNom c st e.target then
          [.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE)]
        else
          (List.range entry.2).map fun k => .child x.val entry.1 k e.target
      else []
    let U_groups : List RawObj := groups.toArray.toList.flatMap groupObjs
    let U_self : List RawObj :=
      if (st.loops.getD (objProj x) {}).contains s && (st.labels.getD (objProj x) {}).contains d then
        [x.val]
      else []
    let U_parent : List RawObj :=
      match x.val with
      | .child parent _ _ _ => if mergeCandidates c c.index st (objProj x) s d < m then [parent] else []
      | _ => []
    let U : List RawObj := U_parent ++ U_self ++ U_groups
    have hUgroupsLen : U_groups.length ≤ groups.toArray.toList.foldl (fun n entry => n + entry.2) 0 := by
      have haux : ∀ (entries : List (Nat × Nat)),
          (∀ entry ∈ entries, entry ∈ groups.toArray.toList) →
          (entries.flatMap groupObjs).length ≤ entries.foldl (fun n entry => n + entry.2) 0 := by
        intro entries hentries
        induction entries with
        | nil => simp
        | cons entry rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift Prod.snd rest entry.2]
          have hmemA := hentries entry (List.mem_cons_self ..)
          have hget : groups[entry.1]? = some entry.2 := by
            rw [Std.HashMap.toList_toArray] at hmemA
            exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmemA
          obtain ⟨e₀, he₀, hg₀, _, _, hcnt₀⟩ := hmcOrig entry.1 entry.2 hget
          have hcntPos : 1 ≤ entry.2 := Nat.le_trans (hcl.outWf _ x.2.active e₀ he₀).2.2.1 hcnt₀
          have hlenE : (groupObjs entry).length ≤ entry.2 := by
            dsimp only [groupObjs]
            split
            · split
              · simpa using hcntPos
              · simp
            · simp
          have hlenR := ih (fun a ha => hentries a (List.mem_cons_of_mem _ ha))
          omega
      exact haux groups.toArray.toList (fun _ h => h)
    have hUlen : U.length ≤ m := by
      have hmcBound' : mergeCandidates c c.index st (objProj x) s d ≤ m := hmcBound
      have hselfLen : U_self.length =
          if (st.loops.getD (objProj x) {}).contains s && (st.labels.getD (objProj x) {}).contains d then 1 else 0 := by
        dsimp only [U_self]; split <;> rfl
      have hparentLen : U_parent.length ≤
          if mergeCandidates c c.index st (objProj x) s d < m then 1 else 0 := by
        dsimp only [U_parent]
        cases hx : x.val with
        | root => simp
        | nom _ => simp
        | child _ _ _ _ =>
          by_cases hlt : mergeCandidates c c.index st (objProj x) s d < m
          · simp [hlt]
          · simp [hlt]
      have hUeq : U.length = U_parent.length + U_self.length + U_groups.length := by
        simp [U, List.length_append, Nat.add_assoc]
      have hmcEq' : mergeCandidates c c.index st (objProj x) s d =
          U_self.length + groups.toArray.toList.foldl (fun n entry => n + entry.2) 0 := by
        rw [hselfLen]; exact hmcEq
      by_cases hlt : mergeCandidates c c.index st (objProj x) s d < m
      · simp only [hlt, ↓reduceIte] at hparentLen; omega
      · simp only [hlt, ↓reduceIte] at hparentLen; omega
    have hsubU : ∀ raw ∈ xs.map Subtype.val, raw ∈ U := by
      intro raw hraw
      obtain ⟨y, hyXs, rfl⟩ := List.mem_map.mp hraw
      obtain ⟨hrel, hyD⟩ := hqual y hyXs
      obtain ⟨r₀, hrawRel, hsub⟩ := closedRel_of_not_affected hna hrel
      rcases hrawRel with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hyChild, e, he, hg, hk, hcr⟩ |
        ⟨g, k, u, hxChild, e, he, hg, hk, hcr⟩ | ⟨rnom, hyNom, e, he, ⟨hnomE, hcanon⟩, hcr⟩ |
        ⟨rnom, hxN, e, he, ⟨hnomE, hcanon⟩, hcr⟩
      · -- Self-loop on `x = y`
        have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ hρ) hslt (hcr.symm ▸ hsub)
        have hsLoop := hcl.loopsUpClosed _ x.2.active ρ hρ s hsup
        have hdMem : d ∈ st.labels.getD (objProj x) {} := by
          rcases hcl.maxLoopDecided _ x.2.active j hj m s d hnd hsLoop with hd | hndE
          · exact hd
          · exact absurd hyD (ih_nd x hndE)
        have hsC : (st.loops.getD (objProj x) {}).contains s = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hsLoop
        have hdC : (st.labels.getD (objProj x) {}).contains d = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hdMem
        apply List.mem_append_left
        apply List.mem_append_right
        simp only [U_self, hsC, hdC, Bool.and_self, ↓reduceIte, List.mem_singleton]
      · -- Forward tree edge `y.val = .child x.val g k w`
        have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hslt (hcr.symm ▸ hsub)
        have ht := rawRel_child_target_eq hyChild he hg
        have hdMem : d ∈ st.labels.getD e.target {} := by
          rcases hcl.maxOutDecided _ x.2.active j hj m s d hnd e he hsup with hd | hndE
          · exact hd
          · rw [ht] at hndE; exact absurd hyD (ih_nd y hndE)
        have hsC : (c.index.superRoles.getD e.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup)
        have hdC : (st.labels.getD e.target {}).contains d = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hdMem
        obtain ⟨cnt, hcntGet, hcntLe⟩ := hmcMem e he hsC hdC
        have hmemArr : (e.group, cnt) ∈ groups.toArray.toList := by
          rw [Std.HashMap.toList_toArray]
          exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hcntGet
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(e.group, cnt), hmemArr, ?_⟩
        dsimp only [groupObjs]
        have hex : ∃ e' ∈ (st.out.getD (objProj x) #[]).toList, e'.group = e.group := ⟨e, he, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heCh := Classical.choose_spec hex
        have htEq : (Classical.choose hex).target = e.target :=
          hcl.groupTargetEq _ x.2.active _ heCh.1 e he heCh.2
        have hnoNomT : ¬ hasPosNom c st (Classical.choose hex).target := by
          rw [htEq, ht]
          intro hn
          obtain ⟨r', hr'⟩ := (y.2.hasPosNom_iff).mp hn
          rw [hyChild] at hr'; cases hr'
        simp only [hnoNomT, ↓reduceDIte, List.mem_map, List.mem_range]
        refine ⟨k, Nat.lt_of_lt_of_le hk hcntLe, ?_⟩
        have hwEq : e.target = w := by simpa [objProj, hyChild, rawProj] using ht
        rw [htEq, hwEq, hg, hyChild]
      · -- Backward tree edge `x.val = .child y.val g k u` (unique parent!)
        have hlt : mergeCandidates c c.index st (objProj x) s d < m := by
          by_cases heqM : mergeCandidates c c.index st (objProj x) s d = m
          · exfalso
            have ht := rawRel_child_target_eq (x := y) (y := x) hxChild he hg
            have hwf := hcl.outWf _ y.2.active e he
            have hinvRole : c.role (c.index.inverse.getD s s) = flipRole (c.role s) := hinvS.2
            have hsupInv := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinvS.1
              (by rw [hcr, hinvRole]; exact hsub.flip)
            have hjT : j ∈ st.labels.getD e.target {} := ht.symm ▸ hj
            have hmcT : mergeCandidates c c.index st e.target s d = m := ht.symm ▸ heqM
            have hnoNomX : ¬ hasPosNom c st (objProj x) := by
              intro hn
              obtain ⟨r', hr'⟩ := (x.2.hasPosNom_iff).mp hn
              rw [hxChild] at hr'; cases hr'
            have ⟨_, hndY⟩ := hcl.maxTightParent _ y.2.active e he (ht ▸ hnoNomX) j hjT m s d hnd hmcT hsupInv
            exact ih_nd y hndY hyD
          · have hmcBound' : mergeCandidates c c.index st (objProj x) s d ≤ m := hmcBound
            omega
        apply List.mem_append_left
        apply List.mem_append_left
        dsimp only [U_parent]
        rw [hxChild]
        simp [hlt]
      · -- Forward nominal edge `y.val = .nom rnom`
        have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hslt (hcr.symm ▸ hsub)
        have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
        have hdMem : d ∈ st.labels.getD e.target {} := by
          rcases hcl.maxOutDecided _ x.2.active j hj m s d hnd e he hsup with hd | ⟨nd, hndMem, hndEq⟩
          · exact hd
          · exfalso
            have hndY : nd ∈ st.labels.getD (objProj y) {} := by
              simp only [objProj, hyNom, rawProj, ← hcanon]
              exact (hsp.2.2 nd).mp hndMem
            exact ih_nd y ⟨nd, hndY, hndEq⟩ hyD
        have hsC : (c.index.superRoles.getD e.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup)
        have hdC : (st.labels.getD e.target {}).contains d = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hdMem
        obtain ⟨cnt, hcntGet, _⟩ := hmcMem e he hsC hdC
        have hmemArr : (e.group, cnt) ∈ groups.toArray.toList := by
          rw [Std.HashMap.toList_toArray]
          exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hcntGet
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(e.group, cnt), hmemArr, ?_⟩
        dsimp only [groupObjs]
        have hex : ∃ e' ∈ (st.out.getD (objProj x) #[]).toList, e'.group = e.group := ⟨e, he, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heCh := Classical.choose_spec hex
        have htEq : (Classical.choose hex).target = e.target :=
          hcl.groupTargetEq _ x.2.active _ heCh.1 e he heCh.2
        have hnomCh : hasPosNom c st (Classical.choose hex).target := htEq.symm ▸ hnomE
        simp only [hnomCh, ↓reduceDIte, List.mem_singleton]
        have hcanonEq : nomCanon c st crit (Classical.choose hex).target hcl
            (hcl.activeOut _ x.2.active _ heCh.1) hnomCh = rnom := by
          rw [← hcanon]
          exact nomCanon_eq_of_labels_iff c hcl _ _ _ _ (fun k => by rw [htEq])
        rw [hyNom, hcanonEq]
      · -- Backward nominal edge: `e.target` is active with `labels[e.target] = labels[rnom]`
        have hwAct := hcl.activeOut _ y.2.active e he
        have hwf := hcl.outWf _ y.2.active e he
        have hsp := nomCanon_spec c hcl hwAct hnomE
        have hjW : j ∈ st.labels.getD e.target {} := by
          simp only [objProj, hxN, rawProj, ← hcanon] at hj
          exact (hsp.2.2 j).mpr hj
        have hnoInnW := hcl.nomCoLe _ hwAct hnomE j hjW m s d hnd
        have hinvE := c.index_inverse_sound hwf.2.1
        have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
          have h2 := hinvE.2
          change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
          rw [h2, hcr, flipRole_flip]
        have hsup := superRoles_of_roleSubStar c hcore.canon hinvE.1 hslt (hinvRole.symm ▸ hsub)
        rcases hnoInnW e.role (objProj y) y.2.active hwf.2.2.2.1 hsup with
          hndY | ⟨hnomY, r, hrAct, ⟨j0, hj0, a0, hnd0, hno0⟩, hminC, hloopOrOut⟩
        · exact absurd hyD (ih_nd y hndY)
        have hcanEq : nomCanon c st crit e.target hcl hwAct hnomE = r := by
          have hms := minNat_spec (nomCanon_exists c hcl hwAct hnomE)
          obtain ⟨jn, hjn, hjnLt, ⟨an, hcanA⟩, hnoN, _⟩ := hms
          have hndN : c.table.nodes.getD jn .top = .atom (.nom an true) := by
            have hjN : jn < c.table.nodes.size := c.wf.size ▸ hjnLt
            have hok := c.wf.nodes jn hjN
            unfold Table.NodeOK at hok
            rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjnLt] at hok
            have hcj : c.table.concepts[jn] = .nom an true := by
              simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjnLt] using hcanA
            rw [hcj] at hok
            cases hn : c.table.nodes[jn] <;> simp [hn] at hok
            · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
            all_goals obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
          have hle1 : r ≤ nomCanon c st crit e.target hcl hwAct hnomE :=
            hminC jn hjn an _ hndN hnoN
          have hle2 : nomCanon c st crit e.target hcl hwAct hnomE ≤ r := by
            have hj0Lt : j0 < c.table.concepts.size := hcl.labelInBounds e.target hwAct j0 hj0
            have hcj0 : c.concept j0 = .nom a0 true := by
              have hj0N : j0 < c.table.nodes.size := c.wf.size ▸ hj0Lt
              have hok := c.wf.nodes j0 hj0N
              unfold Table.NodeOK at hok
              rw [Array.getElem?_eq_getElem hj0N, Array.getElem?_eq_getElem hj0Lt] at hok
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj0N, Option.getD_some] at hnd0
              dsimp only at hok
              rw [hnd0] at hok
              simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hj0Lt] using hok
            exact minNat_le (nomCanon_exists c hcl hwAct hnomE) ⟨j0, hj0, hj0Lt, ⟨a0, hcj0⟩, hno0, hrAct⟩
          exact Nat.le_antisymm hle2 hle1
        have hxEq : objProj x = r := by
          simp only [objProj, hxN, rawProj, ← hcanon, hcanEq]
        obtain ⟨ry, hyNom⟩ := (y.2.hasPosNom_iff).mp hnomY
        have hyCan : nomCanon c st crit ry hcl (by simpa [objProj, hyNom, rawProj] using y.2.active)
            (by simpa [objProj, hyNom, rawProj] using hnomY) = ry := by
          rcases y with ⟨yRaw, hyV⟩
          dsimp only at hyNom
          subst hyNom
          cases hyV with
          | nom _ _ _ hc' => exact hc'
        rcases hloopOrOut with ⟨hsLoop, huEqOrNom⟩ | ⟨e', he', hsup', htgt'⟩
        · have hlabIff : ∀ k, k ∈ st.labels.getD r {} ↔ k ∈ st.labels.getD (objProj y) {} := by
            rcases huEqOrNom with heq | ⟨jn, hjnY, an, hndJn, hjnR⟩
            · rw [heq]; exact fun _ => Iff.rfl
            · obtain ⟨ry1, hno1, _, hiff1⟩ := hcl.nomCoo (objProj y) y.2.active jn hjnY an hndJn
              obtain ⟨ry2, hno2, _, hiff2⟩ := hcl.nomCoo r hrAct jn hjnR an hndJn
              have hreq : ry2 = ry1 := Option.some.inj (hno2.symm.trans hno1)
              subst hreq
              exact fun k => (hiff2 k).trans (hiff1 k).symm
          have hnomR : hasPosNom c st r := by
            obtain ⟨jn, hjn, hjLt, hnomJ⟩ := hnomY
            exact ⟨jn, (hlabIff jn).mpr hjn, hjLt, hnomJ⟩
          have hrCan : nomCanon c st crit r hcl hrAct hnomR = r := by
            have := nomCanon_eq_of_labels_iff c hcl hrAct hwAct hnomR hnomE
              (fun k => hcanEq ▸ (hsp.2.2 k).symm)
            exact this.trans hcanEq
          have hyEqR : ry = r := by
            have := nomCanon_eq_of_labels_iff c hcl hrAct
              (by simpa [objProj, hyNom, rawProj] using y.2.active) hnomR
              (by simpa [objProj, hyNom, rawProj] using hnomY)
              (fun k => by simpa [objProj, hyNom, rawProj] using hlabIff k)
            exact hyCan.symm.trans (this.symm.trans hrCan)
          have hyVal : y.val = x.val := by rw [hyNom, hxN, hyEqR, ← hcanon, hcanEq]
          have hyEqX : y = x := Subtype.ext hyVal
          have hsLoopX : s ∈ st.loops.getD (objProj x) {} := hxEq.symm ▸ hsLoop
          have hdMem : d ∈ st.labels.getD (objProj x) {} := by
            rcases hcl.maxLoopDecided _ x.2.active j hj m s d hnd hsLoopX with hd | hndX
            · exact hd
            · exact absurd hyD (ih_nd y (hyEqX ▸ hndX))
          have hsC : (st.loops.getD (objProj x) {}).contains s = true := by
            rw [Std.HashSet.contains_iff_mem]; exact hsLoopX
          have hdC : (st.labels.getD (objProj x) {}).contains d = true := by
            rw [Std.HashSet.contains_iff_mem]; exact hdMem
          rw [hyVal]
          apply List.mem_append_left
          apply List.mem_append_right
          simp only [U_self, hsC, hdC, Bool.and_self, ↓reduceIte, List.mem_singleton]
        have he'X : e' ∈ (st.out.getD (objProj x) #[]).toList := hxEq.symm ▸ he'
        have hlabIff : ∀ k, k ∈ st.labels.getD e'.target {} ↔ k ∈ st.labels.getD (objProj y) {} := by
          rcases htgt' with heq | ⟨jn, hjnY, an, hndJn, hjnT⟩
          · rw [heq]; exact fun _ => Iff.rfl
          · obtain ⟨ry1, hno1, _, hiff1⟩ := hcl.nomCoo (objProj y) y.2.active jn hjnY an hndJn
            obtain ⟨ry2, hno2, _, hiff2⟩ := hcl.nomCoo e'.target (hcl.activeOut _ x.2.active e' he'X) jn hjnT an hndJn
            have hreq : ry2 = ry1 := Option.some.inj (hno2.symm.trans hno1)
            subst hreq
            exact fun k => (hiff2 k).trans (hiff1 k).symm
        have hnomT' : hasPosNom c st e'.target := by
          obtain ⟨jn, hjn, hjLt, hnomJ⟩ := hnomY
          exact ⟨jn, (hlabIff jn).mpr hjn, hjLt, hnomJ⟩
        have hdMem : d ∈ st.labels.getD e'.target {} := by
          rcases hcl.maxOutDecided _ x.2.active j hj m s d hnd e' he'X hsup' with hd | ⟨nd, hndMem, hndEq⟩
          · exact hd
          · exact absurd hyD (ih_nd y ⟨nd, (hlabIff nd).mp hndMem, hndEq⟩)
        have hsC : (c.index.superRoles.getD e'.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup')
        have hdC : (st.labels.getD e'.target {}).contains d = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hdMem
        obtain ⟨cnt, hcntGet, _⟩ := hmcMem e' he'X hsC hdC
        have hmemArr : (e'.group, cnt) ∈ groups.toArray.toList := by
          rw [Std.HashMap.toList_toArray]
          exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hcntGet
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(e'.group, cnt), hmemArr, ?_⟩
        dsimp only [groupObjs]
        have hex : ∃ e'' ∈ (st.out.getD (objProj x) #[]).toList, e''.group = e'.group := ⟨e', he'X, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heCh := Classical.choose_spec hex
        have htEq : (Classical.choose hex).target = e'.target :=
          hcl.groupTargetEq _ x.2.active _ heCh.1 e' he'X heCh.2
        have hnomCh : hasPosNom c st (Classical.choose hex).target := htEq.symm ▸ hnomT'
        simp only [hnomCh, ↓reduceDIte, List.mem_singleton]
        have hcanT' : nomCanon c st crit (Classical.choose hex).target hcl
            (hcl.activeOut _ x.2.active _ heCh.1) hnomCh = ry := by
          have := nomCanon_eq_of_labels_iff c hcl (hcl.activeOut _ x.2.active _ heCh.1)
            (by simpa [objProj, hyNom, rawProj] using y.2.active) hnomCh
            (by simpa [objProj, hyNom, rawProj] using hnomY)
            (fun k => by rw [htEq]; simpa [objProj, hyNom, rawProj] using hlabIff k)
          exact this.trans hyCan
        rw [hyNom, hcanT']
    have hndMap : (xs.map Subtype.val).Nodup :=
      list_nodup_map_inj (fun _ _ h => Subtype.ext h) hndXs
    have hle := hndMap.length_le_of_subset hsubU
    rw [List.length_map, hlen] at hle
    omega

end Sabrina.OWL2.SatGraph.Verification
