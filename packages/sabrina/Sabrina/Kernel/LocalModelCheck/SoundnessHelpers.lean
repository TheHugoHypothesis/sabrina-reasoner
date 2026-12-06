import Sabrina.Kernel.LocalModelCheck.Checker

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 5. Soundness Proof (`checkLocalModel_satClosed` & `checkLocalModel_sound`) -/

private theorem forIn_list_yield_id {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun x acc => pure (ForInStep.yield (f x acc))) = l.foldl (fun acc x => f x acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons]
    exact ih (f a init)

private theorem mergeCandidates_eq_foldl (c : CoreTBox p) (st : State) (v s d : Nat) :
    mergeCandidates c c.index st v s d =
      ((st.out.getD v #[]).toList.foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups).toArray.foldl (fun n entry => n + entry.2)
        (if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0) := by
  unfold mergeCandidates
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [← Array.forIn_toList]
  have hite : (fun (edge : WitnessEdge) (__s : Std.HashMap Nat Nat) =>
      if ((c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d) = true then
        ForInStep.yield (__s.alter edge.group fun old => some (max edge.count (old.getD 0)))
      else ForInStep.yield __s) =
    (fun edge __s => pure (f := Id) (ForInStep.yield
      (if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
        __s.alter edge.group (fun old => some (max edge.count (old.getD 0)))
      else __s))) := by
    funext edge __s; split <;> rfl
  rw [hite, forIn_list_yield_id]

private theorem localMergeCandidates_eq_foldl (ix : CoreTBox.Index) (st : State) (g : LocalGraph) (u s d : Nat) :
    localMergeCandidates ix st g u s d =
      ((g.out.getD u #[]).toList.foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
        let tLab := match edge.target with
          | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}
        if (ix.superRoles.getD edge.role #[]).contains s && tLab.contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups).toArray.foldl (fun acc entry => acc + entry.2)
        (if (g.loops.getD u {}).contains s && (g.labels.getD u {}).contains d then 1 else 0) := by
  unfold localMergeCandidates
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [← Array.forIn_toList]
  refine congrArg (fun (m : Std.HashMap Nat Nat) =>
    m.toArray.foldl (fun acc entry => acc + entry.2)
      (if (g.loops.getD u {}).contains s && (g.labels.getD u {}).contains d then 1 else 0)) ?_
  rw [← forIn_list_yield_id]
  congr 1; funext edge __s; cases edge.target <;> dsimp only <;> split <;> rfl

theorem localMergeCandidates_eq (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) (hglabS : g.labels.size = g.rep.size)
    (hloS : st.loops.size = st.rep.size) (hgloS : g.loops.size = g.rep.size)
    (houtS : st.out.size = st.rep.size) (hgoutS : g.out.size = g.rep.size)
    {u s d : Nat} (hu : u < g.rep.size)
    (htgt : ∀ e ∈ (g.out.getD u #[]).toList, match e.target with
      | .localNode u' => u' < g.rep.size | .satNode v => v < st.rep.size) :
    localMergeCandidates c.index st g u s d =
      mergeCandidates c c.index (graftState st g) (st.rep.size + u) s d := by
  rw [localMergeCandidates_eq_foldl, mergeCandidates_eq_foldl]
  have houtEq : (graftState st g).out.getD (st.rep.size + u) #[] =
      (g.out.getD u #[]).map (toWitnessEdge st.rep.size) := by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by rw [houtS, Array.size_map, hgoutS]; omega)]
    rw [houtS, Nat.add_sub_cancel_left]
    have hu' : u < g.out.size := hgoutS.symm ▸ hu
    have huM : u < (g.out.map (·.map (toWitnessEdge st.rep.size))).size := by simp [hu']
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu']
    simp
  have hloEq : (graftState st g).loops.getD (st.rep.size + u) {} = g.loops.getD u {} := by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by rw [hloS, hgloS]; omega), hloS, Nat.add_sub_cancel_left]
  have hlabEq : (graftState st g).labels.getD (st.rep.size + u) {} = g.labels.getD u {} := by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
  have htLabEq : ∀ e ∈ (g.out.getD u #[]).toList,
      (graftState st g).labels.getD (resolveTarget st.rep.size e.target) {} =
      match e.target with | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {} := by
    intro e he
    have h1 := htgt e he
    cases ht : e.target with
    | localNode u' =>
      rw [ht] at h1
      simp only [resolveTarget, graftState]
      rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
    | satNode v =>
      rw [ht] at h1
      simp only [resolveTarget, graftState]
      rw [array_getD_append_left (hlabS.symm ▸ h1)]
  have hfold : ∀ (es : List LocalEdge) (acc : Std.HashMap Nat Nat),
      (∀ e ∈ es, (graftState st g).labels.getD (resolveTarget st.rep.size e.target) {} =
        match e.target with | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}) →
      es.foldl (fun groups edge =>
        let tLab := match edge.target with
          | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}
        if (c.index.superRoles.getD edge.role #[]).contains s && tLab.contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc =
      (es.map (toWitnessEdge st.rep.size)).foldl (fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s &&
           ((graftState st g).labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc := by
    intro es
    induction es with
    | nil => intro acc _; rfl
    | cons e rest ih =>
      intro acc hEq
      simp only [List.map_cons, List.foldl_cons]
      have he0 := hEq e (List.mem_cons_self ..)
      simp only [toWitnessEdge, he0]
      exact ih _ (fun e' he' => hEq e' (List.mem_cons_of_mem _ he'))
  rw [houtEq, hloEq, hlabEq, Array.toList_map, hfold _ {} htLabEq]

theorem mergeCandidates_graft_lt (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) (hloS : st.loops.size = st.rep.size)
    (houtS : st.out.size = st.rep.size)
    {v s d : Nat} (hv : v < st.rep.size)
    (houtLt : ∀ e ∈ (st.out.getD v #[]).toList, e.target < st.rep.size) :
    mergeCandidates c c.index (graftState st g) v s d = mergeCandidates c c.index st v s d := by
  rw [mergeCandidates_eq_foldl, mergeCandidates_eq_foldl]
  have houtEq : (graftState st g).out.getD v #[] = st.out.getD v #[] := by
    simp only [graftState]; exact array_getD_append_left (houtS.symm ▸ hv)
  have hloEq : (graftState st g).loops.getD v {} = st.loops.getD v {} := by
    simp only [graftState]; exact array_getD_append_left (hloS.symm ▸ hv)
  have hlabEq : (graftState st g).labels.getD v {} = st.labels.getD v {} := by
    simp only [graftState]; exact array_getD_append_left (hlabS.symm ▸ hv)
  have hfold : ∀ (es : List WitnessEdge) (acc : Std.HashMap Nat Nat),
      (∀ e ∈ es, e.target < st.rep.size) →
      es.foldl (fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s &&
           ((graftState st g).labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc =
      es.foldl (fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s &&
           (st.labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc := by
    intro es
    induction es with
    | nil => intro acc _; rfl
    | cons e rest ih =>
      intro acc hlt
      have ht := hlt e (List.mem_cons_self ..)
      have hl : (graftState st g).labels.getD e.target {} = st.labels.getD e.target {} := by
        simp only [graftState]; exact array_getD_append_left (hlabS.symm ▸ ht)
      simp only [List.foldl_cons, hl]
      exact ih _ (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
  rw [houtEq, hloEq, hlabEq, hfold _ {} houtLt]

private theorem mem_foldl_insert_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (l : List α) (init : Std.HashSet α) (x : α) :
    x ∈ l.foldl (fun s y => s.insert y) init ↔ x ∈ init ∨ x ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | hr)
      · exact .inr (.inl heq.symm)
      · exact .inl h0
      · exact .inr (.inr hr)
    · rintro (h0 | (heq | hr))
      · exact .inl (.inr h0)
      · exact .inl (.inl heq.symm)
      · exact .inr hr

private theorem mem_array_foldl_insert_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (a : Array α) (x : α) :
    x ∈ a.foldl (fun s y => s.insert y) ({} : Std.HashSet α) ↔ x ∈ a.toList := by
  rw [← Array.foldl_toList, mem_foldl_insert_iff]
  simp

theorem node_all_role_lt (c : CoreTBox p) {j ρ' g' : Nat}
    (hj : j < c.table.concepts.size) (hnd : c.table.nodes.getD j .top = .all ρ' g') :
    ρ' < c.table.roles.size := by
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hj
  have hok := c.wf.nodes j hjN
  have hget : c.table.nodes[j]? = some (.all ρ' g') := by
    have h1 := Array.getElem?_eq_getElem hjN
    have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
    exact h1.trans (congrArg some (h2.symm.trans hnd))
  unfold Table.NodeOK at hok
  rw [hget] at hok
  cases hcj : c.table.concepts[j]? with
  | none => rw [hcj] at hok; exact absurd hok id
  | some cpt =>
    rw [hcj] at hok
    obtain ⟨_, _, _, hrrGet, _, _⟩ := hok
    exact Table.lt_of_getElem? hrrGet

theorem node_max_filler_lt (c : CoreTBox p) {j cnt s d : Nat}
    (hj : j < c.table.concepts.size) (hnd : c.table.nodes.getD j .top = .max cnt s d) :
    d < c.table.concepts.size := by
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hj
  have hok := c.wf.nodes j hjN
  have hget : c.table.nodes[j]? = some (.max cnt s d) := by
    have h1 := Array.getElem?_eq_getElem hjN
    have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
    exact h1.trans (congrArg some (h2.symm.trans hnd))
  unfold Table.NodeOK at hok
  rw [hget] at hok
  cases hcj : c.table.concepts[j]? with
  | none => rw [hcj] at hok; exact absurd hok id
  | some cpt =>
    rw [hcj] at hok
    obtain ⟨_, _, _, _, hdLt, _⟩ := hok
    exact Table.lt_of_getElem? hdLt

theorem node_exist_role_lt (c : CoreTBox p) {k r f : Nat}
    (hk : k < c.table.nodes.size)
    (hnd : c.table.nodes.getD k .top = .some r f ∨ c.table.nodes.getD k .top = .min 1 r f) :
    r < c.table.roles.size := by
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  have h1 := Array.getElem?_eq_getElem hk
  have h2 : c.table.nodes.getD k .top = c.table.nodes[k] := by simp [Array.getD_eq_getD_getElem?, h1]
  rcases hnd with hnd | hnd
  · have hget : c.table.nodes[k]? = some (.some r f) := h1.trans (congrArg some (h2.symm.trans hnd))
    rw [hget] at hok
    cases hcj : c.table.concepts[k]? with
    | none => rw [hcj] at hok; exact absurd hok id
    | some cpt =>
      rw [hcj] at hok
      obtain ⟨_, _, _, hrrGet, _, _⟩ := hok
      exact Table.lt_of_getElem? hrrGet
  · have hget : c.table.nodes[k]? = some (.min 1 r f) := h1.trans (congrArg some (h2.symm.trans hnd))
    rw [hget] at hok
    cases hcj : c.table.concepts[k]? with
    | none => rw [hcj] at hok; exact absurd hok id
    | some cpt =>
      rw [hcj] at hok
      obtain ⟨_, _, _, hrrGet, _, _⟩ := hok
      exact Table.lt_of_getElem? hrrGet

private theorem node_atom_concept_eq (c : CoreTBox p) {j : Nat} {cpt : Concept}
    (hj : j < c.table.concepts.size) (hnd : c.table.nodes.getD j .top = .atom cpt) :
    c.concept j = cpt := by
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hj
  have hok := c.wf.nodes j hjN
  have h1 := Array.getElem?_eq_getElem hjN
  have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
  have hget : c.table.nodes[j]? = some (.atom cpt) := h1.trans (congrArg some (h2.symm.trans hnd))
  unfold Table.NodeOK at hok
  rw [hget] at hok
  cases hcj : c.table.concepts[j]? with
  | none => rw [hcj] at hok; exact absurd hok id
  | some c0 =>
    rw [hcj] at hok
    have hEq := c.concept_eq_of_getElem? hcj
    exact hEq.trans hok

private theorem resolveTarget_localCanonStep (c : CoreTBox p) {st : State} {crit : Array Bool}
    {g : LocalGraph}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (hnoWf : ∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k)
    (acc : Option LocalTarget) (hacc : ∀ r, acc = some (.satNode r) → r < st.rep.size) (j : Nat) :
    (localCanonStep c st crit g acc j).map (resolveTarget st.rep.size) =
      canonNomStep c (graftState st g) (graftCrit crit g) (acc.map (resolveTarget st.rep.size)) j ∧
    (∀ r, localCanonStep c st crit g acc j = some (.satNode r) → r < st.rep.size) := by
  have hactGraft : ∀ w,
      (decide (w < (graftState st g).rep.size) &&
        !(graftCrit crit g).getD w false &&
        !(graftState st g).clashed.getD w false) = true ↔
      ActiveNode (graftState st g) (graftCrit crit g) w := by
    intro w; unfold ActiveNode
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
  unfold localCanonStep canonNomStep
  by_cases hj : j < c.table.concepts.size
  · simp only [hj, decide_true, ↓reduceIte]
    cases hc : c.concept j with
    | nom a pos =>
      cases pos with
      | false => exact ⟨rfl, hacc⟩
      | true =>
        have hnoEq : (graftState st g).nodeOf[j]? =
            st.nodeOf[j]?.map fun r => match overrideLookup g.nomOverrides r with
              | some u_r => st.rep.size + u_r | none => r :=
          graftNodeOf_getElem? st g j
        rw [hnoEq]
        cases hno : st.nodeOf[j]? with
        | none => exact ⟨rfl, hacc⟩
        | some r =>
          have hrlt : r < st.rep.size := (hnoWf j r hno).1
          simp only [Option.map_some]
          cases hov : overrideLookup g.nomOverrides r with
          | some u_r =>
            dsimp only
            by_cases hu_r : u_r < g.rep.size
            · have hactT : (decide (st.rep.size + u_r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD (st.rep.size + u_r) false &&
                  !(graftState st g).clashed.getD (st.rep.size + u_r) false) = true :=
                (hactGraft (st.rep.size + u_r)).mpr
                  ((activeNode_graft_iff hclS hcrS).mpr (.inr ⟨by omega, by omega⟩))
              simp only [hu_r, ↓reduceIte, hactT]
              cases acc with
              | none => exact ⟨rfl, fun _ h => by cases h⟩
              | some cur =>
                cases cur with
                | satNode r1 =>
                  have hr1 : r1 < st.rep.size := hacc r1 rfl
                  simp only [Option.map_some, resolveTarget, Nat.min_eq_left (show r1 ≤ st.rep.size + u_r by omega)]
                  exact ⟨trivial, fun _ h => by cases h; exact hr1⟩
                | localNode u1 =>
                  simp only [Option.map_some, resolveTarget]
                  exact ⟨by congr 1; by_cases h : u1 ≤ u_r <;> simp [Nat.min_def, h], fun _ h => by cases h⟩
            · have hactF : (decide (st.rep.size + u_r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD (st.rep.size + u_r) false &&
                  !(graftState st g).clashed.getD (st.rep.size + u_r) false) = false := by
                cases h1 : (decide (st.rep.size + u_r < (graftState st g).rep.size) &&
                    !(graftCrit crit g).getD (st.rep.size + u_r) false &&
                    !(graftState st g).clashed.getD (st.rep.size + u_r) false) with
                | false => rfl
                | true =>
                  have h2 := (activeNode_graft_iff hclS hcrS).mp ((hactGraft _).mp h1)
                  rcases h2 with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
              simp only [hu_r, ↓reduceIte, hactF, Bool.false_eq_true]
              exact ⟨trivial, hacc⟩
          | none =>
            dsimp only
            have hactEq : (decide (r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD r false &&
                  !(graftState st g).clashed.getD r false) =
                (isActiveB st crit r && !isDeactivated g r) := by
              apply Bool.eq_iff_iff.mpr
              rw [hactGraft r, activeNode_graft_iff hclS hcrS, Bool.and_eq_true, isActiveB_iff, Bool.not_eq_true']
              constructor
              · rintro (⟨_, ha, hnd⟩ | ⟨hge, _⟩)
                · exact ⟨ha, hnd⟩
                · omega
              · intro ⟨ha, hnd⟩; exact .inl ⟨ha.1, ha, hnd⟩
            cases hb : isActiveB st crit r && !isDeactivated g r with
            | false =>
              have hb' : (decide (r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD r false &&
                  !(graftState st g).clashed.getD r false) = false := hactEq.trans hb
              simp only [hb', Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, hacc⟩
            | true =>
              have hb' : (decide (r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD r false &&
                  !(graftState st g).clashed.getD r false) = true := hactEq.trans hb
              simp only [hb', ↓reduceIte]
              cases acc with
              | none => exact ⟨rfl, fun _ h => by cases h; exact hrlt⟩
              | some cur =>
                cases cur with
                | satNode r1 =>
                  have hr1 : r1 < st.rep.size := hacc r1 rfl
                  simp only [Option.map_some, resolveTarget]
                  exact ⟨trivial, fun _ h => by cases h; omega⟩
                | localNode u1 =>
                  simp only [Option.map_some, resolveTarget, Nat.min_eq_right (show r ≤ st.rep.size + u1 by omega)]
                  exact ⟨trivial, fun _ h => by cases h; exact hrlt⟩
    | _ => exact ⟨rfl, hacc⟩
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hacc⟩

theorem resolveTarget_localCanon (c : CoreTBox p) {st : State} {crit : Array Bool}
    {g : LocalGraph}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (hllS : st.labelList.size = st.rep.size) (hgllS : g.labelList.size = g.rep.size)
    (hnoWf : ∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k)
    {u : Nat} (hu : u < g.rep.size) :
    resolveTarget st.rep.size (localCanon c st crit g u) =
      canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u) := by
  have hllEq : (graftState st g).labelList.getD (st.rep.size + u) #[] = g.labelList.getD u #[] := by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hllS]; omega) (by rw [hllS, hgllS]; omega),
        hllS, Nat.add_sub_cancel_left]
  unfold localCanon canonNom
  rw [hllEq, ← Array.foldl_toList, ← Array.foldl_toList]
  suffices h : ∀ (l : List Nat) (acc : Option LocalTarget),
      (∀ r, acc = some (.satNode r) → r < st.rep.size) →
      (l.foldl (localCanonStep c st crit g) acc).map (resolveTarget st.rep.size) =
        l.foldl (canonNomStep c (graftState st g) (graftCrit crit g)) (acc.map (resolveTarget st.rep.size)) by
    have h1 := h (g.labelList.getD u #[]).toList none (fun _ hc => by cases hc)
    simp only [Option.map_none] at h1
    rw [← h1]
    cases (g.labelList.getD u #[]).toList.foldl (localCanonStep c st crit g) none <;> rfl
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons j rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    obtain ⟨hstep, hacc'⟩ := resolveTarget_localCanonStep c hclS hcrS hnoWf acc hacc j
    rw [ih _ hacc', hstep]

theorem canonNom_graft_lt (c : CoreTBox p) {st : State} {crit : Array Bool}
    {g : LocalGraph}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (hllS : st.labelList.size = st.rep.size)
    (hnoWf : ∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k)
    {v : Nat} (hv : v < st.rep.size)
    (hnoOv : ∀ j ∈ (st.labelList.getD v #[]).toList, j < c.table.concepts.size →
      ∀ a, c.concept j = .nom a true → ∀ r, st.nodeOf[j]? = some r →
        overrideLookup g.nomOverrides r = none ∧ isDeactivated g r = false) :
    canonNom c (graftState st g) (graftCrit crit g) v = canonNom c st crit v := by
  have hllEq : (graftState st g).labelList.getD v #[] = st.labelList.getD v #[] :=
    array_getD_append_left (hllS.symm ▸ hv)
  unfold canonNom
  rw [hllEq, ← Array.foldl_toList, ← Array.foldl_toList]
  suffices h : ∀ (l : List Nat) (acc : Option Nat),
      (∀ j ∈ l, j < c.table.concepts.size → ∀ a, c.concept j = .nom a true →
        ∀ r, st.nodeOf[j]? = some r → overrideLookup g.nomOverrides r = none ∧ isDeactivated g r = false) →
      l.foldl (canonNomStep c (graftState st g) (graftCrit crit g)) acc =
        l.foldl (canonNomStep c st crit) acc by
    rw [h _ none hnoOv]
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons j rest ih =>
    intro acc hall
    simp only [List.foldl_cons]
    have hstep : canonNomStep c (graftState st g) (graftCrit crit g) acc j =
        canonNomStep c st crit acc j := by
      unfold canonNomStep
      by_cases hj : j < c.table.concepts.size
      · simp only [hj, decide_true, ↓reduceIte]
        cases hc : c.concept j with
        | nom a pos =>
          cases pos with
          | false => rfl
          | true =>
            have hnoEq : (graftState st g).nodeOf[j]? =
                st.nodeOf[j]?.map fun r => match overrideLookup g.nomOverrides r with
                  | some u_r => st.rep.size + u_r | none => r :=
              graftNodeOf_getElem? st g j
            rw [hnoEq]
            cases hno : st.nodeOf[j]? with
            | none => rfl
            | some r =>
              have hrlt : r < st.rep.size := (hnoWf j r hno).1
              obtain ⟨hov, hnd⟩ := hall j (List.mem_cons_self ..) hj a hc r hno
              simp only [Option.map_some, hov]
              have hactEq : (decide (r < (graftState st g).rep.size) &&
                    !(graftCrit crit g).getD r false &&
                    !(graftState st g).clashed.getD r false) =
                  (decide (r < st.rep.size) && !crit.getD r false && !st.clashed.getD r false) := by
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
                change ActiveNode (graftState st g) (graftCrit crit g) r ↔ ActiveNode st crit r
                rw [activeNode_graft_iff hclS hcrS]
                constructor
                · rintro (⟨_, ha, _⟩ | ⟨hge, _⟩)
                  · exact ha
                  · omega
                · intro ha; exact .inl ⟨ha.1, ha, hnd⟩
              rw [hactEq]
        | _ => rfl
      · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    exact ih _ (fun j' hj' => hall j' (List.mem_cons_of_mem _ hj'))

theorem allLocalCanonGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {g : LocalGraph}
    {locInn : Array (Array (Nat × Nat))} {locTbl : LocalCanonTable} {u : Nat}
    {f : Nat → LocalTarget → Bool}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (houtS : st.out.size = st.rep.size) (hgoutS : g.out.size = g.rep.size)
    (hloS : st.loops.size = st.rep.size) (hgloS : g.loops.size = g.rep.size)
    (hu : u < g.rep.size)
    (hlocInn : ∀ u₀, u₀ < g.rep.size → ∀ e ∈ (g.out.getD u₀ #[]).toList,
      match e.target with
      | .localNode u' => u' < g.rep.size ∧ (e.role, u₀) ∈ (locInn.getD u' #[]).toList
      | .satNode v => ActiveNode st crit v ∧ isDeactivated g v = false)
    (hstCan : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = ctx.stCanonArr.getD v v ∧
      ctx.stCanonArr.getD v v < st.rep.size)
    (hlocCan : ∀ u₀, u₀ < g.rep.size →
      canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u₀) =
        resolveTarget st.rep.size (locTbl.canonArr.getD u₀ (.localNode u₀)) ∧
      (∀ u', locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u' →
        u' < g.rep.size ∧ u₀ ∈ (locTbl.members.getD u' #[]).toList) ∧
      (∀ r, locTbl.canonArr.getD u₀ (.localNode u₀) = .satNode r → r < st.rep.size))
    (h : allLocalCanonGraphSteps c.index ctx g locInn locTbl u f = true)
    {a w' : Nat}
    (hstep : CanonGraphStep c (graftState st g) (graftCrit crit g) (st.rep.size + u) a w') :
    ∃ tgt : LocalTarget, resolveTarget st.rep.size tgt = w' ∧ f a tgt = true ∧
      (∀ v0, tgt = .satNode v0 → v0 < st.rep.size) := by
  unfold allLocalCanonGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hout⟩, hinn⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨e', he', _, rfl, rfl⟩ | ⟨x, ρ_in, hxAct, hxCan, hin, rfl⟩
  · have hloEq : (graftState st g).loops.getD (st.rep.size + u) {} = g.loops.getD u {} := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [hloS, hgloS]; omega), hloS, Nat.add_sub_cancel_left]
    rw [hloEq] at hlo
    exact ⟨.localNode u, rfl, allHashSet_sound hloop a hlo, fun _ hc => by cases hc⟩
  · have houtEq : (graftState st g).out.getD (st.rep.size + u) #[] =
        (g.out.getD u #[]).map (toWitnessEdge st.rep.size) := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [houtS, Array.size_map, hgoutS]; omega),
          houtS, Nat.add_sub_cancel_left]
      have hu' : u < g.out.size := hgoutS.symm ▸ hu
      have huM : u < (g.out.map (·.map (toWitnessEdge st.rep.size))).size := by simp [hu']
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu']
      simp
    rw [houtEq, Array.toList_map, List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have h1 := array_all_sound hout e he
    have hb := hlocInn u hu e he
    cases ht : e.target with
    | satNode v =>
      rw [ht] at hb h1
      have hcv := hstCan v hb.1 hb.2
      refine ⟨targetCanon ctx locTbl (.satNode v), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcv.1.symm
      · simp only [targetCanon] at hv0; cases hv0; exact hcv.2
    | localNode u₀ =>
      rw [ht] at hb h1
      have hcu := hlocCan u₀ hb.1
      refine ⟨targetCanon ctx locTbl (.localNode u₀), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcu.1.symm
      · simp only [targetCanon] at hv0; exact hcu.2.2 v0 hv0
  · rcases (activeNode_graft_iff hclS hcrS).mp hxAct with ⟨_, hxSt, hxNd⟩ | ⟨hge, hlt⟩
    · exfalso
      have hcv := (hstCan x hxSt hxNd)
      rw [hcv.1] at hxCan; omega
    · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < g.rep.size, x = st.rep.size + u_x := ⟨x - st.rep.size, by omega, by omega⟩
      have hcu := hlocCan u_x hu_x
      rw [hcu.1] at hxCan
      have hlocEq : locTbl.canonArr.getD u_x (.localNode u_x) = .localNode u := by
        cases hte : locTbl.canonArr.getD u_x (.localNode u_x) with
        | satNode r =>
          have hrlt := hcu.2.2 r hte
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan; omega
        | localNode u' =>
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan
          have : u' = u := by omega
          rw [this]
      have huxMem := (hcu.2.1 u hlocEq).2
      simp only [graftState] at hin
      rw [mem_graftInn_ge hu_x] at hin
      obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
      have hb := hlocInn u₀ hu₀ e he
      cases ht : e.target with
      | satNode v =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres; have := hb.1.1; omega
      | localNode u' =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres
        have huEq : u' = u_x := by omega
        subst u'
        have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
        have hpair2 : w' = st.rep.size + u₀ := (Prod.mk.inj hpair).2
        subst hpair1; subst hpair2
        exact ⟨.localNode u₀, rfl, array_all_sound (array_all_sound hinn u_x huxMem) (e.role, u₀) hb.2,
          fun _ hc => by cases hc⟩

theorem allLocalCanonRevGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {g : LocalGraph}
    {locInn : Array (Array (Nat × Nat))} {locTbl : LocalCanonTable} {u' : Nat}
    {f : Nat → LocalTarget → Bool}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (houtS : st.out.size = st.rep.size) (hgoutS : g.out.size = g.rep.size)
    (hloS : st.loops.size = st.rep.size) (hgloS : g.loops.size = g.rep.size)
    (hu' : u' < g.rep.size)
    (hlocInn : ∀ u₀, u₀ < g.rep.size → ∀ e ∈ (g.out.getD u₀ #[]).toList,
      match e.target with
      | .localNode u'' => u'' < g.rep.size ∧ (e.role, u₀) ∈ (locInn.getD u'' #[]).toList
      | .satNode v => ActiveNode st crit v ∧ isDeactivated g v = false)
    (hstCan : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = ctx.stCanonArr.getD v v ∧
      ctx.stCanonArr.getD v v < st.rep.size)
    (hlocCan : ∀ u₀, u₀ < g.rep.size →
      canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u₀) =
        resolveTarget st.rep.size (locTbl.canonArr.getD u₀ (.localNode u₀)) ∧
      (∀ u'', locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u'' →
        u'' < g.rep.size ∧ u₀ ∈ (locTbl.members.getD u'' #[]).toList) ∧
      (∀ r, locTbl.canonArr.getD u₀ (.localNode u₀) = .satNode r → r < st.rep.size))
    (h : allLocalCanonRevGraphSteps c.index ctx g locInn locTbl u' f = true)
    {a w : Nat}
    (hstep : CanonRevGraphStep c (graftState st g) (graftCrit crit g) (st.rep.size + u') a w) :
    ∃ tgt : LocalTarget, resolveTarget st.rep.size tgt = w ∧ f a tgt = true ∧
      (∀ v0, tgt = .satNode v0 → v0 < st.rep.size) := by
  unfold allLocalCanonRevGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hinn⟩, hout⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨x, hxAct, hxCan, hin⟩ | ⟨e', he', _, rfl, rfl⟩
  · have hloEq : (graftState st g).loops.getD (st.rep.size + u') {} = g.loops.getD u' {} := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [hloS, hgloS]; omega), hloS, Nat.add_sub_cancel_left]
    rw [hloEq] at hlo
    exact ⟨.localNode u', rfl, allHashSet_sound hloop a hlo, fun _ hc => by cases hc⟩
  · rcases (activeNode_graft_iff hclS hcrS).mp hxAct with ⟨_, hxSt, hxNd⟩ | ⟨hge, hlt⟩
    · exfalso
      have hcv := hstCan x hxSt hxNd
      rw [hcv.1] at hxCan; omega
    · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < g.rep.size, x = st.rep.size + u_x := ⟨x - st.rep.size, by omega, by omega⟩
      have hcu := hlocCan u_x hu_x
      rw [hcu.1] at hxCan
      have hlocEq : locTbl.canonArr.getD u_x (.localNode u_x) = .localNode u' := by
        cases hte : locTbl.canonArr.getD u_x (.localNode u_x) with
        | satNode r =>
          have hrlt := hcu.2.2 r hte
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan; omega
        | localNode u'' =>
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan
          have : u'' = u' := by omega
          rw [this]
      have huxMem := (hcu.2.1 u' hlocEq).2
      simp only [graftState] at hin
      rw [mem_graftInn_ge hu_x] at hin
      obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
      have hb := hlocInn u₀ hu₀ e he
      cases ht : e.target with
      | satNode v =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres; have := hb.1.1; omega
      | localNode u'' =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres
        have huEq : u'' = u_x := by omega
        subst u''
        have hpair1 : a = e.role := (Prod.mk.inj hpair).1
        have hpair2 : w = st.rep.size + u₀ := (Prod.mk.inj hpair).2
        subst hpair1; subst hpair2
        exact ⟨.localNode u₀, rfl, array_all_sound (array_all_sound hinn u_x huxMem) (e.role, u₀) hb.2,
          fun _ hc => by cases hc⟩
  · have houtEq : (graftState st g).out.getD (st.rep.size + u') #[] =
        (g.out.getD u' #[]).map (toWitnessEdge st.rep.size) := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [houtS, Array.size_map, hgoutS]; omega),
          houtS, Nat.add_sub_cancel_left]
      have hu1 : u' < g.out.size := hgoutS.symm ▸ hu'
      have huM : u' < (g.out.map (·.map (toWitnessEdge st.rep.size))).size := by simp [hu1]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu1]
      simp
    rw [houtEq, Array.toList_map, List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have h1 := array_all_sound hout e he
    have hb := hlocInn u' hu' e he
    cases ht : e.target with
    | satNode v =>
      rw [ht] at hb h1
      have hcv := hstCan v hb.1 hb.2
      refine ⟨targetCanon ctx locTbl (.satNode v), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcv.1.symm
      · simp only [targetCanon] at hv0; cases hv0; exact hcv.2
    | localNode u₀ =>
      rw [ht] at hb h1
      have hcu := hlocCan u₀ hb.1
      refine ⟨targetCanon ctx locTbl (.localNode u₀), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcu.1.symm
      · simp only [targetCanon] at hv0; exact hcu.2.2 v0 hv0

theorem autoReach_reachByRole (c : CoreTBox p) {auto : RoleAuto}
    (hwf : AutoWf c auto) {rset relStates : Std.HashSet Nat} {r : Nat}
    (hr : r < c.table.roles.size)
    (hinit : auto.init.getD r 0 ∈ rset)
    (hstep : ∀ q ∈ rset, q ∈ relStates ∧ ∀ aq ∈ (auto.stepList.getD q #[]).toList, aq.2 ∈ rset)
    {q : Nat} (hreach : AutoReach auto (auto.init.getD r 0) q) :
    q ∈ rset ∧ q ∈ relStates ∧ q < auto.numStates := by
  induction hreach with
  | refl =>
    exact ⟨hinit, (hstep _ hinit).1, hwf.initLt r hr⟩
  | @step q1 a q2 _ hst ih =>
    obtain ⟨hq1R, _, hq1lt⟩ := ih
    obtain ⟨hmemL, hq2lt⟩ := hwf.stepMemList q1 hq1lt a q2 hst
    have hq2R : q2 ∈ rset := (hstep q1 hq1R).2 (a, q2) hmemL
    exact ⟨hq2R, (hstep q2 hq2R).1, hq2lt⟩

theorem hasPosNom_graft_lt (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) :
    hasPosNom c (graftState st g) v ↔ hasPosNom c st v := by
  unfold hasPosNom graftState
  rw [array_getD_append_left (hlabS.symm ▸ hv)]

theorem hasPosNom_graft_ge (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) (hglabS : g.labels.size = g.rep.size)
    {u : Nat} (hu : u < g.rep.size) :
    hasPosNom c (graftState st g) (st.rep.size + u) ↔
      ∃ j ∈ g.labels.getD u {}, j < c.table.concepts.size ∧ ∃ a, c.concept j = .nom a true := by
  unfold hasPosNom graftState
  rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]

theorem nodeData_graft_lt (t : Table) {st : State} {g : LocalGraph}
    (hllS : st.labelList.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) :
    nodeData t (graftState st g) v = nodeData t st v := by
  unfold nodeData graftState
  rw [array_getD_append_left (hllS.symm ▸ hv)]

theorem nodeData_graft_ge (t : Table) {st : State} {g : LocalGraph}
    (hllS : st.labelList.size = st.rep.size) (hgllS : g.labelList.size = g.rep.size)
    {u : Nat} (hu : u < g.rep.size) :
    nodeData t (graftState st g) (st.rep.size + u) = localNodeData t g u := by
  unfold nodeData localNodeData graftState
  rw [array_getD_append_right (by omega) (by rw [hllS, hgllS]; omega), hllS, Nat.add_sub_cancel_left]

theorem conjRefuted_graft_lt (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) {k : Nat}
    (h : ConjRefuted c st v k) : ConjRefuted c (graftState st g) v k := by
  induction h with
  | posAbsent h1 h2 h3 =>
    refine .posAbsent h1 h2 ?_
    simp only [graftState]
    rw [array_getD_append_left (hlabS.symm ▸ hv)]
    exact h3
  | dualPresent h1 h2 h3 =>
    refine .dualPresent h1 h2 ?_
    simp only [graftState]
    rw [array_getD_append_left (hlabS.symm ▸ hv)]
    exact h3
  | conjL h1 h2 _ ih => exact .conjL h1 h2 ih
  | conjR h1 h2 _ ih => exact .conjR h1 h2 ih


end Sabrina.OWL2.SatGraph.Coupled
