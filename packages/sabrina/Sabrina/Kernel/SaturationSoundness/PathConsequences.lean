import Sabrina.Kernel.SaturationSoundness.Precompute

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

variable {p : Problem}

/-! ### 4. Soundness of `PathConsequences.build` (role-chain path automaton) -/

structure PathSpec (paths : PathConsequences) (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) where
  rel : Nat → i.Object → i.Object → Prop
  queryPred : Nat → i.Object → Prop
  seeds_sound : ∀ seed q query, (q, query) ∈ (paths.seeds.getD seed #[]).toList →
    ∀ x, holds i x (c.concept seed) → ∃ y, rel q x y ∧ queryPred query y
  reverseStep_sound : ∀ r after before, before ∈ (paths.reverseStep.getD (r, after) #[]).toList →
    ∀ x y z, holdsOriented i (c.role r) x y → rel after y z → rel before x z
  conclusions_sound : ∀ q query label, label ∈ (paths.conclusions.getD (q, query) #[]).toList →
    ∀ x y, rel q x y → queryPred query y → holds i x (c.concept label)

theorem list_mapM_lookupRole_spec {t : Table} {bs : List Sabrina.ALC.OrientedRole} {ws : List Nat}
    (h : bs.mapM (fun role => t.lookupRole role) = some ws) :
    ws.length = bs.length ∧
    (∀ r ∈ ws, r < t.roles.size) ∧
    ws.map (fun r => t.roles.getD r ("", false)) = bs := by
  induction bs generalizing ws with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hm => by simp at hm, rfl⟩
  | cons b tl ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hl : t.lookupRole b with
    | none => simp [hl] at h
    | some r =>
      rw [hl] at h
      simp only [Option.bind_some] at h
      cases hm : tl.mapM (fun role => t.lookupRole role) with
      | none => simp [hm] at h
      | some ws' =>
        rw [hm] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hlt, hmap⟩ := ih hm
        have hspec := Table.lookupRole_spec hl
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | htl
          · exact Table.lt_of_getElem? hspec
          · exact hlt r' htl
        · rw [List.map_cons, hmap]
          simp [Array.getD_eq_getD_getElem?, hspec]

theorem holdsOriented_index_inverse (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {ρ : Nat} (hρ : ρ < c.table.roles.size) (x y : i.Object) :
    holdsOriented i (c.role (c.index.inverse.getD ρ ρ)) x y ↔ holdsOriented i (c.role ρ) y x := by
  have h := (c.index_inverse_sound hρ).2
  rw [h]
  rcases c.role ρ with ⟨_, _ | _⟩ <;> exact Iff.rfl

theorem objPath_converse_word (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {word : List Nat} (hlt : ∀ r ∈ word, r < c.table.roles.size)
    {x y : i.Object} :
    objPath i ((word.reverse.map fun role => c.index.inverse.getD role role).map c.role) x y →
    objPath i (word.map c.role) y x := by
  have hmap : (word.reverse.map fun role => c.index.inverse.getD role role).map c.role =
      RoleChains.TransitivePaths.flipWord (word.map c.role) := by
    unfold RoleChains.TransitivePaths.flipWord
    rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact (c.index_inverse_sound (hlt r hr)).2
  rw [hmap]
  exact (objPath_flip_iff i (word.map c.role) y x).mp

theorem pathConsequences_buildFromChains_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) :
    Nonempty (PathSpec (PathConsequences.buildFromChains c c.index) c i) := by
  unfold PathConsequences.buildFromChains
  dsimp only
  by_cases hempty : p.chains.isEmpty = true
  · simp only [hempty, ↓reduceIte, Id.run_pure]
    exact ⟨{
      rel := fun _ _ _ => False
      queryPred := fun _ _ => False
      seeds_sound := fun _ _ _ h => by simp at h
      reverseStep_sound := fun _ _ _ h => by simp at h
      conclusions_sound := fun _ _ _ h => by simp at h
    }⟩
  · have hne : p.chains.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    let t := c.table
    let ix := c.index
    let qPred (query : Nat) (y : i.Object) : Prop :=
      if query < t.nodes.size then holds i y (c.concept query)
      else holds i y (c.concept (query - t.nodes.size))
    -- 1. Invariants for existentials & universals tables
    let Pexu (s : Std.HashMap Nat (Array (Nat × Nat)) × Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
      (∀ r f lbl, (f, lbl) ∈ (s.1.getD r #[]).toList →
        f < t.nodes.size ∧
        (∀ x y, holdsOriented i (c.role r) x y → holds i y (c.concept f) → holds i x (c.concept lbl))) ∧
      (∀ r lbl f, (lbl, f) ∈ (s.2.getD r #[]).toList →
        r < t.roles.size ∧ lbl < t.nodes.size ∧
        (∀ x y, holdsOriented i (c.role r) x y → holds i x (c.concept lbl) → holds i y (c.concept f)))
    -- 2. Invariant for subRoles table
    let Psub (subRoles : Array (Array Nat)) : Prop :=
      ∀ letter a, a ∈ (subRoles.getD letter #[]).toList →
        ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role letter) x y
    -- 3. Invariant for (out, next) across chain loop
    let Pout (st : PathConsequences × Nat) : Prop :=
      ∃ rel : Nat → i.Object → i.Object → Prop,
        (∀ q, st.2 ≤ q → ∀ x y, ¬ rel q x y) ∧
        (∀ seed q query, (q, query) ∈ (st.1.seeds.getD seed #[]).toList →
          q < st.2 ∧ (∀ x, holds i x (c.concept seed) → ∃ y, rel q x y ∧ qPred query y)) ∧
        (∀ r after before, before ∈ (st.1.reverseStep.getD (r, after) #[]).toList →
          before < st.2 ∧ after < st.2 ∧
          (∀ x y z, holdsOriented i (c.role r) x y → rel after y z → rel before x z)) ∧
        (∀ q query lbl, lbl ∈ (st.1.conclusions.getD (q, query) #[]).toList →
          q < st.2 ∧ (∀ x y, rel q x y → qPred query y → holds i x (c.concept lbl)))
    apply id_bind_inv Pexu (fun res => Nonempty (PathSpec res c i))
    · -- Loop 1: existentials & universals
      apply forIn_range_inv (P := Pexu)
      · exact ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      · intro k _ hklt s ⟨hex, huniv⟩
        have hok := c.wf.nodes k hklt
        unfold Table.NodeOK at hok
        cases hnk : t.nodes[k]? with
        | none => rw [hnk] at hok; exact absurd hok id
        | some nd =>
          cases hck : t.concepts[k]? with
          | none => rw [hnk, hck] at hok; exact absurd hok id
          | some cpt =>
            have hbang : c.table.nodes[k]! = nd := by
              rw [getElem!_pos c.table.nodes k hklt]
              exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hklt]; exact hnk)
            rw [hnk, hck] at hok
            rw [hbang]
            cases nd with
            | some r f =>
              simp only [Id.run_pure]
              obtain ⟨hf, rr, cf, hrr, hcf, rfl⟩ := hok
              refine ⟨?_, huniv⟩
              intro r' f' lbl' hmem
              rcases (mem_alter_push s.1 r r' (f, k) (f', lbl')).mp hmem with h0 | ⟨rfl, heq⟩
              · exact hex r' f' lbl' h0
              · cases heq
                refine ⟨Nat.lt_trans hf hklt, fun x y hxy hfy => ?_⟩
                rw [c.role_eq_of_getElem? hrr] at hxy
                rw [c.concept_eq_of_getElem? hcf] at hfy
                rw [c.concept_eq_of_getElem? hck]
                exact ⟨y, hxy, hfy⟩
            | min n r f =>
              cases n with
              | zero => simp only [Id.run_pure]; exact ⟨hex, huniv⟩
              | succ m =>
                cases m with
                | zero =>
                  simp only [Id.run_pure]
                  obtain ⟨hf, rr, cf, hrr, hcf, rfl⟩ := hok
                  refine ⟨?_, huniv⟩
                  intro r' f' lbl' hmem
                  rcases (mem_alter_push s.1 r r' (f, k) (f', lbl')).mp hmem with h0 | ⟨rfl, heq⟩
                  · exact hex r' f' lbl' h0
                  · cases heq
                    refine ⟨Nat.lt_trans hf hklt, fun x y hxy hfy => ?_⟩
                    rw [c.role_eq_of_getElem? hrr] at hxy
                    rw [c.concept_eq_of_getElem? hcf] at hfy
                    rw [c.concept_eq_of_getElem? hck]
                    exact ⟨[y], rfl, by simp, by simp [hxy, hfy]⟩
                | succ _ => simp only [Id.run_pure]; exact ⟨hex, huniv⟩
            | all r f =>
              simp only [Id.run_pure]
              obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
              refine ⟨hex, ?_⟩
              intro r' lbl' f' hmem
              rcases (mem_alter_push s.2 r r' (k, f) (lbl', f')).mp hmem with h0 | ⟨rfl, heq⟩
              · exact huniv r' lbl' f' h0
              · cases heq
                refine ⟨Table.lt_of_getElem? hrr, hklt, fun x y hxy hkx => ?_⟩
                rw [c.role_eq_of_getElem? hrr] at hxy
                rw [c.concept_eq_of_getElem? hck] at hkx
                rw [c.concept_eq_of_getElem? hcf]
                exact hkx y hxy
            | _ => simp only [Id.run_pure]; exact ⟨hex, huniv⟩
    · intro ⟨existentials, universals⟩ ⟨hex, huniv⟩
      dsimp only
      apply id_bind_inv Psub (fun res => Nonempty (PathSpec res c i))
      · -- Loop 2: subRoles
        apply forIn_range_inv (P := Psub)
        · intro letter a hmem
          have : (Array.replicate t.roles.size (#[] : Array Nat)).getD letter #[] = #[] := by
            by_cases hlt : letter < t.roles.size <;> simp [Array.getD_eq_getD_getElem?, hlt]
          rw [this] at hmem; simp at hmem
        · intro r _ _ subRoles hsub
          apply forIn_array_inv (P := Psub) hsub
          intro s hs acc hacc
          simp only [Id.run_pure]
          intro letter a hmem x y hxy
          rcases (mem_getD_modify_push acc s letter r a).mp hmem with h0 | ⟨rfl, rfl, _⟩
          · exact hacc letter a h0 x y hxy
          · exact c.index_superRoles_sound i hm hs x y hxy
      · intro subRoles hsub
        apply id_bind_inv Pout (fun res => Nonempty (PathSpec res c i))
        · -- Loop 3: p.chains
          apply forIn_list_inv (P := Pout)
          · exact ⟨fun _ _ _ => False,
              fun _ _ _ _ h => h,
              fun s _ _ h => by
                by_cases hs : s < c.table.nodes.size <;>
                  simp [Array.getD_eq_getD_getElem?, hs] at h,
              fun _ _ _ h => by simp at h,
              fun _ _ _ h => by simp at h⟩
          · intro chain hchainMem st hst
            cases hhead : t.lookupRole (chain.head, false) with
            | none => simp only [Id.run_pure]; exact hst
            | some head =>
              cases hword : chain.body.mapM (fun role => t.lookupRole role) with
              | none => simp only [Id.run_pure]; exact hst
              | some word =>
                by_cases hlen : word.length < 2
                · simp only [hlen, ↓reduceIte, Id.run_pure]; exact hst
                · simp only [hlen, ↓reduceIte]
                  have hheadSpec := Table.lookupRole_spec hhead
                  have hheadLt : head < t.roles.size := Table.lt_of_getElem? hheadSpec
                  obtain ⟨hwLenEq, hwLt, hwMap⟩ := list_mapM_lookupRole_spec hword
                  have hhw1 : ∀ x y, objPath i (word.map c.role) x y → holdsOriented i (c.role head) x y := by
                    intro x y hpath
                    have hmapEq : word.map c.role = chain.body := hwMap
                    rw [hmapEq] at hpath
                    have := hm.chains chain hchainMem x y hpath
                    rw [c.role_eq_of_getElem? hheadSpec]
                    exact this
                  let inverse := ix.inverse.getD head head
                  let converse := word.reverse.map fun role => ix.inverse.getD role role
                  have hhw2 : ∀ x y, objPath i (converse.map c.role) x y → holdsOriented i (c.role inverse) x y := by
                    intro x y hpath
                    have hp := objPath_converse_word c i hwLt hpath
                    have hh := hhw1 y x hp
                    exact (holdsOriented_index_inverse c i hheadLt x y).mpr hh
                  -- Loop over the 2 orientations [(head, word), (inverse, converse)]
                  apply forIn_list_inv (P := Pout) hst
                  intro pair hpairMem ⟨out0, next0⟩ ⟨rel0, hfresh0, hseeds0, hrev0, hconcl0⟩
                  have horient : pair.2.length ≥ 2 ∧
                      (∀ x y, objPath i (pair.2.map c.role) x y → holdsOriented i (c.role pair.1) x y) := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpairMem
                    rcases hpairMem with rfl | rfl
                    · dsimp only; exact ⟨by omega, hhw1⟩
                    · dsimp only; exact ⟨by simp only [List.length_map, List.length_reverse]; omega, hhw2⟩
                  obtain ⟨hwge2, hpairChain⟩ := horient
                  -- Collect targets & checked
                  let PtgtArr (tgts : Array (Nat × Nat × Nat)) : Prop :=
                    ∀ seed query lbl, (seed, query, lbl) ∈ tgts.toList →
                      (∀ x, holds i x (c.concept seed) → qPred query x) ∧
                      (∀ x y, holdsOriented i (c.role pair.1) x y → qPred query y → holds i x (c.concept lbl))
                  let Ptgt (tc : Array (Nat × Nat × Nat) × Array Nat) : Prop := PtgtArr tc.1
                  refine id_bind_inv Ptgt (stepInv Pout) ?_ ?_
                  · -- Build targets
                    apply forIn_array_inv (P := Ptgt)
                    · intro _ _ _ h; simp at h
                    · intro r hr tc htc
                      refine id_bind_inv PtgtArr (stepInv Ptgt) ?_ ?_
                      · apply forIn_array_inv (P := PtgtArr) htc
                        intro fl hfl acc hacc
                        simp only [Id.run_pure]
                        intro seed query lbl hmem
                        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
                        rcases hmem with h0 | heq
                        · exact hacc seed query lbl h0
                        · cases heq
                          obtain ⟨hflt, hflS⟩ := hex r fl.1 fl.2 hfl
                          refine ⟨fun x hx => by simp [qPred, hflt, hx], fun x y hxy hy => ?_⟩
                          simp only [qPred, hflt, ↓reduceIte] at hy
                          exact hflS x y (c.index_superRoles_sound i hm hr x y hxy) hy
                      · intro tc1 htc1
                        refine id_bind_inv PtgtArr (stepInv Ptgt) ?_ ?_
                        · apply forIn_array_inv (P := PtgtArr) htc1
                          intro lf hlf acc hacc
                          simp only [Id.run_pure]
                          intro seed query lbl hmem
                          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
                          rcases hmem with h0 | heq
                          · exact hacc seed query lbl h0
                          · cases heq
                            obtain ⟨hrevLt, hlblLt, hlfS⟩ := huniv (ix.inverse.getD r r) lf.1 lf.2 hlf
                            have hrlt : r < t.roles.size := by
                              apply Classical.byContradiction; intro hnot
                              have hge : t.roles.size ≤ r := Nat.le_of_not_lt hnot
                              have hisz : ix.inverse.size = t.roles.size := by simp [ix, t, CoreTBox.index]
                              have hinv : ix.inverse.getD r r = r := by
                                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hisz ▸ hge)]
                              omega
                            have hnge : ¬ (c.table.nodes.size + lf.1 < c.table.nodes.size) := by omega
                            refine ⟨fun x hx => ?_, fun x y hxy hy => ?_⟩
                            · simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left]; exact hx
                            · simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left] at hy
                              have hrxy := c.index_superRoles_sound i hm hr x y hxy
                              have hrev_yx := (holdsOriented_index_inverse c i hrlt y x).mpr hrxy
                              exact hlfS y x hrev_yx hy
                        · intro tc2 htc2
                          by_cases huc : universals.contains r = true <;> simp [huc, Id.run_pure, Ptgt, htc2]
                  · intro ⟨targets, checked⟩ htgt
                    dsimp only
                    by_cases hskip : (targets.isEmpty && checked.isEmpty) = true
                    · simp only [hskip, ↓reduceIte, Id.run_pure]
                      exact ⟨rel0, hfresh0, hseeds0, hrev0, hconcl0⟩
                    · have hskipf : (targets.isEmpty && checked.isEmpty) = false := Bool.eq_false_iff.mpr hskip
                      simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
                      -- Define the extended relation rel1 on [next0, endState]
                      let h := pair.1
                      let w := pair.2
                      let endState := next0 + w.length
                      let rel1 : Nat → i.Object → i.Object → Prop := fun q x y =>
                        if q < next0 then rel0 q x y
                        else if q > endState then False
                        else if w == [h, h] then
                          if q == endState then x = y ∨ holdsOriented i (c.role h) x y
                          else holdsOriented i (c.role h) x y
                        else objPath i ((w.drop (q - next0)).map c.role) x y
                      -- Key properties of rel1:
                      have hrel1_old : ∀ q, q < next0 → ∀ x y, rel1 q x y ↔ rel0 q x y := by
                        intro q hq x y; simp [rel1, hq]
                      have hrel1_fresh : ∀ q, endState + 1 ≤ q → ∀ x y, ¬ rel1 q x y := by
                        intro q hq x y
                        have h1 : ¬ q < next0 := by omega
                        have h2 : q > endState := by omega
                        simp only [rel1, h1, h2, ↓reduceIte]; exact id
                      have hrel1_end_refl : ∀ x, rel1 endState x x := by
                        intro x
                        have h1 : ¬ endState < next0 := by omega
                        have h2 : ¬ endState > endState := by omega
                        simp only [rel1, h1, h2, ↓reduceIte]
                        by_cases htr : (w == [h, h]) = true
                        · simp [htr]
                        · have htrf : (w == [h, h]) = false := Bool.eq_false_iff.mpr htr
                          simp only [htrf, Bool.false_eq_true, ↓reduceIte]
                          have hsub : endState - next0 = w.length := by omega
                          rw [hsub, List.drop_length]; rfl
                      have hrel1_start : ∀ x y, rel1 next0 x y → holdsOriented i (c.role h) x y := by
                        intro x y hr
                        have h1 : ¬ next0 < next0 := by omega
                        have h2 : ¬ next0 > endState := by omega
                        simp only [rel1, h1, h2, ↓reduceIte] at hr
                        by_cases htr : (w == [h, h]) = true
                        · simp only [htr, ↓reduceIte] at hr
                          have hne : (next0 == endState) = false := by
                            apply beq_false_of_ne; dsimp only [endState, w]; omega
                          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
                          exact hr
                        · have htrf : (w == [h, h]) = false := Bool.eq_false_iff.mpr htr
                          simp only [htrf, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.drop_zero] at hr
                          exact hpairChain x y hr
                      have htrans_h : w == [h, h] → ∀ x y z,
                          holdsOriented i (c.role h) x y → holdsOriented i (c.role h) y z →
                          holdsOriented i (c.role h) x z := by
                        intro htr x y z hxy hyz
                        have hweq : pair.2 = [h, h] := beq_iff_eq.mp htr
                        apply hpairChain x z
                        rw [hweq]; exact ⟨y, hxy, z, hyz, rfl⟩
                      -- Verify every step in `steps` is sound under rel1
                      let baseSteps := w.zipIdx.map fun (letter, idx) => (letter, next0 + idx, next0 + idx + 1)
                      let steps := if w == [h, h] then (h, endState, endState) :: baseSteps else baseSteps
                      have hsteps_sound : ∀ letter before after, (letter, before, after) ∈ steps →
                          before < endState + 1 ∧ after < endState + 1 ∧
                          (∀ x y z, holdsOriented i (c.role letter) x y → rel1 after y z → rel1 before x z) := by
                        intro letter before after hmem
                        have hcase : (w == [h, h] ∧ letter = h ∧ before = endState ∧ after = endState) ∨
                            (letter, before, after) ∈ baseSteps := by
                          dsimp only [steps] at hmem
                          by_cases htr : (w == [h, h]) = true
                          · simp only [htr, ↓reduceIte, List.mem_cons] at hmem
                            rcases hmem with heq | htl
                            · cases heq; exact .inl ⟨htr, rfl, rfl, rfl⟩
                            · exact .inr htl
                          · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hmem
                            exact .inr hmem
                        rcases hcase with ⟨htr, rfl, rfl, rfl⟩ | hbase
                        · refine ⟨by omega, by omega, fun x y z hxy hyz => ?_⟩
                          have h1 : ¬ endState < next0 := by omega
                          have h2 : ¬ endState > endState := by omega
                          simp only [rel1, h1, h2, htr, beq_self_eq_true, ↓reduceIte] at hyz ⊢
                          rcases hyz with rfl | hyz'
                          · exact .inr hxy
                          · exact .inr (htrans_h htr x y z hxy hyz')
                        · obtain ⟨⟨lt', idx⟩, hzip, heq⟩ := List.mem_map.mp hbase
                          cases heq
                          have hzip' := List.mem_zipIdx hzip
                          have hltIdx : idx < w.length := by omega
                          have hget : w[idx]? = some letter := by
                            rw [List.getElem?_eq_getElem hltIdx]
                            simpa using congrArg some hzip'.2.2.symm
                          refine ⟨by omega, by omega, fun x y z hxy hyz => ?_⟩
                          have hb1 : ¬ (next0 + idx < next0) := by omega
                          have hb2 : ¬ (next0 + idx > endState) := by omega
                          have ha1 : ¬ (next0 + idx + 1 < next0) := by omega
                          have ha2 : ¬ (next0 + idx + 1 > endState) := by omega
                          simp only [rel1, hb1, hb2, ha1, ha2, ↓reduceIte] at hyz ⊢
                          by_cases htr : (w == [h, h]) = true
                          · have hweq : w = [h, h] := beq_iff_eq.mp htr
                            have hltEq : letter = h := by
                              rw [hweq] at hget
                              cases idx with
                              | zero => exact (Option.some.inj (by simpa using hget)).symm
                              | succ m =>
                                cases m with
                                | zero => exact (Option.some.inj (by simpa using hget)).symm
                                | succ _ => simp at hget
                            subst hltEq
                            have hbne : (next0 + idx == endState) = false := by
                              apply beq_false_of_ne; omega
                            simp only [htr, hbne, Bool.false_eq_true, ↓reduceIte] at hyz ⊢
                            by_cases hae : (next0 + idx + 1 == endState) = true
                            · simp only [hae, ↓reduceIte] at hyz
                              rcases hyz with rfl | hyz'
                              · exact hxy
                              · exact htrans_h htr x y z hxy hyz'
                            · simp only [hae, Bool.false_eq_true, ↓reduceIte] at hyz
                              exact htrans_h htr x y z hxy hyz
                          · have htrf : (w == [h, h]) = false := Bool.eq_false_iff.mpr htr
                            simp only [htrf, Bool.false_eq_true, ↓reduceIte] at hyz ⊢
                            have hsub1 : next0 + idx - next0 = idx := by omega
                            have hsub2 : next0 + idx + 1 - next0 = idx + 1 := by omega
                            rw [hsub1]
                            rw [hsub2] at hyz
                            have hdrop : w.drop idx = letter :: w.drop (idx + 1) := by
                              rw [List.drop_eq_getElem_cons hltIdx]
                              have : w[idx] = letter := Option.some.inj (by rw [← List.getElem?_eq_getElem hltIdx]; exact hget)
                              rw [this]
                            rw [hdrop, List.map_cons]
                            exact ⟨y, hxy, hyz⟩
                      -- Invariant for out across the 3 inner loops (steps, checked, targets)
                      let Pcur (o : PathConsequences) : Prop :=
                        (∀ seed q query, (q, query) ∈ (o.seeds.getD seed #[]).toList →
                          q < endState + 1 ∧ (∀ x, holds i x (c.concept seed) → ∃ y, rel1 q x y ∧ qPred query y)) ∧
                        (∀ r after before, before ∈ (o.reverseStep.getD (r, after) #[]).toList →
                          before < endState + 1 ∧ after < endState + 1 ∧
                          (∀ x y z, holdsOriented i (c.role r) x y → rel1 after y z → rel1 before x z)) ∧
                        (∀ q query lbl, lbl ∈ (o.conclusions.getD (q, query) #[]).toList →
                          q < endState + 1 ∧ (∀ x y, rel1 q x y → qPred query y → holds i x (c.concept lbl)))
                      have hcur0 : Pcur out0 := by
                        refine ⟨?_, ?_, ?_⟩
                        · intro seed q query hmem
                          obtain ⟨hqlt, hqS⟩ := hseeds0 seed q query hmem
                          refine ⟨by omega, fun x hx => ?_⟩
                          obtain ⟨y, hry, hqy⟩ := hqS x hx
                          exact ⟨y, (hrel1_old q hqlt x y).mpr hry, hqy⟩
                        · intro r after before hmem
                          obtain ⟨hblt, halt, hstepS⟩ := hrev0 r after before hmem
                          refine ⟨by omega, by omega, fun x y z hxy hyz => ?_⟩
                          exact (hrel1_old before hblt x z).mpr
                            (hstepS x y z hxy ((hrel1_old after halt y z).mp hyz))
                        · intro q query lbl hmem
                          obtain ⟨hqlt, hqC⟩ := hconcl0 q query lbl hmem
                          refine ⟨by omega, fun x y hxy hy => ?_⟩
                          exact hqC x y ((hrel1_old q hqlt x y).mp hxy) hy
                      -- Reusable proof of the 3 inner loops for any valid stepsList
                      have hrun3 : ∀ (stepsList : List (Nat × Nat × Nat)),
                          (∀ letter before after, (letter, before, after) ∈ stepsList →
                            before < endState + 1 ∧ after < endState + 1 ∧
                            (∀ x y z, holdsOriented i (c.role letter) x y → rel1 after y z → rel1 before x z)) →
                          stepInv Pout (do
                            let __s_1 ← ForIn.forIn (m := Id) stepsList out0 fun (x : Nat × Nat × Nat) __s_1 => do
                              let __s ← ForIn.forIn (m := Id) (subRoles.getD x.1 #[]) __s_1 fun a __s_2 =>
                                if (!checked.isEmpty) = true then
                                  pure (ForInStep.yield { __s_2 with
                                    nextStep := __s_2.nextStep.insert (a, x.2.1) ((__s_2.nextStep.getD (a, x.2.1) #[]).push x.2.2)
                                    continues := __s_2.continues.insert x.2.1
                                    reverseStep := __s_2.reverseStep.alter (a, x.2.2) fun old => some ((old.getD #[]).push x.2.1) })
                                else
                                  pure (ForInStep.yield { __s_2 with
                                    reverseStep := __s_2.reverseStep.alter (a, x.2.2) fun old => some ((old.getD #[]).push x.2.1) })
                              pure (ForInStep.yield __s)
                            let __s_2 ← ForIn.forIn (m := Id) checked __s_1 fun r __s =>
                              pure (ForInStep.yield { __s with
                                initial := __s.initial.alter r fun old => some ((old.getD #[]).push next0)
                                accepting := __s.accepting.insert endState })
                            let __s ← ForIn.forIn (m := Id) targets __s_2 fun (x : Nat × Nat × Nat) __s =>
                              pure (ForInStep.yield { __s with
                                seeds := __s.seeds.modify x.1 (·.push (endState, x.2.1))
                                conclusions := __s.conclusions.alter (next0, x.2.1) fun old => some ((old.getD #[]).push x.2.2) })
                            pure (ForInStep.yield (__s, endState + 1))).run := by
                        intro stepsList hstepsL
                        refine id_bind_inv Pcur (stepInv Pout) ?_ ?_
                        · apply forIn_list_inv (P := Pcur) hcur0
                          intro stp hstp o ho
                          refine id_bind_inv Pcur (stepInv Pcur) ?_ ?_
                          · apply forIn_array_inv (P := Pcur) ho
                            intro a ha o' ⟨hs', hr', hc'⟩
                            have hrevUpd : ∀ r after before,
                                before ∈ ((o'.reverseStep.alter (a, stp.2.2)
                                  (fun old => some ((old.getD #[]).push stp.2.1))).getD (r, after) #[]).toList →
                                before < endState + 1 ∧ after < endState + 1 ∧
                                (∀ x y z, holdsOriented i (c.role r) x y → rel1 after y z → rel1 before x z) := by
                              intro r after before hmem
                              rcases (mem_alter_push o'.reverseStep (a, stp.2.2) (r, after) stp.2.1 before).mp hmem with h0 | ⟨heqk, rfl⟩
                              · exact hr' r after before h0
                              · cases heqk
                                obtain ⟨hblt, halt, hsS⟩ := hstepsL stp.1 stp.2.1 stp.2.2 hstp
                                refine ⟨hblt, halt, fun x y z hxy hyz => ?_⟩
                                exact hsS x y z (hsub stp.1 a ha x y hxy) hyz
                            by_cases hchk : checked.isEmpty = true
                            · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                              exact ⟨hs', hrevUpd, hc'⟩
                            · have hchkf : checked.isEmpty = false := Bool.eq_false_iff.mpr hchk
                              simp only [hchkf, Bool.not_false, ↓reduceIte, Id.run_pure]
                              exact ⟨hs', hrevUpd, hc'⟩
                          · intro o' ho'; simp only [Id.run_pure]; exact ho'
                        · intro o1 ho1
                          refine id_bind_inv Pcur (stepInv Pout) ?_ ?_
                          · apply forIn_array_inv (P := Pcur) ho1
                            intro _ _ o' ho'
                            simp only [Id.run_pure]; exact ho'
                          · intro o2 ho2
                            refine id_bind_inv Pcur (stepInv Pout) ?_ ?_
                            · apply forIn_array_inv (P := Pcur) ho2
                              intro tgt htgtMem o' ⟨hs', hr', hc'⟩
                              simp only [Id.run_pure]
                              obtain ⟨hseedQ, hconclQ⟩ := htgt tgt.1 tgt.2.1 tgt.2.2 htgtMem
                              refine ⟨?_, hr', ?_⟩
                              · intro seed q query hmem
                                rcases (mem_getD_modify_push o'.seeds tgt.1 seed (endState, tgt.2.1) (q, query)).mp hmem with h0 | ⟨rfl, heq, _⟩
                                · exact hs' seed q query h0
                                · cases heq
                                  exact ⟨by omega, fun x hx => ⟨x, hrel1_end_refl x, hseedQ x hx⟩⟩
                              · intro q query lbl hmem
                                rcases (mem_alter_push o'.conclusions (next0, tgt.2.1) (q, query) tgt.2.2 lbl).mp hmem with h0 | ⟨heqk, rfl⟩
                                · exact hc' q query lbl h0
                                · cases heqk
                                  exact ⟨by omega, fun x y hxy hy => hconclQ x y (hrel1_start x y hxy) hy⟩
                            · intro o3 ⟨hs3, hr3, hc3⟩
                              simp only [Id.run_pure]
                              exact ⟨rel1, hrel1_fresh, hs3, hr3, hc3⟩
                      by_cases htr : (pair.2 == [pair.1, pair.1]) = true
                      · simp only [htr, ↓reduceIte]
                        apply hrun3 ((h, endState, endState) :: baseSteps)
                        intro letter before after hmem
                        exact hsteps_sound letter before after (by simp [steps, h, w, htr, hmem])
                      · have htrf : (pair.2 == [pair.1, pair.1]) = false := Bool.eq_false_iff.mpr htr
                        simp only [htrf, Bool.false_eq_true, ↓reduceIte]
                        apply hrun3 baseSteps
                        intro letter before after hmem
                        exact hsteps_sound letter before after (by simp [steps, h, w, htrf, hmem])
        · intro ⟨outFinal, _⟩ ⟨rel, _, hseeds, hrev, hconcl⟩
          split
          · simp only [Id.run_pure]
            exact ⟨{
              rel := rel
              queryPred := qPred
              seeds_sound := fun _ _ _ hmem => by simp at hmem
              reverseStep_sound := fun r after before hmem => (hrev r after before hmem).2.2
              conclusions_sound := fun q query lbl hmem => (hconcl q query lbl hmem).2
            }⟩
          · simp only [Id.run_pure]
            exact ⟨{
              rel := rel
              queryPred := qPred
              seeds_sound := fun seed q query hmem => (hseeds seed q query hmem).2
              reverseStep_sound := fun r after before hmem => (hrev r after before hmem).2.2
              conclusions_sound := fun q query lbl hmem => (hconcl q query lbl hmem).2
            }⟩

theorem pathConsequences_buildFromAuto_sound (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) (hsound : RoleAutoSound c auto) :
    Nonempty (PathSpec (PathConsequences.buildFromAuto c c.index auto) c i) := by
  unfold PathConsequences.buildFromAuto
  dsimp only
  let t := c.table
  let ix := c.index
  let rel : Nat → i.Object → i.Object → Prop := fun q x y =>
    ∃ w, AutoWord auto q w ∧ objPath i (w.map c.role) x y
  let qPred (query : Nat) (y : i.Object) : Prop :=
    if query < t.nodes.size then holds i y (c.concept query)
    else holds i y (c.concept (query - t.nodes.size))
  let Pex (ex : Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
    ∀ r f lbl, (f, lbl) ∈ (ex.getD r #[]).toList →
      r < t.roles.size ∧ f < t.nodes.size ∧
      (∀ x y, holdsOriented i (c.role r) x y → holds i y (c.concept f) → holds i x (c.concept lbl))
  let Puniv (un : Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
    ∀ r u f, (u, f) ∈ (un.getD r #[]).toList →
      r < t.roles.size ∧ u < t.nodes.size ∧
      (∀ x y, holdsOriented i (c.role r) x y → holds i y (c.concept u) → holds i x (c.concept f))
  let Pout (s : PathConsequences × Std.HashSet Nat) : Prop :=
    (∀ seed q query, (q, query) ∈ (s.1.seeds.getD seed #[]).toList →
      ∀ x, holds i x (c.concept seed) → ∃ y, rel q x y ∧ qPred query y) ∧
    (∀ a after before, before ∈ (s.1.reverseStep.getD (a, after) #[]).toList →
      ∀ x y z, holdsOriented i (c.role a) x y → rel after y z → rel before x z) ∧
    (∀ q query lbl, lbl ∈ (s.1.conclusions.getD (q, query) #[]).toList →
      ∀ x y, rel q x y → qPred query y → holds i x (c.concept lbl))
  let Pout1 (o : PathConsequences) : Prop := Pout (o, {})
  apply id_bind_inv Pex (fun res => Nonempty (PathSpec res c i))
  · -- Loop 1: existentials from witnessedRestrictions
    apply forIn_range_inv (P := Pex)
    · intro r f lbl h; simp at h
    · intro f0 _ _ ex0 hex0
      refine id_bind_inv Pex (stepInv Pex) ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
      apply forIn_hashMap_inv (P := Pex) hex0
      intro kv _ ex hex
      by_cases hcond : (decide (kv.1 < c.table.roles.size) && (chainRoles c c.index).contains kv.1) = true
      · simp only [hcond, ↓reduceIte]
        have hrLt : kv.1 < c.table.roles.size :=
          decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hcond).1
        refine id_bind_inv Pex (stepInv Pex) ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
        apply forIn_array_inv (P := Pex) hex
        intro idx _ acc hacc
        by_cases hidx : idx < c.table.nodes.size
        · simp only [hidx, ↓reduceIte]
          have hok := c.wf.nodes idx hidx
          unfold Table.NodeOK at hok
          have hgetN : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hidx
          have hbang : c.table.nodes[idx]! = c.table.nodes[idx] := getElem!_pos c.table.nodes idx hidx
          rw [hbang]
          cases hnd : c.table.nodes[idx] with
          | some r' f' =>
            by_cases heq : (r' == kv.1 && f' == f0) = true
            · simp only [heq, ↓reduceIte, Id.run_pure]
              have hrEq : r' = kv.1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).1
              have hfEq : f' = f0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).2
              rw [hgetN, hnd] at hok
              cases hck : c.table.concepts[idx]? with
              | none => rw [hck] at hok; exact absurd hok id
              | some cpt =>
                rw [hck] at hok
                obtain ⟨hfLt, rr, cf, hrr, hcf, rfl⟩ := hok
                intro r f lbl hmem
                rcases (mem_alter_push acc kv.1 r (f0, idx) (f, lbl)).mp hmem with h0 | ⟨rfl, heq'⟩
                · exact hacc r f lbl h0
                · cases heq'
                  rw [← hrEq] at hrLt ⊢; rw [← hfEq]
                  refine ⟨hrLt, Nat.lt_trans hfLt hidx, fun x y hxy hfy => ?_⟩
                  rw [c.role_eq_of_getElem? hrr] at hxy
                  rw [c.concept_eq_of_getElem? hcf] at hfy
                  rw [c.concept_eq_of_getElem? hck]
                  exact ⟨y, hxy, hfy⟩
            · have hne : (r' == kv.1 && f' == f0) = false := Bool.eq_false_iff.mpr heq
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
          | min n r' f' =>
            cases n with
            | zero => simp only [Id.run_pure]; exact hacc
            | succ m =>
              cases m with
              | zero =>
                by_cases heq : (r' == kv.1 && f' == f0) = true
                · simp only [heq, ↓reduceIte, Id.run_pure]
                  have hrEq : r' = kv.1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).1
                  have hfEq : f' = f0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).2
                  rw [hgetN, hnd] at hok
                  cases hck : c.table.concepts[idx]? with
                  | none => rw [hck] at hok; exact absurd hok id
                  | some cpt =>
                    rw [hck] at hok
                    obtain ⟨hfLt, rr, cf, hrr, hcf, rfl⟩ := hok
                    intro r f lbl hmem
                    rcases (mem_alter_push acc kv.1 r (f0, idx) (f, lbl)).mp hmem with h0 | ⟨rfl, heq'⟩
                    · exact hacc r f lbl h0
                    · cases heq'
                      rw [← hrEq] at hrLt ⊢; rw [← hfEq]
                      refine ⟨hrLt, Nat.lt_trans hfLt hidx, fun x y hxy hfy => ?_⟩
                      rw [c.role_eq_of_getElem? hrr] at hxy
                      rw [c.concept_eq_of_getElem? hcf] at hfy
                      rw [c.concept_eq_of_getElem? hck]
                      exact ⟨[y], rfl, by simp, by simp [hxy, hfy]⟩
                · have hne : (r' == kv.1 && f' == f0) = false := Bool.eq_false_iff.mpr heq
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
              | succ _ => simp only [Id.run_pure]; exact hacc
          | _ => simp only [Id.run_pure]; exact hacc
        · simp only [hidx, ↓reduceIte, Id.run_pure]; exact hacc
      · have hcf : (decide (kv.1 < c.table.roles.size) && (chainRoles c c.index).contains kv.1) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hex
  · intro existentials hex
    apply id_bind_inv Puniv (fun res => Nonempty (PathSpec res c i))
    · -- Loop 2: inverse universals
      apply forIn_range_inv (P := Puniv)
      · intro r u f h; simp at h
      · intro idx _ hidx acc hacc
        have hok := c.wf.nodes idx hidx
        unfold Table.NodeOK at hok
        have hgetN : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hidx
        have hbang : c.table.nodes[idx]! = c.table.nodes[idx] := getElem!_pos c.table.nodes idx hidx
        rw [hbang]
        cases hnd : c.table.nodes[idx] with
        | all rInv f =>
          by_cases hrInvLt : rInv < c.table.roles.size
          · simp only [hrInvLt, ↓reduceIte]
            by_cases hcond : (decide (c.index.inverse.getD rInv rInv < c.table.roles.size) &&
                (chainRoles c c.index).contains (c.index.inverse.getD rInv rInv)) = true
            · simp only [hcond, ↓reduceIte, Id.run_pure]
              have hrLt : c.index.inverse.getD rInv rInv < c.table.roles.size :=
                decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hcond).1
              rw [hgetN, hnd] at hok
              cases hck : c.table.concepts[idx]? with
              | none => rw [hck] at hok; exact absurd hok id
              | some cpt =>
                rw [hck] at hok
                obtain ⟨_, rr, cf, hrr, hcf, rfl⟩ := hok
                intro r u f' hmem
                rcases (mem_alter_push acc (c.index.inverse.getD rInv rInv) r (idx, f) (u, f')).mp hmem with h0 | ⟨rfl, heq'⟩
                · exact hacc r u f' h0
                · cases heq'
                  refine ⟨hrLt, hidx, fun x y hxy hyu => ?_⟩
                  have hinv := (holdsOriented_index_inverse c i hrInvLt x y).mp hxy
                  rw [c.role_eq_of_getElem? hrr] at hinv
                  rw [c.concept_eq_of_getElem? hck] at hyu
                  rw [c.concept_eq_of_getElem? hcf]
                  exact hyu x hinv
            · have hcf : (decide (c.index.inverse.getD rInv rInv < c.table.roles.size) &&
                  (chainRoles c c.index).contains (c.index.inverse.getD rInv rInv)) = false :=
                Bool.eq_false_iff.mpr hcond
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc
          · simp only [hrInvLt, ↓reduceIte, Id.run_pure]; exact hacc
        | _ => simp only [Id.run_pure]; exact hacc
    · intro invUniversals huniv
      apply id_bind_inv Pout (fun res => Nonempty (PathSpec res c i))
      · -- Loop 3: per-role automaton transitions, seeds, and conclusions
        apply forIn_range_inv (P := Pout)
        · exact ⟨fun s _ _ h => by
              by_cases hs : s < c.table.nodes.size <;>
                simp [Array.getD_eq_getD_getElem?, hs] at h,
            fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
        · intro r _ hrLt st hst
          by_cases hemp : ((existentials.getD r #[]).isEmpty && (invUniversals.getD r #[]).isEmpty) = true
          · simp only [hemp, ↓reduceIte, Id.run_pure]; exact hst
          · have hne : ((existentials.getD r #[]).isEmpty && (invUniversals.getD r #[]).isEmpty) = false :=
              Bool.eq_false_iff.mpr hemp
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            by_cases hq0Ge : auto.init.getD r 0 ≥ auto.numStates
            · simp only [hq0Ge, ↓reduceIte, Id.run_pure]; exact hst
            · simp only [hq0Ge, ↓reduceIte]
              have hq0Sound : ∀ x y, rel (auto.init.getD r 0) x y → holdsOriented i (c.role r) x y := by
                intro x y ⟨w, haw, hp⟩
                exact hsound i hm r hrLt w haw x y hp
              -- Sub-loop 3a: reverseStep from `auto.stepList`
              refine id_bind_inv Pout (stepInv Pout) ?_ ?_
              · apply forIn_array_inv (P := Pout) hst
                intro q _ s ⟨hsS, hrS, hcS⟩
                by_cases hcond : (decide (q < auto.numStates) && !s.2.contains q) = true
                · simp only [hcond, ↓reduceIte]
                  have hqLt : q < auto.numStates :=
                    decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hcond).1
                  refine id_bind_inv Pout1 (stepInv Pout) ?_ (fun o ho => by
                    simp only [Id.run_pure]; exact ho)
                  apply forIn_array_inv (P := Pout1) ⟨hsS, hrS, hcS⟩
                  intro aq' haq' o ⟨hsO, hrO, hcO⟩
                  simp only [Id.run_pure]
                  refine ⟨hsO, ?_, hcO⟩
                  intro a after before hmem x y z hxy hyz
                  rcases (mem_alter_push o.reverseStep (aq'.1, aq'.2) (a, after) q before).mp hmem with h0 | ⟨heq, rfl⟩
                  · exact hrO a after before h0 x y z hxy hyz
                  · cases heq
                    have hstep := (hcert.wf.listMemStep before hqLt aq'.1 aq'.2 haq').1
                    obtain ⟨w, haw, hp⟩ := hyz
                    exact ⟨aq'.1 :: w, .cons hstep haw, ⟨y, hxy, hp⟩⟩
                · have hcf : (decide (q < auto.numStates) && !s.2.contains q) = false :=
                    Bool.eq_false_iff.mpr hcond
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                  exact ⟨hsS, hrS, hcS⟩
              · intro s1 hs1
                let accStates := (autoReachableStates auto (auto.init.getD r 0)).filter
                  fun q => auto.nullable.getD q false
                have haccNull : ∀ q ∈ accStates.toList, auto.nullable.getD q false = true := by
                  intro q hq
                  rw [Array.toList_filter, List.mem_filter] at hq
                  exact hq.2
                -- Sub-loop 3b: existential seeds & conclusions
                refine id_bind_inv (fun p : PathConsequences × Std.HashSet Nat => Pout1 p.1) (stepInv Pout) ?_ ?_
                · apply forIn_array_inv (P := fun p : PathConsequences × Std.HashSet Nat => Pout1 p.1)
                    (init := (s1.1, {})) hs1
                  intro fl hfl ⟨o, seenF⟩ ⟨hsO, hrO, hcO⟩
                  obtain ⟨_, hfLt, hflS⟩ := hex r fl.1 fl.2 hfl
                  have hseedLoop : ∀ o0, Pout1 o0 →
                      Pout1 (ForIn.forIn (m := Id) accStates o0 fun q o1 =>
                        pure (ForInStep.yield { o1 with seeds := o1.seeds.modify fl.1 (·.push (q, fl.1)) })).run := by
                    intro o0 ho0
                    apply forIn_array_inv (P := Pout1) ho0
                    intro q hq o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨?_, hr1', hc1'⟩
                    intro seed q' query hmem x hx
                    rcases (mem_getD_modify_push o1.seeds fl.1 seed (q, fl.1) (q', query)).mp hmem with h0 | ⟨rfl, heq, _⟩
                    · exact hs1' seed q' query h0 x hx
                    · cases heq
                      exact ⟨x, ⟨[], .nil (haccNull q hq), rfl⟩, by simp [qPred, hfLt, hx]⟩
                  by_cases hnf : (!seenF.contains fl.1) = true
                  · simp only [hnf, ↓reduceIte]
                    refine id_bind_inv Pout1 (stepInv (fun p : PathConsequences × Std.HashSet Nat => Pout1 p.1))
                      (hseedLoop o ⟨hsO, hrO, hcO⟩) ?_
                    intro o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨hs1', hr1', ?_⟩
                    intro q query lbl hmem x y hxy hy
                    rcases (mem_alter_push o1.conclusions (auto.init.getD r 0, fl.1) (q, query) fl.2 lbl).mp hmem with h0 | ⟨heq, rfl⟩
                    · exact hc1' q query lbl h0 x y hxy hy
                    · cases heq
                      simp only [qPred, hfLt, ↓reduceIte] at hy
                      exact hflS x y (hq0Sound x y hxy) hy
                  · have hnff : (!seenF.contains fl.1) = false := Bool.eq_false_iff.mpr hnf
                    simp only [hnff, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
                    refine ⟨hsO, hrO, ?_⟩
                    intro q query lbl hmem x y hxy hy
                    rcases (mem_alter_push o.conclusions (auto.init.getD r 0, fl.1) (q, query) fl.2 lbl).mp hmem with h0 | ⟨heq, rfl⟩
                    · exact hcO q query lbl h0 x y hxy hy
                    · cases heq
                      simp only [qPred, hfLt, ↓reduceIte] at hy
                      exact hflS x y (hq0Sound x y hxy) hy
                · intro ⟨o2, _⟩ ho2
                  -- Sub-loop 3c: inverse universal seeds & conclusions
                  refine id_bind_inv Pout1 (stepInv Pout) ?_ (fun o3 ho3 => by
                    simp only [Id.run_pure]; exact ho3)
                  apply forIn_array_inv (P := Pout1) ho2
                  intro uf huf o ⟨hsO, hrO, hcO⟩
                  obtain ⟨_, huLt, hufS⟩ := huniv r uf.1 uf.2 huf
                  have hnge : ¬ (c.table.nodes.size + uf.1 < c.table.nodes.size) := by omega
                  refine id_bind_inv Pout1 (stepInv Pout1) ?_ ?_
                  · apply forIn_array_inv (P := Pout1) ⟨hsO, hrO, hcO⟩
                    intro q hq o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨?_, hr1', hc1'⟩
                    intro seed q' query hmem x hx
                    rcases (mem_getD_modify_push o1.seeds uf.1 seed (q, c.table.nodes.size + uf.1) (q', query)).mp hmem with h0 | ⟨rfl, heq, _⟩
                    · exact hs1' seed q' query h0 x hx
                    · cases heq
                      refine ⟨x, ⟨[], .nil (haccNull q hq), rfl⟩, ?_⟩
                      simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left]; exact hx
                  · intro o1 ⟨hs1', hr1', hc1'⟩
                    simp only [Id.run_pure]
                    refine ⟨hs1', hr1', ?_⟩
                    intro q query lbl hmem x y hxy hy
                    rcases (mem_alter_push o1.conclusions (auto.init.getD r 0, c.table.nodes.size + uf.1) (q, query) uf.2 lbl).mp hmem with h0 | ⟨heq, rfl⟩
                    · exact hc1' q query lbl h0 x y hxy hy
                    · cases heq
                      simp only [qPred, t, hnge, ↓reduceIte, Nat.add_sub_cancel_left] at hy
                      exact hufS x y (hq0Sound x y hxy) hy
      · intro ⟨outFinal, _⟩ ⟨hseeds, hrev, hconcl⟩
        split
        · simp only [Id.run_pure]
          exact ⟨{
            rel := rel
            queryPred := qPred
            seeds_sound := fun _ _ _ h => by simp at h
            reverseStep_sound := hrev
            conclusions_sound := hconcl
          }⟩
        · simp only [Id.run_pure]
          exact ⟨{
            rel := rel
            queryPred := qPred
            seeds_sound := hseeds
            reverseStep_sound := hrev
            conclusions_sound := hconcl
          }⟩

theorem pathConsequences_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) :
    Nonempty (PathSpec (PathConsequences.build c c.index) c i) := by
  unfold PathConsequences.build
  by_cases hempty : p.chains.isEmpty = true
  · simp only [hempty, ↓reduceIte]
    exact ⟨{
      rel := fun _ _ _ => False
      queryPred := fun _ _ => False
      seeds_sound := fun _ _ _ h => by simp at h
      reverseStep_sound := fun _ _ _ h => by simp at h
      conclusions_sound := fun _ _ _ h => by simp at h
    }⟩
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    cases hauto : buildCertifiedRoleAuto c c.index with
    | none => exact pathConsequences_buildFromChains_sound c i hm
    | some auto =>
      obtain ⟨hcert, hsound⟩ := buildCertifiedRoleAuto_sound c hauto
      exact pathConsequences_buildFromAuto_sound c i hm hcert hsound

