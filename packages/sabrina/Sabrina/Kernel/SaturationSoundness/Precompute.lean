import Sabrina.Kernel.SaturationSoundness.Helpers

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

/-! ### 3. Soundness of precomputed tables (`DisjunctionIndex`, `witnessed`, `booleanAntecedents`,
    `Relevance`, `dataImplies`, `SatConfig`) -/

variable {p : Problem}

theorem disjunctIds_holds_iff (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (x : i.Object) (fuel id : Nat) :
    (∃ a ∈ (disjunctIds c.table fuel id).toList, holds i x (c.concept a)) ↔
      holds i x (c.concept id) := by
  induction fuel generalizing id with
  | zero => simp [disjunctIds]
  | succ fuel ih =>
    unfold disjunctIds
    cases hn : c.table.nodes[id]? with
    | none => simp
    | some nd =>
      cases nd with
      | disj l r =>
        rw [c.concept_of_node_disj hn]
        simp only [Array.toList_append, List.mem_append, holds]
        constructor
        · rintro ⟨a, ha | ha, hhold⟩
          · exact .inl ((ih l).mp ⟨a, ha, hhold⟩)
          · exact .inr ((ih r).mp ⟨a, ha, hhold⟩)
        · rintro (hl | hr)
          · obtain ⟨a, ha, hh⟩ := (ih l).mpr hl
            exact ⟨a, .inl ha, hh⟩
          · obtain ⟨a, ha, hh⟩ := (ih r).mpr hr
            exact ⟨a, .inr ha, hh⟩
      | _ => simp

/-- Soundness of `DisjunctionIndex.build`: `complement` yields the exact dual, and every
    clause's `alternatives` array is a sound disjunction covering the clause. -/
theorem disjunctionIndex_complement_sound (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) {a k : Nat}
    (h : (DisjunctionIndex.build c.table).complement.getD a none = some k) :
    ∀ x, holds i x (c.concept k) ↔ ¬ holds i x (c.concept a) := by
  have hcomp : (DisjunctionIndex.build c.table).complement =
      c.table.concepts.map fun cpt => c.table.lookup cpt.dual := by
    unfold DisjunctionIndex.build; rfl
  rw [hcomp] at h
  by_cases ha : a < c.table.concepts.size
  · have hlt : a < (c.table.concepts.map fun cpt => c.table.lookup cpt.dual).size := by simpa using ha
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt,
      Option.getD_some, Array.getElem_map] at h
    have hk := Table.lookup_spec h
    have hca : c.concept a = c.table.concepts[a] := c.concept_eq_of_getElem? (Array.getElem?_eq_getElem ha)
    intro x
    rw [c.concept_eq_of_getElem? hk, ← hca]
    exact holds_dual i x (c.concept a)
  · have hge : (c.table.concepts.map fun cpt => c.table.lookup cpt.dual).size ≤ a := by
      simp; omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge, Option.getD_none] at h
    cases h

theorem disjunctionIndex_alternatives_sound (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) {d : Nat}
    (hd : ∃ l r, c.table.nodes[d]? = some (.disj l r)) :
    ∀ x, holds i x (c.concept d) →
      ∃ a ∈ ((DisjunctionIndex.build c.table).alternatives.getD d #[]).toList,
        holds i x (c.concept a) := by
  intro x hx
  have hdlt : d < c.table.nodes.size := by
    obtain ⟨l, r, h⟩ := hd; exact Table.lt_of_getElem? h
  obtain ⟨a, ha, hh⟩ := (disjunctIds_holds_iff c i x c.table.nodes.size d).mpr hx
  refine ⟨a, ?_, hh⟩
  unfold DisjunctionIndex.build
  dsimp only
  rw [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range']
  have hmemRange : d ∈ List.range' [:c.table.nodes.size].start [:c.table.nodes.size].size [:c.table.nodes.size].step := by
    rw [List.mem_range']; refine ⟨d, ?_, by simp⟩
    simp only [Std.Legacy.Range.size]; omega
  have hnd : (List.range' [:c.table.nodes.size].start [:c.table.nodes.size].size [:c.table.nodes.size].step).Nodup :=
    List.nodup_range'
  let P (rem : List Nat) (st : Array (Array Nat) × Array (Array Nat)) : Prop :=
    st.1.size = c.table.nodes.size ∧ rem.Nodup ∧ (d ∈ rem ∨ a ∈ (st.1.getD d #[]).toList)
  let Q (st : Array (Array Nat) × Array (Array Nat)) : Prop :=
    a ∈ (st.1.getD d #[]).toList
  change Q _
  apply forIn_list_visit (P := P) (Q := Q)
  · exact ⟨by simp, hnd, .inl hmemRange⟩
  · intro st ⟨_, _, hmem⟩
    rcases hmem with h1 | h2
    · simp at h1
    · exact h2
  · intro k rest st ⟨hsz, hnd', hmem⟩
    obtain ⟨hknot, hrestnd⟩ := List.nodup_cons.mp hnd'
    by_cases hdk : d = k
    · subst hdk
      obtain ⟨l, r, hndd⟩ := hd
      have hgetD : c.table.nodes.getD d .top = .disj l r := by
        simp [Array.getD_eq_getD_getElem?, hndd]
      simp only [hgetD, Id.run_bind, Id.run_pure]
      refine ⟨by simp [hsz], hrestnd, Or.inr ?_⟩
      have hdlt' : d < st.1.size := hsz ▸ hdlt
      simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
        hdlt', ↓reduceIte, Option.getD_some]
      let Pi (rem' : List Nat) (s : Array (Array Nat) × Std.HashSet Nat × Array Nat) : Prop :=
        (∀ y, y ∈ s.2.1 → y ∈ s.2.2.toList) ∧ (a ∈ s.2.2.toList ∨ a ∈ rem')
      let Qi (s : Array (Array Nat) × Std.HashSet Nat × Array Nat) : Prop :=
        a ∈ s.2.2.toList
      change Qi _
      apply forIn_array_visit (P := Pi) (Q := Qi)
      · exact ⟨fun _ hy => by simp at hy, .inr ha⟩
      · intro s ⟨_, ha'⟩
        rcases ha' with h1 | h2
        · exact h1
        · simp at h2
      · intro elem tl s ⟨hsu, ha'⟩
        by_cases hc : s.2.1.contains elem = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          refine ⟨hsu, ?_⟩
          rcases ha' with h1 | h2
          · exact .inl h1
          · rcases List.mem_cons.mp h2 with heq | htl
            · subst heq; exact .inl (hsu _ (Std.HashSet.contains_iff_mem.mp hc))
            · exact .inr htl
        · have hcf : s.2.1.contains elem = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.not_false, ↓reduceIte]
          cases (Array.map (fun c_1 => c.table.lookup c_1.dual) c.table.concepts)[elem]?.getD none <;>
          · simp only [Id.run_pure]
            refine ⟨?_, ?_⟩
            · intro y hy
              rcases Std.HashSet.mem_insert.mp hy with hy1 | hy2
              · rw [← beq_iff_eq.mp hy1]; simp [Array.toList_push]
              · simp [Array.toList_push, hsu y hy2]
            · rcases ha' with h1 | h2
              · exact .inl (by simp [Array.toList_push, h1])
              · rcases List.mem_cons.mp h2 with heq | htl
                · subst heq; exact .inl (by simp [Array.toList_push])
                · exact .inr htl
    · have hmem' : d ∈ rest ∨ a ∈ (st.1.getD d #[]).toList := by
        rcases hmem with hm | halr
        · rcases List.mem_cons.mp hm with rfl | hrest
          · exact absurd rfl hdk
          · exact .inl hrest
        · exact .inr halr
      have hne : k ≠ d := fun heq => hdk heq.symm
      cases hndk : c.table.nodes.getD k .top <;> simp only [Id.run_bind, Id.run_pure]
      all_goals
        first
        | exact ⟨hsz, hrestnd, hmem'⟩
        | (refine ⟨by simp [hsz], hrestnd, ?_⟩
           rcases hmem' with h1 | h2
           · exact .inl h1
           · exact .inr (by simpa [Array.set!, Array.getD_eq_getD_getElem?, hne] using h2))

theorem propagateUnit_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (x : i.Object) (lab : Std.HashSet Nat) (d : Nat)
    (hlab : ∀ j ∈ lab, holds i x (c.concept j))
    (hd : ∃ l r, c.table.nodes[d]? = some (.disj l r))
    (hhold : holds i x (c.concept d)) :
    match propagateUnit (DisjunctionIndex.build c.table) lab d with
    | some (some a) => holds i x (c.concept a)
    | some none => False
    | none => True := by
  obtain ⟨w, hwMem, hwHold⟩ := disjunctionIndex_alternatives_sound c i hd x hhold
  unfold propagateUnit
  dsimp only
  let R (res : Option (Option Nat)) : Prop :=
    match res with
    | some (some a) => holds i x (c.concept a)
    | some none => False
    | none => True
  let Q (s : Option (Option (Option Nat)) × Option Nat) : Prop :=
    R (match s.1 with | some r => r | none => some s.2)
  let P (rem : List Nat) (s : Option (Option (Option Nat)) × Option Nat) : Prop :=
    s.1 = none ∧ (w ∈ rem ∨ s.2 = some w)
  change R _
  apply id_bind_inv Q R
  · apply forIn_array_visit (P := P) (Q := Q)
    · exact ⟨rfl, .inl hwMem⟩
    · intro ⟨early, rem⟩ ⟨he, hmem⟩
      subst he
      rcases hmem with h1 | h2
      · simp at h1
      · subst h2
        simpa [Q, R] using hwHold
    · intro a rest ⟨early, rem⟩ ⟨he, hmem⟩
      subst he
      by_cases h1 : lab.contains a = true
      · simp only [h1, ↓reduceIte, Id.run_pure, Q, R]
      · have h1f : lab.contains a = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : ((DisjunctionIndex.build c.table).complement.getD a none).any lab.contains = true
        · simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          refine ⟨rfl, ?_⟩
          rcases hmem with hm | hr
          · rcases List.mem_cons.mp hm with rfl | hrest
            · exfalso
              cases hcomp : (DisjunctionIndex.build c.table).complement.getD w none with
              | none => simp [hcomp] at h2
              | some k =>
                rw [hcomp] at h2
                simp only [Option.any_some] at h2
                have hkh := hlab k (Std.HashSet.contains_iff_mem.mp h2)
                exact (disjunctionIndex_complement_sound c i hcomp x).mp hkh hwHold
            · exact .inl hrest
          · exact .inr hr
        · have h2f : ((DisjunctionIndex.build c.table).complement.getD a none).any lab.contains = false :=
            Bool.eq_false_iff.mpr h2
          by_cases h3 : rem.isSome = true
          · simp only [h1f, h2f, h3, Bool.false_eq_true, ↓reduceIte, Id.run_pure, Q, R]
          · have h3f : rem.isSome = false := Bool.eq_false_iff.mpr h3
            simp only [h1f, h2f, h3f, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
            refine ⟨rfl, ?_⟩
            rcases hmem with hm | hr
            · rcases List.mem_cons.mp hm with rfl | hrest
              · exact .inr rfl
              · exact .inl hrest
            · dsimp only at hr; rw [hr] at h3f; cases h3f
  · intro ⟨early, rem⟩ hq
    cases early with
    | some r => simpa [Q, Id.run_pure] using hq
    | none => simpa [Q, Id.run_pure] using hq

theorem witnessedRestrictions_sound (c : CoreTBox p) (disj : DisjunctionIndex)
    {dm : DatatypeMap} (i : Interpretation dm)
    {r f k : Nat} (hk : k ∈ (((witnessedRestrictions c disj).getD f {}).getD r #[]).toList) :
    ∀ x, (∃ y, holdsOriented i (c.role r) x y ∧ holds i y (c.concept f)) →
      holds i x (c.concept k) := by
  have hmem : ∀ r f k, k ∈ (((witnessedRestrictions c disj).getD f {}).getD r #[]).toList →
      c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f) := by
    unfold witnessedRestrictions
    dsimp only [Id.run]
    let P (s : Std.HashSet Nat × Array (Std.HashMap Nat (Array Nat))) : Prop :=
      ∀ r f k, k ∈ ((s.2.getD f {}).getD r #[]).toList →
        c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f)
    have hstepOne : ∀ (idx : Nat) (s : Std.HashSet Nat × Array (Std.HashMap Nat (Array Nat))),
        P s →
        ∀ r f k, k ∈ (((match c.table.nodes.getD idx .top with
          | .some r' f' | .min 1 r' f' =>
            s.2.modify f' (·.alter r' (fun ids => some ((ids.getD #[]).push idx)))
          | _ => s.2).getD f {}).getD r #[]).toList →
          c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f) := by
      intro idx s hs
      by_cases hlt : idx < c.table.nodes.size
      · have hget : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hlt
        have hgetD : c.table.nodes.getD idx .top = c.table.nodes[idx] := by
          simp [Array.getD_eq_getD_getElem?, hget]
        cases hnd : c.table.nodes.getD idx .top with
        | some r' f' =>
          intro r f k hk'
          rcases (mem_getD_modify_alter_push s.2 f' f r' r idx k).mp hk' with h1 | ⟨rfl, rfl, rfl, _⟩
          · exact hs r f k h1
          · exact .inl (hget.trans (congrArg some (hgetD.symm.trans hnd)))
        | min n r' f' =>
          cases n with
          | zero => exact hs
          | succ n' =>
            cases n' with
            | zero =>
              intro r f k hk'
              rcases (mem_getD_modify_alter_push s.2 f' f r' r idx k).mp hk' with h1 | ⟨rfl, rfl, rfl, _⟩
              · exact hs r f k h1
              · exact .inr (hget.trans (congrArg some (hgetD.symm.trans hnd)))
            | succ _ => exact hs
        | _ => exact hs
      · have hgetD : c.table.nodes.getD idx .top = .top := by
          simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hlt]
        rw [hgetD]; exact hs
    apply id_bind_inv P (fun (m : Array (Std.HashMap Nat (Array Nat))) =>
      ∀ r f k, k ∈ ((m.getD f {}).getD r #[]).toList →
        c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f))
    · apply forIn_array_inv (P := P)
      · intro r f k h
        by_cases hf : f < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, hf] at h
      · intro entry _ s hs
        by_cases hseen : s.1.contains entry.1 = true
        · simp only [hseen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hs
        · have hf : s.1.contains entry.1 = false := Bool.eq_false_iff.mpr hseen
          simp only [hf, Bool.not_false, ↓reduceIte]
          have h1 := hstepOne entry.1 s hs
          cases hnd : c.table.nodes.getD entry.1 .top with
          | some r' f' =>
            simp only [Id.run_pure]; rw [hnd] at h1; exact h1
          | min n r' f' =>
            cases n with
            | zero => simp only [Id.run_pure]; exact hs
            | succ n' =>
              cases n' with
              | zero => simp only [Id.run_pure]; rw [hnd] at h1; exact h1
              | succ _ => simp only [Id.run_pure]; exact hs
          | _ => simp only [Id.run_pure]; exact hs
    · intro s1 hs1
      apply id_bind_inv P (fun (m : Array (Std.HashMap Nat (Array Nat))) =>
        ∀ r f k, k ∈ ((m.getD f {}).getD r #[]).toList →
          c.table.nodes[k]? = some (.some r f) ∨ c.table.nodes[k]? = some (.min 1 r f))
      · apply forIn_range_inv (P := P) hs1
        intro idx _ _ s hs
        by_cases hcond : (!(disj.refutes.getD idx #[]).isEmpty && !s.1.contains idx) = true
        · simp only [hcond, ↓reduceIte]
          have h1 := hstepOne idx s hs
          cases hnd : c.table.nodes.getD idx .top with
          | some r' f' =>
            simp only [Id.run_pure]; rw [hnd] at h1; exact h1
          | min n r' f' =>
            cases n with
            | zero => simp only [Id.run_pure]; exact hs
            | succ n' =>
              cases n' with
              | zero => simp only [Id.run_pure]; rw [hnd] at h1; exact h1
              | succ _ => simp only [Id.run_pure]; exact hs
          | _ => simp only [Id.run_pure]; exact hs
        · have hf : (!(disj.refutes.getD idx #[]).isEmpty && !s.1.contains idx) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hs
      · intro s2 hs2; simp only [Id.run_pure]; exact hs2
  intro x ⟨y, hxy, hyf⟩
  rcases hmem r f k hk with hs | hm
  · rw [c.concept_of_node_some hs]
    exact ⟨y, hxy, hyf⟩
  · rw [c.concept_of_node_min hm]
    exact ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hxy, hyf⟩⟩

theorem booleanAntecedents_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {k : Nat} {other : Option Nat} {j : Nat}
    (h : (other, j) ∈ ((booleanAntecedents c).getD k #[]).toList) :
    other = none ∧ ∀ x, holds i x (c.concept k) → holds i x (c.concept j) := by
  have hwalk : ∀ (fuel : Nat) (pend : List Nat) (seen : Std.HashSet Nat)
      (trig : Array (Array (Option Nat × Nat))),
      (∀ a o b, (o, b) ∈ (trig.getD a #[]).toList →
        o = none ∧ ∀ x, holds i x (c.concept a) → holds i x (c.concept b)) →
      ∀ a o b, (o, b) ∈ ((collectDisjAntecedents c.table fuel pend seen trig).getD a #[]).toList →
        o = none ∧ ∀ x, holds i x (c.concept a) → holds i x (c.concept b) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ htrig; exact htrig
    | succ fuel ih =>
      intro pend seen trig htrig
      cases pend with
      | nil => exact htrig
      | cons idx rest =>
        unfold collectDisjAntecedents
        split
        · exact ih rest seen trig htrig
        · by_cases hlt : idx < c.table.nodes.size
          · have hget : c.table.nodes[idx]? = some c.table.nodes[idx] := Array.getElem?_eq_getElem hlt
            have hgetD : c.table.nodes.getD idx .top = c.table.nodes[idx] := by
              simp [Array.getD_eq_getD_getElem?, hget]
            cases hnd : c.table.nodes.getD idx .top with
            | conj l r => exact ih (l :: r :: rest) (seen.insert idx) trig htrig
            | disj l r =>
              have hdisj : c.table.nodes[idx]? = some (.disj l r) :=
                hget.trans (congrArg some (hgetD.symm.trans hnd))
              apply ih (l :: r :: rest) (seen.insert idx) _
              intro a o b hab
              rcases (mem_getD_modify_push _ r a (none, idx) (o, b)).mp hab with h1 | ⟨rfl, heq, _⟩
              · rcases (mem_getD_modify_push trig l a (none, idx) (o, b)).mp h1 with h2 | ⟨rfl, heq, _⟩
                · exact htrig a o b h2
                · cases heq
                  exact ⟨rfl, fun x hx => by rw [c.concept_of_node_disj hdisj]; exact .inl hx⟩
              · cases heq
                exact ⟨rfl, fun x hx => by rw [c.concept_of_node_disj hdisj]; exact .inr hx⟩
            | some _ f => exact ih (f :: rest) (seen.insert idx) trig htrig
            | min n _ f =>
              cases n with
              | zero => exact ih rest (seen.insert idx) trig htrig
              | succ m =>
                cases m with
                | zero => exact ih (f :: rest) (seen.insert idx) trig htrig
                | succ _ => exact ih rest (seen.insert idx) trig htrig
            | _ => exact ih rest (seen.insert idx) trig htrig
          · have hgetD : c.table.nodes.getD idx .top = .top := by
              simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hlt]
            rw [hgetD]
            exact ih rest (seen.insert idx) trig htrig
  have hinit : ∀ a o b, (o, b) ∈ ((Array.replicate c.table.nodes.size (#[] : Array (Option Nat × Nat))).getD a #[]).toList →
      o = none ∧ ∀ x, holds i x (c.concept a) → holds i x (c.concept b) := by
    intro a o b hab
    by_cases ha : a < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, ha] at hab
  exact hwalk _ _ _ _ hinit k other j h

theorem relevance_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) :
    let rel := Relevance.build c c.index
    (∀ a b k, (b, k) ∈ (rel.binary.getD a #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) ∧
    (∀ a b k, k ∈ (rel.pair.getD (a, b) #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) ∧
    (∀ sub sup, sup ∈ (rel.conjTold.getD sub #[]).toList →
      ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup)) := by
  have hconj : ∀ (fuel : Nat) (pend : List Nat) (seen : Std.HashSet Nat)
      (bin : Array (Array (Nat × Nat))) (pr : Std.HashMap (Nat × Nat) (Array Nat)),
      (∀ a b k, (b, k) ∈ (bin.getD a #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) →
      (∀ a b k, k ∈ (pr.getD (a, b) #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) →
      let res := collectConjSubterms c.table fuel pend seen bin pr
      (∀ a b k, (b, k) ∈ (res.2.1.getD a #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) ∧
      (∀ a b k, k ∈ (res.2.2.getD (a, b) #[]).toList →
        ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hb hp; exact ⟨hb, hp⟩
    | succ fuel ih =>
      intro pend seen bin pr hb hp
      cases pend with
      | nil => exact ⟨hb, hp⟩
      | cons k rest =>
        unfold collectConjSubterms
        split
        · exact ih rest seen bin pr hb hp
        · by_cases hlt : k < c.table.nodes.size
          · have hget : c.table.nodes[k]? = some c.table.nodes[k] := Array.getElem?_eq_getElem hlt
            have hgetD : c.table.nodes.getD k .top = c.table.nodes[k] := by
              simp [Array.getD_eq_getD_getElem?, hget]
            cases hnd : c.table.nodes.getD k .top with
            | conj l r =>
              have hck : c.table.nodes[k]? = some (.conj l r) :=
                hget.trans (congrArg some (hgetD.symm.trans hnd))
              have hconc := c.concept_of_node_conj hck
              apply ih (l :: r :: rest) (seen.insert k)
              · intro a b m hm'
                have hb1 : ∀ a b m, (b, m) ∈ ((bin.modify l (·.push (r, k))).getD a #[]).toList →
                    ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept m) := by
                  intro a b m h1
                  rcases (mem_getD_modify_push bin l a (r, k) (b, m)).mp h1 with h0 | ⟨rfl, heq, _⟩
                  · exact hb a b m h0
                  · cases heq; intro x hl hr; rw [hconc]; exact ⟨hl, hr⟩
                by_cases hne : (l != r) = true
                · rw [ite_eq_left hne] at hm'
                  rcases (mem_getD_modify_push _ r a (l, k) (b, m)).mp hm' with h1 | ⟨rfl, heq, _⟩
                  · exact hb1 a b m h1
                  · cases heq; intro x hr hl; rw [hconc]; exact ⟨hl, hr⟩
                · rw [ite_eq_right hne] at hm'
                  exact hb1 a b m hm'
              · intro a b m hm'
                have hp1 : ∀ a b m, m ∈ ((pr.alter (l, r) (fun js => some ((js.getD #[]).push k))).getD (a, b) #[]).toList →
                    ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept m) := by
                  intro a b m h1
                  rcases (mem_alter_push pr (l, r) (a, b) k m).mp h1 with h0 | ⟨heq, rfl⟩
                  · exact hp a b m h0
                  · cases heq; intro x hl hr; rw [hconc]; exact ⟨hl, hr⟩
                by_cases hne : (l != r) = true
                · rw [ite_eq_left hne] at hm'
                  rcases (mem_alter_push _ (r, l) (a, b) k m).mp hm' with h1 | ⟨heq, rfl⟩
                  · exact hp1 a b m h1
                  · cases heq; intro x hr hl; rw [hconc]; exact ⟨hl, hr⟩
                · rw [ite_eq_right hne] at hm'
                  exact hp1 a b m hm'
            | disj l r => exact ih (l :: r :: rest) (seen.insert k) bin pr hb hp
            | some _ f => exact ih (f :: rest) (seen.insert k) bin pr hb hp
            | min n _ f =>
              cases n with
              | zero => exact ih rest (seen.insert k) bin pr hb hp
              | succ m =>
                cases m with
                | zero => exact ih (f :: rest) (seen.insert k) bin pr hb hp
                | succ _ => exact ih rest (seen.insert k) bin pr hb hp
            | _ => exact ih rest (seen.insert k) bin pr hb hp
          · have hgetD : c.table.nodes.getD k .top = .top := by
              simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hlt]
            rw [hgetD]
            exact ih rest (seen.insert k) bin pr hb hp
  have hinitBin : ∀ a b k, (b, k) ∈ ((Array.replicate c.table.nodes.size (#[] : Array (Nat × Nat))).getD a #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k) := by
    intro a b k h
    by_cases ha : a < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, ha] at h
  have hinitPair : ∀ a b k, k ∈ (({} : Std.HashMap (Nat × Nat) (Array Nat)).getD (a, b) #[]).toList →
      ∀ x, holds i x (c.concept a) → holds i x (c.concept b) → holds i x (c.concept k) := by
    intro a b k h; simp at h
  have hbp := hconj ((c.tbox.toList.map Prod.fst).length + 2 * c.table.nodes.size + 1)
    (c.tbox.toList.map Prod.fst) {} (Array.replicate c.table.nodes.size #[]) {} hinitBin hinitPair
  have hct : ∀ sub sup, sup ∈ ((Relevance.build c c.index).conjTold.getD sub #[]).toList →
      ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup) := by
    unfold Relevance.build
    dsimp only
    let P (m : Array (Array Nat)) : Prop :=
      ∀ sub sup, sup ∈ (m.getD sub #[]).toList → ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup)
    apply foldl_array_inv (P := P)
    · intro sub sup h
      by_cases hsub : sub < c.table.nodes.size <;> simp [Array.getD_eq_getD_getElem?, hsub] at h
    · intro m hmap e he
      split
      · intro sub sup h
        rcases (mem_getD_modify_push m e.1 sub e.2 sup).mp h with h1 | ⟨rfl, rfl, _⟩
        · exact hmap sub sup h1
        · exact (c.tbox_iff i).mpr hm.tbox e he
      · exact hmap
  exact ⟨hbp.1, hbp.2, hct⟩

theorem relevance_fire_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) (lab : Std.HashSet Nat) (labels : Array Nat) (v id : Nat)
    (adds : WorkQueue) (x : i.Object)
    (hlab : ∀ j ∈ lab, holds i x (c.concept j))
    (hlist : ∀ j ∈ labels.toList, holds i x (c.concept j))
    (hid : holds i x (c.concept id))
    (hadds : adds.nodes.size = adds.labels.size ∧
      ∀ k, k < adds.nodes.size → adds.nodes[k]! = v → holds i x (c.concept adds.labels[k]!)) :
    let res := (Relevance.build c c.index).fire lab labels v id adds
    res.nodes.size = res.labels.size ∧
    ∀ k, k < res.nodes.size → res.nodes[k]! = v → holds i x (c.concept res.labels[k]!) := by
  obtain ⟨hbin, hpair, hct⟩ := relevance_sound c i hm
  unfold Relevance.fire
  let P (acc : WorkQueue) : Prop :=
    acc.nodes.size = acc.labels.size ∧
    ∀ k, k < acc.nodes.size → acc.nodes[k]! = v → holds i x (c.concept acc.labels[k]!)
  have htail : ∀ acc, P acc → P (ForIn.forIn (m := Id) ((Relevance.build c c.index).conjTold.getD id #[])
      acc fun j __s =>
        if (!lab.contains j) = true then pure (ForInStep.yield (__s.push v j))
        else pure (ForInStep.yield __s)).run := by
    intro acc hacc
    apply forIn_array_inv (P := P) hacc
    intro j hj b hb
    split
    · simp only [Id.run_pure]
      exact workQueue_push_sound (P := fun u l => u = v → holds i x (c.concept l)) hb.1 hb.2
        (fun _ => hct id j hj x hid)
    · simp only [Id.run_pure]; exact hb
  change P _
  dsimp only
  split
  · rw [Id.run_bind, Id.run_bind, Id.run_pure]
    apply htail
    apply forIn_array_inv (P := P) hadds
    intro ok hok acc hacc
    by_cases hcont : (lab.contains ok.1 && !lab.contains ok.2) = true
    · simp only [hcont, ↓reduceIte, Id.run_pure]
      have h1 : lab.contains ok.1 = true := (Bool.and_eq_true_iff.mp hcont).1
      exact workQueue_push_sound (P := fun u l => u = v → holds i x (c.concept l)) hacc.1 hacc.2
        (fun _ => hbin id ok.1 ok.2 hok x hid (hlab ok.1 (Std.HashSet.contains_iff_mem.mp h1)))
    · have hcf : (lab.contains ok.1 && !lab.contains ok.2) = false := Bool.eq_false_iff.mpr hcont
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      exact hacc
  · rw [Id.run_bind, Id.run_bind, Id.run_pure]
    apply htail
    apply forIn_array_inv (P := P) hadds
    intro o ho acc hacc
    rw [Id.run_bind, Id.run_pure]
    apply forIn_array_inv (P := P) hacc
    intro k hk acc' hacc'
    split
    · simp only [Id.run_pure]
      exact workQueue_push_sound (P := fun u l => u = v → holds i x (c.concept l)) hacc'.1 hacc'.2
        (fun _ => hpair id o k hk x hid (hlist o ho))
    · simp only [Id.run_pure]; exact hacc'

theorem subDataStar_sound {dm : DatatypeMap} (i : Interpretation dm) (hm : p.Models i)
    {q dp : IRI} (h : dp ∈ dataSupers p q) :
    ∀ x y, i.dataProperties q x y → i.dataProperties dp x y := by
  unfold dataSupers SROIQD.Termination.subDataStar at h
  have hstep : ∀ cur : List IRI,
      (∀ d ∈ cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y) →
      ∀ d ∈ SROIQD.Termination.subDataStep p.subData cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y := by
    intro cur hcur d hd x y hq
    rcases List.mem_append.mp (List.mem_eraseDups.mp hd) with h1 | h2
    · exact hcur d h1 x y hq
    · obtain ⟨⟨a, b⟩, hab, hif⟩ := List.mem_filterMap.mp h2
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hif
      obtain ⟨hca, rfl⟩ := hif
      exact hm.subData (a, b) hab x y (hcur a (List.contains_iff_mem.mp hca) x y hq)
  have hloop : ∀ (n : Nat) (cur : List IRI),
      (∀ d ∈ cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y) →
      ∀ d ∈ SROIQD.Termination.subDataLoop p.subData n cur, ∀ x y, i.dataProperties q x y → i.dataProperties d x y := by
    intro n
    induction n with
    | zero => intro cur hcur; exact hcur
    | succ n ih =>
      intro cur hcur
      unfold SROIQD.Termination.subDataLoop
      by_cases hall : (SROIQD.Termination.subDataStep p.subData cur).all (cur.contains ·) = true
      · rw [ite_eq_left hall]; exact hcur
      · rw [ite_eq_right hall]; exact ih _ (hstep cur hcur)
  exact hloop _ [q] (fun d hd x y hq => by simp at hd; rw [hd]; exact hq) dp h

theorem atLeast_mono {α : Type} {m n : Nat} {P Q : α → Prop}
    (hle : m ≤ n) (himp : ∀ y, P y → Q y) (h : AtLeast n P) : AtLeast m Q := by
  obtain ⟨xs, hlen, hnd, hall⟩ := h
  refine ⟨xs.take m, List.length_take_of_le (by omega), (List.take_sublist m xs).nodup hnd, ?_⟩
  intro y hy
  exact himp y (hall y (List.mem_of_mem_take hy))

theorem buildDataSupersMap_sound (p : Problem) (q : IRI) :
    ∀ dp ∈ (buildDataSupersMap p)[q]?.getD [q], dp ∈ dataSupers p q := by
  have hinv : ∀ (xs : List (IRI × IRI)) (m : Std.HashMap IRI (List IRI)),
      (∀ k v, m[k]? = some v → v = dataSupers p k) →
      ∀ k v, (xs.foldl (fun acc ab => if acc.contains ab.1 then acc else acc.insert ab.1 (dataSupers p ab.1)) m)[k]? = some v →
        v = dataSupers p k := by
    intro xs
    induction xs with
    | nil => intro m hm; exact hm
    | cons ab rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      apply ih
      intro k v hkv
      split at hkv
      · exact hm k v hkv
      · by_cases heq : ab.1 = k
        · subst heq
          rw [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hkv
          exact hkv.symm
        · rw [Std.HashMap.getElem?_insert, beq_false_of_ne heq] at hkv
          simp only [Bool.false_eq_true, ↓reduceIte] at hkv
          exact hm k v hkv
  cases h : (buildDataSupersMap p)[q]? with
  | some vs =>
    have heq := hinv p.subData {} (fun _ _ hm => by simp at hm) q vs h
    subst heq; intro dp hdp; exact hdp
  | none =>
    intro dp hdp
    simp only [Option.getD_none, List.mem_singleton] at hdp
    subst hdp
    exact SROIQD.Termination.self_mem_subDataStar p.subData dp

theorem dataImpliesWith_sound (i : Interpretation Datatypes.datatypeMap) (hm : p.Models i)
    {con a : Concept} {low : IRI × DataRange × Nat} {supers : List IRI}
    (hlow : dataLower con = some low)
    (hsupSub : ∀ dp ∈ supers, dp ∈ dataSupers p low.1)
    (himp : dataImpliesWith supers low a = some true) :
    ∀ x, holds i x con → holds i x a := by
  intro x hx
  have hlowAt : AtLeast low.2.2 (fun y => i.dataProperties low.1 x y ∧ dataHolds i y low.2.1) := by
    cases con <;> simp [dataLower] at hlow
    · rcases hlow with rfl
      obtain ⟨y, hy, hd⟩ := hx
      exact ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hy, hd⟩⟩
    · rename_i dp l sign
      cases sign <;> simp at hlow
      rcases hlow with rfl
      exact ⟨[i.literalValue l], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hx, l, List.mem_singleton_self _, rfl⟩⟩
    · rcases hlow with rfl
      exact hx
  have hdataHoldsLit : ∀ (l : Literal) (d : DataRange) (v : Datatypes.Value) (y : i.Data),
      d.isSROIQD = true → Datatypes.decodeLiteral l = some v →
      SROIQD.Termination.evalDataRange d v = true →
      dataHolds i y (.oneOf [l]) → dataHolds i y d := by
    intro l d v y hdS hdec hev hy
    obtain ⟨l', hl', rfl⟩ := hy
    rw [List.mem_singleton.mp hl']
    have hlit : i.literalValue l = i.embedValue v := i.lexicalAgreement l v hdec
    rw [hlit]
    exact (SROIQD.Termination.evalDataRange_iff hdS i v).mp hev
  rcases low with ⟨q, range, count⟩
  cases a <;> simp [dataImpliesWith] at himp
  · rename_i dp d
    split at himp
    · rename_i hsup
      have hsup' : dp ∈ dataSupers p q := hsupSub dp hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hrange⟩ := hcond
        have hat : AtLeast 1 (fun y => i.dataProperties dp x y ∧ dataHolds i y d) :=
          atLeast_mono hge (fun y ⟨hy, hr⟩ =>
            ⟨subDataStar_sound i hm hsup' x y hy,
             hrange.elim (fun heq => heq ▸ hr) (fun heq => by rw [heq]; exact i.literalDatatypeExt y)⟩) hlowAt
        obtain ⟨ys, hlen, _, hall⟩ := hat
        cases ys with
        | nil => simp at hlen
        | cons y _ => exact show ∃ y, _ from ⟨y, hall y (by simp)⟩
      · cases range with
        | oneOf ls =>
          cases ls with
          | nil => simp at himp
          | cons l rest =>
            cases rest with
            | cons _ _ => simp at himp
            | nil =>
              dsimp only at himp
              split at himp
              · rename_i hdS
                cases hdec : Datatypes.decodeLiteral l with
                | none => rw [hdec] at himp; simp at himp
                | some v =>
                  rw [hdec] at himp; dsimp only at himp
                  split at himp
                  · rename_i hev
                    split at himp
                    · rename_i hge
                      have hat : AtLeast 1 (fun y => i.dataProperties dp x y ∧ dataHolds i y d) :=
                        atLeast_mono hge (fun y ⟨hy, hr⟩ =>
                          ⟨subDataStar_sound i hm hsup' x y hy, hdataHoldsLit l d v y hdS hdec hev hr⟩) hlowAt
                      obtain ⟨ys, hlen, _, hall⟩ := hat
                      cases ys with
                      | nil => simp at hlen
                      | cons y _ => exact show ∃ y, _ from ⟨y, hall y (by simp)⟩
                    · cases himp
                  · cases himp
              · cases himp
        | _ => cases himp
    · cases himp
  · rename_i dp l sign
    cases sign <;> simp at himp
    split at himp
    · rename_i hsup
      have hsup' : dp ∈ dataSupers p q := hsupSub dp hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hreq⟩ := hcond
        have hat := atLeast_mono hge (fun y h => h) hlowAt
        obtain ⟨ys, hlen, _, hall⟩ := hat
        cases ys with
        | nil => simp at hlen
        | cons y _ =>
          obtain ⟨hy, hd⟩ := hall y (by simp)
          rw [hreq] at hd
          obtain ⟨l', hl', rfl⟩ := hd
          rw [List.mem_singleton.mp hl'] at hy
          exact subDataStar_sound i hm hsup' x _ hy
      · split at himp
        · split at himp
          · split at himp <;> cases himp
          · cases himp
        · cases himp
    · cases himp
  · rename_i n dp d
    split at himp
    · rename_i hsup
      have hsup' : dp ∈ dataSupers p q := hsupSub dp hsup
      split at himp
      · rename_i hcond
        obtain ⟨hge, hrange⟩ := hcond
        exact atLeast_mono hge (fun y ⟨hy, hr⟩ =>
          ⟨subDataStar_sound i hm hsup' x y hy,
           hrange.elim (fun heq => heq ▸ hr) (fun heq => by rw [heq]; exact i.literalDatatypeExt y)⟩) hlowAt
      · cases range with
        | oneOf ls =>
          cases ls with
          | nil => simp at himp
          | cons l rest =>
            cases rest with
            | cons _ _ => simp at himp
            | nil =>
              dsimp only at himp
              split at himp
              · rename_i hdS
                cases hdec : Datatypes.decodeLiteral l with
                | none => rw [hdec] at himp; simp at himp
                | some v =>
                  rw [hdec] at himp; dsimp only at himp
                  split at himp
                  · rename_i hev
                    split at himp
                    · rename_i hge
                      exact atLeast_mono hge (fun y ⟨hy, hr⟩ =>
                        ⟨subDataStar_sound i hm hsup' x y hy, hdataHoldsLit l d v y hdS hdec hev hr⟩) hlowAt
                    · cases himp
                  · cases himp
              · cases himp
        | _ => cases himp
    · cases himp

theorem dataImplies_sound (i : Interpretation Datatypes.datatypeMap) (hm : p.Models i)
    {con a : Concept} {low : IRI × DataRange × Nat}
    (hlow : dataLower con = some low)
    (himp : dataImplies p low a = some true) :
    ∀ x, holds i x con → holds i x a :=
  dataImpliesWith_sound i hm hlow (fun _ h => h) himp

/-- Every initial label in `SatConfig.initial` holds at every element of any model of `p`. -/
theorem satConfig_initial_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {tp : Nat} (htp : tp ∈ (SatConfig.build c c.index).initial.toList) :
    ∀ x, holds i x (c.concept tp) := by
  intro x
  unfold SatConfig.build at htp
  simp only [List.mem_append, List.mem_filterMap] at htp
  rcases htp with htop | ⟨rn, hrn, hlook⟩
  · cases hl : c.table.lookup .top with
    | none => simp [hl] at htop
    | some j =>
      rw [hl] at htop
      simp only [Option.toList_some, List.mem_singleton] at htop
      subst htop
      rw [c.concept_eq_of_getElem? (Table.lookup_spec hl)]
      trivial
  · rw [c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
    exact hm.reflexive rn hrn x

theorem satConfig_forbiddenLoops_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {ρ : Nat} (hρ : ρ ∈ (SatConfig.build c c.index).forbiddenLoops) :
    ∀ x, ¬ holdsOriented i (c.role ρ) x x := by
  intro x hx
  unfold SatConfig.build at hρ
  obtain ⟨rn, hrn, hlook⟩ := List.mem_filterMap.mp hρ
  rw [c.role_eq_of_getElem? (Table.lookupRole_spec hlook)] at hx
  rcases List.mem_append.mp hrn with hirr | hasym
  · exact hm.irreflexive rn hirr x hx
  · exact hm.asymmetric rn hasym x x hx hx

theorem satConfig_disjointLoops_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {a b : Nat} (hab : (a, b) ∈ (SatConfig.build c c.index).disjointLoops) :
    ∀ x y, ¬ (holdsOriented i (c.role a) x y ∧ holdsOriented i (c.role b) x y) := by
  intro x y hxy
  unfold SatConfig.build at hab
  obtain ⟨⟨r, s⟩, hrs, hbind⟩ := List.mem_filterMap.mp hab
  cases hr : c.table.lookupRole r with
  | none => simp [hr] at hbind
  | some ra =>
    cases hs : c.table.lookupRole s with
    | none => simp [hr, hs] at hbind
    | some rb =>
      simp only [hr, hs] at hbind
      cases hbind
      rw [c.role_eq_of_getElem? (Table.lookupRole_spec hr),
          c.role_eq_of_getElem? (Table.lookupRole_spec hs)] at hxy
      exact hm.disjoint (r, s) hrs x y hxy

theorem satConfig_disjointLoops_lt (c : CoreTBox p) {a b : Nat}
    (hab : (a, b) ∈ (SatConfig.build c c.index).disjointLoops) :
    a < c.table.roles.size ∧ b < c.table.roles.size := by
  unfold SatConfig.build at hab
  obtain ⟨⟨r, s⟩, _, hbind⟩ := List.mem_filterMap.mp hab
  cases hr : c.table.lookupRole r with
  | none => simp [hr] at hbind
  | some ra =>
    cases hs : c.table.lookupRole s with
    | none => simp [hr, hs] at hbind
    | some rb =>
      simp only [hr, hs] at hbind
      cases hbind
      exact ⟨Table.lt_of_getElem? (Table.lookupRole_spec hr),
             Table.lt_of_getElem? (Table.lookupRole_spec hs)⟩

theorem satConfig_selfLabels_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {s : Nat} {pos : Bool} {lbl : Nat}
    (h : (pos, lbl) ∈ ((SatConfig.build c c.index).selfLabels.getD s #[]).toList) :
    ∀ x, holdsOriented i (c.role s) x x →
      if pos then holds i x (c.concept lbl) else ¬ holds i x (c.concept lbl) := by
  unfold SatConfig.build at h
  dsimp only at h
  let P (m : Array (Array (Bool × Nat))) : Prop :=
    ∀ s pos lbl, (pos, lbl) ∈ (m.getD s #[]).toList →
      ∀ x, holdsOriented i (c.role s) x x →
        if pos then holds i x (c.concept lbl) else ¬ holds i x (c.concept lbl)
  have hall : P (c.table.concepts.foldl (init := Array.replicate c.table.roles.size #[]) fun acc label =>
      match label with
      | .self r positive =>
        match c.table.lookupRole r, c.table.lookup label with
        | some id, some j => acc.modify id (·.push (positive, j))
        | _, _ => acc
      | _ => acc) := by
    apply foldl_array_inv (P := P)
    · intro s pos lbl h0
      by_cases hs : s < c.table.roles.size <;> simp [Array.getD_eq_getD_getElem?, hs] at h0
    · intro m hm cpt _
      cases cpt with
      | self r positive =>
        cases hr : c.table.lookupRole r with
        | none => simp only [hr]; exact hm
        | some id =>
          cases hl : c.table.lookup (.self r positive) with
          | none => simp only [hr]; exact hm
          | some idx =>
            simp only [hr]
            intro s pos lbl hmem x hx
            rcases (mem_getD_modify_push m id s (positive, idx) (pos, lbl)).mp hmem with h0 | ⟨rfl, heq, _⟩
            · exact hm s pos lbl h0 x hx
            · cases heq
              rw [c.role_eq_of_getElem? (Table.lookupRole_spec hr)] at hx
              rw [c.concept_eq_of_getElem? (Table.lookup_spec hl)]
              cases positive <;> simpa [holds] using hx
      | _ => exact hm
  exact hall s pos lbl h

