import Sabrina.Kernel.SaturationSoundness.StateOps

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

variable {p : Problem}

theorem replaceEdges_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    {edges : Array WitnessEdge} (hsz : edges.size = (st.out.getD v #[]).size)
    (he : EdgesSound c i st scopeOf v edges) :
    StateSoundWith c i spec (st.replaceEdges v edges) scopeOf ∧
    (st.replaceEdges v edges).rep = st.rep ∧
    (st.replaceEdges v edges).out.getD v #[] = edges := by
  unfold State.replaceEdges
  dsimp only
  let st0 : State := { st with out := st.out.set! v edges }
  have hst0 : StateSoundWith c i spec st0 scopeOf ∧ st0.rep = st.rep ∧ st0.out.getD v #[] = edges := by
    have hvOut : v < st.out.size := hs.outSize ▸ hv
    have houtV : st0.out.getD v #[] = edges := by
      simp [st0, Array.set!, Array.getD_eq_getD_getElem?, hvOut]
    refine ⟨{ hs with
      outSize := by simp [st0, hs.outSize]
      outCountSound := by
        intro u hu e hmem
        by_cases huv : u = v
        · subst huv; rw [houtV] at hmem ⊢; exact he.1 e hmem
        · have houtU : st0.out.getD u #[] = st.out.getD u #[] := by
            simp [st0, Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
          rw [houtU] at hmem ⊢; exact hs.outCountSound u hu e hmem
      outGroupSound := by
        intro u hu g hg x hx
        by_cases huv : u = v
        · subst huv; rw [houtV] at hg ⊢; exact he.2 g hg x hx
        · have houtU : st0.out.getD u #[] = st.out.getD u #[] := by
            simp [st0, Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
          rw [houtU] at hg ⊢; exact hs.outGroupSound u hu g hg x hx
    }, rfl, houtV⟩
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.out.getD v #[] = edges
  refine id_bind_inv P P ?_ ?_
  · apply forIn_range_inv (P := P) hst0
    intro idx _ hidxLt s ⟨hsS, hrep, houtV⟩
    have hedgeMem : edges[idx]! ∈ edges.toList := by
      rw [getElem!_pos edges idx hidxLt]; exact Array.getElem_mem_toList hidxLt
    let edge := edges[idx]!
    let old := (st.out.getD v #[])[idx]!
    split
    · simp only [Id.run_pure]; exact ⟨hsS, hrep, houtV⟩
    · -- Step 1: optional filter of inn[old.target]
      have hfilter : ∀ (s1 : State), StateSoundWith c i spec s1 scopeOf → s1.rep = st.rep →
          s1.out.getD v #[] = edges →
          let s2 := { s1 with inn := s1.inn.modify old.target (·.filter (· != (old.role, v))) }
          StateSoundWith c i spec s2 scopeOf ∧ s2.rep = st.rep ∧ s2.out.getD v #[] = edges := by
        intro s1 hs1 hrep1 hout1
        refine ⟨{ hs1 with
          innSize := by simp [hs1.innSize]
          innSound := by
            intro w hw rv hrv
            by_cases hwo : old.target = w
            · subst hwo
              have hw' : old.target < s1.inn.size := hs1.innSize ▸ hw
              have hw'' : old.target < (s1.inn.modify old.target (·.filter (· != (old.role, v)))).size := by
                simpa using hw'
              have hget : (s1.inn.modify old.target (·.filter (· != (old.role, v)))).getD old.target #[] =
                  (s1.inn.getD old.target #[]).filter (· != (old.role, v)) := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
                    Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
                    Option.getD_some]
              rw [hget] at hrv
              have hmem0 : rv ∈ (s1.inn.getD old.target #[]).toList := by
                have := (Array.mem_toList_iff.mp hrv)
                rw [Array.mem_filter] at this
                exact Array.mem_toList_iff.mpr this.1
              exact hs1.innSound old.target hw rv hmem0
            · rw [array_getD_modify_ne _ _ _ hwo] at hrv
              exact hs1.innSound w hw rv hrv
        }, hrep1, hout1⟩
      -- Step 2: conditional push of (edge.role, v) to inn[edge.target]
      have hpush : ∀ (s1 : State), StateSoundWith c i spec s1 scopeOf → s1.rep = st.rep →
          s1.out.getD v #[] = edges →
          let s2 := { s1 with inn := s1.inn.modify edge.target (fun inc =>
            if inc.contains (edge.role, v) then inc else inc.push (edge.role, v)) }
          StateSoundWith c i spec s2 scopeOf ∧ s2.rep = st.rep ∧ s2.out.getD v #[] = edges := by
        intro s1 hs1 hrep1 hout1
        refine ⟨{ hs1 with
          innSize := by simp [hs1.innSize]
          innSound := by
            intro w hw rv hrv
            by_cases hwe : edge.target = w
            · subst hwe
              have hw' : edge.target < s1.inn.size := hs1.innSize ▸ hw
              have hw'' : edge.target < (s1.inn.modify edge.target (fun inc =>
                  if inc.contains (edge.role, v) then inc else inc.push (edge.role, v))).size := by
                simpa using hw'
              have hget : (s1.inn.modify edge.target (fun inc =>
                  if inc.contains (edge.role, v) then inc else inc.push (edge.role, v))).getD edge.target #[] =
                  if (s1.inn.getD edge.target #[]).contains (edge.role, v) then s1.inn.getD edge.target #[]
                  else (s1.inn.getD edge.target #[]).push (edge.role, v) := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
                    Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
                    Option.getD_some]
              rw [hget] at hrv
              by_cases hc : (s1.inn.getD edge.target #[]).contains (edge.role, v) = true
              · simp only [hc, ↓reduceIte] at hrv; exact hs1.innSound edge.target hw rv hrv
              · simp only [hc, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hrv
                rcases hrv with h0 | heq
                · exact hs1.innSound edge.target hw rv h0
                · cases heq
                  refine ⟨hrep1 ▸ hv, fun x hx => ?_⟩
                  obtain ⟨y, hy⟩ := he.2 edge.group ⟨edge, hedgeMem, rfl⟩ x (hrep1 ▸ hx)
                  obtain ⟨hr, _, hnp⟩ := hy edge hedgeMem rfl
                  exact ⟨y, hr, hrep1 ▸ hnp⟩
            · rw [array_getD_modify_ne _ _ _ hwe] at hrv
              exact hs1.innSound w hw rv hrv
        }, hrep1, hout1⟩
      split
      · simp only [Id.run_pure]
        have hf := hfilter s hsS hrep houtV
        exact hpush _ hf.1 hf.2.1 hf.2.2
      · simp only [Id.run_pure]
        exact hpush s hsS hrep houtV
  · intro s hs'; simp only [Id.run_pure]; exact hs'

/-- Soundness of batched incoming-edge additions waiting to be flushed by `State.applyInnBatch`. -/
def InnAddSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (rep : Array Nat) (scopeOf : Nat → List Nat)
    (innAdd : Std.HashMap Nat (Array (Nat × Nat))) : Prop :=
  ∀ w r u, (r, u) ∈ (innAdd.getD w #[]).toList →
    w < rep.size ∧ u < rep.size ∧
    ∀ x, nodePremise c i rep scopeOf u x →
      ∃ y, holdsOriented i (c.role r) x y ∧ nodePremise c i rep scopeOf w y

theorem innAddSound_of_extends {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {sc sc' : Nat → List Nat} (hext : ExtendsState st st' sc sc')
    {innAdd : Std.HashMap Nat (Array (Nat × Nat))}
    (h : InnAddSound c i st.rep sc innAdd) :
    InnAddSound c i st'.rep sc' innAdd := by
  intro w r u hmem
  obtain ⟨hw, hu, hwit⟩ := h w r u hmem
  refine ⟨Nat.lt_of_lt_of_le hw hext.sizeLe, Nat.lt_of_lt_of_le hu hext.sizeLe, fun x hx => ?_⟩
  obtain ⟨y, hr, hy⟩ := hwit x ((hext.nodePremise_iff hu x).mp hx)
  exact ⟨y, hr, (hext.nodePremise_iff hw y).mpr hy⟩

theorem setOut_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    {edges : Array WitnessEdge} (he : EdgesSound c i st scopeOf v edges) :
    let st0 : State := { st with out := st.out.set! v edges }
    StateSoundWith c i spec st0 scopeOf ∧ st0.out.getD v #[] = edges := by
  dsimp only
  have hvOut : v < st.out.size := hs.outSize ▸ hv
  have houtV : ({ st with out := st.out.set! v edges } : State).out.getD v #[] = edges := by
    simp [Array.set!, Array.getD_eq_getD_getElem?, hvOut]
  refine ⟨{ hs with
    outSize := by simp [hs.outSize]
    outCountSound := by
      intro u hu e hmem
      by_cases huv : u = v
      · subst huv; rw [houtV] at hmem ⊢; exact he.1 e hmem
      · have houtU : (st.out.set! v edges).getD u #[] = st.out.getD u #[] := by
          simp [Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
        rw [houtU] at hmem ⊢; exact hs.outCountSound u hu e hmem
    outGroupSound := by
      intro u hu g hg x hx
      by_cases huv : u = v
      · subst huv; rw [houtV] at hg ⊢; exact he.2 g hg x hx
      · have houtU : (st.out.set! v edges).getD u #[] = st.out.getD u #[] := by
          simp [Array.set!, Array.getD_eq_getD_getElem?, show v ≠ u from fun h => huv h.symm]
        rw [houtU] at hg ⊢; exact hs.outGroupSound u hu g hg x hx
  }, houtV⟩

theorem applyInnBatch_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    (innRem : Std.HashMap Nat (Std.HashSet (Nat × Nat)))
    {innAdd : Std.HashMap Nat (Array (Nat × Nat))}
    (hadd : InnAddSound c i st.rep scopeOf innAdd) :
    StateSoundWith c i spec (st.applyInnBatch innRem innAdd) scopeOf := by
  unfold State.applyInnBatch
  dsimp only
  let InnOk (inn : Array (Array (Nat × Nat))) : Prop :=
    inn.size = st.rep.size ∧
    ∀ w, w < st.rep.size → ∀ rv, rv ∈ (inn.getD w #[]).toList →
      rv.2 < st.rep.size ∧
      ∀ x, nodePremise c i st.rep scopeOf rv.2 x →
        ∃ y, holdsOriented i (c.role rv.1) x y ∧ nodePremise c i st.rep scopeOf w y
  have hinit : InnOk st.inn := ⟨hs.innSize, hs.innSound⟩
  refine id_bind_inv InnOk (fun s => StateSoundWith c i spec s scopeOf) ?_ ?_
  · apply forIn_hashMap_inv (P := InnOk) hinit
    intro ⟨w0, rem⟩ _ inn ⟨hsz, hsnd⟩
    simp only [Id.run_pure]
    refine ⟨by simp [hsz], fun w hw rv hrv => ?_⟩
    by_cases hww : w0 = w
    · subst hww
      have hw' : w0 < inn.size := hsz ▸ hw
      have hw'' : w0 < (inn.modify w0 (·.filter fun p => !rem.contains p)).size := by simpa using hw'
      have hget : (inn.modify w0 (·.filter fun p => !rem.contains p)).getD w0 #[] =
          (inn.getD w0 #[]).filter fun p => !rem.contains p := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
            Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
            Option.getD_some]
      rw [hget] at hrv
      have hmem0 : rv ∈ (inn.getD w0 #[]).toList := by
        have := Array.mem_toList_iff.mp hrv
        rw [Array.mem_filter] at this
        exact Array.mem_toList_iff.mpr this.1
      exact hsnd w0 hw rv hmem0
    · rw [array_getD_modify_ne _ _ _ hww] at hrv
      exact hsnd w hw rv hrv
  · intro inn1 hinn1
    refine id_bind_inv InnOk (fun s => StateSoundWith c i spec s scopeOf) ?_ ?_
    · apply forIn_hashMap_inv (P := InnOk) hinn1
      intro ⟨w0, adds⟩ hkv inn ⟨hsz, hsnd⟩
      simp only [Id.run_pure]
      have haddsEq : innAdd.getD w0 #[] = adds := by
        have hget : innAdd[w0]? = some adds := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hkv
        rw [Std.HashMap.getD_eq_getD_getElem?, hget, Option.getD_some]
      have haddsSnd : ∀ rv, rv ∈ adds.toList →
          rv.2 < st.rep.size ∧
          ∀ x, nodePremise c i st.rep scopeOf rv.2 x →
            ∃ y, holdsOriented i (c.role rv.1) x y ∧ nodePremise c i st.rep scopeOf w0 y := by
        intro ⟨r, u⟩ hmem
        have := hadd w0 r u (haddsEq ▸ hmem)
        exact ⟨this.2.1, this.2.2⟩
      refine ⟨by simp [hsz], fun w hw rv hrv => ?_⟩
      by_cases hww : w0 = w
      · subst hww
        have hw' : w0 < inn.size := hsz ▸ hw
        have hget : ∀ (f : Array (Nat × Nat) → Array (Nat × Nat)),
            (inn.modify w0 f).getD w0 #[] = f (inn.getD w0 #[]) := fun f => by
          have hw'' : w0 < (inn.modify w0 f).size := by simpa using hw'
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'', Option.getD_some,
              Array.getElem_modify_self, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw',
              Option.getD_some]
        rw [hget] at hrv
        by_cases hsmall : (inn.getD w0 #[]).size + adds.size ≤ 16
        · simp only [hsmall, ↓reduceIte] at hrv
          have hfold : ∀ (arr : Array (Nat × Nat)), (∀ x ∈ arr.toList, x.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
              ∀ x ∈ (adds.foldl (init := arr) fun inc p => if inc.contains p then inc else inc.push p).toList,
              x.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y := by
            intro arr harr
            rw [← Array.foldl_toList]
            have : ∀ (xs : List (Nat × Nat)), (∀ p ∈ xs, p.2 < st.rep.size ∧
                ∀ o, nodePremise c i st.rep scopeOf p.2 o →
                  ∃ y, holdsOriented i (c.role p.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
                ∀ (a : Array (Nat × Nat)), (∀ x ∈ a.toList, x.2 < st.rep.size ∧
                  ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                    ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
                ∀ x ∈ (xs.foldl (fun inc p => if inc.contains p then inc else inc.push p) a).toList,
                x.2 < st.rep.size ∧
                ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                  ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y := by
              intro xs
              induction xs with
              | nil => intro _ a ha; exact ha
              | cons hd tl ih =>
                intro hxs a ha
                simp only [List.foldl_cons]
                apply ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
                split
                · exact ha
                · intro x hx
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with h0 | rfl
                  · exact ha x h0
                  · exact hxs x List.mem_cons_self
            exact this adds.toList haddsSnd arr harr
          exact hfold (inn.getD w0 #[]) (fun x hx => hsnd w0 hw x hx) rv hrv
        · simp only [hsmall, ↓reduceIte] at hrv
          have hfold : ∀ (xs : List (Nat × Nat)), (∀ p ∈ xs, p.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf p.2 o →
                ∃ y, holdsOriented i (c.role p.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
              ∀ (acc : Array (Nat × Nat) × Std.HashSet (Nat × Nat)),
              (∀ x ∈ acc.1.toList, x.2 < st.rep.size ∧
                ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                  ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y) →
              ∀ x ∈ (xs.foldl (fun (inc, seen) p =>
                if seen.contains p then (inc, seen) else (inc.push p, seen.insert p)) acc).1.toList,
              x.2 < st.rep.size ∧
              ∀ o, nodePremise c i st.rep scopeOf x.2 o →
                ∃ y, holdsOriented i (c.role x.1) o y ∧ nodePremise c i st.rep scopeOf w0 y := by
            intro xs
            induction xs with
            | nil => intro _ acc hacc; exact hacc
            | cons hd tl ih =>
              intro hxs ⟨inc, seen⟩ hacc
              simp only [List.foldl_cons]
              apply ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
              split
              · exact hacc
              · intro x hx
                simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with h0 | rfl
                · exact hacc x h0
                · exact hxs x List.mem_cons_self
          rw [← Array.foldl_toList] at hrv
          exact hfold adds.toList haddsSnd _ (fun x hx => hsnd w0 hw x hx) rv hrv
      · rw [array_getD_modify_ne _ _ _ hww] at hrv
        exact hsnd w hw rv hrv
    · intro inn2 ⟨hsz2, hsnd2⟩
      simp only [Id.run_pure]
      exact { hs with innSize := hsz2, innSound := hsnd2 }

theorem disjunctionIndex_refutes_isDisj (t : Table) {i d : Nat}
    (h : d ∈ ((DisjunctionIndex.build t).refutes.getD i #[]).toList) :
    ∃ l r, t.nodes[d]? = some (.disj l r) := by
  let P (st : Array (Array Nat) × Array (Array Nat)) : Prop :=
    ∀ idx d', d' ∈ (st.2.getD idx #[]).toList → ∃ l r, t.nodes[d']? = some (.disj l r)
  have hall : ∀ idx d', d' ∈ ((DisjunctionIndex.build t).refutes.getD idx #[]).toList →
      ∃ l r, t.nodes[d']? = some (.disj l r) := by
    unfold DisjunctionIndex.build
    dsimp only
    refine id_bind_inv P (fun (res : DisjunctionIndex) =>
      ∀ idx d', d' ∈ (res.refutes.getD idx #[]).toList → ∃ l r, t.nodes[d']? = some (.disj l r)) ?_
      (fun st hst => by simp only [Id.run_pure]; exact hst)
    apply forIn_range_inv (P := P)
    · intro idx d' hm
      have : (Array.replicate t.nodes.size (#[] : Array Nat)).getD idx #[] = #[] := by
        by_cases hlt : idx < t.nodes.size <;> simp [Array.getD_eq_getD_getElem?, hlt]
      rw [this] at hm; simp at hm
    · intro k _ hklt st hst
      cases hnk : t.nodes.getD k .top with
      | disj l r =>
        have hget : t.nodes[k]? = some (.disj l r) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hklt, Option.getD_some] at hnk
          rw [Array.getElem?_eq_getElem hklt, hnk]
        let Pi (s : Array (Array Nat) × Std.HashSet Nat × Array Nat) : Prop :=
          ∀ idx d', d' ∈ (s.1.getD idx #[]).toList → ∃ l' r', t.nodes[d']? = some (.disj l' r')
        refine id_bind_inv Pi (stepInv P) ?_ ?_
        · apply forIn_array_inv (P := Pi) hst
          intro d' _ s hs'
          split
          · split
            · rename_i nd _
              simp only [Id.run_pure]
              intro idx d'' hm
              rcases (mem_getD_modify_push s.1 nd idx k d'').mp hm with h0 | ⟨rfl, rfl, _⟩
              · exact hs' idx d'' h0
              · exact ⟨l, r, hget⟩
            · simp only [Id.run_pure]; exact hs'
          · simp only [Id.run_pure]; exact hs'
        · intro r hr; simp only [Id.run_pure]; exact hr
      | _ => simp only [Id.run_pure]; exact hst
  exact hall i d h

theorem resolveUnits_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    (clauses : Array Nat)
    (hdisj : ∀ d ∈ clauses.toList, ∃ l r, c.table.nodes[d]? = some (.disj l r)) :
    StateSoundWith c i spec (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st) scopeOf ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).rep = st.rep ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).nodeOf = st.nodeOf ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).labels = st.labels ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).labelList = st.labelList ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).out = st.out ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).inn = st.inn ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).loops = st.loops ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).universals = st.universals ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).functional = st.functional ∧
    (resolveUnits (DisjunctionIndex.build c.table) (st.labels.getD v {}) v clauses st).disjWatch = st.disjWatch := by
  unfold resolveUnits
  dsimp only
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
    s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.out = st.out ∧
    s.inn = st.inn ∧ s.loops = st.loops ∧ s.universals = st.universals ∧
    s.functional = st.functional ∧ s.disjWatch = st.disjWatch
  refine id_bind_inv P P ?_ (fun s hs' => by simp only [Id.run_pure]; exact hs')
  apply forIn_array_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro d hdMem s ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
  by_cases hc : (st.labels.getD v {}).contains d = true
  · simp only [hc, ↓reduceIte]
    have hdIn : d ∈ st.labels.getD v {} := Std.HashSet.contains_iff_mem.mp hc
    have hpu : ∀ x, nodePremise c i st.rep scopeOf v x →
        match propagateUnit (DisjunctionIndex.build c.table) (st.labels.getD v {}) d with
        | some (some a) => holds i x (c.concept a)
        | some none => False
        | none => True := fun x hx =>
      propagateUnit_sound c i x (st.labels.getD v {}) d
        (fun j hj => hs.labelsSound v hv j hj x hx) (hdisj d hdMem) (hs.labelsSound v hv d hdIn x hx)
    cases hres : propagateUnit (DisjunctionIndex.build c.table) (st.labels.getD v {}) d with
    | none =>
      simp only [Id.run_pure]
      exact ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
    | some opt =>
      cases opt with
      | some a =>
        simp only [Id.run_pure]
        refine ⟨{ hsS with queueSound := (workQueue_push_sound
            (P := fun u l => u < s.rep.size ∧ ∀ x, nodePremise c i s.rep scopeOf u x → holds i x (c.concept l))
            hsS.queueSound.1 hsS.queueSound.2
            ⟨hrep ▸ hv, fun x hx => by have h := hpu x (hrep ▸ hx); rw [hres] at h; exact h⟩) },
          hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
      | none =>
        simp only [Id.run_pure]
        refine ⟨{ hsS with
          clashedSize := by simp [hsS.clashedSize]
          clashedSound := by
            intro u hu hcl x hx
            by_cases huv : u = v
            · subst huv
              have h := hpu x (hrep ▸ hx); rw [hres] at h; exact h
            · have hne : v ≠ u := fun h => huv h.symm
              have hget : (s.clashed.set! v true).getD u false = s.clashed.getD u false := by
                simp [Array.set!, Array.getD_eq_getD_getElem?, hne]
              rw [hget] at hcl
              exact hsS.clashedSound u hu hcl x hx
        }, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩
  · have hcf : (st.labels.getD v {}).contains d = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    exact ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc, hdw⟩

theorem addWitnessed_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {st : State} {scopeOf : Nat → List Nat}
    (labV : Std.HashSet Nat) {adds : WorkQueue} {v ρ f : Nat}
    (hv : v < st.rep.size)
    (hadds : adds.nodes.size = adds.labels.size ∧
      ∀ k, k < adds.nodes.size → adds.nodes[k]! < st.rep.size ∧
        (∀ x, nodePremise c i st.rep scopeOf adds.nodes[k]! x → holds i x (c.concept adds.labels[k]!)))
    (hwit : ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, holdsOriented i (c.role ρ) x y ∧ holds i y (c.concept f)) :
    let res := addWitnessed c.index (witnessedRestrictions c (DisjunctionIndex.build c.table)) labV adds v ρ f
    res.nodes.size = res.labels.size ∧
    ∀ k, k < res.nodes.size → res.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf res.nodes[k]! x → holds i x (c.concept res.labels[k]!)) := by
  unfold addWitnessed
  dsimp only
  let P (acc : WorkQueue) : Prop :=
    acc.nodes.size = acc.labels.size ∧
    ∀ k, k < acc.nodes.size → acc.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf acc.nodes[k]! x → holds i x (c.concept acc.labels[k]!))
  split
  · simp only [Id.run_pure]; exact hadds
  · refine id_bind_inv P P ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
    apply forIn_array_inv (P := P) hadds
    intro r hr acc hacc
    refine id_bind_inv P (stepInv P) ?_ (fun acc' hacc' => by simp only [Id.run_pure]; exact hacc')
    apply forIn_array_inv (P := P) hacc
    intro lbl hlbl acc' hacc'
    split
    · simp only [Id.run_pure]
      exact workQueue_push_sound
        (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
        hacc'.1 hacc'.2
        ⟨hv, fun x hx => by
          obtain ⟨y, hxy, hfy⟩ := hwit x hx
          exact witnessedRestrictions_sound c (DisjunctionIndex.build c.table) i hlbl x
            ⟨y, c.index_superRoles_sound i hm hr x y hxy, hfy⟩⟩
    · simp only [Id.run_pure]; exact hacc'

theorem replayWitness_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {adds : WorkQueue} {v ρ w : Nat}
    (hv : v < st.rep.size) (hw : w < st.rep.size)
    (hadds : adds.nodes.size = adds.labels.size ∧
      ∀ k, k < adds.nodes.size → adds.nodes[k]! < st.rep.size ∧
        (∀ x, nodePremise c i st.rep scopeOf adds.nodes[k]! x → holds i x (c.concept adds.labels[k]!)))
    (hedge : ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, holdsOriented i (c.role ρ) x y ∧ nodePremise c i st.rep scopeOf w y) :
    let res := replayWitness c.table c.index (witnessedRestrictions c (DisjunctionIndex.build c.table)) st adds v ρ w
    res.nodes.size = res.labels.size ∧
    ∀ k, k < res.nodes.size → res.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf res.nodes[k]! x → holds i x (c.concept res.labels[k]!)) := by
  unfold replayWitness
  dsimp only
  let P (acc : WorkQueue) : Prop :=
    acc.nodes.size = acc.labels.size ∧
    ∀ k, k < acc.nodes.size → acc.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf acc.nodes[k]! x → holds i x (c.concept acc.labels[k]!))
  refine id_bind_inv P P ?_ (fun acc hacc => by simp only [Id.run_pure]; exact hacc)
  apply forIn_array_inv (P := P) hadds
  intro j hj acc hacc
  have hacc1 : P (addWitnessed c.index (witnessedRestrictions c (DisjunctionIndex.build c.table))
      (st.labels.getD v {}) acc v ρ j) :=
    addWitnessed_sound c i hm (st.labels.getD v {}) hv hacc (fun x hx => by
      obtain ⟨y, hxy, hwy⟩ := hedge x hx
      exact ⟨y, hxy, hs.labelListSound hw hj y hwy⟩)
  cases hnd : c.table.nodes.getD j .top with
  | all r g =>
    by_cases hc : ((c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r &&
        !(st.labels.getD v {}).contains g) = true
    · simp only [hc, ↓reduceIte, Id.run_pure]
      have hcr : (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r = true :=
        (Bool.and_eq_true_iff.mp hc).1
      exact workQueue_push_sound
        (P := fun u l => u < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept l))
        hacc1.1 hacc1.2
        ⟨hv, fun x hx => by
          obtain ⟨y, hxy, hwy⟩ := hedge x hx
          have hjy := hs.labelListSound hw hj y hwy
          have hjlt : j < c.table.nodes.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
          have hok := c.wf.nodes j hjlt
          unfold Table.NodeOK at hok
          have hnj : c.table.nodes[j]? = some (.all r g) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjlt, Option.getD_some] at hnd
            rw [Array.getElem?_eq_getElem hjlt, hnd]
          rw [hnj] at hok
          cases hcj : c.table.concepts[j]? with
          | none => rw [hcj] at hok; exact absurd hok id
          | some cj =>
            rw [hcj] at hok
            obtain ⟨_, rr, cg, hrr, hcg, rfl⟩ := hok
            rw [c.concept_eq_of_getElem? hcj] at hjy
            rw [c.concept_eq_of_getElem? hcg]
            apply hjy x
            rw [← c.role_eq_of_getElem? hrr]
            have hsub := c.index_superRoles_sound i hm (mem_of_contains_array hcr) y x
            apply hsub
            have hρlt : ρ < c.table.roles.size := by
              apply Classical.byContradiction; intro hnot
              have hge : c.table.roles.size ≤ ρ := Nat.le_of_not_lt hnot
              have hisz : c.index.inverse.size = c.table.roles.size := by simp [CoreTBox.index]
              have hinv : c.index.inverse.getD ρ ρ = ρ := by
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hisz ▸ hge)]
              rw [hinv] at hcr
              have hssz : c.index.superRoles.size = c.table.roles.size := by simp [CoreTBox.index]
              have hem : c.index.superRoles.getD ρ #[] = #[] := by
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hssz ▸ hge)]
              rw [hem] at hcr; simp at hcr
            exact (holdsOriented_index_inverse c i hρlt y x).mpr hxy⟩
    · have hcf : ((c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).contains r &&
          !(st.labels.getD v {}).contains g) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hacc1
  | _ => simp only [Id.run_pure]; exact hacc1

theorem propagateClashes_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    (fuel : Nat) (pending : List Nat) (st : State) (scopeOf : Nat → List Nat)
    (hs : StateSoundWith c i spec st scopeOf)
    (hpend : ∀ v ∈ pending, v < st.rep.size ∧ st.clashed.getD v false = true) :
    StateSoundWith c i spec (propagateClashes c.table fuel pending st) scopeOf ∧
    (propagateClashes c.table fuel pending st).rep = st.rep := by
  induction fuel generalizing pending st with
  | zero => exact ⟨hs, rfl⟩
  | succ fuel ih =>
    cases pending with
    | nil => exact ⟨hs, rfl⟩
    | cons v rest =>
      unfold propagateClashes
      dsimp only
      obtain ⟨hvLt, hvCl⟩ := hpend v (by simp)
      have hvUnsat : ∀ x, ¬ nodePremise c i st.rep scopeOf v x :=
        hs.clashedSound v hvLt hvCl
      let P (sp : State × List Nat) : Prop :=
        StateSoundWith c i spec sp.1 scopeOf ∧ sp.1.rep = st.rep ∧ sp.1.nodeOf = st.nodeOf ∧
        sp.1.disjWatch = st.disjWatch ∧
        (∀ u ∈ sp.2, u < sp.1.rep.size ∧ sp.1.clashed.getD u false = true)
      have hpred : P (((st.inn.getD v #[]).map Prod.snd ++ st.nominalWatch.getD v #[]).foldl
          (init := (st, rest)) fun (s, pend) u =>
            if !s.clashed.getD u false then ({ s with clashed := s.clashed.set! u true }, u :: pend)
            else (s, pend)) := by
        apply foldl_array_inv (P := P)
        · exact ⟨hs, rfl, rfl, rfl, fun u hu => hpend u (by simp [hu])⟩
        · intro ⟨s, pend⟩ ⟨hsS, hrep, hno, hdw, hp⟩ u hu
          have huSpec : u < st.rep.size ∧ (∀ x, nodePremise c i st.rep scopeOf u x → False) := by
            simp only [Array.toList_append, List.mem_append] at hu
            rcases hu with h1 | h2
            · simp only [Array.toList_map] at h1
              obtain ⟨⟨ρ, u'⟩, hmem, rfl⟩ := List.mem_map.mp h1
              obtain ⟨hult, hinn⟩ := hs.innSound v hvLt (ρ, u') hmem
              exact ⟨hult, fun x hx => by
                obtain ⟨y, _, hvy⟩ := hinn x hx; exact hvUnsat y hvy⟩
            · obtain ⟨_, hult, hnw⟩ := hs.nominalWatchSound v u h2
              exact ⟨hult, fun x hx => hvUnsat x (hnw x hx)⟩
          by_cases hcl : s.clashed.getD u false = true
          · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hsS, hrep, hno, hdw, hp⟩
          · have hclf : s.clashed.getD u false = false := Bool.eq_false_iff.mpr hcl
            simp only [hclf, Bool.not_false, ↓reduceIte]
            have huLt' : u < s.clashed.size := by rw [hsS.clashedSize, hrep]; exact huSpec.1
            refine ⟨{ hsS with
              clashedSize := by simp [hsS.clashedSize]
              clashedSound := by
                intro w hw hclw x hx
                by_cases huw : u = w
                · subst huw; exact huSpec.2 x (hrep ▸ hx)
                · have hget : (s.clashed.set! u true).getD w false = s.clashed.getD w false := by
                    simp [Array.set!, Array.getD_eq_getD_getElem?, huw]
                  rw [hget] at hclw
                  exact hsS.clashedSound w hw hclw x hx
            }, hrep, hno, hdw, ?_⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | htl
            · refine ⟨hrep ▸ huSpec.1, ?_⟩
              simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
            · obtain ⟨hwlt, hwcl⟩ := hp w htl
              refine ⟨hwlt, ?_⟩
              by_cases huw : u = w
              · subst huw
                simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
              · simpa [Array.set!, Array.getD_eq_getD_getElem?, huw] using hwcl
      -- Step 2: foldl over st1.disjWatch.getD v #[]
      have hdisj : ∀ (st1 : State) (pending1 : List Nat), P (st1, pending1) →
          P ((st1.disjWatch.getD v #[]).foldl (init := (st1, pending1)) fun (s, pend) (u, disj) =>
            if s.clashed.getD u false then (s, pend)
            else match c.table.nodes.getD disj .top with
            | .disj l r =>
              let surviving := if s.nodeOf[l]? == some v then r else l
              if (s.nodeOf[surviving]?).any (s.clashed.getD · false) then
                ({ s with clashed := s.clashed.set! u true }, u :: pend)
              else if !(s.labels.getD u {}).contains surviving then
                ({ s with queue := s.queue.push u surviving }, pend)
              else (s, pend)
            | _ => (s, pend)) := by
        intro st1 pending1 hstep1
        apply foldl_array_inv (P := P) hstep1
        intro ⟨s, pend⟩ ⟨hsS, hrep, hno, hdw, hp⟩ ⟨u, disj⟩ hud
        have hud0 : (u, disj) ∈ (st.disjWatch.getD v #[]).toList := hstep1.2.2.2.1 ▸ hud
        by_cases hclu : s.clashed.getD u false = true
        · simp only [hclu, ↓reduceIte]; exact ⟨hsS, hrep, hno, hdw, hp⟩
        · have hcluf : s.clashed.getD u false = false := Bool.eq_false_iff.mpr hclu
          simp only [hcluf, Bool.false_eq_true, ↓reduceIte]
          cases hnd : c.table.nodes.getD disj .top with
          | disj l r =>
            obtain ⟨_, huLt, hdH, hlrNode⟩ := hs.disjWatchSound v u disj hud0
            have hdisjLt : disj < c.table.nodes.size := by
              apply Classical.byContradiction; intro hge
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
            have hok := c.wf.nodes disj hdisjLt
            unfold Table.NodeOK at hok
            have hndj : c.table.nodes[disj]? = some (.disj l r) := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hdisjLt, Option.getD_some] at hnd
              rw [Array.getElem?_eq_getElem hdisjLt, hnd]
            rw [hndj] at hok
            have hlor : ∀ x, nodePremise c i st.rep scopeOf u x →
                holds i x (c.concept l) ∨ holds i x (c.concept r) := by
              intro x hx
              have hd := hdH x hx
              cases hcd : c.table.concepts[disj]? with
              | none => rw [hcd] at hok; exact absurd hok id
              | some cd =>
                rw [hcd] at hok
                obtain ⟨_, _, cl, cr, hcl, hcr, rfl⟩ := hok
                rw [c.concept_eq_of_getElem? hcd] at hd
                rw [c.concept_eq_of_getElem? hcl, c.concept_eq_of_getElem? hcr]
                exact hd
            let surviving := if s.nodeOf[l]? == some v then r else l
            have hsurv : ∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept surviving) := by
              intro x hx
              have hdisjOr := hlor x hx
              dsimp only [surviving]
              by_cases hl : (s.nodeOf[l]? == some v) = true
              · simp only [hl, ↓reduceIte]
                have hlv : st.nodeOf[l]? = some v := hno ▸ beq_iff_eq.mp hl
                obtain ⟨_, hrepL, hscL⟩ := hs.nodeOfSound l v hlv
                rcases hdisjOr with hxl | hxr
                · exact absurd ⟨by simpa [hrepL] using hxl, by simp [hscL]⟩ (hvUnsat x)
                · exact hxr
              · have hlf : (s.nodeOf[l]? == some v) = false := Bool.eq_false_iff.mpr hl
                simp only [hlf, Bool.false_eq_true, ↓reduceIte]
                have hrv : st.nodeOf[r]? = some v := by
                  rcases hlrNode l r hnd with h1 | h2
                  · rw [← hno] at h1; rw [h1] at hlf; simp at hlf
                  · exact h2
                obtain ⟨_, hrepR, hscR⟩ := hs.nodeOfSound r v hrv
                rcases hdisjOr with hxl | hxr
                · exact hxl
                · exact absurd ⟨by simpa [hrepR] using hxr, by simp [hscR]⟩ (hvUnsat x)
            have hstepSurv : ∀ (surv : Nat),
                (∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept surv)) →
                P (if (s.nodeOf[surv]?).any (s.clashed.getD · false) then
                    ({ s with clashed := s.clashed.set! u true }, u :: pend)
                  else if !(s.labels.getD u {}).contains surv then
                    ({ s with queue := s.queue.push u surv }, pend)
                  else (s, pend)) := by
              intro surv hsurv'
              by_cases hsurvCl : (s.nodeOf[surv]?).any (s.clashed.getD · false) = true
              · simp only [hsurvCl, ↓reduceIte]
                have huUnsat : ∀ x, ¬ nodePremise c i s.rep scopeOf u x := by
                  intro x hx
                  cases hns : s.nodeOf[surv]? with
                  | none => simp [hns] at hsurvCl
                  | some w =>
                    rw [hns] at hsurvCl; simp only [Option.any_some] at hsurvCl
                    obtain ⟨hwLt, hwRep, hwSc⟩ := hsS.nodeOfSound surv w hns
                    have hsx := hsurv' x (hrep ▸ hx)
                    exact hsS.clashedSound w hwLt hsurvCl x ⟨by simpa [hwRep] using hsx, by simp [hwSc]⟩
                have huLt' : u < s.clashed.size := by rw [hsS.clashedSize, hrep]; exact huLt
                refine ⟨{ hsS with
                  clashedSize := by simp [hsS.clashedSize]
                  clashedSound := by
                    intro w hw hclw x hx
                    by_cases huw : u = w
                    · subst huw; exact huUnsat x hx
                    · have hget : (s.clashed.set! u true).getD w false = s.clashed.getD w false := by
                        simp [Array.set!, Array.getD_eq_getD_getElem?, huw]
                      rw [hget] at hclw
                      exact hsS.clashedSound w hw hclw x hx
                }, hrep, hno, hdw, ?_⟩
                intro w hw
                rcases List.mem_cons.mp hw with rfl | htl
                · refine ⟨hrep ▸ huLt, ?_⟩
                  simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
                · obtain ⟨hwlt, hwcl⟩ := hp w htl
                  refine ⟨hwlt, ?_⟩
                  by_cases huw : u = w
                  · subst huw
                    simp [Array.set!, Array.getD_eq_getD_getElem?, huLt']
                  · simpa [Array.set!, Array.getD_eq_getD_getElem?, huw] using hwcl
              · have hsurvClf : (s.nodeOf[surv]?).any (s.clashed.getD · false) = false :=
                  Bool.eq_false_iff.mpr hsurvCl
                simp only [hsurvClf, Bool.false_eq_true, ↓reduceIte]
                by_cases hlabS : (s.labels.getD u {}).contains surv = true
                · simp only [hlabS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨hsS, hrep, hno, hdw, hp⟩
                · have hlabSf : (s.labels.getD u {}).contains surv = false :=
                    Bool.eq_false_iff.mpr hlabS
                  simp only [hlabSf, Bool.not_false, ↓reduceIte]
                  refine ⟨{ hsS with queueSound := (workQueue_push_sound
                      (P := fun u' l => u' < s.rep.size ∧ ∀ x, nodePremise c i s.rep scopeOf u' x → holds i x (c.concept l))
                      hsS.queueSound.1 hsS.queueSound.2
                      ⟨hrep ▸ huLt, fun x hx => hsurv' x (hrep ▸ hx)⟩) }, hrep, hno, hdw, hp⟩
            exact hstepSurv surviving hsurv
          | _ => exact ⟨hsS, hrep, hno, hdw, hp⟩
      obtain ⟨hs2, hrep2, _, _, hp2⟩ := hdisj _ _ hpred
      have hrec := ih _ _ hs2 hp2
      exact ⟨hrec.1, hrec.2.trans hrep2⟩

theorem closeClashes_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) :
    StateSoundWith c i spec (st.closeClashes c.table c.index) scopeOf ∧
    (st.closeClashes c.table c.index).rep = st.rep := by
  unfold State.closeClashes
  dsimp only
  let isNom (k : Nat) : Bool := match c.table.nodes.getD k .top with | .atom (.nom _ true) => true | _ => false
  have hisNom : ∀ k, isNom k = true → ∃ a, c.concept k = .nom a true := by
    intro k hk
    dsimp only [isNom] at hk
    cases hnd : c.table.nodes.getD k .top with
    | atom cpt =>
      cases cpt with
      | nom a pos =>
        cases pos with
        | true =>
          have hklt : k < c.table.nodes.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
          have hok := c.wf.nodes k hklt
          unfold Table.NodeOK at hok
          have hnk : c.table.nodes[k]? = some (.atom (.nom a true)) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hklt, Option.getD_some] at hnd
            rw [Array.getElem?_eq_getElem hklt, hnd]
          rw [hnk] at hok
          cases hck : c.table.concepts[k]? with
          | none => rw [hck] at hok; exact absurd hok id
          | some ck =>
            rw [hck] at hok
            exact ⟨a, by rw [c.concept_eq_of_getElem? hck, hok]⟩
        | false => simp [hnd] at hk
      | _ => simp [hnd] at hk
    | _ => simp [hnd] at hk
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.out = st.out ∧
    s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.nodeOf = st.nodeOf ∧
    s.universals = st.universals ∧ s.loops = st.loops
  have hclashSet : ∀ (s : State) (v : Nat), P s → v < s.rep.size →
      (∀ x, ¬ nodePremise c i s.rep scopeOf v x) →
      P { s with clashed := s.clashed.set! v true } := by
    intro s v ⟨hsS, hrep, hout, hlab, hll, hno, huniv, hlo⟩ hv hunsat
    refine ⟨{ hsS with
      clashedSize := by simp [hsS.clashedSize]
      clashedSound := by
        intro u hu hcl x hx
        by_cases huv : u = v
        · subst huv; exact hunsat x hx
        · have hne : v ≠ u := fun h => huv h.symm
          have hget : (s.clashed.set! v true).getD u false = s.clashed.getD u false := by
            simp [Array.set!, Array.getD_eq_getD_getElem?, hne]
          rw [hget] at hcl
          exact hsS.clashedSound u hu hcl x hx
    }, hrep, hout, hlab, hll, hno, huniv, hlo⟩
  have hfinish : ∀ sFinal, P sFinal →
      StateSoundWith c i spec
        (if (!sFinal.clashed.any id) = true then pure (f := Id) sFinal
         else pure (f := Id) (propagateClashes c.table (sFinal.rep.size + 1)
           ((List.range sFinal.rep.size).filter (sFinal.clashed.getD · false)) sFinal)).run scopeOf ∧
      (if (!sFinal.clashed.any id) = true then pure (f := Id) sFinal
       else pure (f := Id) (propagateClashes c.table (sFinal.rep.size + 1)
         ((List.range sFinal.rep.size).filter (sFinal.clashed.getD · false)) sFinal)).run.rep = st.rep := by
    intro sFinal ⟨hsF, hrepF, _, _, _, _, _, _⟩
    split
    · simp only [Id.run_pure]; exact ⟨hsF, hrepF⟩
    · simp only [Id.run_pure]
      have hpend : ∀ v ∈ (List.range sFinal.rep.size).filter (sFinal.clashed.getD · false),
          v < sFinal.rep.size ∧ sFinal.clashed.getD v false = true := by
        intro v hv
        obtain ⟨hvR, hvCl⟩ := List.mem_filter.mp hv
        exact ⟨List.mem_range.mp hvR, hvCl⟩
      have hprop := propagateClashes_sound c i spec (sFinal.rep.size + 1) _ sFinal scopeOf hsF hpend
      exact ⟨hprop.1, hprop.2.trans hrepF⟩
  split
  · refine id_bind_inv P (fun s => StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep) ?_ hfinish
    apply forIn_range_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro v _ hvLt s0 hs0
    have hAfter1 : ∀ (s1 : State), P s1 →
        stepInv P (if (c.table.nodes.any fun nd => match nd with | .max _ _ _ => true | _ => false) = true then
          do
            let mut st := s1
            for upper in st.labelList.getD v #[] do
              let .max m r d := c.table.nodes.getD upper .top | continue
              let lab := st.labels.getD v {}
              if m == 0 && (st.loops.getD v {}).contains r && lab.contains d then
                st := { st with clashed := st.clashed.set! v true }
              for (edge : WitnessEdge) in st.out.getD v #[] do
                if !(c.index.superRoles.getD edge.role #[]).contains r then continue
                let forced := if m == 0 then (st.labels.getD edge.target {}).contains d
                  else edge.filler == d ||
                    (st.nodeOf[edge.filler]?).any (fun w => (st.labels.getD w {}).contains d) ||
                    (st.scopeFor c.index v edge.role).contains d
                if decide (edge.count > m) && forced then st := { st with clashed := st.clashed.set! v true }
            pure (ForInStep.yield st)
        else pure (ForInStep.yield s1) : Id _).run := by
      intro s1 hs1
      split
      · refine id_bind_inv P (stepInv P) ?_ (fun s2 hs2 => by simp only [Id.run_pure]; exact hs2)
        apply forIn_array_inv (P := P) hs1
        intro upper hupper s hsS
        have hupper0 : upper ∈ (st.labelList.getD v #[]).toList := hs1.2.2.2.2.1 ▸ hupper
        cases hnd : c.table.nodes.getD upper .top with
        | max m r d =>
          have hupperLt : upper < c.table.nodes.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd
          have hok := c.wf.nodes upper hupperLt
          unfold Table.NodeOK at hok
          have hnu : c.table.nodes[upper]? = some (.max m r d) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hupperLt, Option.getD_some] at hnd
            rw [Array.getElem?_eq_getElem hupperLt, hnd]
          rw [hnu] at hok
          have hmaxH : ∀ x, nodePremise c i st.rep scopeOf v x →
              ¬ AtLeast (m + 1) (fun y => holdsOriented i (c.role r) x y ∧ holds i y (c.concept d)) := by
            intro x hx
            have hu := hs.labelListSound hvLt hupper0 x hx
            cases hcu : c.table.concepts[upper]? with
            | none => rw [hcu] at hok; exact absurd hok id
            | some cu =>
              rw [hcu] at hok
              obtain ⟨_, rr, cd, hrr, hcd, rfl⟩ := hok
              rw [c.concept_eq_of_getElem? hcu] at hu
              rw [c.role_eq_of_getElem? hrr, c.concept_eq_of_getElem? hcd]
              exact hu
          -- First check loop clash (m == 0 ∧ loop r ∧ d ∈ lab)
          have hsAfterLoop : P (if (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = true
              then { s with clashed := s.clashed.set! v true } else s) := by
            by_cases hlc : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = true
            · simp only [hlc, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hlc
              obtain ⟨⟨hm0, hrLoop⟩, hdLab⟩ := hlc
              subst hm0
              apply hclashSet s v hsS (hsS.2.1 ▸ hvLt)
              intro x hx
              have hx0 := hsS.2.1 ▸ hx
              have hxx := hsS.1.loopsSound v (hsS.2.1 ▸ hvLt) r (Std.HashSet.contains_iff_mem.mp hrLoop) x hx
              have hdx := hsS.1.labelsSound v (hsS.2.1 ▸ hvLt) d (Std.HashSet.contains_iff_mem.mp hdLab) x hx
              exact hmaxH x hx0 ⟨[x], rfl, by simp, by simp [hxx, hdx]⟩
            · have hlcf : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = false :=
                Bool.eq_false_iff.mpr hlc
              simp only [hlcf, Bool.false_eq_true, ↓reduceIte]; exact hsS
          -- Now inner loop over edges
          have hloopInner : ∀ (sA : State), P sA →
              P (ForIn.forIn (m := Id) (sA.out.getD v #[]) sA fun edge sB =>
                if !((c.index.superRoles.getD edge.role #[]).contains r) then pure (ForInStep.yield sB)
                else
                  let forced := if m == 0 then (sB.labels.getD edge.target {}).contains d
                    else edge.filler == d ||
                      (sB.nodeOf[edge.filler]?).any (fun w => (sB.labels.getD w {}).contains d) ||
                      (sB.scopeFor c.index v edge.role).contains d
                  if decide (edge.count > m) && forced then
                    pure (ForInStep.yield { sB with clashed := sB.clashed.set! v true })
                  else pure (ForInStep.yield sB)).run := by
            intro sA hsA
            apply forIn_array_inv (P := P) hsA
            intro edge hedge sB hsB
            have hedge0 : edge ∈ (st.out.getD v #[]).toList := hsA.2.2.1 ▸ hedge
            by_cases hsub : (c.index.superRoles.getD edge.role #[]).contains r = true
            · simp only [hsub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hcf : (decide (edge.count > m) &&
                  (if m == 0 then (sB.labels.getD edge.target {}).contains d
                    else edge.filler == d ||
                      (sB.nodeOf[edge.filler]?).any (fun w => (sB.labels.getD w {}).contains d) ||
                      (sB.scopeFor c.index v edge.role).contains d)) = true
              · simp only [hcf, ↓reduceIte, Id.run_pure]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
                obtain ⟨hgtM, hforced⟩ := hcf
                apply hclashSet sB v hsB (hsB.2.1 ▸ hvLt)
                intro x hx
                have hx0 := hsB.2.1 ▸ hx
                by_cases hm0 : m = 0
                · subst hm0
                  simp only [beq_self_eq_true, ↓reduceIte] at hforced
                  obtain ⟨y, hy⟩ := hs.outGroupSound v hvLt edge.group ⟨edge, hedge0, rfl⟩ x hx0
                  obtain ⟨hrE, _, hnpT⟩ := hy edge hedge0 rfl
                  have htlt : edge.target < st.rep.size := (hs.outCountSound v hvLt edge hedge0).1
                  have hrR := c.index_superRoles_sound i hm (mem_of_contains_array hsub) x y hrE
                  have hdY := hs.labelsSound edge.target htlt d
                    (Std.HashSet.contains_iff_mem.mp (hsB.2.2.2.1 ▸ hforced)) y hnpT
                  exact hmaxH x hx0 ⟨[y], rfl, by simp, by simp [hrR, hdY]⟩
                · have hm0f : (m == 0) = false := beq_false_of_ne hm0
                  simp only [hm0f, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hforced
                  have hcnt := (hs.outCountSound v hvLt edge hedge0).2.2 x hx0
                  have hcntM1 : AtLeast (m + 1) (fun y => holdsOriented i (c.role edge.role) x y ∧ holds i y (c.concept edge.filler)) :=
                    atLeast_of_le hcnt (by omega)
                  apply hmaxH x hx0
                  apply atLeast_mono (Nat.le_refl _) _ hcntM1
                  intro y ⟨hrE, hfY⟩
                  refine ⟨c.index_superRoles_sound i hm (mem_of_contains_array hsub) x y hrE, ?_⟩
                  rcases hforced with (h1 | h2) | h3
                  · rw [← beq_iff_eq.mp h1]; exact hfY
                  · cases hnf : sB.nodeOf[edge.filler]? with
                    | none => rw [hnf] at h2; simp at h2
                    | some w =>
                      rw [hnf] at h2; simp only [Option.any_some] at h2
                      obtain ⟨hwLt, hwRep, hwSc⟩ := hsB.1.nodeOfSound edge.filler w hnf
                      exact hsB.1.labelsSound w hwLt d (Std.HashSet.contains_iff_mem.mp h2) y
                        ⟨by simpa [hwRep] using hfY, by simp [hwSc]⟩
                  · exact scopeFor_sound c i hm spec hsB.1 (hsB.2.1 ▸ hvLt)
                      (mem_of_contains_array h3) x hx y hrE
              · have hcff : (decide (edge.count > m) &&
                    (if m == 0 then (sB.labels.getD edge.target {}).contains d
                      else edge.filler == d ||
                        (sB.nodeOf[edge.filler]?).any (fun w => (sB.labels.getD w {}).contains d) ||
                        (sB.scopeFor c.index v edge.role).contains d)) = false :=
                  Bool.eq_false_iff.mpr hcf
                simp only [hcff, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hsB
            · have hsubf : (c.index.superRoles.getD edge.role #[]).contains r = false :=
                Bool.eq_false_iff.mpr hsub
              simp only [hsubf, Bool.not_false, ↓reduceIte, Id.run_pure]; exact hsB
          by_cases hlc : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = true
          · simp only [hlc, ↓reduceIte] at hsAfterLoop ⊢
            refine id_bind_inv P (stepInv P) (hloopInner _ hsAfterLoop)
              (fun sB hsB => by simp only [Id.run_pure]; exact hsB)
          · have hlcf : (m == 0 && (s.loops.getD v {}).contains r && (s.labels.getD v {}).contains d) = false :=
              Bool.eq_false_iff.mpr hlc
            simp only [hlcf, Bool.false_eq_true, ↓reduceIte] at hsAfterLoop ⊢
            refine id_bind_inv P (stepInv P) (hloopInner _ hsAfterLoop)
              (fun sB hsB => by simp only [Id.run_pure]; exact hsB)
        | _ => simp only [Id.run_pure]; exact hsS
      · simp only [Id.run_pure]; exact hs1
    split
    · refine id_bind_inv P (stepInv P) ?_ hAfter1
      -- Loop 1: Condition 5 (edge.count > 1 with forced nominal)
      apply forIn_array_inv (P := P) hs0
      intro edge hedge s hsS
      have hedge0 : edge ∈ (st.out.getD v #[]).toList := hs0.2.2.1 ▸ hedge
      by_cases hgt1 : decide (edge.count > 1) = true
      · simp only [hgt1, ↓reduceIte]
        have hgt1' : edge.count > 1 := of_decide_eq_true hgt1
        have hnomCheck : ∀ (fillerLabs : Array Nat),
            (∀ k ∈ fillerLabs.toList, ∃ w, s.nodeOf[edge.filler]? = some w ∧ k ∈ (s.labelList.getD w #[]).toList) →
            stepInv P (if (isNom edge.filler || fillerLabs.any isNom || (s.scopeFor c.index v edge.role).any isNom) = true then
              pure (f := Id) (ForInStep.yield { s with clashed := s.clashed.set! v true })
            else pure (f := Id) (ForInStep.yield s)).run := by
          intro fillerLabs hfl
          by_cases hnom : (isNom edge.filler || fillerLabs.any isNom || (s.scopeFor c.index v edge.role).any isNom) = true
          · simp only [hnom, ↓reduceIte, Id.run_pure]
            apply hclashSet s v hsS (hsS.2.1 ▸ hvLt)
            intro x hx
            have hcnt := (hs.outCountSound v hvLt edge hedge0).2.2 x (hsS.2.1 ▸ hx)
            simp only [Bool.or_eq_true] at hnom
            rcases hnom with (h1 | h2) | h3
            · obtain ⟨a, ha⟩ := hisNom edge.filler h1
              exact atLeast_two_singleton_false hcnt hgt1' (fun y hy => by simpa [ha, holds] using hy.2)
            · obtain ⟨idx, hidx, _, _, hkNom⟩ := Array.any_iff_exists.mp h2
              obtain ⟨w, hnf, hkW⟩ := hfl fillerLabs[idx] (Array.getElem_mem_toList hidx)
              obtain ⟨a, ha⟩ := hisNom fillerLabs[idx] hkNom
              obtain ⟨hwLt, hwRep, hwSc⟩ := hsS.1.nodeOfSound edge.filler w hnf
              exact atLeast_two_singleton_false hcnt hgt1' (fun y hy => by
                have hpremW : nodePremise c i s.rep scopeOf w y :=
                  ⟨by simpa [hwRep] using hy.2, by simp [hwSc]⟩
                have hky := hsS.1.labelListSound hwLt hkW y hpremW
                simpa [ha, holds] using hky)
            · obtain ⟨idx, hidx, _, _, hkNom⟩ := Array.any_iff_exists.mp h3
              obtain ⟨a, ha⟩ := hisNom (s.scopeFor c.index v edge.role)[idx] hkNom
              exact atLeast_two_singleton_false hcnt hgt1' (fun y hy => by
                have hky := scopeFor_sound c i hm spec hsS.1 (hsS.2.1 ▸ hvLt)
                  (Array.getElem_mem_toList hidx) x hx y hy.1
                simpa [ha, holds] using hky)
          · have hnomf : (isNom edge.filler || fillerLabs.any isNom || (s.scopeFor c.index v edge.role).any isNom) = false :=
              Bool.eq_false_iff.mpr hnom
            simp only [hnomf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hsS
        cases hnf : s.nodeOf[edge.filler]? with
        | some w => exact hnomCheck (s.labelList.getD w #[]) (fun k hk => ⟨w, hnf, hk⟩)
        | none => exact hnomCheck #[] (fun k hk => by simp at hk)
      · have hgt1f : decide (edge.count > 1) = false := Bool.eq_false_iff.mpr hgt1
        simp only [hgt1f, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact hsS
    · exact hAfter1 s0 hs0
  · exact hfinish st ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

