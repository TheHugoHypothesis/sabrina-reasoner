import Sabrina.Calculi.Saturation.Horn.Canonical.Builder
import Proofs.Calculi.Saturation.Horn.Canonical.UnravelModel

/-! Proofs about `Sabrina.Calculi.Saturation.Horn.Canonical.Builder`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-- Worker-count invariance for `checkAdjConsistent`, `checkCBCanonicalModel`, and `classifyHornCB`. -/
theorem checkAdjConsistent_workers_eq (m : CBCanonicalModel) (w : Nat) :
    checkAdjConsistent m w = checkAdjConsistent m 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkAdjConsistent, Bool.and_eq_true, allRangePar_iff]

theorem checkCBCanonicalModel_workers_eq (o : Ontology) (m : CBCanonicalModel) (w : Nat) :
    checkCBCanonicalModel o m w = checkCBCanonicalModel o m 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBCanonicalModel, Bool.and_eq_true, checkAdjConsistent_workers_eq, allRangePar_iff]

theorem classifyHornCB_workers_eq (o : Ontology) (namedClasses : List IRI)
    (w maxContexts maxCtxSize maxLinks : Nat) :
    classifyHornCB o namedClasses w maxContexts maxCtxSize maxLinks =
      classifyHornCB o namedClasses 1 maxContexts maxCtxSize maxLinks := by
  dsimp only [classifyHornCB]
  rw [checkCBSound_workers_eq, checkUnravelModel_workers_eq, checkCBCanonicalModel_workers_eq]
  have hall : ∀ (n : Nat) (f : Nat → Bool), allRangePar n f w = allRangePar n f 1 := fun n f => by
    apply Bool.eq_iff_iff.mpr
    simp only [allRangePar_iff]
  simp only [hall]

/-! ### 7. Soundness and completeness of `classifyHornCB` -/

private theorem cb_mem_foldl_insert (L : List IRI) (s0 : Std.HashSet IRI) (x : IRI) :
    x ∈ L.foldl (fun s c => s.insert c) s0 ↔ x ∈ s0 ∨ x ∈ L := by
  induction L generalizing s0 with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

private theorem cb_mem_foldl_push (a : IRI) (L : List IRI) (arr : Array (IRI × IRI)) (x : IRI × IRI) :
    x ∈ (L.foldl (fun arr b => arr.push (a, b)) arr).toList ↔ x ∈ arr.toList ∨ ∃ b ∈ L, x = (a, b) := by
  induction L generalizing arr with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons, ih, Array.toList_push, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | ⟨c, hc, rfl⟩)
      · exact .inl h
      · exact .inr ⟨b, List.mem_cons_self .., h⟩
      · exact .inr ⟨c, List.mem_cons_of_mem _ hc, rfl⟩
    · rintro (h | ⟨c, hc, rfl⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact .inl (.inr rfl)
        · exact .inr ⟨c, hc, rfl⟩

theorem mem_cbSubsArr {NC : List IRI} {uf : Std.HashSet IRI}
    {ks : Std.HashMap IRI (Std.HashSet IRI)} {a b : IRI} :
    (a, b) ∈ (cbSubsArr NC uf ks).toList ↔
      a ∈ NC ∧ (if uf.contains a then b ∈ NC else b ∈ ks.getD a {}) := by
  unfold cbSubsArr
  have key : ∀ (L : List IRI) (arr : Array (IRI × IRI)),
      (a, b) ∈ (L.foldl (fun arr a =>
        if uf.contains a then NC.foldl (fun arr b => arr.push (a, b)) arr
        else (ks.getD a {}).fold (fun arr b => arr.push (a, b)) arr) arr).toList ↔
      (a, b) ∈ arr.toList ∨ (a ∈ L ∧ (if uf.contains a then b ∈ NC else b ∈ ks.getD a {})) := by
    intro L
    induction L with
    | nil => intro arr; simp
    | cons c rest ih =>
      intro arr
      rw [List.foldl_cons, ih]
      have hstep : (a, b) ∈ (if uf.contains c then NC.foldl (fun arr b => arr.push (c, b)) arr
          else (ks.getD c {}).fold (fun arr b => arr.push (c, b)) arr).toList ↔
          (a, b) ∈ arr.toList ∨ (a = c ∧ (if uf.contains c then b ∈ NC else b ∈ ks.getD c {})) := by
        split
        · rw [cb_mem_foldl_push]
          constructor
          · rintro (h | ⟨d, hd, he⟩)
            · exact .inl h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact .inr ⟨rfl, hd⟩
          · rintro (h | ⟨rfl, hd⟩)
            · exact .inl h
            · exact .inr ⟨b, hd, rfl⟩
        · rw [Std.HashSet.fold_eq_foldl_toList, cb_mem_foldl_push]
          constructor
          · rintro (h | ⟨d, hd, he⟩)
            · exact .inl h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact .inr ⟨rfl, Std.HashSet.mem_toList.mp hd⟩
          · rintro (h | ⟨rfl, hd⟩)
            · exact .inl h
            · exact .inr ⟨b, Std.HashSet.mem_toList.mpr hd, rfl⟩
      rw [hstep, List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl, h⟩) | ⟨hr, h⟩)
        · exact .inl h
        · exact .inr ⟨.inl rfl, h⟩
        · exact .inr ⟨.inr hr, h⟩
      · rintro (h | ⟨rfl | hr, h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr ⟨hr, h⟩
  rw [key]; simp

/-- Every known subsumer is an output class and is entailed. -/
private theorem cbKnownSups_sound {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {nset : Std.HashSet IRI} (hnset : ∀ x, x ∈ nset ↔ x ∈ NC)
    {subs : List (IRI × IRI)} (hsubs : ∀ a b, (a, b) ∈ subs → Entails dm o [.subClassOf (.named a) (.named b)])
    {x y : IRI} (hy : y ∈ (cbKnownSups NC nset (nset.contains thing) subs).getD x {}) :
    y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)] := by
  have hrefl : ∀ a, Entails dm o [.subClassOf (.named a) (.named a)] := by
    rintro a i ⟨assign, hs⟩
    exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun _ h => h⟩
  have hthing : ∀ a, Entails dm o [.subClassOf (.named a) (.named thing)] := by
    rintro a i ⟨assign, hs⟩
    exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun z _ => (i.withAnonymous assign).thingExt z⟩
  let P (ks : Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
    ∀ x y, y ∈ ks.getD x {} → y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)]
  have hinit : ∀ (L : List IRI) (ks : Std.HashMap IRI (Std.HashSet IRI)), (∀ c ∈ L, c ∈ NC) → P ks →
      P (L.foldl (fun ks a => ks.insert a (cbInitSups (nset.contains thing) a)) ks) := by
    intro L
    induction L with
    | nil => intro ks _ h; exact h
    | cons c rest ih =>
      intro ks hL h
      apply ih _ (fun d hd => hL d (List.mem_cons_of_mem _ hd))
      intro x y hy
      rw [Std.HashMap.getD_insert] at hy
      split at hy
      · rename_i hcx
        have hcx' : c = x := beq_iff_eq.mp hcx
        subst hcx'
        unfold cbInitSups at hy
        dsimp only at hy
        have hc : c ∈ NC := hL c (List.mem_cons_self ..)
        split at hy
        · rename_i hT
          rcases Std.HashSet.mem_insert.mp hy with h1 | h1
          · have : thing = y := beq_iff_eq.mp h1
            subst this
            exact ⟨(hnset _).mp (Std.HashSet.contains_iff_mem.mp hT), hthing c⟩
          · rcases Std.HashSet.mem_insert.mp h1 with h2 | h2
            · have : c = y := beq_iff_eq.mp h2
              subst this; exact ⟨hc, hrefl c⟩
            · simp at h2
        · rcases Std.HashSet.mem_insert.mp hy with h2 | h2
          · have : c = y := beq_iff_eq.mp h2
            subst this; exact ⟨hc, hrefl c⟩
          · simp at h2
      · exact h x y hy
  have hadd : ∀ (L : List (IRI × IRI)) (ks : Std.HashMap IRI (Std.HashSet IRI)), (∀ ab ∈ L, ab ∈ subs) →
      P ks → P (L.foldl (cbAddSub nset) ks) := by
    intro L
    induction L with
    | nil => intro ks _ h; exact h
    | cons ab rest ih =>
      intro ks hL h
      apply ih _ (fun d hd => hL d (List.mem_cons_of_mem _ hd))
      unfold cbAddSub
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        intro x y hy
        rw [Std.HashMap.getD_alter] at hy
        split at hy
        · rename_i hax
          have hax' : ab.1 = x := beq_iff_eq.mp hax
          subst hax'
          simp only [Option.getD_some] at hy
          rcases Std.HashSet.mem_insert.mp hy with h1 | h1
          · have : ab.2 = y := beq_iff_eq.mp h1
            subst this
            exact ⟨(hnset _).mp (Std.HashSet.contains_iff_mem.mp hc.2),
              hsubs ab.1 ab.2 (hL ab (List.mem_cons_self ..))⟩
          · exact h ab.1 y (by rw [Std.HashMap.getD_eq_getD_getElem?]; exact h1)
        · exact h x y hy
      · exact h
  have hP := hadd subs _ (fun _ h => h)
    (hinit NC {} (fun _ h => h) (fun x y hy => by simp at hy))
  exact hP x y hy

/-- `owl:Thing`, when it is an output class, is a known subsumer of every output class. -/
private theorem thing_mem_cbKnownSups {NC : List IRI} {nset : Std.HashSet IRI}
    {subs : List (IRI × IRI)} (hT : nset.contains thing = true) {a : IRI} (ha : a ∈ NC) :
    thing ∈ (cbKnownSups NC nset (nset.contains thing) subs).getD a {} := by
  let Q (ks : Std.HashMap IRI (Std.HashSet IRI)) (S : IRI → Prop) : Prop :=
    ∀ x, S x → thing ∈ ks.getD x {}
  have hinit : ∀ (L : List IRI) (ks : Std.HashMap IRI (Std.HashSet IRI)) (S : IRI → Prop), Q ks S →
      Q (L.foldl (fun ks a => ks.insert a (cbInitSups (nset.contains thing) a)) ks)
        (fun x => S x ∨ x ∈ L) := by
    intro L
    induction L with
    | nil => intro ks S h x hx; simp at hx; exact h x hx
    | cons c rest ih =>
      intro ks S h
      have h' := ih (ks.insert c (cbInitSups (nset.contains thing) c)) (fun x => S x ∨ x = c) (by
        intro x hx
        rw [Std.HashMap.getD_insert]
        split
        · unfold cbInitSups; simp [hT]
        · rename_i hcx
          rcases hx with hx | rfl
          · exact h x hx
          · simp at hcx)
      intro x hx
      apply h' x
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl (.inr rfl)
        · exact .inr hx
  have hadd : ∀ (L : List (IRI × IRI)) (ks : Std.HashMap IRI (Std.HashSet IRI)) (x : IRI),
      thing ∈ ks.getD x {} → thing ∈ (L.foldl (cbAddSub nset) ks).getD x {} := by
    intro L
    induction L with
    | nil => intro ks x h; exact h
    | cons ab rest ih =>
      intro ks x h
      apply ih
      unfold cbAddSub
      split
      · rw [Std.HashMap.getD_alter]
        split
        · rename_i hax
          have hax' : ab.1 = x := beq_iff_eq.mp hax
          subst hax'
          simp only [Option.getD_some]
          exact Std.HashSet.mem_insert.mpr (.inr (by rw [← Std.HashMap.getD_eq_getD_getElem?]; exact h))
        · exact h
      · exact h
  exact hadd subs _ a (hinit NC {} (fun _ => False) (fun x hx => hx.elim) a (.inr ha))

private theorem mem_cbUnsatSet {nset : Std.HashSet IRI} {us : List IRI} {u : IRI}
    (h : u ∈ cbUnsatSet nset us) : u ∈ nset ∧ (u = nothing ∨ u ∈ us) := by
  unfold cbUnsatSet at h
  have key : ∀ (L : List IRI) (s : Std.HashSet IRI), u ∈ L.foldl
      (fun s u => if nset.contains u then s.insert u else s) s → u ∈ s ∨ (u ∈ nset ∧ u ∈ L) := by
    intro L
    induction L with
    | nil => intro s h; exact .inl h
    | cons c rest ih =>
      intro s h
      rcases ih _ h with h | ⟨hn, hr⟩
      · dsimp only at h
        split at h
        · rename_i hc
          rcases Std.HashSet.mem_insert.mp h with h | h
          · have : c = u := beq_iff_eq.mp h
            subst this
            exact .inr ⟨Std.HashSet.contains_iff_mem.mp hc, List.mem_cons_self ..⟩
          · exact .inl h
        · exact .inl h
      · exact .inr ⟨hn, List.mem_cons_of_mem _ hr⟩
  rcases key us _ h with h | ⟨hn, hr⟩
  · split at h
    · rename_i hc
      rcases Std.HashSet.mem_insert.mp h with h | h
      · have : nothing = u := beq_iff_eq.mp h
        subst this
        exact ⟨Std.HashSet.contains_iff_mem.mp hc, .inl rfl⟩
      · simp at h
    · simp at h
  · exact ⟨hn, .inr hr⟩

/-- What a covered class gives: it is flagged unsatisfiable, or a node of the model holds it and
    every output class at that node is a known subsumer. -/
private theorem cbCovers_spec {m : CBCanonicalModel} {wn : Std.HashMap IRI Nat}
    {nset us : Std.HashSet IRI} {ks : Std.HashMap IRI (Std.HashSet IRI)} {a : IRI}
    (h : cbCovers m wn nset us ks a = true) :
    (a = nothing ∨ us.contains a = true) ∨
    ∃ x, x < m.numNodes ∧ m.hasCls a x = true ∧
      ∀ b, (m.nodeClasses.getD x {}).contains b = true → nset.contains b = true →
        (ks.getD a {}).contains b = true := by
  unfold cbCovers at h
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    exact .inl hc
  · split at h
    · rename_i _ hT
      have hT' : a = thing := beq_iff_eq.mp hT
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨hn, hall⟩ := h
      refine .inr ⟨0, hn, by subst hT'; simp [CBCanonicalModel.hasCls], fun b hb hbn => ?_⟩
      rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
      · rw [hbn] at h; cases h
      · exact h
    · split at h
      · cases h
      · rename_i x _
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at h
        obtain ⟨⟨hx, ha⟩, hall⟩ := h
        refine .inr ⟨x, hx, ha, fun b hb hbn => ?_⟩
        rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
        · rw [hbn] at h; cases h
        · exact h

private theorem cbCoversUnravel_spec {g : UnravelGraph} {wn : Std.HashMap IRI Nat}
    {nset us : Std.HashSet IRI} {ks : Std.HashMap IRI (Std.HashSet IRI)} {a : IRI}
    (h : cbCoversUnravel g wn nset us ks a = true) :
    (a = nothing ∨ us.contains a = true) ∨
    ∃ x, x < g.numNodes ∧ g.hasCls a x = true ∧
      ∀ b, (g.nodeClasses.getD x {}).contains b = true → nset.contains b = true →
        (ks.getD a {}).contains b = true := by
  unfold cbCoversUnravel at h
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    exact .inl hc
  · split at h
    · rename_i _ hT
      have hT' : a = thing := beq_iff_eq.mp hT
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨hn, hall⟩ := h
      refine .inr ⟨0, hn, by subst hT'; simp [UnravelGraph.hasCls], fun b hb hbn => ?_⟩
      rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
      · rw [hbn] at h; cases h
      · exact h
    · split at h
      · cases h
      · rename_i x _
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at h
        obtain ⟨⟨hx, ha⟩, hall⟩ := h
        refine .inr ⟨x, hx, ha, fun b hb hbn => ?_⟩
        rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
        · rw [hbn] at h; cases h
        · exact h

/-- Shared completeness assembly from any certified witness model (`CBCanonicalModel` or `UnravelGraph`). -/
private theorem cbHierarchy_sound_complete_of_model {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {nset us : Std.HashSet IRI} {ks : Std.HashMap IRI (Std.HashSet IRI)}
    {numNodes : Nat} {nodeClasses : Array (Std.HashSet IRI)}
    (hsatO : Satisfiable dm o)
    (hnset : ∀ x, x ∈ nset ↔ x ∈ NC)
    (hKs : ∀ x y, y ∈ ks.getD x {} → y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)])
    (hUs : ∀ u ∈ us, Entails dm o [.subClassOf (.named u) (.named nothing)])
    (hThingKs : ∀ a ∈ NC, nset.contains thing = true → thing ∈ ks.getD a {})
    (hM : ∀ a b, Entails dm o [.subClassOf (.named a) (.named b)] → ∀ x, x < numNodes →
      (if a == thing then true else if a == nothing then false else (nodeClasses.getD x {}).contains a) = true →
      (if b == thing then true else if b == nothing then false else (nodeClasses.getD x {}).contains b) = true)
    (hcov : ∀ a ∈ NC, (a = nothing ∨ us.contains a = true) ∨
      ∃ x, x < numNodes ∧
        (if a == thing then true else if a == nothing then false else (nodeClasses.getD x {}).contains a) = true ∧
        ∀ b, (nodeClasses.getD x {}).contains b = true → nset.contains b = true →
          (ks.getD a {}).contains b = true) :
    let h := buildCBHierarchy NC ks us
    (h.consistent = false → ¬ Satisfiable dm o) ∧
    (h.consistent = true →
      Satisfiable dm o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ NC ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ NC ∧ b ∈ NC ∧ Entails dm o [.subClassOf (.named a) (.named b)])) := by
  have hLive : ∀ a ∈ NC, a ≠ nothing → us.contains a = false →
      ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] ∧
      ∀ b ∈ NC, Entails dm o [.subClassOf (.named a) (.named b)] → b ∈ ks.getD a {} := by
    intro a ha haN haU
    rcases hcov a ha with hc | ⟨x, hx, hax, hall⟩
    · rcases hc with hc | hc
      · exact absurd hc haN
      · rw [haU] at hc; cases hc
    refine ⟨fun he => ?_, fun b hb he => ?_⟩
    · have := hM a nothing he x hx hax
      simp [thing, nothing] at this
    · have hbx := hM a b he x hx hax
      by_cases hbT : b = thing
      · subst hbT
        exact hThingKs a ha (Std.HashSet.contains_iff_mem.mpr ((hnset _).mpr hb))
      · by_cases hbN : b = nothing
        · subst hbN; simp [thing, nothing] at hbx
        · have hbx' : (nodeClasses.getD x {}).contains b = true := by
            simpa [hbT, hbN] using hbx
          exact Std.HashSet.contains_iff_mem.mp
            (hall b hbx' (Std.HashSet.contains_iff_mem.mpr ((hnset _).mpr hb)))
  have hunsIff : ∀ c ∈ NC, ((c == nothing || us.contains c) = true ↔
      Entails dm o [.subClassOf (.named c) (.named nothing)]) := by
    intro c hc
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have : c = nothing := beq_iff_eq.mp h
        subst this
        rintro i ⟨assign, hs⟩
        exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun _ h => h⟩
      · exact hUs c (Std.HashSet.contains_iff_mem.mp h)
    · intro he
      by_cases hN : c = nothing
      · simp [hN]
      · cases hU : us.contains c with
        | true => simp
        | false => exact absurd he (hLive c hc hN hU).1
  have hent_of_unsat : ∀ a b, Entails dm o [.subClassOf (.named a) (.named nothing)] →
      Entails dm o [.subClassOf (.named a) (.named b)] := by
    rintro a b he i hm
    obtain ⟨assign, hq⟩ := he i hm
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    exact absurd (hq _ (List.mem_singleton_self _) x hx) ((i.withAnonymous assign).nothingExt x)
  refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, fun c => ?_, fun a b => ?_⟩⟩
  · simp only [buildCBHierarchy, List.mem_filter]
    constructor
    · rintro ⟨hc, hu⟩; exact ⟨hc, (hunsIff c hc).mp hu⟩
    · rintro ⟨hc, he⟩; exact ⟨hc, (hunsIff c hc).mpr he⟩
  · simp only [buildCBHierarchy]
    rw [mem_cbSubsArr]
    have huf : ∀ a, (List.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI)
        (List.filter (fun c => c == nothing || us.contains c) NC)).contains a = true ↔
        a ∈ NC ∧ (a == nothing || us.contains a) = true := by
      intro a
      rw [Std.HashSet.contains_iff_mem, cb_mem_foldl_insert, List.mem_filter]
      simp
    constructor
    · rintro ⟨ha, hb⟩
      split at hb
      · rename_i hu
        obtain ⟨-, hu⟩ := (huf a).mp hu
        exact ⟨ha, hb, hent_of_unsat a b ((hunsIff a ha).mp hu)⟩
      · obtain ⟨hbM, he⟩ := hKs a b hb
        exact ⟨ha, hbM, he⟩
    · rintro ⟨ha, hb, he⟩
      refine ⟨ha, ?_⟩
      split
      · exact hb
      · rename_i hu
        have hu' : ¬ (a ∈ NC ∧ (a == nothing || us.contains a) = true) := fun h => hu ((huf a).mpr h)
        simp only [Bool.or_eq_true, beq_iff_eq, not_and, not_or] at hu'
        obtain ⟨haN, haU⟩ := hu' ha
        exact (hLive a ha haN (by simpa using haU)).2 b hb he

/-- `classifyHornCB` is sound and complete for every datatype map. -/
theorem classifyHornCB_sound_complete {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {numWorkers maxContexts maxCtxSize maxLinks : Nat} {h : ClassHierarchy}
    (hcls : classifyHornCB o NC numWorkers maxContexts maxCtxSize maxLinks = some h) :
    (h.consistent = false → ¬ Satisfiable dm o) ∧
    (h.consistent = true →
      Satisfiable dm o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ NC ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ NC ∧ b ∈ NC ∧ Entails dm o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyHornCB at hcls
  dsimp only at hcls
  split at hcls
  · cases hcls
  split at hcls
  · cases hcls
  rename_i hpure
  split at hcls
  · cases hcls
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hchk
  generalize hcertDef : saturateHornSHI (extractHornSHIQ o)
    (max maxContexts ((extractHornSHIQ o).table.classes.size * 4)) maxCtxSize
    (max maxLinks ((extractHornSHIQ o).table.classes.size * 32)) = cert at hcls hchk
  have hUns : ∀ u ∈ extractNamedUnsats (extractHornSHIQ o) cert,
      Entails dm o [.subClassOf (.named u) (.named nothing)] :=
    fun u hu => extractNamedUnsats_sound hchk hu
  have hSubs : ∀ a b, (a, b) ∈ extractNamedSubs (extractHornSHIQ o) cert →
      Entails dm o [.subClassOf (.named a) (.named b)] :=
    fun a b hab => extractNamedSubs_sound hchk hab
  split at hcls
  · -- `owl:Thing` is unsatisfiable: inconsistent.
    rename_i hT
    simp only [Option.some.injEq] at hcls
    subst hcls
    refine ⟨fun _ => ?_, fun hc => by cases hc⟩
    rintro ⟨i, hm⟩
    obtain ⟨assign, hq⟩ := hUns thing (List.contains_iff_mem.mp hT) i hm
    let x : i.Object := Classical.choice i.objectNonempty
    exact (i.withAnonymous assign).nothingExt x
      (hq _ (List.mem_singleton_self _) x ((i.withAnonymous assign).thingExt x))
  have hnset : ∀ x, x ∈ NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) ↔ x ∈ NC := by
    intro x; rw [cb_mem_foldl_insert]; simp
  generalize hnsDef : NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) = nset at hcls hnset
  generalize hksDef : cbKnownSups NC nset (nset.contains thing)
    (extractNamedSubs (extractHornSHIQ o) cert) = ks at hcls
  generalize husDef : cbUnsatSet nset (extractNamedUnsats (extractHornSHIQ o) cert) = us at hcls
  have hKs : ∀ x y, y ∈ ks.getD x {} → y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)] := by
    intro x y hy; rw [← hksDef] at hy; exact cbKnownSups_sound hnset hSubs hy
  have hUs : ∀ u ∈ us, Entails dm o [.subClassOf (.named u) (.named nothing)] := by
    intro u hu
    rw [← husDef] at hu
    rcases (mem_cbUnsatSet hu).2 with rfl | hu
    · rintro i ⟨assign, hs⟩
      exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun _ h => h⟩
    · exact hUns u hu
  have hThingKs : ∀ a ∈ NC, nset.contains thing = true → thing ∈ ks.getD a {} := by
    intro a ha hT; rw [← hksDef]; exact thing_mem_cbKnownSups hT ha
  split at hcls
  · -- Fast path: infinite unravelled canonical model
    rename_i hunr
    split at hcls
    rotate_left
    · cases hcls
    rename_i hcov
    simp only [Option.some.injEq] at hcls
    subst hcls
    generalize hgw : buildUnravelGraph o (extractHornSHIQ o) cert = gw at hunr hcov
    obtain ⟨hne, hsat⟩ := checkUnravelModel_sound (dm := dm) hunr
    have hcov' := (allRangePar_iff _ _ numWorkers).mp hcov
    refine cbHierarchy_sound_complete_of_model (numNodes := gw.1.numNodes) (nodeClasses := gw.1.nodeClasses)
      ⟨_, satisfies_models hsat⟩ hnset hKs hUs hThingKs ?_ ?_
    · intro a b he x hx ha
      obtain ⟨assign, hq⟩ := he _ (satisfies_models hsat)
      exact hq _ (List.mem_singleton_self _) (UnravelNode.mkRoot ⟨x, hx⟩) ha
    · intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have h1 := hcov' idx (by simpa using hidx)
      have h2 : cbCoversUnravel gw.1 gw.2 nset us ks NC[idx] = true := by
        simpa [List.getElem?_toArray, hidx] using h1
      exact cbCoversUnravel_spec h2
  · -- Fallback: finite `CBCanonicalModel`
    split at hcls
    · cases hcls
    rename_i hmod
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hmod
    split at hcls
    rotate_left
    · cases hcls
    rename_i hcov
    simp only [Option.some.injEq] at hcls
    subst hcls
    generalize hmw : buildCBCanonicalModel o (extractHornSHIQ o) cert = mw at hmod hcov
    obtain ⟨hne, hsat⟩ := checkCBCanonicalModel_sound (dm := dm) hmod
    have hcov' := (allRangePar_iff _ _ numWorkers).mp hcov
    refine cbHierarchy_sound_complete_of_model (numNodes := mw.1.numNodes) (nodeClasses := mw.1.nodeClasses)
      ⟨_, satisfies_models hsat⟩ hnset hKs hUs hThingKs ?_ ?_
    · intro a b he x hx ha
      obtain ⟨assign, hq⟩ := he _ (satisfies_models hsat)
      exact hq _ (List.mem_singleton_self _) ⟨x, hx⟩ ha
    · intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have h1 := hcov' idx (by simpa using hidx)
      have h2 : cbCovers mw.1 mw.2 nset us ks NC[idx] = true := by
        simpa [List.getElem?_toArray, hidx] using h1
      exact cbCovers_spec h2

end Sabrina.OWL2.HornCB
