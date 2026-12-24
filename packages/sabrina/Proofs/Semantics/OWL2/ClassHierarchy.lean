import Sabrina.Semantics.OWL2.ClassHierarchy
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Frontend.IO.FunctionalSyntax
import Proofs.Semantics.OWL2.QueryEntailment
import Proofs.Semantics.OWL2.StrictTyping

/-! Proofs about `Sabrina.Semantics.OWL2.ClassHierarchy`. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

@[simp] theorem ClassHierarchy.subsumptions_mk {c : Bool} {cls unsat : List IRI} {ps : List (IRI × IRI)}
    {eqs : List (List IRI)} {dps : List (IRI × List IRI)} :
    (ClassHierarchy.mk c cls unsat ps [] eqs dps).subsumptions = ps := rfl

theorem ClassHierarchy.mem_subsumptions {h : ClassHierarchy} {a b : IRI} :
    (a, b) ∈ h.subsumptions ↔ (a, b) ∈ h.pairs ∨ a ∈ h.bots ∧ b ∈ h.classes := by
  unfold ClassHierarchy.subsumptions
  split
  · rename_i he; simp [he]
  · rename_i c cs he
    rw [he, List.mem_append, List.mem_flatMap]
    refine or_congr_right ⟨?_, fun ⟨ha, hb⟩ => ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩
    rintro ⟨x, hx, hm⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨hx, hy⟩

theorem ClassHierarchy.mem_filterMap_subsumptionsFrom {α : Type} {h : ClassHierarchy} {p : IRI → Bool}
    {f : IRI × IRI → Option α} (hf : ∀ x y, f x = some y → p x.1 = true) {y : α} :
    y ∈ (h.subsumptionsFrom p).filterMap f ↔ y ∈ h.subsumptions.filterMap f := by
  have key : ∀ x, f x = some y → (x ∈ h.subsumptionsFrom p ↔ x ∈ h.subsumptions) := fun ⟨a, b⟩ hx => by
    rw [ClassHierarchy.mem_subsumptions, ClassHierarchy.subsumptionsFrom, List.mem_append, List.mem_flatMap]
    refine or_congr_right ⟨?_, fun ⟨ha, hb⟩ =>
      ⟨a, List.mem_filter.mpr ⟨ha, hf _ _ hx⟩, List.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩
    rintro ⟨x, hx, hm⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨(List.mem_filter.mp hx).1, hy⟩
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, (key x h2).mp h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, (key x h2).mpr h1, h2⟩⟩

private theorem mem_dedupIRIs {xs : List IRI} {x : IRI} (h : x ∈ dedupIRIs xs) : x ∈ xs := by
  unfold dedupIRIs at h
  have key : ∀ (L : List IRI) (acc : Std.HashSet IRI × Array IRI),
      x ∈ (L.foldl (fun (acc : Std.HashSet IRI × Array IRI) x =>
        if !acc.1.contains x then (acc.1.insert x, acc.2.push x) else acc) acc).2.toList →
      x ∈ acc.2.toList ∨ x ∈ L := by
    intro L
    induction L with
    | nil => intro acc h; exact .inl h
    | cons y rest ih =>
      intro acc h
      rcases ih _ h with h | h
      · dsimp only at h
        split at h
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact .inl h
          · exact .inr (List.mem_cons_self ..)
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases key xs _ h with h | h
  · simp at h
  · exact h

private theorem dedupIRIs_mem {xs : List IRI} {x : IRI} (h : x ∈ xs) : x ∈ dedupIRIs xs := by
  unfold dedupIRIs
  have key : ∀ (L : List IRI) (acc : Std.HashSet IRI × Array IRI),
      (∀ y, acc.1.contains y = true → y ∈ acc.2.toList) → (x ∈ acc.2.toList ∨ x ∈ L) →
      x ∈ (L.foldl (fun (acc : Std.HashSet IRI × Array IRI) x =>
        if !acc.1.contains x then (acc.1.insert x, acc.2.push x) else acc) acc).2.toList := by
    intro L
    induction L with
    | nil => intro acc _ h; simpa using h
    | cons y rest ih =>
      intro acc hinv h
      rw [List.foldl_cons]
      cases hy : acc.1.contains y with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ih _ hinv ?_
        rcases h with h | h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl (hinv _ hy)
          · exact .inr h
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        refine ih _ (fun z hz => ?_) ?_
        · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hz
          rcases hz with rfl | hz
          · simp
          · simp [hinv z hz]
        · rcases h with h | h
          · exact .inl (by simp [h])
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl (by simp)
            · exact .inr h
  exact key xs _ (fun y hy => by simp at hy) (.inr h)

theorem mem_dedupIRIs_iff {xs : List IRI} {x : IRI} : x ∈ dedupIRIs xs ↔ x ∈ xs :=
  ⟨mem_dedupIRIs, dedupIRIs_mem⟩

theorem dedupIRIs_nodup (xs : List IRI) : (dedupIRIs xs).Nodup := by
  unfold dedupIRIs
  have key : ∀ (L : List IRI) (acc : Std.HashSet IRI × Array IRI),
      (∀ y, y ∈ acc.2.toList → acc.1.contains y = true) → acc.2.toList.Nodup →
      (L.foldl (fun (acc : Std.HashSet IRI × Array IRI) x =>
        if !acc.1.contains x then (acc.1.insert x, acc.2.push x) else acc) acc).2.toList.Nodup := by
    intro L
    induction L with
    | nil => intro acc _ h; exact h
    | cons y rest ih =>
      intro acc hinv hnd
      rw [List.foldl_cons]
      cases hy : acc.1.contains y with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih _ hinv hnd
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        refine ih _ (fun z hz => ?_) ?_
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
          rcases hz with hz | rfl
          · exact .inr (hinv z hz)
          · exact .inl rfl
        · rw [Array.toList_push, List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb hab => ?_⟩
          rw [List.mem_singleton.mp hb] at hab
          rw [hab] at ha
          rw [hinv y ha] at hy
          cases hy
  exact key xs _ (by simp) (by simp)

theorem mem_collectNamedClasses {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {c : IRI} : c ∈ collectNamedClasses o decls ↔ (c ≠ thing ∧ c ≠ nothing) ∧
      ((∃ a ∈ o, c ∈ axiomClasses a) ∨ ∃ d ∈ decls, d.kind = .cls ∧ d.iri = c) := by
  unfold collectNamedClasses
  rw [show ∀ xs : List IRI, c ∈ dedupIRIs xs ↔ c ∈ xs from
    fun xs => ⟨mem_dedupIRIs, dedupIRIs_mem⟩]
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, bne_iff_ne,
    ne_eq, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq]
  constructor
  · rintro (⟨h, hc⟩ | ⟨d, hd, ⟨⟨hk, h1⟩, h2⟩, rfl⟩)
    · exact ⟨hc, .inl h⟩
    · exact ⟨⟨h1, h2⟩, .inr ⟨d, hd, hk, rfl⟩⟩
  · rintro ⟨hc, h | ⟨d, hd, hk, rfl⟩⟩
    · exact .inl ⟨h, hc⟩
    · exact .inr ⟨d, hd, ⟨⟨hk, hc.1⟩, hc.2⟩, rfl⟩

/-- The named classes are never `owl:Thing` or `owl:Nothing`. -/
theorem ne_of_mem_collectNamedClasses {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {c : IRI} (h : c ∈ collectNamedClasses o decls) : c ≠ thing ∧ c ≠ nothing := by
  unfold collectNamedClasses at h
  rcases List.mem_append.mp (mem_dedupIRIs h) with h | h
  · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.2
  · obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp h
    split at hd
    · rename_i hc
      simp only [Option.some.injEq] at hd
      subst hd
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨hc.1.2, hc.2⟩
    · cases hd

/-- `decidesSubsumption_iff` needing the solver to be sound only on the witness ontology. -/
theorem decidesSubsumption_iff_on {dm : DatatypeMap} {solve : Ontology → Option Bool}
    {o : Ontology} {a b : IRI}
    (hsolve : ∀ {s}, solve (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o) =
      some s → (s = true ↔
        Satisfiable dm (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o)))
    {res : Bool} (h : decidesSubsumption solve o a b = some res) :
    res = true ↔ Entails dm o [.subClassOf (.named a) (.named b)] := by
  simp only [decidesSubsumption, Option.map_eq_some_iff] at h
  obtain ⟨sat, hsat, rfl⟩ := h
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named b)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))) := rfl
  have hcnt := counterexample_sat_iff (dm := dm) o hneg
  cases sat with
  | false =>
    simp only [Bool.not_false, true_iff]
    exact Classical.byContradiction fun hne =>
      Bool.noConfusion ((hsolve hsat).mpr (hcnt.mpr hne))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact hcnt.mp ((hsolve hsat).mp rfl)

theorem decidesSubsumption_iff {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {o : Ontology} {a b : IRI} {res : Bool}
    (h : decidesSubsumption solve o a b = some res) :
    res = true ↔ Entails dm o [.subClassOf (.named a) (.named b)] :=
  decidesSubsumption_iff_on hsolve h

/-- `decidesInstance_iff` needing the solver to be sound only on the counter-assertion ontology. -/
theorem decidesInstance_iff_on {dm : DatatypeMap} {solve : Ontology → Option Bool}
    {o : Ontology} {c ind : IRI}
    (hsolve : ∀ {s}, solve (.classAssertion (.complement (.named c)) (.named ind) :: o) = some s →
      (s = true ↔ Satisfiable dm (.classAssertion (.complement (.named c)) (.named ind) :: o)))
    {res : Bool} (h : decidesInstance solve o c ind = some res) :
    res = true ↔ Entails dm o [.classAssertion (.named c) (.named ind)] := by
  simp only [decidesInstance, Option.map_eq_some_iff] at h
  obtain ⟨sat, hsat, rfl⟩ := h
  have hneg : negateQueryAxiom (.classAssertion (.named c) (.named ind)) =
      some (.classAssertion (.complement (.named c)) (.named ind)) := rfl
  have hcnt := counterexample_sat_iff (dm := dm) o hneg
  cases sat with
  | false =>
    simp only [Bool.not_false, true_iff]
    exact Classical.byContradiction fun hne =>
      Bool.noConfusion ((hsolve hsat).mpr (hcnt.mpr hne))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact hcnt.mp ((hsolve hsat).mp rfl)

theorem decidesInstance_iff {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {o : Ontology} {c ind : IRI} {res : Bool}
    (h : decidesInstance solve o c ind = some res) :
    res = true ↔ Entails dm o [.classAssertion (.named c) (.named ind)] :=
  decidesInstance_iff_on hsolve h

theorem SolvesQueriesOf.of_all {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o)) (o : Ontology) :
    SolvesQueriesOf dm solve o :=
  ⟨hsolve, fun _ _ _ h => hsolve h, fun _ _ _ h => hsolve h⟩

private theorem filterMOption_mem_iff {α : Type} {p : α → Option Bool} {P : α → Prop}
    (hp : ∀ {x b}, p x = some b → (b = true ↔ P x))
    {xs ys : List α} (h : filterMOption p xs = some ys) :
    ∀ x, x ∈ ys ↔ x ∈ xs ∧ P x := by
  induction xs generalizing ys with
  | nil =>
    simp only [filterMOption, Option.some.injEq] at h; subst h
    intro x; simp
  | cons a xs ih =>
    simp only [filterMOption, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rest, hrest, rfl⟩ := h
    have ih' := ih hrest
    intro x
    cases b with
    | true =>
      simp only [↓reduceIte, List.mem_cons, ih']
      have hPa : P a := (hp hb).mp rfl
      constructor
      · rintro (rfl | ⟨hx, hPx⟩)
        · exact ⟨Or.inl rfl, hPa⟩
        · exact ⟨Or.inr hx, hPx⟩
      · rintro ⟨rfl | hx, hPx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hPx⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih', List.mem_cons]
      have hnPa : ¬ P a := fun hP => Bool.noConfusion ((hp hb).mpr hP)
      constructor
      · rintro ⟨hx, hPx⟩; exact ⟨Or.inr hx, hPx⟩
      · rintro ⟨rfl | hx, hPx⟩
        · exact absurd hPx hnPa
        · exact ⟨hx, hPx⟩

/-- Soundness and completeness of `classifyOntologyWith` from a solver that is exact on the
    ontologies it is called on. -/
theorem classifyOntologyWith_sound_complete_on {dm : DatatypeMap} {solve : Ontology → Option Bool}
    {o : Ontology} (hS : SolvesQueriesOf dm solve o) {namedClasses : List IRI} {h : ClassHierarchy}
    (hcls : classifyOntologyWith solve o namedClasses = some h) :
    (h.consistent = false → ¬ Satisfiable dm o) ∧
    (h.consistent = true →
      Satisfiable dm o ∧
      (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails dm o [.subClassOf (.named a) (.named b)])) := by
  simp only [classifyOntologyWith, Option.bind_eq_some_iff] at hcls
  obtain ⟨cons, hcons, hrest⟩ := hcls
  cases cons with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hrest
    subst hrest
    exact ⟨fun _ hsat => Bool.noConfusion ((hS.1 hcons).mpr hsat), fun hc => by cases hc⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hrest
    obtain ⟨unsat, hunsat, subs, hsubs, rfl⟩ := hrest
    refine ⟨(fun hc => by cases hc), fun _ => ⟨(hS.1 hcons).mp rfl, ?_, ?_⟩⟩
    · exact filterMOption_mem_iff (fun h => decidesSubsumption_iff_on (hS.2.1 _ _) h) hunsat
    · intro a b
      have hm := filterMOption_mem_iff (P := fun p : IRI × IRI =>
          Entails dm o [.subClassOf (.named p.1) (.named p.2)])
        (fun {p b} hp => decidesSubsumption_iff_on (hS.2.1 _ _) hp) hsubs (a, b)
      simpa [mem_orderedPairs_iff, and_assoc] using hm

/-- Kernel-checked soundness and completeness theorem for `classifyOntologyWith`. -/
theorem classifyOntologyWith_sound_complete {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {o : Ontology} {namedClasses : List IRI} {h : ClassHierarchy}
    (hcls : classifyOntologyWith solve o namedClasses = some h) :
    (h.consistent = false → ¬ Satisfiable dm o) ∧
    (h.consistent = true →
      Satisfiable dm o ∧
      (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails dm o [.subClassOf (.named a) (.named b)])) :=
  classifyOntologyWith_sound_complete_on (SolvesQueriesOf.of_all hsolve o) hcls

private theorem mapMOption_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : mapMOption f xs = some ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) := by
  induction xs generalizing ys with
  | nil =>
    simp only [mapMOption, Option.some.injEq] at h; subst h
    exact ⟨(fun _ hy => by cases hy), (fun _ hx => by cases hx)⟩
  | cons a xs ih =>
    simp only [mapMOption, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rest, hrest, rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := ih hrest
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨x, hx, hfx⟩ := ih1 y hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨y, hy, hfx⟩ := ih2 x hx'; exact ⟨y, List.mem_cons_of_mem _ hy, hfx⟩

/-- Soundness and completeness of `realizeOntologyWith` from a solver that is exact on the
    ontologies it is called on. -/
theorem realizeOntologyWith_sound_complete_on {dm : DatatypeMap} {solve : Ontology → Option Bool}
    {o : Ontology} (hS : SolvesQueriesOf dm solve o) {namedClasses namedInds : List IRI}
    {r : RealizationResult}
    (hreal : realizeOntologyWith solve o namedClasses namedInds = some r) :
    (r.consistent = false → ¬ Satisfiable dm o) ∧
    (r.consistent = true →
      Satisfiable dm o ∧
      ∀ e ∈ r.entries,
        e.individual ∈ namedInds ∧
        (∀ c, c ∈ e.allTypes ↔ c ∈ namedClasses ∧ Entails dm o [.classAssertion (.named c) (.named e.individual)]) ∧
        (∀ c ∈ e.directTypes, c ∈ e.allTypes)) := by
  simp only [realizeOntologyWith, Option.bind_eq_some_iff] at hreal
  obtain ⟨hier, hcls, hrest⟩ := hreal
  have ⟨hunsatCls, hsatCls⟩ := classifyOntologyWith_sound_complete_on hS hcls
  cases hcon : hier.consistent with
  | false =>
    rw [hcon] at hrest
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hrest
    subst hrest
    exact ⟨fun _ => hunsatCls hcon, fun hc => by cases hc⟩
  | true =>
    rw [hcon] at hrest
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hrest
    obtain ⟨entries, hentries, rfl⟩ := hrest
    refine ⟨(fun hc => by cases hc), fun _ => ⟨(hsatCls hcon).1, fun e he => ?_⟩⟩
    obtain ⟨ind, hind, hfe⟩ := (mapMOption_mem hentries).1 e he
    simp only [Option.map_eq_some_iff] at hfe
    obtain ⟨ts, hts, rfl⟩ := hfe
    refine ⟨hind, filterMOption_mem_iff (fun h => decidesInstance_iff_on (hS.2.2 _ _) h) hts,
      fun c hc => ?_⟩
    exact (List.mem_filter.mp hc).1

/-- Kernel-checked soundness and completeness theorem for `realizeOntologyWith`. -/
theorem realizeOntologyWith_sound_complete {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {o : Ontology} {namedClasses namedInds : List IRI} {r : RealizationResult}
    (hreal : realizeOntologyWith solve o namedClasses namedInds = some r) :
    (r.consistent = false → ¬ Satisfiable dm o) ∧
    (r.consistent = true →
      Satisfiable dm o ∧
      ∀ e ∈ r.entries,
        e.individual ∈ namedInds ∧
        (∀ c, c ∈ e.allTypes ↔ c ∈ namedClasses ∧ Entails dm o [.classAssertion (.named c) (.named e.individual)]) ∧
        (∀ c ∈ e.directTypes, c ∈ e.allTypes)) :=
  realizeOntologyWith_sound_complete_on (SolvesQueriesOf.of_all hsolve o) hreal

end Sabrina.OWL2.Classification
