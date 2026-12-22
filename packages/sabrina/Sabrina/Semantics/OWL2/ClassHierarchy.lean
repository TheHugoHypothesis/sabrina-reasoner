import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Semantics.OWL2.QueryEntailment
import Std.Data.HashSet
import Sabrina.Semantics.OWL2.StrictTyping

/-! # Classification and realization: result types and reduction to entailment

    `ClassHierarchy` and `RealizationResult` are the outputs of classification and realization.
    `classifyOntologyWith` and `realizeOntologyWith` compute them from any decision function for
    satisfiability, and `classifyOntologyWith_sound_complete` / `realizeOntologyWith_sound_complete`
    prove them correct whenever that function is (the reduction of named-class subsumption and
    instance checking to (un)satisfiability). Engines and procedures share these types. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ### 1. Named Class & Named Individual Extraction -/

/-- `xs` without repetitions, in order of first occurrence. -/
def dedupIRIs (xs : List IRI) : List IRI :=
  (xs.foldl (fun (acc : Std.HashSet IRI × Array IRI) x =>
    if !acc.1.contains x then (acc.1.insert x, acc.2.push x) else acc) ({}, #[])).2.toList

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

/-- Collect all non-built-in named classes appearing in `o` or explicit `decls`. -/
def collectNamedClasses (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := []) : List IRI :=
  let fromOnt := (o.flatMap axiomClasses).filter fun c => c != thing && c != nothing
  let fromDecls := decls.filterMap fun d =>
    if d.kind == .cls && d.iri != thing && d.iri != nothing then some d.iri else none
  dedupIRIs (fromOnt ++ fromDecls)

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

private def indNamedIRIs : Individual → List IRI
  | .named i => [i]
  | .anonymous _ _ => []

private def classNamedIndIRIs : ClassExpr → List IRI
  | .named _ => []
  | .complement c => classNamedIndIRIs c
  | .intersection a b | .union a b => classNamedIndIRIs a ++ classNamedIndIRIs b
  | .oneOf inds => inds.flatMap indNamedIRIs
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    classNamedIndIRIs c
  | .objectValue _ a => indNamedIRIs a
  | _ => []

private def axiomNamedIndIRIs : Axiom → List IRI
  | .subClassOf a b => classNamedIndIRIs a ++ classNamedIndIRIs b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classNamedIndIRIs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c | .hasKey c _ _ =>
    classNamedIndIRIs c
  | .sameIndividuals inds | .differentIndividuals inds => inds.flatMap indNamedIRIs
  | .classAssertion c a => classNamedIndIRIs c ++ indNamedIRIs a
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b => indNamedIRIs a ++ indNamedIRIs b
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => indNamedIRIs a
  | _ => []

/-- Collect all named individuals appearing in `o` or explicit `decls`. -/
def collectNamedIndividuals (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := []) : List IRI :=
  let fromOnt := o.flatMap axiomNamedIndIRIs
  let fromDecls := decls.filterMap fun d =>
    if d.kind == .namedIndividual then some d.iri else none
  dedupIRIs (fromOnt ++ fromDecls)

/-! ### 2. Certified Classification Data Structures & Algorithm -/

/-- A classification. The classifiers decide `consistent`, `unsatisfiable` and `subsumptions` and
    leave `equivalences` and `directParents` empty; `ClassHierarchy.answer` derives those two from
    the subsumptions, with a proof, wherever they are printed or used. -/
structure ClassHierarchy where
  consistent : Bool
  classes : List IRI
  unsatisfiable : List IRI
  /-- All verified entailed pairs `(sub, sup)` among `classes`. -/
  subsumptions : List (IRI × IRI)
  /-- Equivalence classes of mutually subsuming satisfiable named classes. -/
  equivalences : List (List IRI) := []
  /-- Transitive-reduction direct superclasses for each named class. -/
  directParents : List (IRI × List IRI) := []
  deriving Repr

/-- Exact semantic check for `o ⊨ SubClassOf(a, b)` via any sound & complete
    consistency solver `solve`. -/
def decidesSubsumption (solve : Ontology → Option Bool) (o : Ontology) (a b : IRI) : Option Bool :=
  (solve (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o)).map (!·)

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

/-- Check `o ⊨ ClassAssertion(c, ind)` via any sound & complete consistency solver. -/
def decidesInstance (solve : Ontology → Option Bool) (o : Ontology) (c ind : IRI) : Option Bool :=
  (solve (.classAssertion (.complement (.named c)) (.named ind) :: o)).map (!·)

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

/-- `solve` is sound and complete on `o` and on every ontology the classifier and the realizer
    pass it for `o`: the subsumption witnesses and the instance counter-assertions. -/
def SolvesQueriesOf (dm : DatatypeMap) (solve : Ontology → Option Bool) (o : Ontology) : Prop :=
  (∀ {s}, solve o = some s → (s = true ↔ Satisfiable dm o)) ∧
  (∀ a b : IRI, ∀ {s},
    solve (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o) = some s →
    (s = true ↔ Satisfiable dm (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: o))) ∧
  (∀ c ind : IRI, ∀ {s}, solve (.classAssertion (.complement (.named c)) (.named ind) :: o) = some s →
    (s = true ↔ Satisfiable dm (.classAssertion (.complement (.named c)) (.named ind) :: o)))

theorem SolvesQueriesOf.of_all {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o)) (o : Ontology) :
    SolvesQueriesOf dm solve o :=
  ⟨hsolve, fun _ _ _ h => hsolve h, fun _ _ _ h => hsolve h⟩

private def filterMOption {α : Type} (p : α → Option Bool) : List α → Option (List α)
  | [] => some []
  | x :: xs =>
    (p x).bind fun b =>
      (filterMOption p xs).map fun rest => if b then x :: rest else rest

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

/-- Certified full TBox classification with any exact consistency solver `solve`. -/
def classifyOntologyWith (solve : Ontology → Option Bool) (o : Ontology)
    (namedClasses : List IRI) : Option ClassHierarchy :=
  (solve o).bind fun consistent =>
    if !consistent then
      some {
        consistent := false
        classes := namedClasses
        unsatisfiable := namedClasses
        subsumptions := []
        equivalences := []
        directParents := []
      }
    else
      (filterMOption (fun c => decidesSubsumption solve o c nothing) namedClasses).bind fun unsat =>
        let allPairs := orderedPairs namedClasses
        (filterMOption (fun (a, b) => decidesSubsumption solve o a b) allPairs).map fun subs =>
          { consistent := true, classes := namedClasses, unsatisfiable := unsat
            subsumptions := subs }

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

/-! ### 3. ABox Realization -/

structure IndividualTypes where
  individual : IRI
  allTypes : List IRI
  directTypes : List IRI
  deriving Repr

structure RealizationResult where
  consistent : Bool
  individuals : List IRI
  entries : List IndividualTypes
  deriving Repr

private def computeDirectTypes (types : List IRI) (subs : List (IRI × IRI)) : List IRI :=
  let strictSub (a b : IRI) : Bool := subs.contains (a, b) && !subs.contains (b, a)
  types.filter fun c => !types.any fun moreSpec => strictSub moreSpec c

private def mapMOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => (f x).bind fun y => (mapMOption f xs).map (y :: ·)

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

/-- Certified ABox realization: for every named individual in `namedInds`, computes
    all entailed named classes from `namedClasses` and the minimal (most specific)
    direct types under the ontology's subsumption preorder. -/
def realizeOntologyWith (solve : Ontology → Option Bool) (o : Ontology)
    (namedClasses namedInds : List IRI) : Option RealizationResult :=
  (classifyOntologyWith solve o namedClasses).bind fun hier =>
    if !hier.consistent then
      some { consistent := false, individuals := namedInds, entries := [] }
    else
      (mapMOption (fun ind =>
        (filterMOption (fun c => decidesInstance solve o c ind) namedClasses).map fun ts =>
          { individual := ind
            allTypes := ts
            directTypes := computeDirectTypes ts hier.subsumptions }) namedInds).map fun entries =>
        { consistent := true, individuals := namedInds, entries := entries }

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
