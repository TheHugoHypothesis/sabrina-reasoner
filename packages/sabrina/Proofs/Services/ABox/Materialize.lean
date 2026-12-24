import Sabrina.Services.ABox.Materialize
import Proofs.Procedures.Classification.Hierarchy
import Proofs.Procedures.Classification.Taxonomy
import Proofs.Strategy.Pipeline.Runtime
import Proofs.Frontend.IO.RDF.OWLMapping
import Proofs.Frontend.IO.RDF.Graph
import Proofs.Semantics.OWL2.StrictTyping
import Proofs.Semantics.OWL2.HierarchyFacts

/-! Proofs about `Sabrina.Services.ABox.Materialize`. -/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Classification
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping
open Sabrina.OWL2.RDF.Serialize
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

theorem dedupList_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    x ∈ dedupList xs → x ∈ xs := by
  induction xs with
  | nil => intro h; cases h
  | cons a tl ih =>
    intro h
    simp only [dedupList] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih htl)

private theorem anyBranchSat_iff {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (o : Ontology) (branches : List Ontology)
    (hsolve : ∀ br ∈ branches, ∀ {b}, solve (br ++ o) = some b → (b = true ↔ Satisfiable dm (br ++ o)))
    {res : Bool}
    (h : anyBranchSat solve o branches = some res) :
    res = true ↔ ∃ b ∈ branches, Satisfiable dm (b ++ o) := by
  induction branches generalizing res with
  | nil =>
    simp only [anyBranchSat, Option.some.injEq] at h
    subst h; simp
  | cons hd tl ih =>
    simp only [anyBranchSat] at h
    cases hhd : solve (hd ++ o) with
    | none => simp [hhd] at h
    | some bhd =>
      cases bhd with
      | true =>
        simp only [hhd, Option.some.injEq] at h
        subst h
        exact ⟨fun _ => ⟨hd, List.mem_cons_self .., (hsolve hd (List.mem_cons_self ..) hhd).mp rfl⟩, fun _ => rfl⟩
      | false =>
        simp only [hhd] at h
        have htl := ih (fun br hbr => hsolve br (List.mem_cons_of_mem _ hbr)) h
        have hnot : ¬ Satisfiable dm (hd ++ o) := fun hs =>
          Bool.noConfusion ((hsolve hd (List.mem_cons_self ..) hhd).mpr hs)
        constructor
        · intro hr
          obtain ⟨b, hb, hsat⟩ := htl.mp hr
          exact ⟨b, List.mem_cons_of_mem _ hb, hsat⟩
        · rintro ⟨b, hb, hsat⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd hsat hnot
          · exact htl.mpr ⟨b, hb', hsat⟩

/-- `decidesAxiomEntails_iff` needing the solver to be sound only on the negation branches. -/
theorem decidesAxiomEntails_iff_on {dm : DatatypeMap} {solve : Ontology → Option Bool}
    {o : Ontology} {ax : Axiom}
    (hsolve : ∀ {bs}, negateQueryBranches o ax = some bs → ∀ br ∈ bs, ∀ {b},
      solve (br ++ o) = some b → (b = true ↔ Satisfiable dm (br ++ o)))
    {res : Bool}
    (h : decidesAxiomEntails solve o ax = some res) :
    res = true ↔ Entails dm o [ax] := by
  simp only [decidesAxiomEntails, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨branches, hneg, b, hb, rfl⟩ := h
  have hcnt := counterexample_branches_sat_iff (dm := dm) o hneg
  have hbs := anyBranchSat_iff o branches (hsolve hneg) hb
  cases b with
  | false =>
    simp only [Bool.not_false, true_iff]
    exact Classical.byContradiction fun hne =>
      Bool.noConfusion (hbs.mpr (hcnt.mpr hne))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact hcnt.mp (hbs.mp rfl)

theorem decidesAxiomEntails_iff {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {o : Ontology} {ax : Axiom} {res : Bool}
    (h : decidesAxiomEntails solve o ax = some res) :
    res = true ↔ Entails dm o [ax] :=
  decidesAxiomEntails_iff_on (fun _ _ _ _ hb => hsolve hb) h

private theorem filterEntailedAxioms_sound {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {o : Ontology} {cands kept : List Axiom}
    (h : filterEntailedAxioms solve o cands = some kept) :
    ∀ a ∈ kept, a ∈ cands ∧ Entails dm o [a] := by
  induction cands generalizing kept with
  | nil =>
    simp only [filterEntailedAxioms, Option.some.injEq] at h
    subst h; intro a ha; cases ha
  | cons ax rest ih =>
    simp only [filterEntailedAxioms, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, restKept, hrest, rfl⟩ := h
    have ih' := ih hrest
    intro a ha
    cases b with
    | true =>
      simp only [↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | htl
      · exact ⟨List.mem_cons_self .., (decidesAxiomEntails_iff hsolve hb).mp rfl⟩
      · exact ⟨List.mem_cons_of_mem _ (ih' a htl).1, (ih' a htl).2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      exact ⟨List.mem_cons_of_mem _ (ih' a ha).1, (ih' a ha).2⟩

private theorem classHolds_named_equiv {dm : DatatypeMap} (o : Ontology) (cs : List IRI)
    (hsub : ∀ a ∈ cs, ∀ b ∈ cs, Entails dm o [.subClassOf (.named a) (.named b)]) :
    Entails dm o [.equivalentClasses (cs.map .named)] := by
  intro i hmod
  refine satisfies_models fun q hq => ?_
  simp only [List.mem_singleton] at hq
  subst hq
  intro ca hca cb hcb x
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hca
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hcb
  constructor
  · intro hx
    obtain ⟨assign, hs⟩ := hsub a ha b hb i hmod
    have h1 := hs _ (List.mem_singleton.mpr rfl) x
    exact h1 hx
  · intro hx
    obtain ⟨assign, hs⟩ := hsub b hb a ha i hmod
    have h1 := hs _ (List.mem_singleton.mpr rfl) x
    exact h1 hx

theorem entails_to_axiomHolds_of_noAnon {dm : DatatypeMap} {o : Ontology} {a : Axiom}
    (hno : axiomAnonDocs a = []) (hent : Entails dm o [a])
    {i : Interpretation dm} {assign : String → String → i.Object}
    (hsat : satisfies (i.withAnonymous assign) o) :
    axiomHolds (i.withAnonymous assign) a := by
  obtain ⟨assign', hs'⟩ := hent i ⟨assign, hsat⟩
  have hholds : axiomHolds (i.withAnonymous assign') a := hs' a (List.mem_singleton.mpr rfl)
  exact (axiomHolds_withAnonymous_agree i (a1 := assign) (a2 := assign')
    (fun d hd => by simp [hno] at hd)).mpr hholds

private theorem dataAssertionCandidates_noAnon {o : Ontology} {decls : List EntityDecl}
    {inds : List IRI} {a : Axiom} (h : a ∈ dataAssertionCandidates o decls inds) :
    axiomAnonDocs a = [] := by
  unfold dataAssertionCandidates at h
  obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, hl⟩ := List.mem_flatMap.mp hs
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
  rfl

theorem mem_writtenPairs {hier : ClassHierarchy} {opts : MaterializeOptions} {a b : IRI}
    (h : (a, b) ∈ writtenPairs hier opts) : (a, b) ∈ hier.subsumptions := by
  unfold writtenPairs at h
  split at h
  · exact (ClassHierarchy.mem_satSubsumptions.mp h).1
  · exact h

/-- A pair that is left out belongs to a class written as unsatisfiable. -/
theorem writtenPairs_or_unsat {hier : ClassHierarchy} (opts : MaterializeOptions) {a b : IRI}
    (h : (a, b) ∈ hier.subsumptions) :
    (a, b) ∈ writtenPairs hier opts ∨ opts.includeUnsatisfiable = true ∧ a ∈ hier.unsatisfiable := by
  unfold writtenPairs
  split
  · rename_i ho
    by_cases ha : a ∈ hier.unsatisfiable
    · exact .inr ⟨ho, ha⟩
    · exact .inl (ClassHierarchy.mem_satSubsumptions.mpr ⟨h, ha⟩)
  · exact .inl h

theorem unsat_mem_materializedClassAxioms {hier : ClassHierarchy} {opts : MaterializeOptions} {c : IRI}
    (ho : opts.includeUnsatisfiable = true) (hc : c ∈ hier.unsatisfiable) :
    Axiom.subClassOf (.named c) (.named nothing) ∈ materializedClassAxioms hier opts := by
  simp only [materializedClassAxioms, ho, ↓reduceIte, List.mem_append]
  exact .inr (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem materializedClassAxioms_sound {dm : DatatypeMap} {o : Ontology}
    {namedClasses : List IRI} {hier : ClassHierarchy} (opts : MaterializeOptions)
    (hunsat : ∀ c, c ∈ hier.unsatisfiable ↔ c ∈ namedClasses ∧ Entails dm o [.subClassOf (.named c) (.named nothing)])
    (hsub : ∀ a b, (a, b) ∈ hier.subsumptions ↔ a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails dm o [.subClassOf (.named a) (.named b)]) :
    ∀ a ∈ materializedClassAxioms hier opts, Entails dm o [a] ∧ axiomAnonDocs a = [] := by
  intro a ha
  simp only [materializedClassAxioms, List.mem_append] at ha
  rcases ha with (h1 | h2) | h3
  · -- subAxioms
    split at h1
    · obtain ⟨⟨x, y⟩, hxy, hif⟩ := List.mem_filterMap.mp h1
      split at hif; · cases hif
      simp only [Option.some.injEq] at hif; subst hif
      exact ⟨(hsub x y).mp (mem_writtenPairs hxy) |>.2.2, rfl⟩
    · split at h1
      · obtain ⟨⟨x, ps⟩, _, hbm⟩ := List.mem_flatMap.mp h1
        obtain ⟨y, _, hif⟩ := List.mem_filterMap.mp hbm
        split at hif; rotate_left; · cases hif
        rename_i hmem
        simp only [Option.some.injEq] at hif; subst hif
        exact ⟨(hsub x y).mp (mem_writtenPairs (by simpa using hmem)) |>.2.2, rfl⟩
      · cases h1
  · -- eqAxioms
    split at h2
    · obtain ⟨eq, _, hif⟩ := List.mem_filterMap.mp h2
      split at hif; rotate_left; · cases hif
      rename_i hcond
      simp only [Option.some.injEq] at hif; subst hif
      have hpair : ∀ x ∈ eq, ∀ y ∈ eq, Entails dm o [.subClassOf (.named x) (.named y)] := by
        intro x hx y hy
        have h2' := (Bool.and_eq_true ..).mp hcond |>.2
        have hx' := List.all_eq_true.mp h2' x hx
        have hy' := List.all_eq_true.mp hx' y hy
        exact (hsub x y).mp (mem_writtenPairs (by simpa using hy')) |>.2.2
      refine ⟨classHolds_named_equiv o eq hpair, ?_⟩
      simp only [axiomAnonDocs, List.flatMap_eq_nil_iff]
      intro c hc
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
      rfl
    · cases h2
  · -- unsatAxioms
    split at h3
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3
      exact ⟨(hunsat c).mp hc |>.2, rfl⟩
    · cases h3

theorem materializedTypeAxioms_sound {dm : DatatypeMap} {o : Ontology}
    {namedClasses : List IRI} {real : RealizationResult} (opts : MaterializeOptions)
    (hent : ∀ e ∈ real.entries,
      (∀ c, c ∈ e.allTypes ↔ c ∈ namedClasses ∧ Entails dm o [.classAssertion (.named c) (.named e.individual)]) ∧
      (∀ c ∈ e.directTypes, c ∈ e.allTypes)) :
    ∀ a ∈ materializedTypeAxioms real opts, Entails dm o [a] ∧ axiomAnonDocs a = [] := by
  intro a ha
  simp only [materializedTypeAxioms] at ha
  split at ha
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc
    exact ⟨((hent e he).1 c).mp hcm |>.2, rfl⟩
  · split at ha
    · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp ha
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc
      exact ⟨((hent e he).1 c).mp ((hent e he).2 c hcm) |>.2, rfl⟩
    · cases ha

/-- Kernel-checked soundness and conservative model-equivalence theorem for
    `materializeWith`:
    1. If inconsistent, `o` is genuinely unsatisfiable.
    2. If consistent, `o` is satisfiable, every inferred axiom is semantically
       entailed by `o` (and anonymous-individual-free), and whenever asserted
       axioms are retained (`opts.includeAsserted = true`), the materialized
       ontology has the exact same models as `o`. -/
theorem materializeWith_entailed {dm : DatatypeMap} {solve : Ontology → Option Bool}
    (hsolve : ∀ {o b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {o : Ontology} {decls : List EntityDecl} {opts : MaterializeOptions}
    {res : MaterializeResult}
    (hm : materializeWith solve o decls opts = some res) :
    (res.consistent = false → ¬ Satisfiable dm o) ∧
    (res.consistent = true →
      Satisfiable dm o ∧
      (∀ a ∈ res.inferredAxioms, Entails dm o [a] ∧ axiomAnonDocs a = []) ∧
      (opts.includeAsserted = true →
        ∀ i : Interpretation dm, models i res.materializedOntology ↔ models i o)) := by
  simp only [materializeWith, Option.bind_eq_some_iff] at hm
  obtain ⟨hier, hcls, hrest⟩ := hm
  have ⟨hunsatCls, hsatCls⟩ := classifyOntologyWith_sound_complete hsolve hcls
  cases hhc : hier.consistent with
  | false =>
    rw [hhc] at hrest
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hrest
    subst hrest
    exact ⟨fun _ => hunsatCls hhc, fun hc => by cases hc⟩
  | true =>
    rw [hhc] at hrest
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hrest
    obtain ⟨real, hreal, hrest2⟩ := hrest
    have ⟨hunsatReal, hsatReal⟩ := realizeOntologyWith_sound_complete hsolve hreal
    cases hrc : real.consistent with
    | false =>
      rw [hrc] at hrest2
      simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hrest2
      subst hrest2
      exact ⟨fun _ => hunsatReal hrc, fun hc => by cases hc⟩
    | true =>
      rw [hrc] at hrest2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hrest2
      obtain ⟨extraInferred, hextra, rfl⟩ := hrest2
      obtain ⟨hSat, hUnsat, hSub⟩ := hsatCls hhc
      obtain ⟨_, hEntReal⟩ := hsatReal hrc
      have hExtraSound := filterEntailedAxioms_sound hsolve hextra
      have hExtraNoAnon : ∀ a ∈ extraInferred, axiomAnonDocs a = [] := by
        intro a ha
        have hcand := (hExtraSound a ha).1
        simp only [List.mem_append] at hcand
        rcases hcand with ((h1 | h2) | h3) | h4
        · split at h1
          · obtain ⟨⟨r, s⟩, _, rfl⟩ := List.mem_map.mp h1; rfl
          · cases h1
        · split at h2
          · obtain ⟨r, _, h2a⟩ := List.mem_flatMap.mp h2
            obtain ⟨x, _, h2b⟩ := List.mem_flatMap.mp h2a
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp h2b
            rfl
          · cases h2
        · split at h3
          · obtain ⟨⟨x, y⟩, _, rfl⟩ := List.mem_map.mp h3; rfl
          · cases h3
        · split at h4
          · exact dataAssertionCandidates_noAnon h4
          · cases h4
      have hClsSound := materializedClassAxioms_sound opts hUnsat hSub
      have hTypSound := materializedTypeAxioms_sound opts (fun e he =>
        let h := hEntReal e he; ⟨h.2.1, h.2.2⟩)
      have hInfSound : ∀ a ∈ (dedupList (materializedClassAxioms hier opts ++
          materializedTypeAxioms real opts ++ extraInferred)).filter (fun ax => !o.contains ax),
          Entails dm o [a] ∧ axiomAnonDocs a = [] := by
        intro a ha
        have hmem := dedupList_mem (List.mem_filter.mp ha).1
        simp only [List.mem_append] at hmem
        rcases hmem with (h1 | h2) | h3
        · exact hClsSound a h1
        · exact hTypSound a h2
        · exact ⟨(hExtraSound a h3).2, hExtraNoAnon a h3⟩
      refine ⟨(fun hc => by cases hc), fun _ => ⟨hSat, hInfSound, fun hinc i => ?_⟩⟩
      simp only [hinc, ↓reduceIte]
      constructor
      · rintro ⟨assign, hsat⟩
        exact ⟨assign, fun a ha => hsat a (List.mem_append_left _ ha)⟩
      · rintro ⟨assign, hsat⟩
        refine ⟨assign, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ho | hi
        · exact hsat a ho
        · obtain ⟨hent, hno⟩ := hInfSound a hi
          exact entails_to_axiomHolds_of_noAnon hno hent hsat

theorem materializeReal_entailed {o : Ontology} {decls : List EntityDecl}
    {opts : MaterializeOptions} {res : MaterializeResult}
    (hm : materializeReal o decls opts = some res) :
    (res.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (res.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ a ∈ res.inferredAxioms, Entails realDatatypeMap o [a] ∧ axiomAnonDocs a = []) ∧
      (opts.includeAsserted = true →
        ∀ i : Interpretation realDatatypeMap, models i res.materializedOntology ↔ models i o)) :=
  materializeWith_entailed decideRealOntology_iff hm

theorem mem_directBy {pair : Axiom → Option (IRI × IRI)} {asserted inferred : List Axiom}
    {ax : Axiom} (h : ax ∈ directBy pair asserted inferred) : ax ∈ inferred := by
  unfold directBy at h
  dsimp only at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

theorem mem_selectSubProperties {opts : MaterializeOptions} {asserted inferred : List Axiom}
    {ax : Axiom} (h : ax ∈ selectSubProperties opts asserted inferred) : ax ∈ inferred := by
  unfold selectSubProperties at h
  dsimp only at h
  have hobj : ∀ {b : Axiom}, b ∈ (if opts.includeAllSubObjectProperties then inferred
      else directBy subPropPair asserted inferred) → b ∈ inferred := by
    intro b hb; split at hb
    · exact hb
    · exact mem_directBy hb
  split at h
  · exact hobj h
  · exact hobj (mem_directBy h)

/-! #### The direct filter loses nothing

`directBy_complete`: every model of the asserted axioms and the kept ones satisfies every inferred
axiom. A dropped `r ⊑ s` has a `t` with `r ⊑ t` and `t ⊑ s` entailed, and fewer properties lie
strictly between `r` and `t`, and between `t` and `s`, than between `r` and `s`; induction on that
count ends in kept or asserted axioms, and sub-properties compose. -/

private theorem countP_lt_of_witness {α : Type} {p q : α → Bool} :
    ∀ {l : List α} {t : α}, (∀ u ∈ l, p u = true → q u = true) → t ∈ l → q t = true →
      p t = false → l.countP p < l.countP q
  | [], _, _, ht, _, _ => absurd ht List.not_mem_nil
  | a :: l, t, hpq, ht, hqt, hpt => by
    have hrest : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun u hu => hpq u (List.mem_cons_of_mem _ hu)
    rcases List.mem_cons.mp ht with rfl | ht'
    · simp only [List.countP_cons, hqt, hpt, Bool.false_eq_true, ↓reduceIte]; omega
    · have ih := countP_lt_of_witness (fun u hu => hpq u (List.mem_cons_of_mem _ hu)) ht' hqt hpt
      simp only [List.countP_cons]
      cases hpa : p a
      · cases q a <;> simp <;> omega
      · simp [hpq a (List.mem_cons_self ..) hpa]; omega

private theorem mem_pairSupers_foldl (ps : List (IRI × IRI)) :
    ∀ (m : Std.HashMap IRI (List IRI)) (t s : IRI),
      s ∈ (ps.foldl (fun m (r, s) => m.alter r fun xs => some (s :: xs.getD [])) m).getD t [] ↔
        s ∈ m.getD t [] ∨ (t, s) ∈ ps := by
  induction ps with
  | nil => intro m t s; simp
  | cons p ps ih =>
    intro m t s
    obtain ⟨a, b⟩ := p
    rw [List.foldl_cons, ih, Std.HashMap.getD_alter]
    by_cases hat : a = t
    · subst hat
      simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, List.mem_cons,
        ← Std.HashMap.getD_eq_getD_getElem?, Prod.mk.injEq, true_and]
      constructor
      · rintro ((rfl | h) | h)
        · exact .inr (.inl rfl)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr h
    · have hne : (a == t) = false := beq_eq_false_iff_ne.mpr hat
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | ⟨rfl, -⟩ | h)
        · exact .inl h
        · exact absurd rfl hat
        · exact .inr h

theorem mem_pairSupers {ps : List (IRI × IRI)} {t s : IRI} :
    s ∈ (pairSupers ps).getD t [] ↔ (t, s) ∈ ps := by
  unfold pairSupers
  rw [mem_pairSupers_foldl]
  simp

/-- **The direct filter loses no information.** Let `Sub r s` be what a pair axiom means in an
    interpretation (`hsem`), transitively (`htrans`). In any interpretation where the asserted
    axioms and the kept ones hold, every inferred axiom holds. -/
theorem directBy_complete_on {d : DatatypeMap} (i : Interpretation d)
    {pair : Axiom → Option (IRI × IRI)} (Sub : IRI → IRI → Prop) (P : Axiom → Prop)
    (hP : ∀ ax r s, pair ax = some (r, s) → P ax)
    (hirr : ∀ ax r s, pair ax = some (r, s) → r ≠ s)
    (hsem : ∀ ax r s, pair ax = some (r, s) → (axiomHolds i ax ↔ Sub r s))
    (htrans : ∀ r t s, Sub r t → Sub t s → Sub r s)
    {asserted inferred : List Axiom}
    (hasr : ∀ ax ∈ asserted, P ax → axiomHolds i ax)
    (hout : ∀ ax ∈ directBy pair asserted inferred, P ax → axiomHolds i ax) :
    ∀ ax ∈ inferred, P ax → axiomHolds i ax := by
  unfold directBy at hout
  dsimp only at hout
  split at hout
  · exact hout
  rename_i hclosed
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hclosed
  -- Membership in the pair set and in the successor lists.
  generalize hps : (asserted ++ inferred).filterMap pair = ps at hout hclosed
  have hE : ∀ a b, (Std.HashSet.ofList ps).contains (a, b) = true ↔ (a, b) ∈ ps := by
    intro a b; rw [Std.HashSet.contains_ofList, List.contains_iff_mem]
  have hS : ∀ t s, s ∈ (pairSupers ps).getD t [] ↔ (t, s) ∈ ps := fun t s => mem_pairSupers
  have hps : ∀ r s, (r, s) ∈ ps ↔ ∃ ax ∈ asserted ++ inferred, pair ax = some (r, s) := by
    intro r s; rw [← hps, List.mem_filterMap]
  have hnrefl : ∀ t, (t, t) ∉ ps := by
    intro t ht
    obtain ⟨ax, -, hax⟩ := (hps t t).mp ht
    exact hirr ax t t hax rfl
  have hcl : ∀ r t s, (r, t) ∈ ps → (t, s) ∈ ps → r ≠ s → (r, s) ∈ ps := by
    intro r t s hrt hts hrs
    have h1 := List.all_eq_true.mp hclosed (r, t) hrt
    have h2 := List.all_eq_true.mp h1 s ((hS t s).mpr hts)
    rcases Bool.or_eq_true_iff.mp h2 with h | h
    · exact absurd (beq_iff_eq.mp h) hrs
    · exact (hE r s).mp h
  let between (r s : IRI) : Nat :=
    (ps.map Prod.fst).countP fun t =>
      (Std.HashSet.ofList ps).contains (r, t) && (Std.HashSet.ofList ps).contains (t, s)
  have key : ∀ n r s, between r s = n → (r, s) ∈ ps → Sub r s := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih
    · intro r s hn hrs
      obtain ⟨ax, hax, hpair⟩ := (hps r s).mp hrs
      rcases List.mem_append.mp hax with hax | hax
      · exact (hsem ax r s hpair).mp (hasr ax hax (hP ax r s hpair))
      by_cases hkept : ax ∈ inferred.filter fun ax => match pair ax with
          | some (r, s) => !(!((Std.HashSet.ofList ps).contains (r, s) &&
                (Std.HashSet.ofList ps).contains (s, r)) &&
              ((pairSupers ps).getD r []).any fun t =>
                t != r && t != s &&
                !((Std.HashSet.ofList ps).contains (t, r) && (Std.HashSet.ofList ps).contains (r, t)) &&
                !((Std.HashSet.ofList ps).contains (t, s) && (Std.HashSet.ofList ps).contains (s, t)) &&
                (Std.HashSet.ofList ps).contains (t, s))
          | none => true
      · exact (hsem ax r s hpair).mp (hout ax hkept (hP ax r s hpair))
      -- Dropped: an intermediate `t`.
      have hind := fun h => hkept (List.mem_filter.mpr ⟨hax, h⟩)
      simp only [hpair, Bool.not_eq_true'] at hind
      rw [imp_false, Bool.not_eq_false] at hind
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        bne_iff_ne, ne_eq] at hind
      obtain ⟨-, t, htS, ⟨⟨⟨htr, hts⟩, hntr⟩, hnts⟩, hEts⟩ := hind
      have hrt : (r, t) ∈ ps := (hS r t).mp htS
      have hts' : (t, s) ∈ ps := (hE t s).mp hEts
      have htmem : t ∈ ps.map Prod.fst := List.mem_map.mpr ⟨(t, s), hts', rfl⟩
      have hEtt : (Std.HashSet.ofList ps).contains (t, t) = false := by
        cases h : (Std.HashSet.ofList ps).contains (t, t)
        · rfl
        · exact absurd ((hE t t).mp h) (hnrefl t)
      have hlt1 : between r t < n := by
        rw [← hn]
        refine countP_lt_of_witness (fun u _ hu => ?_) htmem ?_ ?_
        · simp only [Bool.and_eq_true] at hu ⊢
          refine ⟨hu.1, (hE u s).mpr (hcl u t s ((hE u t).mp hu.2) hts' fun hus => ?_)⟩
          subst hus
          simp [hEts, hu.2] at hnts
        · simp [(hE r t).mpr hrt, hEts]
        · simp [hEtt]
      have hlt2 : between t s < n := by
        rw [← hn]
        refine countP_lt_of_witness (fun u _ hu => ?_) htmem ?_ ?_
        · simp only [Bool.and_eq_true] at hu ⊢
          refine ⟨(hE r u).mpr (hcl r t u hrt ((hE t u).mp hu.1) fun hru => ?_), hu.2⟩
          subst hru
          simp [hu.1, (hE r t).mpr hrt] at hntr
        · simp [(hE r t).mpr hrt, hEts]
        · simp [hEtt]
      exact htrans r t s (ih _ hlt1 r t rfl hrt) (ih _ hlt2 t s rfl hts')
  intro ax hax hPax
  cases hp : pair ax with
  | none =>
    refine hout ax (List.mem_filter.mpr ⟨hax, ?_⟩) hPax
    simp [hp]
  | some rs =>
    obtain ⟨r, s⟩ := rs
    have hrs : (r, s) ∈ ps := (hps r s).mpr ⟨ax, List.mem_append_right _ hax, hp⟩
    exact (hsem ax r s hp).mpr (key _ r s rfl hrs)

/-- `directBy_complete_on` for every axiom. -/
theorem directBy_complete {d : DatatypeMap} (i : Interpretation d)
    {pair : Axiom → Option (IRI × IRI)} (Sub : IRI → IRI → Prop)
    (hirr : ∀ ax r s, pair ax = some (r, s) → r ≠ s)
    (hsem : ∀ ax r s, pair ax = some (r, s) → (axiomHolds i ax ↔ Sub r s))
    (htrans : ∀ r t s, Sub r t → Sub t s → Sub r s)
    {asserted inferred : List Axiom}
    (hasr : ∀ ax ∈ asserted, axiomHolds i ax)
    (hout : ∀ ax ∈ directBy pair asserted inferred, axiomHolds i ax) :
    ∀ ax ∈ inferred, axiomHolds i ax := fun ax hax =>
  directBy_complete_on i Sub (fun _ => True) (fun _ _ _ _ => trivial) hirr hsem htrans
    (fun ax h _ => hasr ax h) (fun ax h _ => hout ax h) ax hax trivial

theorem subPropPair_spec {ax : Axiom} {r s : IRI} (h : subPropPair ax = some (r, s)) :
    ax = .subObjectProperty (.named r) (.named s) ∧ r ≠ s := by
  unfold subPropPair at h
  split at h
  · split at h
    · cases h
    · rename_i hne; cases h; exact ⟨rfl, fun e => hne (beq_iff_eq.mpr e)⟩
  · cases h

theorem subDataPropPair_spec {ax : Axiom} {r s : IRI} (h : subDataPropPair ax = some (r, s)) :
    ax = .subDataProperty r s ∧ r ≠ s := by
  unfold subDataPropPair at h
  split at h
  · split at h
    · cases h
    · rename_i hne; cases h; exact ⟨rfl, fun e => hne (beq_iff_eq.mpr e)⟩
  · cases h

theorem directBy_subProp_complete {d : DatatypeMap} (i : Interpretation d)
    {asserted inferred : List Axiom} (hasr : ∀ ax ∈ asserted, axiomHolds i ax)
    (hout : ∀ ax ∈ directBy subPropPair asserted inferred, axiomHolds i ax) :
    ∀ ax ∈ inferred, axiomHolds i ax :=
  directBy_complete i (fun r s => ∀ x y, i.objectProperties r x y → i.objectProperties s x y)
    (fun _ _ _ h => (subPropPair_spec h).2)
    (fun _ _ _ h => by rw [(subPropPair_spec h).1]; exact Iff.rfl)
    (fun _ _ _ h1 h2 x y hxy => h2 x y (h1 x y hxy)) hasr hout

theorem directBy_subDataProp_complete {d : DatatypeMap} (i : Interpretation d)
    {asserted inferred : List Axiom} (hasr : ∀ ax ∈ asserted, axiomHolds i ax)
    (hout : ∀ ax ∈ directBy subDataPropPair asserted inferred, axiomHolds i ax) :
    ∀ ax ∈ inferred, axiomHolds i ax :=
  directBy_complete i (fun r s => ∀ x y, i.dataProperties r x y → i.dataProperties s x y)
    (fun _ _ _ h => (subDataPropPair_spec h).2)
    (fun _ _ _ h => by rw [(subDataPropPair_spec h).1]; exact Iff.rfl)
    (fun _ _ _ h1 h2 x y hxy => h2 x y (h1 x y hxy)) hasr hout

/-- **The sub-property selection loses no information**: in any interpretation, if the asserted
    axioms and the written inferred ones hold, every inferred axiom holds. So the default output
    (direct sub-properties) with the asserted axioms entails the full `--all-inferred` output. -/
theorem selectSubProperties_complete {d : DatatypeMap} (i : Interpretation d)
    (opts : MaterializeOptions) {asserted inferred : List Axiom}
    (h : ∀ ax ∈ asserted ++ selectSubProperties opts asserted inferred, axiomHolds i ax) :
    ∀ ax ∈ inferred, axiomHolds i ax := by
  have hasr : ∀ ax ∈ asserted, axiomHolds i ax := fun ax hax => h ax (List.mem_append_left _ hax)
  have hsel : ∀ ax ∈ selectSubProperties opts asserted inferred, axiomHolds i ax :=
    fun ax hax => h ax (List.mem_append_right _ hax)
  unfold selectSubProperties at hsel
  dsimp only at hsel
  have hobj : ∀ ax ∈ (if opts.includeAllSubObjectProperties then inferred
      else directBy subPropPair asserted inferred), axiomHolds i ax := by
    split at hsel
    · exact hsel
    · exact directBy_subDataProp_complete i hasr hsel
  split at hobj
  · exact hobj
  · exact directBy_subProp_complete i hasr hobj

/-- The selection at the level of entailment: asserted axioms with the written inferred ones
    entail every inferred axiom. -/
theorem selectSubProperties_entails {d : DatatypeMap} (opts : MaterializeOptions)
    {asserted inferred : List Axiom} :
    Entails d (asserted ++ selectSubProperties opts asserted inferred) inferred := by
  intro i ⟨assign, hs⟩
  exact ⟨assign, selectSubProperties_complete _ opts hs⟩

/-- `selectSubProperties_complete` for hierarchy facts: the asserted and written hierarchy facts
    give every inferred hierarchy fact. -/
theorem selectSubProperties_complete_hf {d : DatatypeMap} (i : Interpretation d)
    (opts : MaterializeOptions) {asserted inferred : List Axiom}
    (h : ∀ ax ∈ asserted ++ selectSubProperties opts asserted inferred,
      ax.isHierarchyFact = true → axiomHolds i ax) :
    ∀ ax ∈ inferred, ax.isHierarchyFact = true → axiomHolds i ax := by
  have hasr : ∀ ax ∈ asserted, ax.isHierarchyFact = true → axiomHolds i ax :=
    fun ax hax => h ax (List.mem_append_left _ hax)
  have hsel : ∀ ax ∈ selectSubProperties opts asserted inferred,
      ax.isHierarchyFact = true → axiomHolds i ax :=
    fun ax hax => h ax (List.mem_append_right _ hax)
  have objOn := fun {asr inf : List Axiom} (ha : ∀ ax ∈ asr, ax.isHierarchyFact = true → axiomHolds i ax)
      (ho : ∀ ax ∈ directBy subPropPair asr inf, ax.isHierarchyFact = true → axiomHolds i ax) =>
    directBy_complete_on i (fun r s => ∀ x y, i.objectProperties r x y → i.objectProperties s x y)
      (fun ax => ax.isHierarchyFact = true)
      (fun _ _ _ hp => by rw [(subPropPair_spec hp).1]; rfl)
      (fun _ _ _ hp => (subPropPair_spec hp).2)
      (fun _ _ _ hp => by rw [(subPropPair_spec hp).1]; exact Iff.rfl)
      (fun _ _ _ h1 h2 x y hxy => h2 x y (h1 x y hxy)) ha ho
  have dataOn := fun {asr inf : List Axiom} (ha : ∀ ax ∈ asr, ax.isHierarchyFact = true → axiomHolds i ax)
      (ho : ∀ ax ∈ directBy subDataPropPair asr inf, ax.isHierarchyFact = true → axiomHolds i ax) =>
    directBy_complete_on i (fun r s => ∀ x y, i.dataProperties r x y → i.dataProperties s x y)
      (fun ax => ax.isHierarchyFact = true)
      (fun _ _ _ hp => by rw [(subDataPropPair_spec hp).1]; rfl)
      (fun _ _ _ hp => (subDataPropPair_spec hp).2)
      (fun _ _ _ hp => by rw [(subDataPropPair_spec hp).1]; exact Iff.rfl)
      (fun _ _ _ h1 h2 x y hxy => h2 x y (h1 x y hxy)) ha ho
  unfold selectSubProperties at hsel
  dsimp only at hsel
  have hobj : ∀ ax ∈ (if opts.includeAllSubObjectProperties then inferred
      else directBy subPropPair asserted inferred), ax.isHierarchyFact = true → axiomHolds i ax := by
    split at hsel
    · exact hsel
    · exact dataOn hasr hsel
  split at hobj
  · exact hobj
  · exact objOn hasr hobj

end Sabrina.OWL2.Materialize

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Classification
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping
open Sabrina.OWL2.RDF.Serialize
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

theorem mem_freshAxioms {o : Ontology} {raw : List Axiom} {ax : Axiom}
    (h : ax ∈ freshAxioms o raw) : ax ∈ raw := by
  unfold freshAxioms at h
  generalize (o.foldl (fun m a => let k := renderAxiom a; m.insert k (a :: m.getD k []))
    ({} : Std.HashMap String (List Axiom))) = A at h
  have key : ∀ (L : List Axiom) (acc : Std.HashMap String (List Axiom) × Array Axiom),
      ax ∈ (L.foldl (fun (acc : Std.HashMap String (List Axiom) × Array Axiom) ax =>
        let k := renderAxiom ax
        if !(A.getD k []).contains ax && !(acc.1.getD k []).contains ax then
          (acc.1.insert k (ax :: acc.1.getD k []), acc.2.push ax)
        else acc) acc).2.toList → ax ∈ acc.2.toList ∨ ax ∈ L := by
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
  rcases key raw _ h with h | h
  · simp at h
  · exact h

end Sabrina.OWL2.Materialize

namespace Sabrina.OWL2.CoupledMaterialize

open Sabrina.OWL2
open Sabrina.OWL2.Materialize

theorem mem_subMissingFrom {subs : List (IRI × IRI)} {opts : MaterializeOptions} {raw : List Axiom} {ax : Axiom}
    (h : ax ∈ subMissingFrom subs opts raw) :
    ∃ a b, (a, b) ∈ subs ∧ ax = .subClassOf (.named a) (.named b) := by
  unfold subMissingFrom at h
  split at h
  · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    split at he
    · cases he
    · cases he; exact ⟨p.1, p.2, hp, rfl⟩
  · cases h

theorem mem_typeMissingFrom {subs types : List (IRI × IRI)} {opts : MaterializeOptions} {raw : List Axiom} {ax : Axiom}
    (h : ax ∈ typeMissingFrom subs types opts raw) :
    ∃ a c, (a, c) ∈ types ∧ ax = .classAssertion (.named c) (.named a) := by
  unfold typeMissingFrom at h
  split at h
  · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    split at he
    · cases he
    · cases he; exact ⟨p.1, p.2, hp, rfl⟩
  · cases h

end Sabrina.OWL2.CoupledMaterialize
