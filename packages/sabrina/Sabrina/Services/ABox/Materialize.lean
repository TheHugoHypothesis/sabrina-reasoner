import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.Serialize
import Sabrina.Semantics.OWL2.StrictTyping

/-! Kernel-verified OWL 2 DL ontology materialization: computes entailed
    class hierarchies (`SubClassOf`, `EquivalentClasses`, unsatisfiable
    classes), object property hierarchies (`SubObjectPropertyOf`), ABox class
    realization (`ClassAssertion`), object property realization
    (`ObjectPropertyAssertion`), and individual equality (`SameIndividual`),
    and renders the materialized ontology to Functional-Style Syntax (`.ofn`),
    Turtle 1.1 (`.ttl`), or RDF/XML 1.1 (`.owl`).

    Proves `materializeWith_entailed` and `materializeReal_entailed`: every
    materialized inferred axiom is semantically entailed by the source ontology
    and contains no anonymous individuals, so appending inferred axioms to `o`
    preserves the exact class of models (`models i res.materializedOntology ↔ models i o`). -/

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

/-! ### 1. Named Object Property Extraction & Generic Entailment Decider -/

private def dedupList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then dedupList xs else x :: dedupList xs

private theorem dedupList_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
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

private def objPropNamedIRIs : ObjectProperty → List IRI
  | .named r | .inverse r => [r]

private def classNamedObjPropIRIs : ClassExpr → List IRI
  | .named _ => []
  | .complement c => classNamedObjPropIRIs c
  | .intersection a b | .union a b => classNamedObjPropIRIs a ++ classNamedObjPropIRIs b
  | .oneOf _ => []
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    objPropNamedIRIs r ++ classNamedObjPropIRIs c
  | .objectValue r _ | .objectSelf r => objPropNamedIRIs r
  | _ => []

private def axiomNamedObjPropIRIs : Axiom → List IRI
  | .subClassOf a b => classNamedObjPropIRIs a ++ classNamedObjPropIRIs b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap classNamedObjPropIRIs
  | .subObjectProperty r s | .inverseObjectProperties r s =>
    objPropNamedIRIs r ++ objPropNamedIRIs s
  | .subObjectPropertyChain rs s =>
    rs.flatMap objPropNamedIRIs ++ objPropNamedIRIs s
  | .equivalentObjectProperties rs | .disjointObjectProperties rs =>
    rs.flatMap objPropNamedIRIs
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
    objPropNamedIRIs r ++ classNamedObjPropIRIs c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .reflexiveObjectProperty r | .irreflexiveObjectProperty r
  | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => objPropNamedIRIs r
  | .dataPropertyDomain _ c => classNamedObjPropIRIs c
  | .hasKey c rs _ => classNamedObjPropIRIs c ++ rs.flatMap objPropNamedIRIs
  | .classAssertion c _ => classNamedObjPropIRIs c
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => objPropNamedIRIs r
  | _ => []

/-- Collect all non-built-in named object properties appearing in `o` or `decls`. -/
def collectNamedObjectProperties (o : Ontology) (decls : List EntityDecl := []) : List IRI :=
  let fromOnt := (o.flatMap axiomNamedObjPropIRIs).filter fun r =>
    r != topObjectProperty && r != bottomObjectProperty
  let fromDecls := decls.filterMap fun d =>
    if d.kind == .objectProperty && d.iri != topObjectProperty && d.iri != bottomObjectProperty
    then some d.iri else none
  dedupList (fromOnt ++ fromDecls)

private def anyBranchSat (solve : Ontology → Option Bool) (o : Ontology) :
    List Ontology → Option Bool
  | [] => some false
  | b :: rest =>
    match solve (b ++ o) with
    | some true => some true
    | some false => anyBranchSat solve o rest
    | none => none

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

/-- Exact entailment decision for any axiom form supported by `negateQueryBranches`. -/
def decidesAxiomEntails (solve : Ontology → Option Bool) (o : Ontology) (ax : Axiom) :
    Option Bool :=
  (negateQueryBranches o ax).bind fun branches =>
    (anyBranchSat solve o branches).map (!·)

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

private def filterEntailedAxioms (solve : Ontology → Option Bool) (o : Ontology) :
    List Axiom → Option (List Axiom)
  | [] => some []
  | ax :: rest =>
    (decidesAxiomEntails solve o ax).bind fun b =>
      (filterEntailedAxioms solve o rest).map fun kept =>
        if b then ax :: kept else kept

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

/-! ### 2. Materialization Options, Engine & Soundness/Equivalence Proofs -/

structure MaterializeOptions where
  includeAsserted : Bool := true
  includeDirectSubClass : Bool := true
  includeAllSubClass : Bool := false
  includeEquivalentClasses : Bool := true
  includeUnsatisfiable : Bool := true
  includeSubObjectProperties : Bool := true
  /-- Write every entailed `SubObjectPropertyOf` between named properties, not only the direct
      ones (`--all-inferred`). -/
  includeAllSubObjectProperties : Bool := false
  includeDirectTypes : Bool := true
  includeAllTypes : Bool := false
  includeObjectPropertyAssertions : Bool := true
  includeDataPropertyAssertions : Bool := true
  includeSameIndividuals : Bool := true
  deriving Repr

structure MaterializeResult where
  consistent : Bool
  assertedAxioms : Ontology
  inferredAxioms : Ontology
  materializedOntology : Ontology
  deriving Repr

private def unorderedPairs : List IRI → List (IRI × IRI)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ unorderedPairs xs

private def orderedDistinctPairs (xs : List IRI) : List (IRI × IRI) :=
  xs.flatMap fun a => (xs.filter (· != a)).map fun b => (a, b)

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

def materializedClassAxioms (hier : ClassHierarchy) (opts : MaterializeOptions) :
    List Axiom :=
  let subAxioms : List Axiom :=
    if opts.includeAllSubClass then
      hier.subsumptions.filterMap fun (a, b) =>
        if a == b then none else some (.subClassOf (.named a) (.named b))
    else if opts.includeDirectSubClass then
      hier.directParents.flatMap fun (a, ps) =>
        ps.filterMap fun b =>
          if hier.subsumptions.contains (a, b) then some (.subClassOf (.named a) (.named b))
          else none
    else []
  let eqAxioms : List Axiom :=
    if opts.includeEquivalentClasses then
      hier.equivalences.filterMap fun eq =>
        if eq.length ≥ 2 &&
            eq.all (fun a => eq.all (fun b => hier.subsumptions.contains (a, b))) then
          some (.equivalentClasses (eq.map .named))
        else none
    else []
  let unsatAxioms : List Axiom :=
    if opts.includeUnsatisfiable then
      hier.unsatisfiable.map fun c => .subClassOf (.named c) (.named nothing)
    else []
  subAxioms ++ eqAxioms ++ unsatAxioms

def materializedTypeAxioms (real : RealizationResult) (opts : MaterializeOptions) :
    List Axiom :=
  if opts.includeAllTypes then
    real.entries.flatMap fun e =>
      e.allTypes.map fun c => .classAssertion (.named c) (.named e.individual)
  else if opts.includeDirectTypes then
    real.entries.flatMap fun e =>
      e.directTypes.map fun c => .classAssertion (.named c) (.named e.individual)
  else []

def dataCandidateLiterals (o : Ontology) : List Literal :=
  (SWRL.collectKnownLiterals o).filter fun l => (Datatypes.decodeLiteral l).isSome

def dataCandidateProperties (o : Ontology) (decls : List EntityDecl) : List IRI :=
  (StrictTyping.allDataProps decls o).eraseDups

private def dataAssertionCandidates (o : Ontology) (decls : List EntityDecl)
    (inds : List IRI) : List Axiom :=
  let lits := dataCandidateLiterals o
  (dataCandidateProperties o decls).flatMap fun p =>
    inds.flatMap fun ind => lits.map fun lit => .dataAssertion p (.named ind) lit

private theorem dataAssertionCandidates_noAnon {o : Ontology} {decls : List EntityDecl}
    {inds : List IRI} {a : Axiom} (h : a ∈ dataAssertionCandidates o decls inds) :
    axiomAnonDocs a = [] := by
  unfold dataAssertionCandidates at h
  obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, hl⟩ := List.mem_flatMap.mp hs
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
  rfl

/-- Materialize entailed axioms for `o` using any sound & complete consistency solver `solve`. -/
def materializeWith (solve : Ontology → Option Bool) (o : Ontology)
    (decls : List EntityDecl := []) (opts : MaterializeOptions := {}) :
    Option MaterializeResult :=
  let namedClasses := collectNamedClasses o decls
  let namedInds := collectNamedIndividuals o decls
  let namedObjProps := collectNamedObjectProperties o decls
  (classifyOntologyWith solve o namedClasses).bind fun hier =>
    if !hier.consistent then
      some {
        consistent := false
        assertedAxioms := o
        inferredAxioms := []
        materializedOntology := if opts.includeAsserted then o else []
      }
    else
      (realizeOntologyWith solve o namedClasses namedInds).bind fun real =>
        if !real.consistent then
          some {
            consistent := false
            assertedAxioms := o
            inferredAxioms := []
            materializedOntology := if opts.includeAsserted then o else []
          }
        else
          let extraCands : List Axiom :=
            (if opts.includeSubObjectProperties then
              (orderedDistinctPairs namedObjProps).map fun (r, s) =>
                .subObjectProperty (.named r) (.named s)
            else []) ++
            (if opts.includeObjectPropertyAssertions then
              namedObjProps.flatMap fun r =>
                namedInds.flatMap fun a =>
                  namedInds.map fun b => .objectAssertion (.named r) (.named a) (.named b)
            else []) ++
            (if opts.includeSameIndividuals then
              (unorderedPairs namedInds).map fun (a, b) =>
                .sameIndividuals [.named a, .named b]
            else []) ++
            (if opts.includeDataPropertyAssertions then dataAssertionCandidates o decls namedInds else [])
          (filterEntailedAxioms solve o extraCands).map fun extraInferred =>
            let rawInferred :=
              materializedClassAxioms hier opts ++
              materializedTypeAxioms real opts ++
              extraInferred
            let deduped := dedupList rawInferred
            let freshInferred := deduped.filter fun ax => !o.contains ax
            let full := if opts.includeAsserted then o ++ freshInferred else freshInferred
            { consistent := true
              assertedAxioms := o
              inferredAxioms := freshInferred
              materializedOntology := full }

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
      exact ⟨(hsub x y).mp hxy |>.2.2, rfl⟩
    · split at h1
      · obtain ⟨⟨x, ps⟩, _, hbm⟩ := List.mem_flatMap.mp h1
        obtain ⟨y, _, hif⟩ := List.mem_filterMap.mp hbm
        split at hif; rotate_left; · cases hif
        rename_i hmem
        simp only [Option.some.injEq] at hif; subst hif
        exact ⟨(hsub x y).mp (List.contains_iff_mem.mp hmem) |>.2.2, rfl⟩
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
        exact (hsub x y).mp (List.contains_iff_mem.mp hy') |>.2.2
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

/-- Certified materialization under Dedekind-cut `realDatatypeMap`. -/
def materializeReal (o : Ontology) (decls : List EntityDecl := [])
    (opts : MaterializeOptions := {}) : Option MaterializeResult :=
  materializeWith decideRealOntology? o decls opts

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

/-- Every recorded row lists the superproperties still possible at one edge of a
    previously unpopulated role. The edge comes from a checked model of `p` (or a
    checked TBox module component passing `checkNomRightOnComponent`). -/
def roleWitnessSuperproperties (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx)
    (p : SROIQD.Problem) (baseModel : SROIQD.SROIQDModel)
    (base : SROIQD.ModelIndex baseModel) (props : List IRI) (numWorkers : Nat) :
    Std.HashMap IRI (Std.HashSet IRI) :=
  let missing := (props.filter fun r => (base.edgesByRole.getD r []).isEmpty).toArray
  let batchSize := 16
  let batches := List.range ((missing.size + batchSize - 1) / batchSize)
  let harvestFromModel (m : SROIQD.SROIQDModel) (roles : List IRI) : List (IRI × Std.HashSet IRI) :=
    let midx := SROIQD.ModelIndex.build m
    roles.filterMap fun r => do
      let (src, dst) ← (midx.edgesByRole.getD r []).head?
      let supers := props.foldl (fun (acc : Std.HashSet IRI) s =>
        if midx.edgeSet.contains (s, src, dst) then acc.insert s else acc) {}
      return (r, supers)
  -- Phase 1: fast batched witness seeding (16 roles per model)
  let phase1 : Std.HashMap IRI (Std.HashSet IRI) :=
    if p.classAssertions.length ≥ 64 then
      let core := Classifiers.counterWithoutIndividuals p
      let comps := (Classifiers.mapIndependent numWorkers (fun i =>
        let roles := (missing.extract (i * batchSize) ((i + 1) * batchSize)).toList
        let seeds := roles.map fun r => SROIQD.Concept.some (r, false) .top
        (SROIQD.proposeSeededCanonicalModel core seeds).map Subtype.val) batches).filterMap id
      let verified := Classifiers.checkComponentBatches p baseModel comps numWorkers
      let missingList := missing.toList
      let rows := Classifiers.mapIndependent numWorkers (fun m =>
        harvestFromModel m missingList) verified
      rows.foldl (fun acc batch => batch.foldl (fun acc (r, supers) =>
        match acc[r]? with
        | some prev => acc.insert r (prev.filter fun s => supers.contains s)
        | none => acc.insert r supers) acc) {}
    else
      let rows := Classifiers.mapIndependent numWorkers (fun i =>
        let roles := (missing.extract (i * batchSize) ((i + 1) * batchSize)).toList
        let seeds := roles.map fun r => SROIQD.Concept.some (r, false) .top
        match SROIQD.proposeSeededCanonicalModel p seeds with
        | none => []
        | some model => harvestFromModel model.val roles) batches
      rows.foldl (fun acc batch => batch.foldl (fun acc (r, supers) => acc.insert r supers) acc) {}
  -- Phase 2: per-role ⊥-local witness for any still-uncovered role so one failed batch
  -- never causes O(|props|) redundant SubObjectPropertyOf queries
  let stillMissing := missing.toList.filter fun r => !phase1.contains r
  if stillMissing.isEmpty then phase1
  else
    let singleRoleWitness (r : IRI) : Option (IRI × Std.HashSet IRI) :=
      let freshA := "urn:sabrina:rolewit_a"
      let freshB := "urn:sabrina:rolewit_b"
      let ax := Axiom.subObjectProperty (.named r) (.named r)
      let tryMod (mod : Ontology) (sigObjs : Option (List IRI)) (nomChecks? : Option (List (SROIQD.Concept × SROIQD.Concept))) :
          Option (IRI × Std.HashSet IRI) := do
        let cntOnt := Axiom.objectAssertion (.named r) (.named freshA) (.named freshB) :: mod
        let (_, pCnt) ← Normalize.normalizeWithDefs cntOnt
        let limits := SROIQD.Limits.forProblem pCnt
        match SROIQD.propose pCnt limits with
        | some (.model comp) =>
          let ok := pCnt.checkSimple && SROIQD.checkModel pCnt comp &&
            match nomChecks? with
            | some checks => Classifiers.checkNomRightOnComponent checks comp
            | none => true
          if !ok then none
          else
            let midx := SROIQD.ModelIndex.build comp
            let (src, dst) ← (midx.edgesByRole.getD r []).head?
            let sigSet? := sigObjs.map fun xs => xs.foldl (fun (s : Std.HashSet IRI) x => s.insert x) {}
            let supers := props.foldl (fun (acc : Std.HashSet IRI) s =>
              let inSig := match sigSet? with | some ss => ss.contains s | none => true
              if inSig && midx.edgeSet.contains (s, src, dst) then acc.insert s else acc) {}
            return (r, supers)
        | _ => none
      let viaTBox := tctx?.bind fun tctx =>
        let (modT, sigT) := ModuleExtraction.extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt (Profile.axiomSig ax)
        tryMod modT (some sigT.obj) (some tctx.nomChecks)
      match viaTBox with
      | some res => some res
      | none =>
        let (modFull, sigFull) := ModuleExtraction.extractBotModuleWithIndex idx o (Profile.axiomSig ax)
        tryMod modFull (some sigFull.obj) none
    let extraRows := (Classifiers.mapIndependent numWorkers singleRoleWitness stillMissing).filterMap id
    extraRows.foldl (fun acc (r, supers) => acc.insert r supers) phase1

/-- Individuals an extra-entailment query is about, for the local ego module. -/
def axSeedInds : Axiom → List IRI
  | .objectAssertion _ (.named a) (.named b) => [a, b]
  | .dataAssertion _ (.named a) _ => [a]
  | .sameIndividuals is => is.filterMap fun | .named a => some a | _ => none
  | _ => []

/-- The ⊥-module of the query's ABox neighborhood proves it. -/
def egoProves (egoIdx? : Option Classifiers.ABoxEgoIndex) (ax : Axiom) : Bool :=
  match egoIdx?, axSeedInds ax with
  | some eidx, sInds@(_ :: _) =>
    let egoMod := (ModuleExtraction.extractBotModuleFast (eidx.egoOntology sInds) (Profile.axiomSig ax)).1
    decidesAxiomEntails fastConsistencyCheck egoMod ax == some true
  | _, _ => false

/-- Decide one extra entailment: the local ego module, then the ⊥-module of `o`. -/
def checkAxGeneral (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (egoIdx? : Option Classifiers.ABoxEgoIndex) (ax : Axiom) : Option (Option Axiom) :=
  let seed := Profile.axiomSig ax
  if egoProves egoIdx? ax then some (some ax)
  else
    let axioms := (ModuleExtraction.extractBotModuleWithIndex idx o seed).1
    (decidesAxiomEntails fastConsistencyCheck axioms ax).map fun entailed =>
      if entailed then some ax else none

/-- Decide one extra entailment. A sub-property is first tried on the TBox module: a verified
    countermodel refutes it, and a refutation of the negation is confirmed by the module check. -/
def checkAxRuntime (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (ax : Axiom) : Option (Option Axiom) :=
  match ax, tctx? with
  | .subObjectProperty (.named r) (.named s), some tctx =>
    match Classifiers.tryDecideSubObjPropViaTBox tctx r s with
    | some false => some none
    | some true =>
      let modT := (ModuleExtraction.extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt
        (Profile.axiomSig ax)).1
      if decidesAxiomEntails fastConsistencyCheck modT ax == some true then some (some ax)
      else checkAxGeneral o idx egoIdx? ax
    | none => checkAxGeneral o idx egoIdx? ax
  | _, _ => checkAxGeneral o idx egoIdx? ax

/-- Check candidates in parallel; keep the entailed ones. -/
def checkBatchRuntime (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (numWorkers : Nat) (cands : List Axiom) : Option (List Axiom) :=
  ((Classifiers.mapIndependent numWorkers (checkAxRuntime o idx tctx? egoIdx?) cands).mapM id).map
    (·.filterMap id)

/-- The superclass map of a hierarchy, for the positive closure. -/
def hierSupersForClosure (hier : ClassHierarchy) : Std.HashMap IRI (List IRI) :=
  Classifiers.hierSuperMap hier

/-- Sub-property assertions: told ones from the role hierarchy, the rest checked. -/
def materializeSubProps (o : Ontology) (props : List IRI) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m)) (numWorkers : Nat) :
    Option (List Axiom) :=
  let toldSub : Std.HashSet (IRI × IRI) := match midx? with
    | some ⟨_, p, _⟩ => (Sabrina.ALC.roleClosure p.rules).foldl (fun acc (r, s) =>
        if !r.2 && !s.2 && r.1 != s.1 then acc.insert (r.1, s.1) else acc) {}
    | none => {}
  let witnessSupers := match midx? with
    | some ⟨m, p, midx⟩ => roleWitnessSuperproperties o idx tctx? p m midx props numWorkers
    | none => {}
  let pairs := props.flatMap fun r => (props.filter fun s => r != s).map fun s => (r, s)
  let refuted (rs : IRI × IRI) : Bool := match witnessSupers[rs.1]?, midx? with
    | some supers, _ => !supers.contains rs.2
    | none, some ⟨_, _, midx⟩ =>
      (midx.edgesByRole.getD rs.1 []).any fun (u, v) => !midx.edgeSet.contains (rs.2, u, v)
    | none, none => false
  let mk (rs : IRI × IRI) : Axiom := .subObjectProperty (.named rs.1) (.named rs.2)
  let told := (pairs.filter fun rs => toldSub.contains rs).map mk
  let toCheck := (pairs.filter fun rs => !toldSub.contains rs && !refuted rs).map mk
  (checkBatchRuntime o idx tctx? egoIdx? numWorkers toCheck).map (told ++ ·)

/-- Candidate object-property assertions: the named edges of the model, each once. -/
def modelEdgeCandidates {m : SROIQD.SROIQDModel} (midx : SROIQD.ModelIndex m) (props inds : List IRI) :
    Array (IRI × IRI × IRI) := Id.run do
  let propSet : Std.HashSet IRI := props.foldl (fun s r => s.insert r) {}
  let mut indsAtWorld : Std.HashMap Nat (List IRI) := {}
  for a in inds do
    let w := (midx.indVal (.named a)).val
    indsAtWorld := indsAtWorld.insert w (a :: indsAtWorld.getD w [])
  let mut seenEdge : Std.HashSet (IRI × IRI × IRI) := {}
  let mut out : Array (IRI × IRI × IRI) := #[]
  for (r, wa, wb) in m.graph.edges do
    if !propSet.contains r then continue
    let as := indsAtWorld.getD wa.val []
    if as.isEmpty then continue
    let bs := indsAtWorld.getD wb.val []
    if bs.isEmpty then continue
    for a in as do
      for b in bs do
        if !seenEdge.contains (r, a, b) then
          seenEdge := seenEdge.insert (r, a, b)
          out := out.push (r, a, b)
  return out

/-- Object-property assertions: told ones from the checked positive closure, the rest checked. -/
def materializeObjAssertions (o : Ontology) (props inds : List IRI)
    (idx : ModuleExtraction.LocalityIndex) (tctx? : Option Classifiers.TBoxFastCtx)
    (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m))
    (closure? : Option Classifiers.CState) (numWorkers : Nat) : Option (List Axiom) :=
  let mk (e : IRI × IRI × IRI) : Axiom := .objectAssertion (.named e.1) (.named e.2.1) (.named e.2.2)
  match midx? with
  | some ⟨_, _, midx⟩ =>
    let toldEdges : Std.HashSet (IRI × IRI × IRI) := match closure? with
      | some cl => cl.edges
      | none => {}
    let cands := (modelEdgeCandidates midx props inds).toList
    let told := (cands.filter fun e => toldEdges.contains e).map mk
    let toCheck := (cands.filter fun e => !toldEdges.contains e).map mk
    (checkBatchRuntime o idx tctx? egoIdx? numWorkers toCheck).map (told ++ ·)
  | none =>
    checkBatchRuntime o idx tctx? egoIdx? numWorkers
      (props.flatMap fun r => inds.flatMap fun a => inds.map fun b => mk (r, a, b))

/-- Same-individual assertions among individuals sharing a world of the model. -/
def materializeSameInds (o : Ontology) (inds : List IRI) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m)) (numWorkers : Nat) :
    Option (List Axiom) :=
  let pairs : Array (IRI × IRI) := match midx? with
    | some ⟨_, _, midx⟩ => Id.run do
      let mut byWorld : Std.HashMap Nat (List IRI) := {}
      for a in inds do
        let w := (midx.indVal (.named a)).val
        byWorld := byWorld.insert w (a :: byWorld.getD w [])
      let mut pairs : Array (IRI × IRI) := #[]
      for (_, grp) in byWorld do
        let arr := grp.reverse.toArray
        if arr.size ≥ 2 then
          for h : i in [:arr.size] do
            for h' : j in [i + 1:arr.size] do
              pairs := pairs.push (arr[i], arr[j])
      return pairs
    | none => Id.run do
      let individuals := inds.toArray
      let mut pairs : Array (IRI × IRI) := #[]
      for h : i in [:individuals.size] do
        for h' : j in [i + 1:individuals.size] do
          pairs := pairs.push (individuals[i], individuals[j])
      return pairs
  checkBatchRuntime o idx tctx? egoIdx? numWorkers
    (pairs.toList.map fun ab => .sameIndividuals [.named ab.1, .named ab.2])

/-- Candidate data assertions read off the model. -/
def modelDataCandidates {m : SROIQD.SROIQDModel} (midx : SROIQD.ModelIndex m) (o : Ontology)
    (decls : List EntityDecl) (inds : List IRI) : Array (IRI × IRI × Literal) :=
  Id.run do
  let lits := dataCandidateLiterals o
  let dProps := dataCandidateProperties o decls
  let assertedSet : Std.HashSet (IRI × IRI × String × IRI) := Id.run do
    let mut s : Std.HashSet (IRI × IRI × String × IRI) := {}
    for ax in o do
      match ax with
      | .dataAssertion dp (.named ind) lit => s := s.insert (dp, ind, lit.lexical, lit.datatype)
      | _ => pure ()
    return s
  let decodedLits : List (Literal × Datatypes.Value) :=
    lits.filterMap fun l => (Datatypes.decodeLiteral l).map (l, ·)
  let mut out : Array (IRI × IRI × Literal) := #[]
  for dp in dProps do
    for ind in inds do
      let vals := midx.dataVals dp (midx.indVal (.named ind))
      if vals.isEmpty then continue
      for (lit, v) in decodedLits do
        if vals.contains v && !assertedSet.contains (dp, ind, lit.lexical, lit.datatype) then
          out := out.push (dp, ind, lit)
  return out

/-- The checked positive closure proves this data assertion. -/
def toldDataHas (toldData : Std.HashMap (IRI × IRI) (List Datatypes.Value))
    (c : IRI × IRI × Literal) : Bool :=
  match Datatypes.decodeLiteral c.2.2 with
  | some v => (toldData.getD (c.1, c.2.1) []).contains v
  | none => false

/-- Data-property assertions: told ones from the checked positive closure, the rest checked. -/
def materializeDataAssertions (o : Ontology) (decls : List EntityDecl) (inds : List IRI)
    (idx : ModuleExtraction.LocalityIndex) (tctx? : Option Classifiers.TBoxFastCtx)
    (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m))
    (closure? : Option Classifiers.CState) (numWorkers : Nat) : Option (List Axiom) :=
  let lits := dataCandidateLiterals o
  if lits.isEmpty then some []
  else
    let mk (c : IRI × IRI × Literal) : Axiom := .dataAssertion c.1 (.named c.2.1) c.2.2
    match midx? with
    | some ⟨_, _, midx⟩ =>
      let toldData : Std.HashMap (IRI × IRI) (List Datatypes.Value) := match closure? with
        | some cl => cl.data
        | none => {}
      let cands := (modelDataCandidates midx o decls inds).toList
      let told := (cands.filter fun c => toldDataHas toldData c).map mk
      let toCheck := (cands.filter fun c => !toldDataHas toldData c).map mk
      (checkBatchRuntime o idx tctx? egoIdx? numWorkers toCheck).map (told ++ ·)
    | none =>
      let dProps := dataCandidateProperties o decls
      let assertedSet : Std.HashSet (IRI × IRI × String × IRI) := Id.run do
        let mut s : Std.HashSet (IRI × IRI × String × IRI) := {}
        for ax in o do
          match ax with
          | .dataAssertion dp (.named ind) lit => s := s.insert (dp, ind, lit.lexical, lit.datatype)
          | _ => pure ()
        return s
      checkBatchRuntime o idx tctx? egoIdx? numWorkers
        (dProps.flatMap fun dp => inds.flatMap fun ind => (lits.filter fun lit =>
          !assertedSet.contains (dp, ind, lit.lexical, lit.datatype)).map fun lit =>
            mk (dp, ind, lit))

/-- A part of the extra entailments, computed only when wanted. -/
def optPart (b : Bool) (x : Unit → Option (List Axiom)) : Option (List Axiom) :=
  if b then x () else some []

/-- The TBox context for sub-property shortcuts. -/
def extraTctx (o : Ontology) (vm? : Option (SROIQD.SROIQDModel × SROIQD.Problem)) :
    Option Classifiers.TBoxFastCtx :=
  vm?.bind fun mp => Classifiers.buildTBoxFastCtx o mp.2

/-- The ego-neighborhood index, on ABoxes with at least 32 individuals. -/
def extraEgo (o : Ontology) (inds : List IRI) : Option Classifiers.ABoxEgoIndex :=
  if inds.length ≥ 32 then some (Classifiers.ABoxEgoIndex.build o) else none

/-- The verified model with its index. -/
def extraMidx (vm? : Option (SROIQD.SROIQDModel × SROIQD.Problem)) :
    Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m) :=
  vm?.map fun mp => ⟨mp.1, mp.2, SROIQD.ModelIndex.build mp.1⟩

/-- The checked positive ABox closure, when property assertions are wanted. -/
def extraClosure (opts : MaterializeOptions) (vm? : Option (SROIQD.SROIQDModel × SROIQD.Problem))
    (hier : ClassHierarchy) (inds : List IRI) : Option Classifiers.CState :=
  if opts.includeObjectPropertyAssertions || opts.includeDataPropertyAssertions then
    vm?.map fun mp =>
      let superMap := hierSupersForClosure hier
      Classifiers.checkClosureLog mp.2 superMap (Classifiers.computePositiveABoxClosure mp.2 superMap inds).log
  else none

/-- Check extra entailments using sound & complete model-based pre-filtering
    (any assertion false in a kernel-verified model `m ⊨ o` cannot be entailed by `o`),
    the checked positive ABox closure, local 2-hop ego-neighborhood monotonicity,
    and parallel ⊥-local module verification. -/
def materializeExtraRuntime (o : Ontology) (decls : List EntityDecl) (props inds : List IRI)
    (hier : ClassHierarchy) (opts : MaterializeOptions)
    (verifiedModel? : Option (SROIQD.SROIQDModel × SROIQD.Problem) := none)
    (numWorkers : Nat := 8) : Option (List Axiom) := do
  let idx := ModuleExtraction.LocalityIndex.build o
  let tctx? := extraTctx o verifiedModel?
  let egoIdx? := extraEgo o inds
  let midx? := extraMidx verifiedModel?
  let closure? := extraClosure opts verifiedModel? hier inds
  let sub ← optPart opts.includeSubObjectProperties fun _ =>
    materializeSubProps o props idx tctx? egoIdx? midx? numWorkers
  let obj ← optPart opts.includeObjectPropertyAssertions fun _ =>
    materializeObjAssertions o props inds idx tctx? egoIdx? midx? closure? numWorkers
  let same ← optPart opts.includeSameIndividuals fun _ =>
    materializeSameInds o inds idx tctx? egoIdx? midx? numWorkers
  let dat ← optPart opts.includeDataPropertyAssertions fun _ =>
    materializeDataAssertions o decls inds idx tctx? egoIdx? midx? closure? numWorkers
  return sub ++ obj ++ same ++ dat

/-- The named pair of a `SubObjectPropertyOf` axiom between distinct named properties. -/
def subPropPair : Axiom → Option (IRI × IRI)
  | .subObjectProperty (.named r) (.named s) => if r == s then none else some (r, s)
  | _ => none

/-- Drop the indirect inferred `SubObjectPropertyOf` axioms, as `SubClassOf` keeps only direct
    parents. Entailed pairs are those of `asserted` and `inferred`; `r ⊑ s` is indirect when a
    property `t` equivalent to neither has `r ⊑ t ⊑ s`. Pairs inside an equivalence class
    (`r ⊑ s` and `s ⊑ r`) are kept, so equivalent properties stay stated. Only removes axioms,
    so every remaining one is still entailed. -/
def directSubProperties (asserted inferred : List Axiom) : List Axiom :=
  let closure : Std.HashSet (IRI × IRI) := (asserted ++ inferred).foldl (fun acc ax =>
    match subPropPair ax with
    | some p => acc.insert p
    | none => acc) {}
  let supers : Std.HashMap IRI (List IRI) :=
    closure.fold (fun m (r, s) => m.alter r fun xs => some (s :: xs.getD [])) {}
  let equiv (a b : IRI) : Bool := closure.contains (a, b) && closure.contains (b, a)
  let indirect (r s : IRI) : Bool :=
    !equiv r s && (supers.getD r []).any fun t =>
      t != r && t != s && !equiv t r && !equiv t s && closure.contains (t, s)
  inferred.filter fun ax => match subPropPair ax with
    | some (r, s) => !indirect r s
    | none => true

/-- The inferred `SubObjectPropertyOf` axioms that `opts` asks for: all entailed ones under
    `includeAllSubObjectProperties` (`--all-inferred`), otherwise the direct ones. -/
def selectSubProperties (opts : MaterializeOptions) (asserted inferred : List Axiom) : List Axiom :=
  if opts.includeAllSubObjectProperties then inferred else directSubProperties asserted inferred

theorem mem_selectSubProperties {opts : MaterializeOptions} {asserted inferred : List Axiom}
    {ax : Axiom} (h : ax ∈ selectSubProperties opts asserted inferred) : ax ∈ inferred := by
  unfold selectSubProperties directSubProperties at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

/-- The inferred axioms not asserted in `o`, each once, in order. -/
def freshAxioms (o : Ontology) (raw : List Axiom) : List Axiom :=
  let assertedByKey : Std.HashMap String (List Axiom) :=
    o.foldl (fun m a => let k := renderAxiom a; m.insert k (a :: m.getD k [])) {}
  (raw.foldl (fun (acc : Std.HashMap String (List Axiom) × Array Axiom) ax =>
    let k := renderAxiom ax
    if !(assertedByKey.getD k []).contains ax && !(acc.1.getD k []).contains ax then
      (acc.1.insert k (ax :: acc.1.getD k []), acc.2.push ax)
    else acc) ({}, #[])).2.toList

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

/-- Fast hybrid runtime materializer that reuses a single kernel-verified model
    and its hierarchy across classification, realization, and extra entailments. -/
def materializeOntologyRuntime (o : Ontology) (decls : List EntityDecl := [])
    (opts : MaterializeOptions := {}) (numWorkers : Nat := 8)
    (auxiliaryClass? : Option IRI := none) (strategy : Strategy := {}) : Option MaterializeResult := do
  let verifiedModel? := Classifiers.proposeVerifiedModel o
  let m0? := verifiedModel?.map Prod.fst
  let p0? := verifiedModel?.map Prod.snd
  let hier ← Classifiers.classifyOntologyFastWithModelRuntime o decls numWorkers m0? auxiliaryClass?
    (strategy := strategy)
  if !hier.consistent then
    return {
      consistent := false
      assertedAxioms := o
      inferredAxioms := []
      materializedOntology := if opts.includeAsserted then o else []
    }
  let real ← Classifiers.realizeFromHierarchyWithModelRuntime o decls hier numWorkers m0? auxiliaryClass? p0?
  let extraInferred ← optPart (opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions ||
      opts.includeSameIndividuals || opts.includeDataPropertyAssertions) fun _ =>
    let props := if opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions then
      collectNamedObjectProperties o decls else []
    materializeExtraRuntime o decls props real.individuals hier opts verifiedModel? numWorkers
  let rawInferred :=
    materializedClassAxioms hier opts ++ materializedTypeAxioms real opts ++ extraInferred
  let freshInferred := freshAxioms o rawInferred
  return {
    consistent := true
    assertedAxioms := o
    inferredAxioms := freshInferred
    materializedOntology := if opts.includeAsserted then o ++ freshInferred else freshInferred
  }

/-! ### 3. Output Formats & Serialization (`.ofn` / `.ttl` / `.owl`) -/

inductive OutputFormat where
  | ofn
  | ttl
  | rdfxml
  deriving DecidableEq, Repr

def OutputFormat.name : OutputFormat → String
  | .ofn => "ofn"
  | .ttl => "ttl"
  | .rdfxml => "rdfxml"

def OutputFormat.ofString? (s : String) : Option OutputFormat :=
  match s.toLower with
  | "ofn" | "fss" | "functional" => some .ofn
  | "ttl" | "turtle" => some .ttl
  | "owl" | "rdf" | "rdfxml" | "rdf/xml" | "xml" => some .rdfxml
  | _ => none

def OutputFormat.fromPath (path : String) : OutputFormat :=
  let low := path.toLower
  if low.endsWith ".ttl" || low.endsWith ".turtle" then .ttl
  else if low.endsWith ".owl" || low.endsWith ".rdf" || low.endsWith ".xml" then .rdfxml
  else .ofn

private def encodeAnnotSubject : AnnotationSubject → RDFTerm
  | .iri v => .iri v
  | .anonymous _ loc => .bnode loc

private def encodeAnnotValue : AnnotationValue → RDFTerm
  | .iri v => .iri v
  | .anonymous _ loc => .bnode loc
  | .literal l => .literal l.lexical l.datatype none

private def annotationAxiomTriple : AnnotationAxiom → RDFTriple
  | .assertion p s v => ⟨encodeAnnotSubject s, p, encodeAnnotValue v⟩
  | .subProperty sub sup => ⟨.iri sub, rdfsSubPropertyOf, .iri sup⟩
  | .domain p dom => ⟨.iri p, rdfsDomain, .iri dom⟩
  | .range p rng => ⟨.iri p, rdfsRange, .iri rng⟩

/-- Render a materialized ontology (with declarations, annotations, prefixes,
    optional ontology/version IRIs, and optional DL-Safe SWRL rules) into
    `.ofn`, `.ttl`, or `.owl` (RDF/XML). -/
def renderMaterialized (fmt : OutputFormat) (decls : List EntityDecl)
    (annots : List AnnotationAxiom) (ont : Ontology) (prefixes : PrefixMap := [])
    (ontIRI : Option IRI := none) (verIRI : Option IRI := none)
    (rules : List SWRL.SWRLRule := []) : String :=
  match fmt with
  | .ofn =>
    renderDocumentOFN decls annots ont prefixes ontIRI verIRI [] rules
  | .ttl =>
    let baseGraph := encodeOntologyRDF decls ont ontIRI verIRI [] rules
    let fullGraph : RDFGraph := {
      triples := baseGraph.triples ++ annots.map annotationAxiomTriple
      prefixes := prefixes
    }
    renderTurtle fullGraph
  | .rdfxml =>
    let baseGraph := encodeOntologyRDF decls ont ontIRI verIRI [] rules
    let fullGraph : RDFGraph := {
      triples := baseGraph.triples ++ annots.map annotationAxiomTriple
      prefixes := prefixes
    }
    renderRDFXML fullGraph

end Sabrina.OWL2.Materialize
