import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Procedures.Classification.Taxonomy
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.Serialize
import Sabrina.Semantics.OWL2.StrictTyping
import Sabrina.Semantics.OWL2.HierarchyFacts
import Sabrina.Observability.Trace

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
  includeSubDataProperties : Bool := true
  /-- Write every entailed `SubDataPropertyOf` between named data properties, not only the
      direct ones (`--all-inferred`). -/
  includeAllSubDataProperties : Bool := false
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
  /-- Set only when the property assertions are proved complete (`coupledMatChecked_complete`). -/
  assertionsComplete : Bool := false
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
  let full : ClassHierarchy :=
    if (opts.includeDirectSubClass && !opts.includeAllSubClass) || opts.includeEquivalentClasses then
      (hier.answer fun _ => []).hier
    else hier
  let subAxioms : List Axiom :=
    if opts.includeAllSubClass then
      hier.subsumptions.filterMap fun (a, b) =>
        if a == b then none else some (.subClassOf (.named a) (.named b))
    else if opts.includeDirectSubClass then
      full.directParents.flatMap fun (a, ps) =>
        ps.filterMap fun b =>
          if hier.subsumptions.contains (a, b) then some (.subClassOf (.named a) (.named b))
          else none
    else []
  let eqAxioms : List Axiom :=
    if opts.includeEquivalentClasses then
      full.equivalences.filterMap fun eq =>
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

/-- The named data properties of `o`, without the top and bottom ones. -/
def namedDataProperties (o : Ontology) (decls : List EntityDecl) : List IRI :=
  (dataCandidateProperties o decls).filter fun p => p != topDataProperty && p != bottomDataProperty

/-- A named class bounded by an enumeration (`C ≡ {a₁,…}` or `C ⊑ {a₁,…}`, `C ≠ owl:Thing`).
    In a disjoint union `I ⊕ I_⊥(m)` with all named individuals in `I`, such an axiom holds
    whenever `C` is empty in `I_⊥(m)` (verified by `duNomBoundsOk`). -/
def duNomBoundedClass : Axiom → Option IRI
  | .equivalentClasses [.named c, .oneOf _]
  | .equivalentClasses [.oneOf _, .named c]
  | .subClassOf (.named c) (.oneOf _) => if c != thing then some c else none
  | _ => none

/-- Fast check that every enumeration-bounded class of `o` is empty in `restrictToSig m.toInterpretation sig`. -/
def duNomBoundsOk (o : Ontology) (sig : Profile.Sig) (m : SROIQD.SROIQDModel) : Bool :=
  (o.filterMap duNomBoundedClass).all fun c =>
    !sig.hasCls c || m.graph.atoms.all fun (a, _) => a != c

/-- For each data property `r`, the data properties that still may contain `r`: those holding every
    `r`-value of a fresh individual in a checked model of a module of `o` with `∃r.rdfs:Literal`
    asserted for it. With a TBox context the module is a TBox module and the model passes
    `checkNomRightOnComponent`, so its disjoint union with a model of the consistent `o` is a model
    of `o`; otherwise it is a ⊥-module of `o`. A property outside the module's signature is empty
    in the extended model. Only prunes candidates: properties without a row are kept. -/
def dataWitnessSupers (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (props : List IRI) (numWorkers : Nat)
    (roles : List IRI := props) : Std.HashMap IRI (Std.HashSet IRI) :=
  let freshA := "urn:sabrina:subdata_a"
  let witness (r : IRI) : Option (IRI × Std.HashSet IRI) :=
    let seed := Profile.axiomSig (.subDataProperty r r)
    let tryMod (mod : Ontology) (sig : Profile.Sig)
        (nomChecks? : Option (List (SROIQD.Concept × SROIQD.Concept))) :
        Option (IRI × Std.HashSet IRI) := do
      let cnt := Axiom.classAssertion (.dataSome r (.datatype literalDatatype)) (.named freshA) :: mod
      let (_, pCnt) ← Normalize.normalizeWithDefs cnt
      match SROIQD.propose pCnt (SROIQD.Limits.forProblem pCnt) with
      | some (.model comp) =>
        let ok := pCnt.checkSimple && SROIQD.checkModel pCnt comp &&
          match nomChecks? with
          | some checks => Classifiers.checkNomRightOnComponent checks comp && duNomBoundsOk o sig comp
          | none => true
        if !ok then none else
        let midx := SROIQD.ModelIndex.build comp
        let w := comp.nomVal freshA
        let rvals := midx.dataByPropWorld.getD (r, w) []
        if rvals.isEmpty then none else
        let inSig : Std.HashSet IRI := sig.data.foldl (fun acc x => acc.insert x) {}
        let supers := props.foldl (fun (acc : Std.HashSet IRI) s =>
          let svals := midx.dataByPropWorld.getD (s, w) []
          if inSig.contains s && rvals.all (svals.contains ·) then acc.insert s else acc) {}
        return (r, supers)
      | _ => none
    let viaTBox := tctx?.bind fun tctx =>
      let (modT, sigT) := ModuleExtraction.extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt seed
      tryMod modT sigT (some tctx.nomChecks)
    match viaTBox with
    | some row => some row
    | none =>
      let (mod, sig) := ModuleExtraction.extractBotModuleWithIndex idx o seed
      tryMod mod sig none
  let rows := (Classifiers.mapIndependent numWorkers witness roles).filterMap id
  rows.foldl (fun acc (r, supers) => acc.insert r supers) {}

/-- Consistency for the data-property checks: the checked saturation's refutation first (it closes
    clashes on data cardinalities the tableau searches long for), then `fastConsistencyCheck`. -/
def satThenFast (o : Ontology) : Option Bool :=
  if Classifiers.isOntologyInconsistentBySat o then some false else Classification.fastConsistencyCheck o

/-- Whether `part ⊨ ax`, decided on the ⊥-module of `part` for `ax`; `some true` only when entailed. -/
def checkOnModule (part : Ontology) (idx : ModuleExtraction.LocalityIndex) (ax : Axiom) : Option Bool :=
  decidesAxiomEntails satThenFast (ModuleExtraction.extractBotModuleWithIndex idx part
    (Profile.axiomSig ax)).1 ax

/-- The candidates `o` entails, decided exactly on growing parts of `o`: each part's entailments
    are `o`'s by monotonicity, and a candidate one part does not entail (or leaves undecided) goes
    to the next. The parts are the given sub-ontologies (with their indexes), then `o`, which must
    decide every candidate left. -/
def checkTiered (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (parts : List (Ontology × ModuleExtraction.LocalityIndex)) (numWorkers : Nat)
    (cands : List Axiom) : Option (List Axiom) :=
  match parts with
  | [] =>
    ((Classifiers.mapIndependent numWorkers (fun ax => (checkOnModule o idx ax).map (ax, ·))
      cands).mapM id).map fun rows => rows.filterMap fun (ax, b) => if b then some ax else none
  | (part, partIdx) :: more =>
    let rows := Classifiers.mapIndependent numWorkers (fun ax => (ax, checkOnModule part partIdx ax)) cands
    let viaPart := rows.filterMap fun
      | (ax, some true) => some ax
      | _ => none
    let done : Std.HashMap String (List Axiom) :=
      viaPart.foldl (fun acc ax => let k := renderAxiom ax; acc.insert k (ax :: acc.getD k [])) {}
    let rest := cands.filter fun ax => !(done.getD (renderAxiom ax) []).contains ax
    (checkTiered o idx more numWorkers rest).map (viaPart ++ ·)

/-- Whether a checked model refutes `o ⊨ SubDataPropertyOf(r s)`: a model of the counterexample
    branch (a fresh `dF ⊑ r` disjoint from `s` with a value) on a module of `o`. With a TBox context
    the module is a TBox module and the model passes `checkNomRightOnComponent` (disjoint union with
    a model of the consistent `o`); otherwise it is a ⊥-module of `o`. Only prunes candidates. -/
def subDataRefuted (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (r s : IRI) : Bool :=
  let seed := Profile.axiomSig (.subDataProperty r s)
  let tryMod (mod : Ontology) (sig : Profile.Sig)
      (nomChecks? : Option (List (SROIQD.Concept × SROIQD.Concept))) : Bool :=
    match SROIQD.Termination.ExtendedQuery.negateQueryBranches mod (.subDataProperty r s) with
    | some [branch] =>
      match Normalize.normalizeWithDefs (branch ++ mod) with
      | some (_, p) =>
        match SROIQD.propose p (SROIQD.Limits.forProblem p) with
        | some (.model comp) =>
          p.checkSimple && SROIQD.checkModel p comp &&
            match nomChecks? with
            | some checks => Classifiers.checkNomRightOnComponent checks comp && duNomBoundsOk o sig comp
            | none => true
        | _ => false
      | none => false
    | _ => false
  match tctx? with
  | some tctx =>
    let (modT, sigT) := ModuleExtraction.extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt seed
    let (mod, sig) := ModuleExtraction.extractBotModuleWithIndex idx o seed
    tryMod modT sigT (some tctx.nomChecks) || tryMod mod sig none
  | none =>
    let (mod, sig) := ModuleExtraction.extractBotModuleWithIndex idx o seed
    tryMod mod sig none

/-- The told super-properties of each data property (reflexive-transitive, through
    `SubDataPropertyOf` and `EquivalentDataProperties`). Only chooses candidates. -/
def toldDataSupers (o : Ontology) (props : List IRI) : Std.HashMap IRI (Std.HashSet IRI) :=
  let edges : Std.HashMap IRI (List IRI) := o.foldl (fun m ax => match ax with
    | .subDataProperty r s => m.alter r fun xs => some (s :: xs.getD [])
    | .equivalentDataProperties rs =>
      rs.foldl (fun m r => m.alter r fun xs => some (rs ++ xs.getD [])) m
    | _ => m) {}
  let reach (r : IRI) : Std.HashSet IRI := Id.run do
    let mut seen : Std.HashSet IRI := ({} : Std.HashSet IRI).insert r
    let mut stack := [r]
    for _ in [0:edges.size + 1] do
      match stack with
      | [] => break
      | x :: rest =>
        stack := rest
        for y in edges.getD x [] do
          if !seen.contains y then
            seen := seen.insert y
            stack := y :: stack
    return seen
  props.foldl (fun m r => m.insert r (reach r)) {}

/-- A checked model of `o`, when the tableau finds one. -/
def checkedModel? (o : Ontology) : Option SROIQD.SROIQDModel :=
  match Normalize.normalizeWithDefs o with
  | some (_, p) =>
    match SROIQD.propose p (SROIQD.Limits.forProblem p) with
    | some (.model m) => if p.checkSimple && SROIQD.checkModel p m then some m else none
    | _ => none
  | none => none

/-- A checked model of `ext` with a module of `o` for `seed`: with a TBox context, of the TBox module,
    passing `checkNomRightOnComponent` (so its disjoint union with a model of the consistent `o` is
    a model of `o` and `ext`); otherwise of the ⊥-module of `o`. Returns the module's signature. -/
def moduleModel? (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (seed : Profile.Sig) (ext : Ontology) :
    Option (SROIQD.SROIQDModel × Profile.Sig) :=
  match tctx? with
  | some tctx =>
    let (mod, sig) := ModuleExtraction.extractBotModuleWithIndex tctx.tboxIdx tctx.tboxOnt seed
    (checkedModel? (ext ++ mod)).bind fun m =>
      if Classifiers.checkNomRightOnComponent tctx.nomChecks m && duNomBoundsOk o sig m
      then some (m, sig) else none
  | none =>
    let (mod, sig) := ModuleExtraction.extractBotModuleWithIndex idx o seed
    (checkedModel? (ext ++ mod)).map (·, sig)

/-- One checked model of `o` with a value of each `r` of `rs` on a fresh individual: for each `r`,
    the properties holding all of that individual's `r`-values (the others are not super-properties
    of `r`). `none` when there is no such model at hand. Only prunes candidates. -/
def groupDataWitness (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (props rs : List IRI) :
    Option (List (IRI × Std.HashSet IRI)) :=
  let ext := rs.zipIdx.map fun (r, i) =>
    Axiom.classAssertion (.dataSome r (.datatype literalDatatype)) (.named s!"urn:sabrina:subdata:w{i}")
  (moduleModel? o idx tctx? { data := rs } ext).bind fun (m, sig) =>
    let inSig : Std.HashSet IRI := sig.data.foldl (fun acc x => acc.insert x) {}
    let midx := SROIQD.ModelIndex.build m
    rs.zipIdx.mapM fun (r, i) =>
      let w := m.nomVal s!"urn:sabrina:subdata:w{i}"
      let rvals := midx.dataByPropWorld.getD (r, w) []
      if rvals.isEmpty then none
      else some (r, props.foldl (fun (acc : Std.HashSet IRI) s =>
        if inSig.contains s && rvals.all ((midx.dataByPropWorld.getD (s, w) []).contains ·) then
          acc.insert s else acc) {})

/-- Whether one checked model of `o` refutes `SubDataPropertyOf(r s)` for every row `(r, S)` and
    `s ∈ S`: each `r` gets a fresh `dF ⊑ r` with a value on a fresh individual, disjoint from each
    such `s`. Only prunes candidates. -/
def groupDataRefuted (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (rows : List (IRI × List IRI)) : Bool :=
  let seed : Profile.Sig := { data := rows.flatMap fun (r, ss) => r :: ss }
  let ext := rows.zipIdx.flatMap fun ((r, ss), i) =>
    let dF := s!"urn:sabrina:subdata:f{i}"
    .subDataProperty dF r ::
    .classAssertion (.dataSome dF (.datatype literalDatatype)) (.named s!"urn:sabrina:subdata:u{i}") ::
    ss.map fun s => .disjointDataProperties [dF, s]
  (moduleModel? o idx tctx? seed ext).isSome

/-- Consecutive pieces of at most `n` elements. -/
def chunksOf {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  let rec go (fuel : Nat) (xs : List α) : List (List α) :=
    match fuel, xs with
    | _, [] => []
    | 0, xs => [xs]
    | fuel + 1, xs => xs.take (max n 1) :: go fuel (xs.drop (max n 1))
  go xs.length xs

/-- Chunk size for `n` items over `w` workers: spread them out, at most 8 per chunk. -/
def spreadChunk (n w : Nat) : Nat := min 8 (max 1 ((n + w - 1) / max w 1))

/-- Split-and-retry over a list: `f` on the whole list, or on halves when it fails, up to `depth`
    splits; the elements no successful call covers are returned with `none`. -/
def splitRetry {α β : Type} (numWorkers : Nat) (f : List α → Option (List β)) :
    Nat → List α → List β × List α
  | _, [] => ([], [])
  | 0, xs => match f xs with
    | some ys => (ys, [])
    | none => ([], xs)
  | depth + 1, xs => match f xs with
    | some ys => (ys, [])
    | none =>
      if xs.length ≤ 1 then ([], xs) else
      let half := xs.length / 2
      let parts := Classifiers.mapIndependent numWorkers (splitRetry numWorkers f depth)
        [xs.take half, xs.drop half]
      (parts.flatMap Prod.fst, parts.flatMap Prod.snd)

/-- The pairs `(r, s)` that certified classification (`classifyCoupled`) does not refute: with a
    fresh `dF ⊑ r` disjoint from `s` and `X ≡ ∃dF.rdfs:Literal`, `X` is satisfiable exactly when
    `o ⊭ SubDataPropertyOf(r s)`. One classification for all pairs; `none` when it does not answer.
    Only chooses candidates: every output axiom is still decided exactly. -/
def coupledDataPairs (o : Ontology) (pairs : List (IRI × IRI)) (numWorkers : Nat) :
    Option (List (IRI × IRI)) :=
  let pre := "urn:sabrina:subdata:"
  let ext : Ontology := pairs.zipIdx.flatMap fun ((r, s), j) =>
    let dF := s!"{pre}p{j}"
    [.equivalentClasses [.named s!"{pre}P{j}", .dataSome dF (.datatype literalDatatype)],
     .subDataProperty dF r, .disjointDataProperties [dF, s]]
  (Classifiers.classifyCoupled (ext ++ o) (pairs.zipIdx.map fun (_, j) => s!"{pre}P{j}")
      numWorkers).bind fun h =>
    if !h.consistent then none else
    let u : Std.HashSet IRI := h.unsatisfiable.foldl (fun acc c => acc.insert c) {}
    some (pairs.zipIdx.filterMap fun (rs, j) => if u.contains s!"{pre}P{j}" then some rs else none)

/-- The properties of `rs` whose every non-told pair certified classification refutes at once: a
    fresh `dF ⊑ r` disjoint from each property `s` outside `told r`, and `X ≡ ∃dF.rdfs:Literal`
    satisfiable. `none` when the classification does not answer. Only chooses candidates. -/
def coupledDataCleared (o : Ontology) (rows : List (IRI × List IRI)) (numWorkers : Nat) :
    Option (List IRI) :=
  let pre := "urn:sabrina:subdata:"
  let ext : Ontology := rows.zipIdx.flatMap fun ((r, ss), i) =>
    let dF := s!"{pre}g{i}"
    .equivalentClasses [.named s!"{pre}G{i}", .dataSome dF (.datatype literalDatatype)] ::
    .subDataProperty dF r :: ss.map fun s => .disjointDataProperties [dF, s]
  (Classifiers.classifyCoupled (ext ++ o) (rows.zipIdx.map fun (_, i) => s!"{pre}G{i}")
      numWorkers).bind fun h =>
    if !h.consistent then none else
    let u : Std.HashSet IRI := h.unsatisfiable.foldl (fun acc c => acc.insert c) {}
    some (rows.zipIdx.filterMap fun ((r, _), i) => if u.contains s!"{pre}G{i}" then none else some r)

/-- Syntactic check that a data range uses only supported datatypes and valid literals,
    so its denotation on embedded values agrees across all interpretations. -/
def duSafeDataRange : DataRange → Bool
  | .datatype dt => dt == literalDatatype || Datatypes.supportedDatatype dt
  | .complement r => duSafeDataRange r
  | .intersection a b | .union a b => duSafeDataRange a && duSafeDataRange b
  | .oneOf ls => ls.all fun l => (Datatypes.decodeLiteral l).isSome
  | .restriction dt fs =>
    (dt == literalDatatype || Datatypes.supportedDatatype dt) &&
    fs.all fun f => (Datatypes.decodeLiteral f.bound).isSome

/-- Syntactic check that a class expression mentions no nominals, `owl:topObjectProperty`,
    `owl:topDataProperty`, custom datatypes, or ill-formed literals, so it is preserved by
    disjoint union of interpretations. -/
def duSafeClassExpr : ClassExpr → Bool
  | .named _ => true
  | .complement c => duSafeClassExpr c
  | .intersection a b | .union a b => duSafeClassExpr a && duSafeClassExpr b
  | .oneOf _ | .objectValue _ _ => false
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    (match r with | .named n | .inverse n => n != topObjectProperty) && duSafeClassExpr c
  | .objectSelf r => match r with | .named n | .inverse n => n != topObjectProperty
  | .dataSome dp d | .dataAll dp d | .dataMin _ dp d | .dataMax _ dp d | .dataExact _ dp d =>
    dp != topDataProperty && duSafeDataRange d
  | .dataValue dp l => dp != topDataProperty && (Datatypes.decodeLiteral l).isSome

/-- Syntactic check that an axiom is preserved by disjoint union `I_base ⊕ I_comp` (with all
    named individuals living in `I_base`): ABox axioms need only `I_base`, while TBox axioms
    must be free of nominals, `HasKey`, `owl:topObjectProperty`, `owl:topDataProperty`,
    and custom datatype definitions. -/
def duSafeAxiomCore : Axiom → Bool
  | .classAssertion c _ => duSafeClassExpr c
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ =>
    match r with | .named n | .inverse n => n != topObjectProperty
  | .dataAssertion dp _ _ | .negativeDataAssertion dp _ _ => dp != topDataProperty
  | .sameIndividuals _ | .differentIndividuals _ => true
  | .subClassOf a b => duSafeClassExpr a && duSafeClassExpr b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.all duSafeClassExpr
  | .subObjectProperty r s =>
    (match r with | .named n | .inverse n => n != topObjectProperty) &&
    (match s with | .named n | .inverse n => n != topObjectProperty)
  | .subObjectPropertyChain rs s =>
    rs.all (fun r => match r with | .named n | .inverse n => n != topObjectProperty) &&
    (match s with | .named n | .inverse n => n != topObjectProperty)
  | .equivalentObjectProperties rs | .disjointObjectProperties rs =>
    rs.all (fun r => match r with | .named n | .inverse n => n != topObjectProperty)
  | .inverseObjectProperties r s =>
    (match r with | .named n | .inverse n => n != topObjectProperty) &&
    (match s with | .named n | .inverse n => n != topObjectProperty)
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
    (match r with | .named n | .inverse n => n != topObjectProperty) && duSafeClassExpr c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .reflexiveObjectProperty r | .irreflexiveObjectProperty r
  | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r =>
    match r with | .named n | .inverse n => n != topObjectProperty
  | .subDataProperty r s => r != topDataProperty && s != topDataProperty
  | .equivalentDataProperties rs | .disjointDataProperties rs => rs.all (· != topDataProperty)
  | .dataPropertyDomain dp c => dp != topDataProperty && duSafeClassExpr c
  | .dataPropertyRange dp d => dp != topDataProperty && duSafeDataRange d
  | .functionalDataProperty dp => dp != topDataProperty
  | .datatypeDefinition _ _ => false
  | .hasKey .. => false

def duSafeAxiom (ax : Axiom) : Bool :=
  (duNomBoundedClass ax).isSome || duSafeAxiomCore ax

/-- Ontology whose TBox models compose with any model of `o` by disjoint union. -/
def disjointUnionSafe (o : Ontology) : Bool :=
  o.all duSafeAxiom

/-- One checked model of `o` with an `r`-edge between fresh individuals for each `r` of `rs`: for each
    `r`, the properties holding that edge (the others are not super-properties of `r`). `none` when
    there is no such model at hand. Only prunes candidates. -/
def groupRoleWitness (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (props rs : List IRI) :
    Option (List (IRI × Std.HashSet IRI)) :=
  let ext := rs.zipIdx.map fun (r, i) =>
    Axiom.objectAssertion (.named r) (.named s!"urn:sabrina:subobj:a{i}") (.named s!"urn:sabrina:subobj:b{i}")
  (moduleModel? o idx tctx? { obj := rs } ext).bind fun (m, sig) =>
    let inSig : Std.HashSet IRI := Std.HashSet.ofList sig.obj
    let midx := SROIQD.ModelIndex.build m
    rs.zipIdx.mapM fun (r, i) =>
      let w := m.nomVal s!"urn:sabrina:subobj:a{i}"
      let v := m.nomVal s!"urn:sabrina:subobj:b{i}"
      if midx.edgeSet.containsAt (w, v) r then
        some (r, props.foldl (fun (acc : Std.HashSet IRI) s =>
          if inSig.contains s && midx.edgeSet.containsAt (w, v) s then acc.insert s else acc) {})
      else none

/-- Told sub-properties: the role closure of the verified model's problem. -/
def toldSubOf (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m)) :
    Std.HashSet (IRI × IRI) :=
  match midx? with
  | some ⟨_, p, _⟩ => (Sabrina.ALC.roleClosure p.rules).foldl (fun acc (r, s) =>
      if !r.2 && !s.2 && r.1 != s.1 then acc.insert (r.1, s.1) else acc) {}
  | none => {}

/-- `groupRoleWitness` on the TBox module, then on the ⊥-module of `o`. -/
def roleWitnessTry (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (props rs : List IRI) :
    Option (List (IRI × Std.HashSet IRI)) :=
  match groupRoleWitness o idx tctx? props rs with
  | some rows => some rows
  | none => if tctx?.isSome then groupRoleWitness o idx none props rs else none

/-- For each property without an edge in the verified model, the properties that may contain it,
    from checked models of modules with an edge on fresh individuals: the TBox module first, then
    the ⊥-module of `o` (nominals can block the disjoint union). -/
def subPropWitnessSupers (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (props missing : List IRI) (numWorkers : Nat) :
    Std.HashMap IRI (Std.HashSet IRI) :=
  let effTctx? := if disjointUnionSafe o then tctx? else none
  let parts := Classifiers.mapIndependent numWorkers
    (splitRetry 1 (roleWitnessTry o idx effTctx? props) 3) (chunksOf 8 missing)
  (parts.flatMap Prod.fst).foldl (fun m rS => m.insert rS.1 rS.2) {}

/-- The properties without an edge in the verified model. -/
def subPropMissing (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m))
    (props : List IRI) : List IRI :=
  match midx? with
  | some ⟨_, _, midx⟩ => props.filter fun r => (midx.edgesByRole.getD r []).isEmpty
  | none => props

/-- Whether a witness model or the verified model refutes `SubObjectPropertyOf(r s)`. -/
def subPropRefuted (witnessSupers : Std.HashMap IRI (Std.HashSet IRI))
    (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m)) (rs : IRI × IRI) : Bool :=
  match witnessSupers[rs.1]?, midx? with
  | some supers, _ => !supers.contains rs.2
  | none, some ⟨_, _, midx⟩ =>
    (midx.edgesByRole.getD rs.1 []).any fun (u, v) => !midx.edgeSet.containsAt (u, v) rs.2
  | none, none => false

/-- Sub-property assertions between named object properties: told ones from the role hierarchy,
    the rest decided exactly (`checkBatchRuntime`). Untrusted stages only choose what to decide: an
    edge of the verified model of `o`, or a checked model of a module with an edge on fresh
    individuals (`groupRoleWitness`), refutes the pairs it does not hold. -/
def materializeSubProps (o : Ontology) (props : List IRI) (idx : ModuleExtraction.LocalityIndex)
    (tctx? : Option Classifiers.TBoxFastCtx) (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m)) (numWorkers : Nat) :
    Option (List Axiom) :=
  let toldSub := toldSubOf midx?
  let witnessSupers := subPropWitnessSupers o idx tctx? props (subPropMissing midx? props) numWorkers
  let pairs := props.flatMap fun r => (props.filter fun s => r != s).map fun s => (r, s)
  let mk (rs : IRI × IRI) : Axiom := .subObjectProperty (.named rs.1) (.named rs.2)
  let told := (pairs.filter fun rs => toldSub.contains rs).map mk
  let toCheck := (pairs.filter fun rs => !toldSub.contains rs && !subPropRefuted witnessSupers midx? rs).map mk
  (checkBatchRuntime o idx none egoIdx? numWorkers toCheck).map (told ++ ·)

/-- Sub-data-property axioms between named data properties. Every output axiom is decided
    exactly (`decidesAxiomEntails` with the fresh-data-property counterexample, on the told
    property axioms, then the TBox part of `o` when there is one, then `o`), or follows from a
    property proved empty (below `owl:bottomDataProperty`). Untrusted stages only choose what to
    decide: checked models of modules give each property the properties that may contain it
    (`groupDataWitness`, `dataWitnessSupers`); certified classification (`coupledDataCleared`,
    `coupledDataPairs`) or more models (`groupDataRefuted`, `subDataRefuted`) refute the rest. -/
def materializeSubDataProps (o : Ontology) (decls : List EntityDecl) (numWorkers : Nat)
    (tctx? : Option Classifiers.TBoxFastCtx := none) : Option (List Axiom) :=
  let props := namedDataProperties o decls
  if props.length < 2 then some [] else
  let idx := ModuleExtraction.LocalityIndex.build o
  let effTctx? := if disjointUnionSafe o then tctx? else none
  let toldSup := toldDataSupers o props
  -- Models of modules give each property the properties that may contain it ...
  let groupWitness (tc : Option Classifiers.TBoxFastCtx) (rs : List IRI) :
      List (IRI × Std.HashSet IRI) × List IRI :=
    let parts := Classifiers.mapIndependent numWorkers
      (splitRetry numWorkers (groupDataWitness o idx tc props) 3) (chunksOf (spreadChunk rs.length numWorkers) rs)
    (parts.flatMap Prod.fst, parts.flatMap Prod.snd)
  let groupRefute (tc : Option Classifiers.TBoxFastCtx) (rows : List (IRI × Std.HashSet IRI)) :
      List IRI × List (IRI × Std.HashSet IRI) :=
    let parts := Classifiers.mapIndependent numWorkers
      (splitRetry numWorkers (fun (rs : List (IRI × Std.HashSet IRI)) =>
        if groupDataRefuted o idx tc (rs.map fun (r, S) =>
            (r, S.toList.filter fun s => s != r && !(toldSup.getD r {}).contains s))
        then some (rs.map Prod.fst) else none) 3) (chunksOf 8 rows)
    (parts.flatMap Prod.fst, parts.flatMap Prod.snd)
  let (rows, unwitnessed) := Observability.timed "materialize.sub_data.group_witness"
    (fun _ => groupWitness effTctx? props)
    (fun r => [("props", .nat props.length), ("rows", .nat r.1.length), ("left", .nat r.2.length)])
  -- ... and more models refute the non-told ones of those.
  let nonTold (r : IRI) (S : List IRI) : List IRI :=
    S.filter fun s => s != r && !(toldSup.getD r {}).contains s
  let cleared := Observability.timed "materialize.sub_data.group_refute"
    (fun _ =>
      let byCoupled := (coupledDataCleared o (rows.map fun (r, S) => (r, nonTold r S.toList))
        numWorkers).getD []
      let byCoupledSet : Std.HashSet IRI := byCoupled.foldl (fun acc r => acc.insert r) {}
      byCoupled ++ (groupRefute effTctx? (rows.filter fun (r, _) => !byCoupledSet.contains r)).1)
    (fun r => [("rows", .nat rows.length), ("cleared", .nat r.length)])
  let clearedSet : Std.HashSet IRI := cleared.foldl (fun acc r => acc.insert r) {}
  let wit0 : Std.HashMap IRI (Std.HashSet IRI) := rows.foldl (fun acc (r, S) =>
    acc.insert r (if clearedSet.contains r then S.filter fun s => (toldSup.getD r {}).contains s else S)) {}
  -- The rest: certified classification clears what it can, models of modules handle the others.
  let clearedMore := Observability.timed "materialize.sub_data.coupled_group"
    (fun _ => if unwitnessed.isEmpty then [] else
      (coupledDataCleared o (unwitnessed.map fun r => (r, nonTold r props)) numWorkers).getD [])
    (fun l => [("props", .nat unwitnessed.length), ("cleared", .nat l.length)])
  let clearedMoreSet : Std.HashSet IRI := clearedMore.foldl (fun acc r => acc.insert r) {}
  let wit0 := clearedMore.foldl (fun acc r => acc.insert r (toldSup.getD r {})) wit0
  let unwitnessed := unwitnessed.filter fun r => !clearedMoreSet.contains r
  let told := o.filter fun
    | .subDataProperty .. | .equivalentDataProperties .. => true
    | _ => false
  let tboxPart := match tctx? with
    | some tctx => [(tctx.tboxOnt, tctx.tboxIdx)]
    | none => []
  let parts := (told, ModuleExtraction.LocalityIndex.build told) :: tboxPart
  let emptyAx (r : IRI) : Axiom := .subDataProperty r bottomDataProperty
  (Observability.timed "materialize.sub_data.empty"
    (fun _ => checkTiered o idx tboxPart numWorkers (unwitnessed.map emptyAx))
    (fun _ => [("unwitnessed", .nat unwitnessed.length)])).bind
    fun empties =>
  let emptySet : Std.HashSet IRI := empties.foldl (fun acc ax => match ax with
    | .subDataProperty r _ => acc.insert r
    | _ => acc) {}
  -- Models of modules, one property at a time, for the non-empty rest.
  let unwitnessed := unwitnessed.filter fun r => !emptySet.contains r
  let witMore := Observability.timed "materialize.sub_data.witness"
    (fun _ => if unwitnessed.isEmpty then {} else dataWitnessSupers o idx effTctx? props numWorkers unwitnessed)
    (fun w => [("props", .nat unwitnessed.length), ("rows", .nat w.size), ("tbox", .bool effTctx?.isSome)])
  let wit := witMore.fold (fun acc r S => acc.insert r S) wit0
  let fromEmpty := empties.flatMap fun ax => match ax with
    | .subDataProperty r _ =>
      if ax == emptyAx r then (props.filter (· != r)).map fun s => Axiom.subDataProperty r s else []
    | _ => []
  let refuted (r s : IRI) : Bool := match wit[r]? with
    | some supers => !supers.contains s
    | none => false
  let pairs := props.flatMap fun r => if emptySet.contains r then [] else
    (props.filter fun s => r != s && !refuted r s).map fun s => (r, s)
  -- A pair the told axioms entail needs no model; the others are tried for a refutation.
  let toldIdx := ModuleExtraction.LocalityIndex.build told
  let (toldPairs, open_) := pairs.partition fun (r, s) =>
    checkOnModule told toldIdx (.subDataProperty r s) == some true
  let survivors := toldPairs ++ Observability.timed "materialize.sub_data.refute"
    (fun _ => match (if open_.isEmpty then some [] else coupledDataPairs o open_ numWorkers) with
      | some kept => kept
      | none => (Classifiers.mapIndependent numWorkers (fun (rs : IRI × IRI) =>
          if subDataRefuted o idx effTctx? rs.1 rs.2 then none else some rs) open_).filterMap id)
    (fun l => [("pairs", .nat open_.length), ("left", .nat l.length)])
  let cands := survivors.map fun (r, s) => Axiom.subDataProperty r s
  (Observability.timed "materialize.sub_data.check"
    (fun _ => checkTiered o idx parts numWorkers cands)
    (fun r => [("candidates", .nat cands.length), ("empty", .nat emptySet.size),
      ("entailed", .nat (r.map List.length |>.getD 0))])).map fun checked => fromEmpty ++ checked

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

/-- The pairs `(a, b)` of individuals with `a` before `b` in `inds` and the same `world`. -/
def sameIndPairs (inds : List IRI) (world : IRI → Nat) : List (IRI × IRI) :=
  let xs := inds.zipIdx
  let byWorld : Std.HashMap Nat (List (IRI × Nat)) :=
    xs.foldl (fun m ai => m.insert (world ai.1) (ai :: m.getD (world ai.1) [])) {}
  xs.flatMap fun ai =>
    ((byWorld.getD (world ai.1) []).filter fun bj => ai.2 < bj.2).map fun bj => (ai.1, bj.1)

/-- Same-individual assertions: pairs the verified model puts in one world (every pair without
    one), each decided exactly. -/
def materializeSameInds (o : Ontology) (inds : List IRI) (idx : ModuleExtraction.LocalityIndex)
    (_tctx? : Option Classifiers.TBoxFastCtx) (egoIdx? : Option Classifiers.ABoxEgoIndex)
    (midx? : Option (Sigma fun m => SROIQD.Problem × SROIQD.ModelIndex m)) (numWorkers : Nat) :
    Option (List Axiom) :=
  let world : IRI → Nat := match midx? with
    | some ⟨_, _, midx⟩ => fun a => (midx.indVal (.named a)).val
    | none => fun _ => 0
  checkBatchRuntime o idx none egoIdx? numWorkers
    ((sameIndPairs inds world).map fun ab => .sameIndividuals [.named ab.1, .named ab.2])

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

/-- The pair of a `SubDataPropertyOf` axiom between distinct data properties. -/
def subDataPropPair : Axiom → Option (IRI × IRI)
  | .subDataProperty r s => if r == s then none else some (r, s)
  | _ => none

/-- The successors of each property in a list of pairs. -/
def pairSupers (ps : List (IRI × IRI)) : Std.HashMap IRI (List IRI) :=
  ps.foldl (fun m (r, s) => m.alter r fun xs => some (s :: xs.getD [])) {}

/-- Whether the pairs are transitively closed: `r ⊑ t ⊑ s` with `r ≠ s` gives `r ⊑ s`. -/
def pairsClosed (ps : List (IRI × IRI)) (E : Std.HashSet (IRI × IRI))
    (supers : Std.HashMap IRI (List IRI)) : Bool :=
  ps.all fun (r, t) => (supers.getD t []).all fun s => r == s || E.contains (r, s)

/-- Drop the indirect inferred axioms of the kind `pair` reads, as `SubClassOf` keeps only direct
    parents. Entailed pairs are those of `asserted` and `inferred`; `r ⊑ s` is indirect when a
    property `t` equivalent to neither has `r ⊑ t ⊑ s`. Pairs inside an equivalence class are kept,
    so equivalent properties stay stated. Filters only when the pairs are transitively closed, the
    case of a complete materialization, so nothing is lost (`directBy_complete`). -/
def directBy (pair : Axiom → Option (IRI × IRI)) (asserted inferred : List Axiom) : List Axiom :=
  let ps := (asserted ++ inferred).filterMap pair
  let E : Std.HashSet (IRI × IRI) := Std.HashSet.ofList ps
  let supers := pairSupers ps
  if !pairsClosed ps E supers then inferred else
  let equiv (a b : IRI) : Bool := E.contains (a, b) && E.contains (b, a)
  let indirect (r s : IRI) : Bool :=
    !equiv r s && (supers.getD r []).any fun t =>
      t != r && t != s && !equiv t r && !equiv t s && E.contains (t, s)
  inferred.filter fun ax => match pair ax with
    | some (r, s) => !indirect r s
    | none => true

/-- The inferred sub-property axioms that `opts` asks for: all entailed ones of a kind under its
    `includeAll…` option (`--all-inferred`), otherwise the direct ones. -/
def selectSubProperties (opts : MaterializeOptions) (asserted inferred : List Axiom) : List Axiom :=
  let obj := if opts.includeAllSubObjectProperties then inferred
    else directBy subPropPair asserted inferred
  if opts.includeAllSubDataProperties then obj else directBy subDataPropPair asserted obj

/-- Drop axioms already present in `asserted` (indexed by `renderAxiom` with exact equality check)
    and any axiom rejected by `keep` (e.g. SWRL guard-class filter). -/
def filterFreshInferred (asserted raw : List Axiom) (keep : Axiom → Bool := fun _ => true) : List Axiom :=
  let assertedByKey : Std.HashMap String (List Axiom) :=
    asserted.foldl (fun m a => let k := renderAxiom a; m.insert k (a :: m.getD k [])) {}
  raw.filter fun ax => !(assertedByKey.getD (renderAxiom ax) []).contains ax && keep ax

/-- Pure CLI post-processing for non-bounded materialization: drop already-asserted and
    filtered-out axioms, then apply direct/all sub-property selection. -/
def filterAndSelectMaterialized (opts : MaterializeOptions) (asserted raw subData : List Axiom)
    (keep : Axiom → Bool := fun _ => true) : List Axiom :=
  selectSubProperties opts asserted (filterFreshInferred asserted (raw ++ subData) keep)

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

/-! Coverage check and repair of the untrusted direct filters, shared by every materialization
    engine (proofs in `CoupledMaterialize.lean`). -/
namespace Sabrina.OWL2.CoupledMaterialize

open Sabrina.OWL2
open Sabrina.OWL2.Materialize

/-- Class pairs an axiom states directly. -/
def subPairsOf : Axiom → List (IRI × IRI)
  | .subClassOf (.named a) (.named b) => [(a, b)]
  | .equivalentClasses cs =>
    if cs.all ClassExpr.isNamed then
      let ns := cs.filterMap fun | .named c => some c | _ => none
      ns.flatMap fun x => ns.map (x, ·)
    else []
  | _ => []

def unsatOf : Axiom → Option IRI
  | .subClassOf (.named c) (.named b) => if b == nothing then some c else none
  | _ => none

def typePairOf : Axiom → Option (IRI × IRI)
  | .classAssertion (.named c) (.named a) => some (a, c)
  | _ => none

def samePairOf : Axiom → Option (IRI × IRI)
  | .sameIndividuals [.named a, .named b] => some (a, b)
  | _ => none

/-- Number of entries per first component: a rank that the check makes decrease. -/
def rankMap (ps : List (IRI × IRI)) : Std.HashMap IRI Nat :=
  ps.foldl (fun m p => m.alter p.1 fun n => some (n.getD 0 + 1)) {}

/-- `a ⊑ b` follows from the written pairs `W`, the written unsatisfiable classes `U`, and the
    pairs of `S` (each covered in turn) through a written super-class of smaller rank. -/
def subOk (S W : Std.HashSet (IRI × IRI)) (Wsup : Std.HashMap IRI (List IRI)) (U : Std.HashSet IRI)
    (rank : IRI → Nat) (a b : IRI) : Bool :=
  a == b || b == thing || W.contains (a, b) || U.contains a ||
    (Wsup.getD a []).any fun t => S.contains (t, b) && decide (rank t < rank a)

def typeOk (useS : Bool) (S T : Std.HashSet (IRI × IRI)) (Tsup : Std.HashMap IRI (List IRI)) (a c : IRI) :
    Bool :=
  c == thing || T.contains (a, c) || (useS && (Tsup.getD a []).any fun d => S.contains (d, c))

def sameOk (Q : Std.HashSet (IRI × IRI)) (a b : IRI) : Bool :=
  a == b || Q.contains (a, b) || Q.contains (b, a)

def covW (raw : List Axiom) : Std.HashSet (IRI × IRI) := Std.HashSet.ofList (raw.flatMap subPairsOf)
def covWsup (raw : List Axiom) : Std.HashMap IRI (List IRI) := Materialize.pairSupers (raw.flatMap subPairsOf)
def covU (raw : List Axiom) : Std.HashSet IRI := Std.HashSet.ofList (raw.filterMap unsatOf)
def covT (raw : List Axiom) : Std.HashSet (IRI × IRI) := Std.HashSet.ofList (raw.filterMap typePairOf)
def covTsup (raw : List Axiom) : Std.HashMap IRI (List IRI) := Materialize.pairSupers (raw.filterMap typePairOf)
def covQ (raw : List Axiom) : Std.HashSet (IRI × IRI) := Std.HashSet.ofList (raw.filterMap samePairOf)

def wantSub (opts : MaterializeOptions) : Bool := opts.includeDirectSubClass || opts.includeAllSubClass
def wantTypes (opts : MaterializeOptions) : Bool := opts.includeDirectTypes || opts.includeAllTypes

def subMissingFrom (subs : List (IRI × IRI)) (opts : MaterializeOptions) (raw : List Axiom) : List Axiom :=
  if wantSub opts then
    let S := Std.HashSet.ofList subs
    let W := covW raw
    let Wsup := covWsup raw
    let U := covU raw
    let rm := rankMap subs
    subs.filterMap fun p =>
      if subOk S W Wsup U (fun c => rm.getD c 0) p.1 p.2 then none
      else some (.subClassOf (.named p.1) (.named p.2))
  else []

def typeMissingFrom (subs types : List (IRI × IRI)) (opts : MaterializeOptions) (raw : List Axiom) : List Axiom :=
  if wantTypes opts then
    let S := Std.HashSet.ofList subs
    let T := covT raw
    let Tsup := covTsup raw
    let useS := wantSub opts
    types.filterMap fun p =>
      if typeOk useS S T Tsup p.1 p.2 then none
      else some (.classAssertion (.named p.2) (.named p.1))
  else []

end Sabrina.OWL2.CoupledMaterialize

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
  let clsTyp := materializedClassAxioms hier opts ++ materializedTypeAxioms real opts
  -- The direct filters are untrusted: write any pair of the exact closure they would lose.
  let allTypes := real.entries.flatMap fun e => e.allTypes.map fun c => (e.individual, c)
  let subRep := CoupledMaterialize.subMissingFrom hier.subsumptions opts clsTyp
  let typRep := CoupledMaterialize.typeMissingFrom hier.subsumptions allTypes opts clsTyp
  let rawInferred := clsTyp ++ subRep ++ typRep ++ extraInferred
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

-- Anonymous labels as `encodeOntologyRDF` writes them, so an annotated anonymous individual
-- stays one node and never meets a fresh one.
private def encodeAnnotSubject : AnnotationSubject → RDFTerm
  | .iri v => .iri v
  | .anonymous _ loc => .bnode (OWLMapping.encodeAnonLabel loc)

private def encodeAnnotValue : AnnotationValue → RDFTerm
  | .iri v => .iri v
  | .anonymous _ loc => .bnode (OWLMapping.encodeAnonLabel loc)
  | .literal l => .literal l.lexical l.datatype none

/-- The RDF triple an annotation axiom is written as. -/
def annotationAxiomTriple : AnnotationAxiom → RDFTriple
  | .assertion p s v => ⟨encodeAnnotSubject s, p, encodeAnnotValue v⟩
  | .subProperty sub sup => ⟨.iri sub, rdfsSubPropertyOf, .iri sup⟩
  | .domain p dom => ⟨.iri p, rdfsDomain, .iri dom⟩
  | .range p rng => ⟨.iri p, rdfsRange, .iri rng⟩

/-- Render a materialized ontology (with declarations, annotations, prefixes,
    optional ontology/version IRIs, and optional DL-Safe SWRL rules) into
    `.ofn`, `.ttl`, or `.owl` (RDF/XML). An error says why RDF/XML cannot express the result
    (`Serialize.rdfxmlUnwritable`); the other formats express every ontology. -/
def renderMaterialized (fmt : OutputFormat) (decls : List EntityDecl)
    (annots : List AnnotationAxiom) (ont : Ontology) (prefixes : PrefixMap := [])
    (ontIRI : Option IRI := none) (verIRI : Option IRI := none)
    (rules : List SWRL.SWRLRule := []) : Except String String :=
  match fmt with
  | .ofn =>
    .ok (renderDocumentOFN decls annots ont prefixes ontIRI verIRI [] rules)
  | .ttl =>
    let baseGraph := encodeOntologyRDF decls ont ontIRI verIRI [] rules
    let fullGraph : RDFGraph := {
      triples := baseGraph.triples ++ annots.map annotationAxiomTriple
      prefixes := prefixes
    }
    .ok (renderTurtle fullGraph)
  | .rdfxml =>
    let baseGraph := encodeOntologyRDF decls ont ontIRI verIRI [] rules
    let fullGraph : RDFGraph := {
      triples := baseGraph.triples ++ annots.map annotationAxiomTriple
      prefixes := prefixes
    }
    renderRDFXML fullGraph

end Sabrina.OWL2.Materialize
