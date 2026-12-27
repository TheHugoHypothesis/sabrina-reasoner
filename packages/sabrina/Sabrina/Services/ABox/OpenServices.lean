import Sabrina.Services.ABox.MaterializeCertify
import Sabrina.Services.Rules.SWRLReduction.Between
import Proofs.Services.Explain.Justification

/-!
# Classification, realization and materialization over data values that are not asserted

When a rule reads a data property whose values are not all asserted, lowering the rules to axioms
misses instances, and only the case search decides `o` with the rules (`SWRL.openDecide`). The
services here use it for single facts:

* `baseFacts`: the facts of the lowering. It is incomplete here but sound (`baseFacts_sound`).
* `fillFacts`: each candidate that these facts do not reach and no known model refutes is decided on its
  counterexample branch (`cex`). An answer adds the fact, or a model that refutes it and more.
* The result is checked: every candidate is reached or refuted (`subsOK`, `typesOK`, ...). So the
  facts are complete whatever the search did, and sound since each was proved.

* Classification asks for single facts only where the classifications without the rules leave a
  pair open (`SWRL.classifyBetween`).

`openClassify_correct`, `openRealize_correct` and `openMaterialize_correct` are the results.
-/

namespace Sabrina.OWL2.OpenServices

open Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.Materialize Sabrina.OWL2.MaterializeCertify
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax (EntityDecl)
open Sabrina.OWL2.Classification (ClassHierarchy RealizationResult)
open Sabrina.OWL2.Classifiers (computeDirectTypesFast)

/-- `o` with the rules entails `φ` under the official semantics. -/
abbrev Ent (N : List IRI) (o : Ontology) (rules : List SWRLRule) (φ : Axiom) : Prop :=
  EntailsWithRules realDatatypeMap realBuiltinSem N o rules [φ]

/-! ## 1. Deciding one fact -/

/-- The branch in which `φ` fails, with anonymous witnesses of document `d`. -/
def cex (d : String) : Axiom → Option (List Axiom)
  | .subClassOf (.named a) (.named b) =>
    some [.classAssertion (.intersection (.named a) (.complement (.named b))) (.anonymous d "0")]
  | .classAssertion (.named c) (.named a) =>
    some [.classAssertion (.complement (.named c)) (.named a)]
  | .sameIndividuals [.named a, .named b] => some [.differentIndividuals [.named a, .named b]]
  | .subObjectProperty (.named r) (.named s) =>
    some [.objectAssertion (.named r) (.anonymous d "0") (.anonymous d "1"),
      .negativeObjectAssertion (.named s) (.anonymous d "0") (.anonymous d "1")]
  | .objectAssertion (.named r) (.named a) (.named b) =>
    some [.negativeObjectAssertion (.named r) (.named a) (.named b)]
  | .dataAssertion p (.named a) l => some [.negativeDataAssertion p (.named a) l]
  | _ => none

/-- Decide whether `o` with the rules entails `φ`: `unsat` when it does, a counterexample when it
    does not. -/
def decideFact (o : Ontology) (N : List IRI) (rules : List SWRLRule) (φ : Axiom) : OpenResult :=
  match cex (freshRuleAnonDoc o rules) φ with
  | some bs => openDecide (bs ++ o) N rules
  | none => .unknown

/-! ## 2. Models as refutations -/

/-- A pool entry refutes only facts that are not entailed. -/
def Refutes (N : List IRI) (o : Ontology) (rules : List SWRLRule) (p : PoolM) : Prop :=
  p.Faithful ∧ ∀ φ, axiomAnonDocs φ = [] → Ontology.realFree [φ] = true → φ.readsNoDatatype →
    (∀ defs hlit hbi,
      ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi) φ) →
    ¬ Ent N o rules φ

/-- `a` has an instance in an entry. -/
def nonemptyP (p : PoolM) (a : IRI) : Bool :=
  a != thing && a != nothing && (p.classWorlds.getD a #[]).any fun w =>
    if w < p.m.graph.additionalWorlds + 1 then p.atoms.contains (a, w) else false

section Checks
variable (g : Graph) (pool : Array PoolM)

/-- `a` is reached to be empty. -/
def emptyReached (a : IRI) : Bool := (reachSet g (.cls a)).contains (.cls nothing)

def unsatOK (NC : List IRI) : Bool :=
  NC.all fun a => emptyReached g a || pool.any (nonemptyP · a)

def subsOK (NC : List IRI) : Bool :=
  NC.all fun a =>
    let R := reachSet g (.cls a)
    NC.all fun b => subReached R b || pool.any (subP · a b)

def typesOK (inds NC : List IRI) : Bool :=
  inds.all fun a =>
    let R := reachSet g (.ind a)
    NC.all fun c => typeReached R c || pool.any (typeP · c a)

def samesOK (inds : List IRI) : Bool :=
  inds.all fun a =>
    let R := reachSet g (.ind a)
    inds.all fun b => sameReached R b || pool.any (sameP · a b)

def objsOK (ps : List IRI) : Bool :=
  ps.all fun r =>
    let R := reachSet g (.obj r)
    ps.all fun s => r == s || objReached R s || pool.any (objP · r s)

end Checks

/-! ## 4. The facts of the lowering -/

/-- Facts the lowered ontology `L` entails, where the lowering is sound; else those of `o` alone,
    as also when no individual is named: DL-safe rules then say nothing, and the axioms of their
    lowering only cost time.
    `false`: the ontology is inconsistent already without the missing rule instances. -/
def baseFacts (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (w : Nat) (strategy : Strategy) : List Axiom :=
  let own := fun (_ : Unit) =>
    match materializeRuleFreePipeline o decls opts w strategy with
    | some res => if res.consistent then res.inferredAxioms else []
    | none => []
  if rules.isEmpty || (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)).isEmpty then
    own () else
  match SWRL.lowerRulesGuarded o decls rules with
  | .error _ => own ()
  | .ok (L, _, guard?) =>
    if !(concreteAtomsOK rules && guard?.all fun g => SWRL.guardFresh g o rules []) then own () else
    match swrlEngine L decls opts w strategy guard? with
    | none => own ()
    | some res =>
      if !res.consistent then [] else
      let subData := (subDataStep L decls opts w strategy).getD []
      selectSubProperties opts o (filterFreshInferred o
        (res.inferredAxioms ++ subData ++ L.filter isNamedFact) (swrlKeep guard?))

/-! ## 5. Filling in the missing facts -/

/-- The search state: verified models, and the facts proved so far (newest first) with the graph
    of all known hierarchy facts. -/
structure Fill where
  pool : Array PoolM
  facts : List Axiom
  graph : Graph

/-- What the search keeps: refuting models and entailed facts. -/
def Fill.Sound (N : List IRI) (o : Ontology) (rules : List SWRLRule) (s : Fill) : Prop :=
  (∀ p ∈ s.pool, Refutes N o rules p) ∧ ∀ ax ∈ s.facts, Ent N o rules ax

/-- One candidate `φ`: known when `reached`, refuted when `ref` holds of a model; else decided. -/
def fillOne (o : Ontology) (N : List IRI) (rules : List SWRLRule) (base : List Axiom) (φ : Axiom)
    (reached : Graph → Bool) (ref : PoolM → Bool) (s : Fill) : Fill :=
  if s.pool.any ref || reached s.graph then s else
  match Observability.timed "open.fact" (fun _ => decideFact o N rules φ)
      (fun r => [("entailed", .str (match r with | .sat .. => "no" | .unsat => "yes" | .unknown => "?")),
        ("pool", .nat s.pool.size)]) with
  | .sat _ m => { s with pool := s.pool.push (mkPoolM m) }
  | .unsat =>
    let facts := φ :: s.facts
    { s with facts := facts, graph := mkGraph (hierarchyFacts (o ++ (base ++ facts))) }
  | .unknown => s

/-- Models in which many classes and properties have instances, by one search for all of `seeds`,
    then for halves. They only save later searches. -/
def seedPool (o : Ontology) (N : List IRI) (rules : List SWRLRule) :
    Nat → List Axiom → Array PoolM → Array PoolM
  | 0, _, pool => pool
  | n + 1, seeds, pool =>
    if seeds.isEmpty then pool else
    match openDecide (seeds ++ o) N rules with
    | .sat _ m => pool.push (mkPoolM m)
    | _ =>
      if seeds.length ≤ 1 then pool else
      let k := seeds.length / 2
      seedPool o N rules n (seeds.drop k) (seedPool o N rules n (seeds.take k) pool)

/-- What a service asks for. -/
structure Wants where
  classes : List IRI := []
  inds : List IRI := []
  /-- Unsatisfiable classes and sub-classes. -/
  subs : Bool := false
  types : Bool := false
  sames : Bool := false
  /-- Object properties to compare. -/
  objs : List IRI := []
  /-- Properties whose assertions between named individuals are looked for. -/
  objAssertions : List IRI := []
  dataAssertions : List IRI := []

/-- One witness for each class and property. -/
def seedsOf (d : String) (want : Wants) : List Axiom :=
  let cs := if want.subs then want.classes else []
  (cs.zipIdx.map fun (c, i) => .classAssertion (.named c) (.anonymous d s!"c{i}")) ++
  want.objs.zipIdx.map fun (r, i) =>
    .objectAssertion (.named r) (.anonymous d s!"r{i}") (.anonymous d s!"s{i}")

/-- The property assertions between named individuals that hold in a model. -/
def assertionCands (p : PoolM) (inds : List IRI) (want : Wants) : List (Axiom × (PoolM → Bool)) :=
  let at_ : Std.HashMap Nat (List IRI) :=
    inds.foldl (fun m a => m.alter (p.nom a) fun l => some (a :: l.getD [])) {}
  (want.objAssertions.flatMap fun r => (p.propEdges.getD r #[]).toList.flatMap fun (u, v) =>
    (at_.getD u []).flatMap fun a => (at_.getD v []).map fun b =>
      (.objectAssertion (.named r) (.named a) (.named b),
        fun q => !q.edges.contains (r, q.nom a, q.nom b))) ++
  want.dataAssertions.flatMap fun dp => (p.dataByProp.getD dp []).flatMap fun uv =>
    match DataModelCheck.valueToLiteralChecked? uv.2 with
    | some l => (at_.getD uv.1.val []).map fun a =>
        (.dataAssertion dp (.named a) l,
          fun (q : PoolM) => !q.m.hasDataEdge dp (q.m.nomVal a) uv.2)
    | none => []

/-- Decide the candidates of `want` that `base` does not reach. -/
def fillFacts (o : Ontology) (N : List IRI) (rules : List SWRLRule) (base : List Axiom)
    (want : Wants) (pool : Array PoolM) : Fill :=
  let seeds := seedsOf (freshRuleAnonDoc o rules) want
  let one := fillOne o N rules base
  let s : Fill := { pool := seedPool o N rules (seeds.length.log2 + 2) seeds pool, facts := []
                    graph := mkGraph (hierarchyFacts (o ++ base)) }
  let s := if !want.subs then s else want.classes.foldl (fun s a =>
    one (.subClassOf (.named a) (.named nothing)) (emptyReached · a) (nonemptyP · a) s) s
  let s := if !want.subs then s else want.classes.foldl (fun s a => want.classes.foldl (fun s b =>
    one (.subClassOf (.named a) (.named b)) (fun g => subReached (reachSet g (.cls a)) b)
      (subP · a b) s) s) s
  let s := if !want.sames then s else want.inds.foldl (fun s a => want.inds.foldl (fun s b =>
    one (.sameIndividuals [.named a, .named b]) (fun g => sameReached (reachSet g (.ind a)) b)
      (sameP · a b) s) s) s
  let s := if !want.types then s else want.inds.foldl (fun s a => want.classes.foldl (fun s c =>
    one (.classAssertion (.named c) (.named a)) (fun g => typeReached (reachSet g (.ind a)) c)
      (typeP · c a) s) s) s
  let s := want.objs.foldl (fun s r => want.objs.foldl (fun s t => if r == t then s else
    one (.subObjectProperty (.named r) (.named t)) (fun g => objReached (reachSet g (.obj r)) t)
      (objP · r t) s) s) s
  if want.objAssertions.isEmpty && want.dataAssertions.isEmpty then s else
  let known := Std.HashSet.ofList ((o ++ base).filter isNamedFact |>.map fun a => reprStr a)
  let cands := match s.pool[0]? with | some p => assertionCands p want.inds want | none => []
  cands.foldl (fun s (φ, ref) => if known.contains (reprStr φ) then s else
    one φ (fun _ => false) ref s) s

/-- `g` reaches the named fact. -/
def factReached (g : Graph) : Axiom → Bool
  | .subClassOf (.named a) (.named b) => subReached (reachSet g (.cls a)) b
  | .classAssertion (.named c) (.named a) => typeReached (reachSet g (.ind a)) c
  | .sameIndividuals [.named a, .named b] => sameReached (reachSet g (.ind a)) b
  | .subObjectProperty (.named r) (.named s) => objReached (reachSet g (.obj r)) s
  | _ => false

/-- Leave out the facts that the others reach. -/
def pruneFacts (known : List Axiom) : List Axiom → List Axiom → List Axiom
  | kept, [] => kept
  | kept, φ :: rest =>
    let known' := hierarchyFacts (known ++ (kept ++ rest))
    pruneFacts known (if factReached (mkGraph known') φ then kept else φ :: kept) rest

/-! ## 6. The facts of a service -/

inductive OpenFacts where
  | inconsistent
  /-- Entailed facts `out` and refuting models. -/
  | facts (out : List Axiom) (pool : Array PoolM)
  | undecided

/-- Entailed facts and refuting models, from a verified model `m` of `o` with the rules. -/
def factsFrom (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (want : Wants) (w : Nat) (strategy : Strategy)
    (m : SROIQD.SROIQDModel) :
    List Axiom × Array PoolM :=
  let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  let base := Observability.timed "open.base_facts"
    (fun _ => baseFacts o decls rules opts w strategy) (fun b => [("facts", .nat b.length)])
  let s := Observability.timed "open.fill" (fun _ => fillFacts o N rules base want #[mkPoolM m])
    (fun s => [("facts", .nat s.facts.length), ("pool", .nat s.pool.size)])
  (base ++ pruneFacts (o ++ base) [] s.facts, s.pool)

/-- A model of `o` with the rules, or that there is none. -/
def baseModel (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) : OpenResult :=
  Observability.timed "open.base_model" (fun _ =>
    openDecide ([] ++ o) (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) rules)
    (fun _ => [])

def openFacts (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (want : Wants) (w : Nat) (strategy : Strategy) : OpenFacts :=
  match baseModel o decls rules with
  | .unsat => .inconsistent
  | .unknown => .undecided
  | .sat _ m =>
    let r := factsFrom o decls rules opts want w strategy m
    .facts r.1 r.2

/-! ## 7. Classification -/

/-- The hierarchy over `NC` that `g` reaches. -/
def reachedHierarchy (g : Graph) (NC : List IRI) : ClassHierarchy :=
  { consistent := true, classes := NC, unsatisfiable := NC.filter (emptyReached g)
    pairs := NC.flatMap fun a =>
      let R := reachSet g (.cls a)
      (NC.filter (subReached R)).map (a, ·) }

/-- Named facts only: without anonymous individuals. -/
def anonFree (out : List Axiom) : Bool := out.all fun a => (axiomAnonDocs a).isEmpty

/-- Options that leave out what classification does not need. -/
def hierarchyOnly : MaterializeOptions :=
  { includeSubObjectProperties := false, includeSubDataProperties := false
    includeDirectTypes := false, includeObjectPropertyAssertions := false
    includeDataPropertyAssertions := false, includeSameIndividuals := false }

/-- Classify `o` with DL-safe rules that may read data values nobody asserted, over
    `ruleOutputClasses`: between the classifications without the rules (`SWRL.classifyBetween`),
    else fact by fact. `none` when the case search leaves a fact undecided. -/
def openClassify (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) (w : Nat := 8)
    (strategy : Strategy := {}) : Option ClassHierarchy :=
  let NC := ruleOutputClasses o decls rules
  match baseModel o decls rules with
  | .unsat => some (SWRL.inconsistentOver NC)
  | .unknown => none
  | .sat _ m =>
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    let sat := fun (o : Ontology) (rules : List SWRLRule) (extra : List Axiom) =>
      match openDecide (extra ++ o) N rules with
      | .sat _ _ => some true
      | _ => none
    let between := match SWRL.knownForm o rules with
      | none => SWRL.classifyBetween o decls rules w false strategy (fun _ => some true)
          (fun _ => sat o rules) (fun _ => N.head?) NC
      | some (o', rules') => SWRL.classifyBetween o' decls rules' w false strategy
          (fun _ => sat o' rules' []) (fun _ => sat o' rules') (fun _ => N.head?) NC (some o)
    match between with
    | some h => some h
    | none =>
      let r := factsFrom o decls rules hierarchyOnly { classes := NC, subs := true } w strategy m
      let g := mkGraph (hierarchyFacts (o ++ r.1))
      if anonFree r.1 && unsatOK g r.2 NC && subsOK g r.2 NC then some (reachedHierarchy g NC)
      else none

/-! ## 8. Realization -/

def typesOnly : MaterializeOptions := { hierarchyOnly with includeDirectTypes := true }

/-- Realize `o` with DL-safe rules that may read data values nobody asserted, over the named
    individuals of the input and `ruleOutputClasses`. -/
def openRealize (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) (w : Nat := 8)
    (strategy : Strategy := {}) : Option RealizationResult :=
  let NC := ruleOutputClasses o decls rules
  let inds := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  match openFacts o decls rules typesOnly
      { classes := NC, inds := inds, subs := true, types := true } w strategy with
  | .inconsistent => some { consistent := false, individuals := [], entries := [] }
  | .undecided => none
  | .facts out pool =>
    let g := mkGraph (hierarchyFacts (o ++ out))
    if anonFree out && unsatOK g pool NC && subsOK g pool NC && typesOK g pool inds NC then
      let subs := Classifiers.setOfPairs (reachedHierarchy g NC).subsumptions
      some { consistent := true, individuals := inds
             entries := inds.map fun a =>
               let R := reachSet g (.ind a)
               let all := NC.filter (typeReached R)
               { individual := a, allTypes := all, directTypes := computeDirectTypesFast all subs } }
    else none

/-! ## 9. Materialization -/

/-- `xs`, then the members of `ys` it lacks. -/
def withNew (xs ys : List IRI) : List IRI := xs ++ (ys.filter fun y => !xs.contains y).eraseDups

/-- The object properties of the rules, which need not occur in the ontology. -/
def ruleObjProps (rules : List SWRLRule) : List IRI :=
  rules.flatMap fun r => (r.body ++ r.head).filterMap fun
    | .objectPropertyAtom r _ _ =>
      let p := atomRoleIRI r
      if p == topObjectProperty || p == bottomObjectProperty then none else some p
    | _ => none

def ruleDataProps (rules : List SWRLRule) : List IRI :=
  rules.flatMap fun r => (r.body ++ r.head).filterMap fun
    | .dataPropertyAtom p _ _ =>
      if p == topDataProperty || p == bottomDataProperty then none else some p
    | _ => none

/-- Materialize `o` with DL-safe rules that may read data values nobody asserted. The vocabulary
    includes the classes and properties that only the rules name. -/
def openMaterialize (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions := {}) (w : Nat := 8) (strategy : Strategy := {}) :
    Option MaterializeResult :=
  let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  let NC := withNew (CoupledMaterialize.matClasses o decls)
    ((ruleOutputClasses o decls rules).filter SROIQD.isCoreClassIRI)
  let inds := withNew (Classification.collectNamedIndividuals o decls) N
  let ps := withNew (collectNamedObjectProperties o decls) (ruleObjProps rules)
  let dps := withNew (namedDataProperties o decls) (ruleDataProps rules)
  let subs := CoupledMaterialize.wantSub opts
  let types := CoupledMaterialize.wantTypes opts
  let want : Wants :=
    { classes := NC, inds := inds, subs := subs, types := types
      sames := opts.includeSameIndividuals
      objs := if opts.includeSubObjectProperties then ps else []
      objAssertions := if opts.includeObjectPropertyAssertions then ps else []
      dataAssertions := if opts.includeDataPropertyAssertions then dps else [] }
  match openFacts o decls rules opts want w strategy with
  | .inconsistent => some { consistent := false, assertedAxioms := o, inferredAxioms := []
                            materializedOntology := if opts.includeAsserted then o else [] }
  | .undecided => none
  | .facts out pool =>
    let g := mkGraph (hierarchyFacts (o ++ out))
    if (!subs || subsOK g pool NC) && (!types || typesOK g pool inds NC) &&
        (!opts.includeSameIndividuals || samesOK g pool inds) &&
        (!opts.includeSubObjectProperties || objsOK g pool ps) then
      let dats := if opts.includeSubDataProperties then
        datCands g opts.includeAllSubDataProperties (o ++ out) dps else []
      (dataExtra o rules N dats).map fun extra =>
        let out' := out ++ extra
        { consistent := true, assertedAxioms := o, inferredAxioms := out'
          materializedOntology := if opts.includeAsserted then o ++ out' else out' }
    else none

end Sabrina.OWL2.OpenServices
