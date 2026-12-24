import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Procedures.Classification.Taxonomy
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.Serialize
import Sabrina.Semantics.OWL2.StrictTyping
import Sabrina.Semantics.OWL2.HierarchyFacts
import Sabrina.Observability.Trace
import Proofs.Calculi.Tableau.SROIQD.Termination.ForestUnraveling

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
open Sabrina.Parallel (mapIndependent)

/-! ### 1. Named Object Property Extraction & Generic Entailment Decider -/

def dedupList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then dedupList xs else x :: dedupList xs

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

def axiomNamedObjPropIRIs : Axiom → List IRI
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

def anyBranchSat (solve : Ontology → Option Bool) (o : Ontology) :
    List Ontology → Option Bool
  | [] => some false
  | b :: rest =>
    match solve (b ++ o) with
    | some true => some true
    | some false => anyBranchSat solve o rest
    | none => none

/-- Exact entailment decision for any axiom form supported by `negateQueryBranches`. -/
def decidesAxiomEntails (solve : Ontology → Option Bool) (o : Ontology) (ax : Axiom) :
    Option Bool :=
  (negateQueryBranches o ax).bind fun branches =>
    (anyBranchSat solve o branches).map (!·)

def filterEntailedAxioms (solve : Ontology → Option Bool) (o : Ontology) :
    List Axiom → Option (List Axiom)
  | [] => some []
  | ax :: rest =>
    (decidesAxiomEntails solve o ax).bind fun b =>
      (filterEntailedAxioms solve o rest).map fun kept =>
        if b then ax :: kept else kept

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

def unorderedPairs : List IRI → List (IRI × IRI)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ unorderedPairs xs

def orderedDistinctPairs (xs : List IRI) : List (IRI × IRI) :=
  xs.flatMap fun a => (xs.filter (· != a)).map fun b => (a, b)

/-- The subsumption pairs that the written axioms have to give. While `SubClassOf(c owl:Nothing)` is
    written for every unsatisfiable class `c`, the other pairs of `c`, one with every class, follow. -/
def writtenPairs (hier : ClassHierarchy) (opts : MaterializeOptions) : List (IRI × IRI) :=
  if opts.includeUnsatisfiable then hier.satSubsumptions else hier.subsumptions

def materializedClassAxioms (hier : ClassHierarchy) (opts : MaterializeOptions) :
    List Axiom :=
  let subs := writtenPairs hier opts
  let subsSet := Std.HashSet.ofList subs
  let full : ClassHierarchy :=
    if (opts.includeDirectSubClass && !opts.includeAllSubClass) || opts.includeEquivalentClasses then
      (hier.answer fun _ => []).hier
    else hier
  let subAxioms : List Axiom :=
    if opts.includeAllSubClass then
      subs.filterMap fun (a, b) =>
        if a == b then none else some (.subClassOf (.named a) (.named b))
    else if opts.includeDirectSubClass then
      full.directParents.flatMap fun (a, ps) =>
        ps.filterMap fun b =>
          if subsSet.contains (a, b) then some (.subClassOf (.named a) (.named b))
          else none
    else []
  let eqAxioms : List Axiom :=
    if opts.includeEquivalentClasses then
      full.equivalences.filterMap fun eq =>
        if eq.length ≥ 2 &&
            eq.all (fun a => eq.all (fun b => subsSet.contains (a, b))) then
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

def dataAssertionCandidates (o : Ontology) (decls : List EntityDecl)
    (inds : List IRI) : List Axiom :=
  let lits := dataCandidateLiterals o
  (dataCandidateProperties o decls).flatMap fun p =>
    inds.flatMap fun ind => lits.map fun lit => .dataAssertion p (.named ind) lit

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

/-- Certified materialization under Dedekind-cut `realDatatypeMap`. -/
def materializeReal (o : Ontology) (decls : List EntityDecl := [])
    (opts : MaterializeOptions := {}) : Option MaterializeResult :=
  materializeWith decideRealOntology? o decls opts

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
  ((mapIndependent numWorkers (checkAxRuntime o idx tctx? egoIdx?) cands).mapM id).map
    (·.filterMap id)

/-- Whether a property assertion or an equality between named individuals fails in the model. -/
def modelRefutes {m : SROIQD.SROIQDModel} (mi : SROIQD.ModelIndex m) : Axiom → Bool
  | .objectAssertion (.named r) (.named a) (.named b) =>
    r != topObjectProperty && !mi.edgeSet.containsAt (mi.indVal (.named a), mi.indVal (.named b)) r
  | .sameIndividuals [.named a, .named b] => mi.indVal (.named a) != mi.indVal (.named b)
  | _ => false

/-- The candidates that hold in one verified model of `o`; the others are not entailed. -/
def pruneByModel (o : Ontology) (cands : List Axiom) : List Axiom :=
  match Classifiers.proposeVerifiedModel o with
  | some (m, _) =>
    let mi := SROIQD.ModelIndex.build m
    cands.filter fun ax => !modelRefutes mi ax
  | none => cands

/-- `pruneByModel` when there are more than `n` candidates: a few cost less than a model. -/
def pruneIfMany (n : Nat) (o : Ontology) (cands : List Axiom) : List Axiom :=
  if cands.length > n then pruneByModel o cands else cands

/-- `checkBatchRuntime` on the ⊥-modules of `o`, for at most `n` candidates. -/
def checkUpTo (n : Nat) (o : Ontology) (idx : ModuleExtraction.LocalityIndex) (numWorkers : Nat)
    (cands : List Axiom) : Option (List Axiom) :=
  if cands.length > n then none else checkBatchRuntime o idx none none numWorkers cands

/-- `checkBatchRuntime` for candidates of which many may be false. Each false one costs a search on a large
    module, so those the ego modules do not prove are first tested together against one model. Declines when
    more than 4,096 are left. -/
def checkBatchPruned (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (egoIdx? : Option Classifiers.ABoxEgoIndex) (numWorkers : Nat) (cands : List Axiom) :
    Option (List Axiom) :=
  -- With many candidates the model comes first: most are false, and an ego module costs more than the test.
  let tried := mapIndependent numWorkers (fun ax => (ax, egoProves egoIdx? ax)) (pruneIfMany 32 o cands)
  let proved := (tried.filter (·.2)).map Prod.fst
  let left := (tried.filter (!·.2)).map Prod.fst
  (checkUpTo 4096 o idx numWorkers (pruneIfMany 4 o left)).map (proved ++ ·)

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
  let rows := (mapIndependent numWorkers witness roles).filterMap id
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
    ((mapIndependent numWorkers (fun ax => (checkOnModule o idx ax).map (ax, ·))
      cands).mapM id).map fun rows => rows.filterMap fun (ax, b) => if b then some ax else none
  | (part, partIdx) :: more =>
    let rows := mapIndependent numWorkers (fun ax => (ax, checkOnModule part partIdx ax)) cands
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
      let parts := mapIndependent numWorkers (splitRetry numWorkers f depth)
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
  let parts := mapIndependent numWorkers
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
    let parts := mapIndependent numWorkers
      (splitRetry numWorkers (groupDataWitness o idx tc props) 3) (chunksOf (spreadChunk rs.length numWorkers) rs)
    (parts.flatMap Prod.fst, parts.flatMap Prod.snd)
  let groupRefute (tc : Option Classifiers.TBoxFastCtx) (rows : List (IRI × Std.HashSet IRI)) :
      List IRI × List (IRI × Std.HashSet IRI) :=
    let parts := mapIndependent numWorkers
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
      | none => (mapIndependent numWorkers (fun (rs : IRI × IRI) =>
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

end Sabrina.OWL2.Materialize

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
  let subs := writtenPairs hier opts
  let subRep := CoupledMaterialize.subMissingFrom subs opts clsTyp
  let typRep := CoupledMaterialize.typeMissingFrom subs allTypes opts clsTyp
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
