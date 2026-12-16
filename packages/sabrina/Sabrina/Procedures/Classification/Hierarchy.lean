import Sabrina.Observability.Trace
import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.Semantics.OWL2.StrictTyping
import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Semantics.OWL2.Profile
import Sabrina.Calculi.Saturation.EL

/-! Certified OWL 2 DL Ontology Classification (complete named-class subsumption
    DAG, equivalence classes, unsatisfiable classes) and ABox Realization (all
    inferred types and most specific direct types per named individual).

    Proves kernel-checked soundness and completeness theorems
    (`classifyOntologyWith_sound_complete`, `realizeOntologyWith_sound_complete`,
    `classifyOntologyReal_sound_complete`, `realizeOntologyReal_sound_complete`)
    using strictly standard Lean core axioms. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.Profile
open Sabrina.OWL2.EL
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- Certified TBox classification under Dedekind-cut `realDatatypeMap`. -/
def classifyOntologyReal (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  classifyOntologyWith decideRealOntology? o namedClasses

theorem classifyOntologyReal_sound_complete {o : Ontology} {namedClasses : List IRI}
    {h : ClassHierarchy} (hcls : classifyOntologyReal o namedClasses = some h) :
    (h.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (h.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ Entails realDatatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails realDatatypeMap o [.subClassOf (.named a) (.named b)])) :=
  classifyOntologyWith_sound_complete decideRealOntology_iff hcls

/-- Certified ABox realization under Dedekind-cut `realDatatypeMap`. -/
def realizeOntologyReal (o : Ontology) (namedClasses namedInds : List IRI) : Option RealizationResult :=
  realizeOntologyWith decideRealOntology? o namedClasses namedInds

theorem realizeOntologyReal_sound_complete {o : Ontology} {namedClasses namedInds : List IRI}
    {r : RealizationResult} (hreal : realizeOntologyReal o namedClasses namedInds = some r) :
    (r.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (r.consistent = true →
      Satisfiable realDatatypeMap o ∧
      ∀ e ∈ r.entries,
        e.individual ∈ namedInds ∧
        (∀ c, c ∈ e.allTypes ↔ c ∈ namedClasses ∧ Entails realDatatypeMap o [.classAssertion (.named c) (.named e.individual)]) ∧
        (∀ c ∈ e.directTypes, c ∈ e.allTypes)) :=
  realizeOntologyWith_sound_complete decideRealOntology_iff hreal

/-! ### 4. Fast Hybrid Runtime Classifier & Realizer (EL++ + Tableau + Exact SROIQ(D)) -/

/-- Return `true` only when bounded `SROIQD.propose` + `checkEvidence` cannot safely
    precede `decideRealOntology?`: namely, when built-in data properties
    (`owl:topDataProperty`/`owl:bottomDataProperty`) appear, or when `owl:real`
    appears outside the wider-admissible fragment where `p.Sat ↔ p.SatWith realDatatypeMap`
    holds (`encodeWiderData_symbolic_real_iff`). -/
def isRealAtom : DataRange → Bool
  | .datatype t | .restriction t _ => t == owlReal
  | _ => false

def needsExactDataSolverFirst (p : SROIQD.Problem) : Bool :=
  p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty) ||
  (p.allDataAtoms.any isRealAtom &&
   !(p.allDataLiterals.all (fun l => (Datatypes.decodeLiteral l).isSome) &&
     SROIQD.Termination.WiderData.widerAtomsAdmissible (.oneOf p.allDataLiterals :: p.allDataAtoms)))

def checkTableauRolesOk (p : SROIQD.Problem) : Bool :=
  let closed := Sabrina.ALC.roleClosure p.rules
  p.simpleRoles.all (fun r => (RoleChains.SimpleRoles.firstComposite closed p.chains r).isNone) &&
  RoleChains.checkInferredRank p.rules p.chains

def tryTableauSatWithLimits (p : SROIQD.Problem) (limits : SROIQD.Limits) : Option Bool :=
  if !needsExactDataSolverFirst p && checkTableauRolesOk p && p.checkSimple then
    match SROIQD.proposeChecked p limits with
    | some ⟨ev, _⟩ => some ev.isModel
    | none => none
  else none

def tryTableauSat (p : SROIQD.Problem) : Option Bool :=
  tryTableauSatWithLimits p (SROIQD.Limits.forProblem p)

def tryTableauSatRounds (p : SROIQD.Problem) (base : SROIQD.Limits) :
    List Nat → Option Bool
  | [] => none
  | mult :: rest =>
    let lim : SROIQD.Limits :=
      { worlds := base.worlds + if mult == 1 then 0 else 64
        depth := base.depth * mult
        visits := base.visits * mult }
    match SROIQD.proposeCheckedWithVisits p lim with
    | (some ⟨ev, _⟩, _) => some ev.isModel
    | (none, 0) => none
    | (none, _) => tryTableauSatRounds p base rest

def tryTableauSatDeepening (p : SROIQD.Problem) : Option Bool :=
  if !needsExactDataSolverFirst p && checkTableauRolesOk p && p.checkSimple then
    tryTableauSatRounds p (SROIQD.Limits.forProblem p) [1, 4]
  else none

/-- Fast hybrid verified consistency solver:
    1. Polynomial `EL++` classifier when `o` is in `EL++`
    2. Direct `SROIQD.counterProblem` tableau fast path when the leading axiom is
       `existsWitnessAxiom e` (avoiding `owl:topObjectProperty` overhead!)
    3. Verified `SROIQ(D)` tableau (`propose` + `checkConsistency`) for standard OWL 2 DL
    4. Exact `decideRealOntology?` fallback for `owl:real`, wider datatypes, string facets,
       built-in data properties, or when bounded tableau search hits limits. -/
def fastConsistencyCheck (o : Ontology) : Option Bool :=
  match o with
  | .subClassOf (.named t) (.objectSome (.named top) e) :: base =>
    if t == thing && top == topObjectProperty then
      -- Fast path for `existsWitnessAxiom e :: base`: check `e ⊓ ¬⊥` at root via `counterProblem`
      let tryFast : Option Bool :=
        match Normalize.normalizeWithDefs base with
        | some (defs, p) =>
          match Normalize.queryToInclusions defs (.subClassOf e (.named nothing)) with
          | some [q] => tryTableauSat (SROIQD.counterProblem p q)
          | _ => none
        | none => none
      match tryFast with
      | some b => some b
      | none => decideRealOntology? o
    else
      fastConsistencyCheckPlain o
  | _ => fastConsistencyCheckPlain o
where
  fastConsistencyCheckPlain (ont : Ontology) : Option Bool :=
    let fp := profileOntology ont
    if fp.leastFragment == .el then
      match normalizeEL ont with
      | some elAxs =>
        match decideELConsistency elAxs with
        | some (.inl _) => some true
        | some (.inr _) => some false
        | none => decideRealOntology? ont
      | none => decideRealOntology? ont
    else
      match Normalize.normalizeWithDefs ont with
      | some (_, p) =>
        match Observability.timed "consistency.tableau" (fun _ => tryTableauSatDeepening p)
            (fun r => [("result", .str (toString r))]) with
        | some b => some b
        | none => Observability.timed "consistency.exact" (fun _ => decideRealOntology? ont)
            (fun r => [("result", .str (toString r))])
      | none => decideRealOntology? ont

def classifyOntologyRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := []) :
    Option ClassHierarchy :=
  let namedClasses := collectNamedClasses o decls
  classifyOntologyWith fastConsistencyCheck o namedClasses

def realizeOntologyRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := []) :
    Option RealizationResult :=
  let namedClasses := collectNamedClasses o decls
  let namedInds := collectNamedIndividuals o decls
  realizeOntologyWith fastConsistencyCheck o namedClasses namedInds

#print axioms classifyOntologyWith_sound_complete
#print axioms classifyOntologyReal_sound_complete
#print axioms realizeOntologyWith_sound_complete
#print axioms realizeOntologyReal_sound_complete

end Sabrina.OWL2.Classification
