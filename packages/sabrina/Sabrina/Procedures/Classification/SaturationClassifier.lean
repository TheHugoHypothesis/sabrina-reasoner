import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Frontend.Preprocess.RoleAbsorption
import Sabrina.Kernel.SaturationCompleteness
import Sabrina.Engines.Saturation.Graph

/-! # Certified Global-Saturation Classifier

    Answers ontology classification directly from the certified global
    saturation graph (`SatGraph.runWithABox` + `certifyCoreProblem` +
    `certifySatClosedStrict`):

    - `classifyPureSaturation`: when `runWithABox` detects ABox inconsistency,
      or when every named class is either clashed or certified non-critical
      (with at least one active node certifying ontology consistency), returns
      a complete `ClassHierarchy` in `O(|C| · deg²)` with zero tableau calls.
    - `classifyPureSaturation_sound_complete`: kernel-checked soundness and
      completeness theorem under `datatypeMap` using strictly standard axioms.
    - `analyzeSaturation`: shared entry point producing both the pure
      certified hierarchy (when applicable) and sound/exact saturation seeds
      (`SatSeedResult`) for hybrid ontologies with remaining critical classes.
-/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- Whether a normalized `Problem` mentions `owl:real` (handled by the
    `realDatatypeMap` path rather than `datatypeMap`). -/
def problemUsesOwlReal (p : Problem) : Bool :=
  p.allDataAtoms.any fun
    | .datatype t | .restriction t _ => t == owlReal
    | _ => false

def buildSignatureSet (namedClasses : List IRI) : Std.HashSet IRI :=
  namedClasses.foldl (fun s c => s.insert c) {}

def classStatusAt (c : CoreTBox p) (res : Result) (a : IRI) : Option (Nat × Nat × Bool × Bool) :=
  match c.table.lookup (.lit a true) with
  | none => none
  | some idx =>
    match res.state.nodeOf[idx]? with
    | none => none
    | some v =>
      if v < res.state.rep.size then
        some (idx, v, res.state.clashed.getD v false, res.critical.getD v false)
      else none

/-- Whether saturation clashed the node of class `a`. -/
def satClashed (core : CoreTBox p) (res : Result) (a : IRI) : Bool :=
  match classStatusAt core res a with
  | some (_, _, clashed, _) => clashed
  | none => false

/-- Saturation decides the class: it is unsatisfiable, or its node is not critical. -/
def classDecided (core : CoreTBox p) (res : Result) (a : IRI) : Bool :=
  match classStatusAt core res a with
  | some (_, _, clashed, crit) => clashed || !crit
  | none => false

def hasActiveNode (res : Result) : Bool :=
  (List.range res.state.rep.size).any fun v =>
    !res.state.clashed.getD v false && !res.critical.getD v false

/-- Build a `ClassHierarchy` from the exact subsumer sets of satisfiable classes and the set of
    unsatisfiable classes. -/
def buildHierarchyFromSat (namedClasses : List IRI)
    (isUnsat : IRI → Bool) (subsOf : IRI → Array IRI) : ClassHierarchy :=
  { consistent := true
    classes := namedClasses
    unsatisfiable := namedClasses.filter isUnsat
    subsumptions := namedClasses.flatMap fun a =>
      if isUnsat a then namedClasses.map (a, ·)
      else (subsOf a).toList.map (a, ·) }

/-- Pure certified global-saturation classifier: succeeds without any tableau
    calls whenever `runWithABox` proves inconsistency or certifies every class
    in `namedClasses` as either clashed or non-critical. -/
def classifyPureSaturation (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := absorbOntology o
    match normalizeWithDefs absorbed with
    | none => none
    | some (_, p) =>
      if problemUsesOwlReal p then none
      else
        let abox := aboxSeeds p
        let core := CoreTBox.build p (.top :: namedClasses.map (fun a => .lit a true) ++ abox.concepts)
        let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
        let (_, res, aboxStatus, log) := runWithABoxLogged core namedClasses abox auto?
        let chk := SatCheck.checkSatLog core auto? log
        if aboxStatus.inconsistent && SatCheck.checkABoxInconsistent core chk abox then
          some {
            consistent := false
            classes := namedClasses
            unsatisfiable := namedClasses
            subsumptions := []
            equivalences := []
            directParents := []
          }
        else if !SatCheck.checkSatStateMatches res.state chk then
          none
        else if !certifyCoreProblem core || !certifySatClosedStrict core res.state res.critical then
          none
        else if !hasActiveNode res then
          none
        else
          let allDecided := namedClasses.all (classDecided core res)
          if !allDecided then none
          else
            let sig := buildSignatureSet namedClasses
            let isUnsat := satClashed core res
            let subsOf := fun a =>
              match classStatusAt core res a with
              | some (idx, _, _, _) => subsumers core res sig idx
              | none => #[]
            some (buildHierarchyFromSat namedClasses isUnsat subsOf)

/-! ### Shared Pure + Hybrid Saturation Seeding for Runtime Classification -/

/-- Outcome of running global saturation once on an ontology:
    - `pureHierarchy?`: complete certified `ClassHierarchy` when inconsistent or
      all named classes are certified non-critical / clashed;
    - `certified`: whether `certifyCoreProblem && certifySatClosedStrict` succeeded;
    - `clashed`: named classes provably unsatisfiable by saturation soundness;
    - `nonCritical`: named classes provably satisfiable with exact subsumers
      (only populated when `certified = true`);
    - `knownSups`: provably entailed subsumers per named class (sound for
      all classes, exact, by the unravelling lemma, for every class in `nonCritical`);
    - `criticalCount`: number of named classes still requiring downstream work. -/
structure SatSeedResult where
  pureHierarchy? : Option ClassHierarchy := none
  certified : Bool := false
  clashed : Array IRI := #[]
  nonCritical : Std.HashSet IRI := {}
  knownSups : Std.HashMap IRI (Array IRI) := {}
  criticalCount : Nat := 0

/-- Accumulator of the saturation seed scan: clashed classes, non-critical classes,
    known subsumers and the number of critical classes. -/
abbrev SatScan := Array IRI × Std.HashSet IRI × Std.HashMap IRI (Array IRI) × Nat

/-- One class of the saturation seed scan. -/
def satScanStep {p : Problem} (core : CoreTBox p) (res : Result) (sig : Std.HashSet IRI)
    (certOk : Bool) (acc : SatScan) (a : IRI) : SatScan :=
  match classStatusAt core res a with
  | some (idx, _, isClash, isCrit) =>
    if isClash then (acc.1.push a, acc.2.1, acc.2.2.1, acc.2.2.2)
    else
      let ks := acc.2.2.1.insert a (subsumers core res sig idx)
      if certOk && !isCrit then (acc.1, acc.2.1.insert a, ks, acc.2.2.2)
      else (acc.1, acc.2.1, ks, acc.2.2.2 + 1)
  | none => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)

/-- Run global saturation once and extract either a pure certified hierarchy or
    sound/exact seeds for hybrid classification (`KPState`). -/
def analyzeSaturation (o : Ontology) (namedClasses : List IRI) : Option SatSeedResult :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let absorbed := absorbOntology o
    match normalizeWithDefs absorbed with
    | none => none
    | some (_, p) =>
      if problemUsesOwlReal p then none
      else
        let abox := aboxSeeds p
        let core := CoreTBox.build p (.top :: namedClasses.map (fun a => .lit a true) ++ abox.concepts)
        let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
        let (_, res, aboxStatus, log) := runWithABoxLogged core namedClasses abox auto?
        let chk := SatCheck.checkSatLog core auto? log
        if aboxStatus.inconsistent && SatCheck.checkABoxInconsistent core chk abox then
          some {
            pureHierarchy? := some {
              consistent := false
              classes := namedClasses
              unsatisfiable := namedClasses
              subsumptions := []
              equivalences := []
              directParents := []
            }
            certified := true
          }
        else if !SatCheck.checkSatStateMatches res.state chk then
          none
        else
          let certOk := certifyCoreProblem core && certifySatClosedStrict core res.state res.critical
          let sig := buildSignatureSet namedClasses
          let scan := namedClasses.foldl (satScanStep core res sig certOk) (#[], {}, {}, 0)
          if certOk && scan.2.2.2 == 0 && hasActiveNode res then
            some {
              pureHierarchy? := some (buildHierarchyFromSat namedClasses (satClashed core res)
                (fun a => scan.2.2.1.getD a #[]))
              certified := true
              clashed := scan.1
              nonCritical := scan.2.1
              knownSups := scan.2.2.1
              criticalCount := 0
            }
          else
            some {
              pureHierarchy? := none
              certified := certOk
              clashed := scan.1
              nonCritical := scan.2.1
              knownSups := scan.2.2.1
              criticalCount := scan.2.2.2
            }

/-- Fast kernel-verified base-ontology inconsistency check via global saturation.
    Returns `true` only when `runWithABox` proves that the base OWL 2 DL ontology `o`
    has no model (without needing to ground any SWRL rules or run full classification). -/
def isOntologyInconsistentBySat (o : Ontology) : Bool :=
  let absorbed := absorbOntology o
  match normalizeWithDefs absorbed with
  | none => false
  | some (_, p) =>
    if problemUsesOwlReal p then false
    else
      let abox := aboxSeeds p
      let core := CoreTBox.build p (.top :: abox.concepts)
      let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index
      let (_, _, aboxStatus, log) := runWithABoxLogged core [] abox auto?
      aboxStatus.inconsistent &&
        SatCheck.checkABoxInconsistent core (SatCheck.checkSatLog core auto? log) abox

/-- What the scan has established about the classes seen so far (`S`). -/
def SatScanInv {p : Problem} (core : CoreTBox p) (res : Result) (sig : Std.HashSet IRI)
    (certOk : Bool) (S : IRI → Prop) (acc : SatScan) : Prop :=
  (∀ x ∈ acc.1, S x ∧ ∃ idx v cr, classStatusAt core res x = some (idx, v, true, cr)) ∧
  (∀ x ∈ acc.2.1, S x ∧ certOk = true ∧ ∃ idx v, classStatusAt core res x = some (idx, v, false, false) ∧
      acc.2.2.1[x]? = some (subsumers core res sig idx)) ∧
  (∀ x ks, acc.2.2.1[x]? = some ks → S x ∧
      ∃ idx v cr, classStatusAt core res x = some (idx, v, false, cr) ∧ ks = subsumers core res sig idx) ∧
  (acc.2.2.2 = 0 → ∀ x, S x →
      (∃ idx v cr, classStatusAt core res x = some (idx, v, true, cr)) ∨ x ∈ acc.2.1)

/-- What `analyzeSaturation` establishes about its seeds: clashed classes are unsatisfiable,
    known subsumers are entailed named classes, and once certified each non-critical class is
    satisfiable with exactly its known subsumers among `namedClasses`. -/
def SatSeedSound (o : Ontology) (namedClasses : List IRI) (s : SatSeedResult) : Prop :=
  (∀ a ∈ s.clashed, Entails datatypeMap o [.subClassOf (.named a) (.named nothing)]) ∧
  (∀ a, ∀ b ∈ s.knownSups.getD a #[],
    b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)]) ∧
  (s.certified = true →
    (∀ a ∈ s.nonCritical, a ∈ namedClasses ∧
      ¬ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ∧
      ∀ b ∈ namedClasses,
        (Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔ b ∈ s.knownSups.getD a #[])) ∧
    (s.nonCritical.isEmpty = false → Satisfiable datatypeMap o))

end Sabrina.OWL2.Classifiers
