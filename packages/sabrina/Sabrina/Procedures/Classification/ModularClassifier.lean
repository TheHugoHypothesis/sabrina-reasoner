import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Observability.Trace

/-! # Saturating in parts: modular coupled classification

When one saturation of the whole ontology exceeds the memory budget, `classifyCoupledModular`
splits `namedClasses` into batches, extracts each batch's syntactic ⊥-locality module
(`ModuleExtraction.extractBotModuleWithIndex`), and runs `classifyCoupled` on one module at a time.

Because each ⊥-local module preserves consistency, unsatisfiability, and all subsumptions over its
closed signature `σ` (and refutes subsumptions to classes outside `σ`, `ValidBotModule`), every
class in `σ ∩ namedClasses` is settled at once and skipped in later batches. If a batch still
exceeds the memory budget and its module is larger than the empty-signature module, the batch is
split in half and retried.

Headline theorem (`Proofs/Procedures/Classification/ModularClassifier.lean`):
- `classifyCoupledModular_sound`: exact same soundness/completeness guarantee as
  `classifyCoupledOrSeed_sound`.
-/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.SatGraph.Coupled

/-- Split `xs` into chunks of at most `chunkSize` elements (for modular batching). -/
def splitBatches {α : Type} (chunkSize : Nat) (xs : List α) : List (List α) :=
  let arr := xs.toArray
  if chunkSize == 0 || arr.isEmpty then []
  else
    (List.range ((arr.size + chunkSize - 1) / chunkSize)).map fun i =>
      (arr.extract (i * chunkSize) ((i + 1) * chunkSize)).toList

/-- Distinct named classes belonging to a module's closed signature `sigCls`. -/
def modNamedClasses (namedClassSet : Std.HashSet IRI) (sigCls : List IRI) : List IRI :=
  (sigCls.foldl (fun (acc : Std.HashSet IRI × Array IRI) c =>
    if namedClassSet.contains c && !acc.1.contains c then (acc.1.insert c, acc.2.push c)
    else acc) ({}, #[])).2.toList

/-- Group hierarchy subsumption pairs `(a, b)` by subclass `a`. -/
def groupModSubs (pairs : List (IRI × IRI)) : Std.HashMap IRI (Array IRI) :=
  pairs.foldl (fun m ab => m.alter ab.1 fun o => some ((o.getD #[]).push ab.2)) {}

/-- Append `owl:Thing` to a satisfiable class's subsumers when `owl:Thing` is in `namedClasses`. -/
def addThingIfNamed (hasThing : Bool) (sups : Array IRI) : Array IRI :=
  if hasThing && !sups.contains thing then sups.push thing else sups

/-- Running state across modular batches. -/
structure ModAcc where
  clashed : Array IRI := #[]
  clashedSet : Std.HashSet IRI := {}
  nonCritical : Std.HashSet IRI := {}
  knownSups : Std.HashMap IRI (Array IRI) := {}
  consistent : Bool := false

/-- Record one class `a` from a consistent module hierarchy into `acc`. -/
def absorbModClass (hasThing : Bool) (unsatSet : Std.HashSet IRI)
    (subMap : Std.HashMap IRI (Array IRI)) (acc : ModAcc) (a : IRI) : ModAcc :=
  if acc.clashedSet.contains a || acc.nonCritical.contains a then acc
  else if unsatSet.contains a then
    { acc with clashed := acc.clashed.push a, clashedSet := acc.clashedSet.insert a }
  else
    let sups := addThingIfNamed hasThing (subMap.getD a #[])
    { acc with nonCritical := acc.nonCritical.insert a, knownSups := acc.knownSups.insert a sups }

/-- Absorb every class of a consistent module hierarchy `h` into `acc`. -/
def absorbModPart (hasThing : Bool) (h : ClassHierarchy) (modClasses : List IRI)
    (acc : ModAcc) : ModAcc :=
  let unsatSet : Std.HashSet IRI := h.unsatisfiable.foldl (·.insert ·) {}
  let subMap := groupModSubs h.subsumptions
  let acc' := modClasses.foldl (absorbModClass hasThing unsatSet subMap) acc
  { acc' with consistent := true }

/-- Process pending class batches sequentially, halving a batch when `classifyCoupled` gives up
    and splitting can shrink the ⊥-locality module. Returns `Sum.inl ()` on proved inconsistency
    and `Sum.inr acc` otherwise. -/
def solveModParts (o : Ontology) (idx : LocalityIndex) (namedClasses : List IRI)
    (namedClassSet : Std.HashSet IRI) (hasThing : Bool) (emptyLen : Nat)
    (numWorkers : Nat) (params : CoupledParams) (useBinAbs useNomAbs : Bool) :
    Nat → List (List IRI) → ModAcc → Sum Unit ModAcc
  | 0, _, acc => .inr acc
  | _, [], acc => .inr acc
  | fuel + 1, batch :: rest, acc =>
    let todo := batch.filter fun c => !acc.clashedSet.contains c && !acc.nonCritical.contains c
    if todo.isEmpty then
      solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
        useBinAbs useNomAbs fuel rest acc
    else
      let (modB, sigB) := extractBotModuleWithIndex idx o { cls := todo, obj := [], data := [] }
      let modClasses := modNamedClasses namedClassSet sigB.cls
      if modB.length ≥ o.length && modClasses.length ≥ namedClasses.length then
        if todo.length > 1 && modB.length > emptyLen then
          let (l, r) := todo.splitAt (todo.length / 2)
          solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
            useBinAbs useNomAbs fuel (l :: r :: rest) acc
        else
          solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
            useBinAbs useNomAbs fuel rest acc
      else
        match Observability.timed "coupled.modular.part"
            (fun _ => classifyCoupled modB modClasses numWorkers params useBinAbs useNomAbs)
            (fun r => [("todo", .nat todo.length), ("mod_axioms", .nat modB.length),
                       ("mod_classes", .nat modClasses.length), ("answered", .bool r.isSome)]) with
        | some h =>
          if !h.consistent then .inl ()
          else
            let acc' := absorbModPart hasThing h modClasses acc
            solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
              useBinAbs useNomAbs fuel rest acc'
        | none =>
          if emptyLen > 0 && modB.length ≤ emptyLen then
            .inr acc
          else if todo.length > 1 then
            let (l, r) := todo.splitAt (todo.length / 2)
            solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
              useBinAbs useNomAbs fuel (l :: r :: rest) acc
          else
            solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
              useBinAbs useNomAbs fuel rest acc

/-- Saturate and classify in parts via ⊥-locality modules. Returns a complete `pureHierarchy?`
    when every named class (or inconsistency) is settled, or a certified partial `SatSeedResult`
    for any settled classes so the fallback skips them. -/
def classifyCoupledModular (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option SatSeedResult :=
  if !namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) then none
  else
    let idx := LocalityIndex.build o
    let (mEmpty, _) := extractBotModuleWithIndex idx o Sig.empty
    if namedClasses.isEmpty then
      if mEmpty.length < o.length then
        (classifyCoupled mEmpty [] numWorkers params useBinaryAbsorption useNominalAbsorption).map
          fun h => { pureHierarchy? := some h, certified := true }
      else none
    else
      let namedClassSet := buildSignatureSet namedClasses
      let hasThing := namedClassSet.contains thing
      let batchSize :=
        if namedClasses.length ≤ 16 then max 1 (namedClasses.length / 2)
        else max 1 (min 256 (namedClasses.length / 8))
      let batches := splitBatches batchSize namedClasses
      let fuel := namedClasses.length * 4 + 4
      match solveModParts o idx namedClasses namedClassSet hasThing mEmpty.length
          numWorkers params useBinaryAbsorption useNominalAbsorption fuel batches {} with
      | .inl () =>
        some {
          pureHierarchy? := some {
            consistent := false
            classes := namedClasses
            unsatisfiable := namedClasses
            pairs := []
            equivalences := []
            directParents := []
          }
          certified := true
        }
      | .inr acc =>
        if acc.consistent &&
            namedClasses.all (fun a => acc.clashedSet.contains a || acc.nonCritical.contains a) then
          some {
            pureHierarchy? := some (buildHierarchy namedClasses
              (fun a => acc.clashedSet.contains a)
              (fun a => acc.knownSups.getD a #[]) numWorkers)
            certified := true
            clashed := acc.clashed
            nonCritical := acc.nonCritical
            knownSups := acc.knownSups
            criticalCount := 0
          }
        else if !acc.clashed.isEmpty || !acc.nonCritical.isEmpty then
          some {
            pureHierarchy? := none
            certified := true
            clashed := acc.clashed
            nonCritical := acc.nonCritical
            knownSups := acc.knownSups
            criticalCount := namedClasses.length - (acc.clashedSet.size + acc.nonCritical.size)
          }
        else none

/-- Try global coupled saturation, and if it gives up (e.g. out of memory), saturate in parts
    via ⊥-locality modules (`classifyCoupledModular`). -/
def classifyCoupledOrModular (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) : Option SatSeedResult :=
  match classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption with
  | some s => some s
  | none =>
    if Observability.gaveBack 0 then none
    else
      Observability.timed "pipeline.coupled_modular"
        (fun _ => classifyCoupledModular o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption)
        (fun r => [("answered", .bool (r.bind (·.pureHierarchy?)).isSome),
                   ("seeded", .bool r.isSome)])

end Sabrina.OWL2.Classifiers
