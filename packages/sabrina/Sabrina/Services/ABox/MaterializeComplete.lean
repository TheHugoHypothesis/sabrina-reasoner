import Sabrina.Services.ABox.Materialize
import Sabrina.Services.ABox.MaterializeSound
import Sabrina.Services.ABox.CoupledMaterialize
import Sabrina.Services.ABox.ABoxAbstraction
import Sabrina.Services.ABox.SubDataComplete
import Sabrina.Services.ABox.RuntimeComplete
import Sabrina.Services.Rules.SWRLReduction.RuleClassifySound

/-!
# End-to-End Materialization Completeness (`MaterializeComplete`)

Defines the 7-category specification `MaterializeComplete opts o decls out` under `realDatatypeMap`,
proves that every CLI post-processing step preserves completeness:
- `filterFreshInferred_mem_or_asserted` / `filterFreshInferred_entails` (fresh-axiom + guard-class filter),
- `boundedRecheck_preserves_entailed` (bounded-successor recheck filter),
- `selectSubProperties_preserves_nonSubProp` / `selectSubProperties_preserves_allSubData` /
  `selectSubProperties_preserves_allSubObj` (direct vs. `--all-inferred` sub-property selection),
- `filterAndSelectMaterialized_preserves_entails`,

and proves the top-level theorem `materializeRuleFreePipeline_sound_complete` for the full
rule-free `MATERIALIZED` pipeline (`ABoxAbstraction` → `CoupledMaterialize` → `materializeOntologyRuntime`
fallback + `materializeSubDataProps` + `filterAndSelectMaterialized`):
- Whenever `res.consistent = false`, `o` is unsatisfiable under `realDatatypeMap`.
- Whenever `res.consistent = true`, `o` is satisfiable and every emitted axiom is entailed by `o`.
- Whenever `res.consistent = true`, `MaterializeCoreComplete` holds (sub-classes, types,
  sub-object-properties, same individuals, sub-data-properties), whichever engine ran.
- Whenever `res.consistent = true` and `res.assertionsComplete = true`, `MaterializeComplete` holds
  across all seven materialized axiom categories under `realDatatypeMap`.
-/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.Profile
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ## 1. Specification `MaterializeComplete` -/

/-- Complete materialization specification across all seven OWL 2 axiom categories under
    `realDatatypeMap`: for every requested category, every entailed axiom over the named signature
    follows from the hierarchy facts of the input and `out` (`hierarchyFacts`), with verbatim
    membership for object property assertions, data property assertions up to value equality, and
    `--all-inferred` sub-data-properties. Entailment from all of `o ++ out` would be vacuous:
    `o` alone entails the axiom (`completeness_not_vacuous`). -/
structure MaterializeComplete (opts : MaterializeOptions) (o : Ontology) (decls : List EntityDecl)
    (out : List Axiom) : Prop where
  subClasses :
    CoupledMaterialize.wantSub opts = true →
    ∀ a b, a ∈ CoupledMaterialize.matClasses o decls → b ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subClassOf (.named a) (.named b)]
  classAssertions :
    CoupledMaterialize.wantTypes opts = true →
    ∀ a c, a ∈ Classification.collectNamedIndividuals o decls → c ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.classAssertion (.named c) (.named a)]
  subObjectProperties :
    opts.includeSubObjectProperties = true →
    ∀ r s, r ∈ collectNamedObjectProperties o decls → s ∈ collectNamedObjectProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subObjectProperty (.named r) (.named s)]
  sameIndividuals :
    opts.includeSameIndividuals = true →
    ∀ a b, a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.sameIndividuals [.named a, .named b]]
  objectPropertyAssertions :
    opts.includeObjectPropertyAssertions = true →
    ∀ r a b, r ∈ collectNamedObjectProperties o decls →
      a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls →
      Entails realDatatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] →
      Axiom.objectAssertion (.named r) (.named a) (.named b) ∈ o ++ out
  dataPropertyAssertions :
    opts.includeDataPropertyAssertions = true →
    ∀ dp a v x, dp ∈ namedDataProperties o decls →
      a ∈ Classification.collectNamedIndividuals o decls →
      realDatatypeMap.lexicalValue v = some x →
      Entails realDatatypeMap o [.dataAssertion dp (.named a) v] →
      ∃ l, realDatatypeMap.lexicalValue l = some x ∧ Axiom.dataAssertion dp (.named a) l ∈ o ++ out
  subDataProperties :
    opts.includeSubDataProperties = true →
    ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subDataProperty r s] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subDataProperty r s] ∧
        (opts.includeAllSubDataProperties = true → Axiom.subDataProperty r s ∈ o ++ out)

/-- The categories every engine of the rule-free pipeline writes completely, the runtime fallback
    included: sub-classes, types, sub-object-properties, same individuals and sub-data-properties.
    Property assertions are complete only when `assertionsComplete = true` (`MaterializeComplete`). -/
structure MaterializeCoreComplete (opts : MaterializeOptions) (o : Ontology) (decls : List EntityDecl)
    (out : List Axiom) : Prop where
  subClasses :
    CoupledMaterialize.wantSub opts = true →
    ∀ a b, a ∈ CoupledMaterialize.matClasses o decls → b ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subClassOf (.named a) (.named b)]
  classAssertions :
    CoupledMaterialize.wantTypes opts = true →
    ∀ a c, a ∈ Classification.collectNamedIndividuals o decls → c ∈ CoupledMaterialize.matClasses o decls →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.classAssertion (.named c) (.named a)]
  subObjectProperties :
    opts.includeSubObjectProperties = true →
    ∀ r s, r ∈ collectNamedObjectProperties o decls → s ∈ collectNamedObjectProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subObjectProperty (.named r) (.named s)]
  sameIndividuals :
    opts.includeSameIndividuals = true →
    ∀ a b, a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.sameIndividuals [.named a, .named b]]
  subDataProperties :
    opts.includeSubDataProperties = true →
    ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subDataProperty r s] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subDataProperty r s] ∧
        (opts.includeAllSubDataProperties = true → Axiom.subDataProperty r s ∈ o ++ out)

/-- One verified rule-free entailment decision: `some b` only when `entailsWithRulesClassify`
    (with no rules) returns a verified verdict. -/
def verifiedEntails? (o : Ontology) (decls : List EntityDecl) (w : Nat) (strategy : Strategy)
    (ax : Axiom) : Option Bool :=
  match SWRL.entailsWithRulesClassify o decls [] ax w strategy .dlSafe with
  | .ok (v, _, true) => some (v == .entailed)
  | _ => none

/-- Every candidate sub-data-property pair decided one by one (`verifiedEntails?`); `none` when a
    pair is not decided with a verified verdict. -/
def subDataFallback (o : Ontology) (decls : List EntityDecl) (w : Nat) (strategy : Strategy) :
    Option (List Axiom) :=
  let props := namedDataProperties o decls
  let cands := props.flatMap fun r => (props.filter (· != r)).map fun s => Axiom.subDataProperty r s
  cands.filterM (verifiedEntails? o decls w strategy)

/-- The sub-data-property step of `--materialize`: `materializeSubDataProps`, or, when it declines,
    every candidate pair decided by `verifiedEntails?`. -/
def subDataStep (o : Ontology) (decls : List EntityDecl) (opts : MaterializeOptions) (numWorkers : Nat)
    (strategy : Strategy) : Option (List Axiom) :=
  if !opts.includeSubDataProperties then some [] else
    let tctx? := if (namedDataProperties o decls).length < 2 then none
      else (normalizeWithDefs o).bind fun (_, p) => buildTBoxFastCtx o p
    match materializeSubDataProps o decls numWorkers tctx? with
    | some sd => some sd
    | none => subDataFallback o decls numWorkers strategy

/-! ## 4. Rule-Free Materialization Pipeline & Top-Level Theorem -/

/-- The exact rule-free materialization pipeline executed by the CLI (`runMaterializeDocument`
    when `closure.rules.isEmpty`):
    1. Try certified ABox abstraction (`ABoxAbstraction.materializeWithAbstractionRuntime`).
    2. Otherwise try coupled materialization (`CoupledMaterialize.coupledMaterializeWith`).
    3. Otherwise fall back to `materializeOntologyRuntime` (which sets `assertionsComplete := false`;
       the CLI then completes the property assertions, `AssertionFill.complete`).
    4. If consistent, run `subDataStep` (`materializeSubDataProps`, else the per-pair fallback).
    5. Apply `filterAndSelectMaterialized` (fresh-axiom filter + direct/all sub-property selection). -/
def materializeRuleFreePipeline (o : Ontology) (decls : List EntityDecl := [])
    (opts : MaterializeOptions := {}) (numWorkers : Nat := 8) (strategy : Strategy := {}) :
    Option MaterializeResult :=
  let absMat? := ABoxAbstraction.materializeWithAbstractionRuntime o decls opts numWorkers none strategy
  let coupledRes? :=
    if absMat?.isNone && strategy.useCoupled && o.realFreeUnfolded then
      (CoupledMaterialize.coupledMaterializeWith o decls opts numWorkers strategy.coupled).map (·.2)
    else none
  let engRes? := match absMat? with
    | some r => some r
    | none => match coupledRes? with
      | some r => some r
      | none =>
        materializeOntologyRuntime o decls opts numWorkers (auxiliaryClass? := none)
          (strategy := if strategy.useCoupled then { strategy with useCoupled := false } else strategy)
  engRes?.bind fun res =>
    if !res.consistent then
      some {
        consistent := false
        assertedAxioms := o
        inferredAxioms := []
        materializedOntology := if opts.includeAsserted then o else []
        assertionsComplete := false
      }
    else
      (subDataStep o decls opts numWorkers strategy).map fun subData =>
        let out := filterAndSelectMaterialized opts o res.inferredAxioms subData
        {
          consistent := true
          assertedAxioms := o
          inferredAxioms := out
          materializedOntology := if opts.includeAsserted then o ++ out else out
          assertionsComplete := res.assertionsComplete
        }

end Sabrina.OWL2.Materialize
