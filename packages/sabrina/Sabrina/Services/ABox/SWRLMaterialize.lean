import Sabrina.Services.ABox.SWRLAbstraction
import Sabrina.Services.Rules.SWRLReduction.SubDataRules

/-!
# Materialization with DL-safe SWRL rules

`materializeDLSafeSWRLPipeline` lowers the rules to OWL axioms with a fresh guard class
(`SWRL.lowerRulesGuarded`) and materializes the lowering with the rule-free engines, with the guard
as auxiliary class: ABox abstraction of the lowering, abstraction before lowering
(`materializeRuleSummary`), the coupled engine when there is no guard, and the runtime engine. It
writes the inferred axioms without the guard class.

`materializeDLSafeSWRL_sound_complete` proves, under `realDatatypeMap` and `realBuiltinSem`:
* the consistency verdict is exact for the ontology with its rules;
* every written axiom is entailed by the ontology with its rules;
* the hierarchy facts of the ontology and the written axioms, without the rules, entail every
  entailed `SubClassOf` and `ClassAssertion` over the materialized classes, every
  `SameIndividual`, every `SubObjectPropertyOf` and every `SubDataPropertyOf`
  (`SWRLCoreComplete`); a sub-data-property
  pair whose sub-property a rule with data variables reads from is decided on `o` with the rules
  (`SWRL.subDataRuleCheck`), since the lowering can miss it;
* when `assertionsComplete = true`, every entailed property assertion is written
  (`SWRLAssertionsComplete`).

It holds when concrete grounding is exact (`concreteGroundingExact`), which the pipeline checks; the
pipeline also checks that the guard is fresh and that the lowering keeps the original signature,
and answers `none` otherwise.
-/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ## 1. The rule-free engines on the lowering -/

/-- The rule-free engines in the CLI's order, with `aux?` as auxiliary class. `summary` is the
    abstraction made before the rules were lowered (`materializeRuleSummary`), tried after the
    abstraction of `L` itself: grounding data variables names individuals in class expressions,
    which leaves `L` little to merge. -/
def swrlEngine (L : Ontology) (decls : List EntityDecl) (opts : MaterializeOptions) (w : Nat)
    (strategy : Strategy) (aux? : Option IRI)
    (summary : Unit → Option MaterializeResult := fun _ => none) : Option MaterializeResult :=
  let absMat? :=
    (ABoxAbstraction.materializeWithAbstractionRuntime L decls opts w aux? strategy).orElse summary
  let coupledRes? :=
    if absMat?.isNone && aux?.isNone && strategy.useCoupled && L.realFreeUnfolded then
      (CoupledMaterialize.coupledMaterializeWith L decls opts w strategy.coupled).map (·.2)
    else none
  match absMat? with
  | some r => some r
  | none => match coupledRes? with
    | some r => some r
    | none =>
      materializeOntologyRuntime L decls opts w (auxiliaryClass? := aux?)
        (strategy := if aux?.isNone && strategy.useCoupled then { strategy with useCoupled := false }
          else strategy)

/-- A class the engines on `L` cover: a materialized class of `L` other than the guard. -/
def EngineClass (L : Ontology) (decls : List EntityDecl) (aux? : Option IRI) (c : IRI) : Prop :=
  c ∈ CoupledMaterialize.matClasses L decls ∧ ∀ g, aux? = some g → c ≠ g

/-- What the engines give on `L`. -/
def EngineSpec (L : Ontology) (decls : List EntityDecl) (opts : MaterializeOptions)
    (aux? : Option IRI) (res : MaterializeResult) : Prop :=
  (res.consistent = false → ¬ Satisfiable realDatatypeMap L) ∧
  (res.consistent = true →
    Satisfiable realDatatypeMap L ∧
    (∀ ax ∈ res.inferredAxioms, Inferred L ax) ∧
    (CoupledMaterialize.wantSub opts = true → ∀ a b, EngineClass L decls aux? a →
      EngineClass L decls aux? b →
      Entails realDatatypeMap L [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (L ++ res.inferredAxioms)) [.subClassOf (.named a) (.named b)]) ∧
    (CoupledMaterialize.wantTypes opts = true → ∀ a c,
      a ∈ Classification.collectNamedIndividuals L decls → EngineClass L decls aux? c →
      Entails realDatatypeMap L [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (L ++ res.inferredAxioms)) [.classAssertion (.named c) (.named a)]) ∧
    (opts.includeSameIndividuals = true → ∀ a b,
      a ∈ Classification.collectNamedIndividuals L decls →
      b ∈ Classification.collectNamedIndividuals L decls → a ≠ b →
      Entails realDatatypeMap L [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (L ++ res.inferredAxioms)) [.sameIndividuals [.named a, .named b]]) ∧
    (opts.includeSubObjectProperties = true → ∀ r s,
      r ∈ collectNamedObjectProperties L decls → s ∈ collectNamedObjectProperties L decls → r ≠ s →
      Entails realDatatypeMap L [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (L ++ res.inferredAxioms)) [.subObjectProperty (.named r) (.named s)]) ∧
    (res.assertionsComplete = true →
      (opts.includeObjectPropertyAssertions = true → ∀ r a b,
        r ∈ collectNamedObjectProperties L decls →
        a ∈ Classification.collectNamedIndividuals L decls →
        b ∈ Classification.collectNamedIndividuals L decls →
        Entails realDatatypeMap L [.objectAssertion (.named r) (.named a) (.named b)] →
        Axiom.objectAssertion (.named r) (.named a) (.named b) ∈ L ++ res.inferredAxioms) ∧
      (opts.includeDataPropertyAssertions = true → ∀ dp a v x,
        dp ∈ namedDataProperties L decls →
        a ∈ Classification.collectNamedIndividuals L decls →
        realDatatypeMap.lexicalValue v = some x →
        Entails realDatatypeMap L [.dataAssertion dp (.named a) v] →
        ∃ l, realDatatypeMap.lexicalValue l = some x ∧
          Axiom.dataAssertion dp (.named a) l ∈ L ++ res.inferredAxioms)))

/-- Materialize a lowering `L` of `o` where the proved pipelines decline, with the same engines. The
    answer is sound (`materializeLoweredRules_sound`); completeness is not claimed. -/
def materializeLoweredRules (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (L : Ontology) (guard? : Option IRI) (boundedOnly bounded : Bool) (opts : MaterializeOptions)
    (w : Nat) (strategy : Strategy) : Option MaterializeResult :=
  swrlEngine L decls opts w strategy guard? fun _ =>
    materializeRuleSummary o decls rules L guard? boundedOnly bounded opts w strategy

/-! ## 2. The pipeline -/

/-- The ground facts of the lowering the output keeps: named property assertions and the
    hierarchy facts (`Axiom.isHierarchyFact`), so that the written hierarchy facts include every
    lowered one without the guard. -/
def isNamedFact : Axiom → Bool
  | .objectAssertion (.named _) (.named _) (.named _) => true
  | .dataAssertion _ (.named _) _ => true
  | ax => ax.isHierarchyFact

/-- `ClassAssertion(g a)` for a named individual `a`. -/
def isGuardAssertion (g : IRI) : Axiom → Bool
  | .classAssertion (.named c) (.named _) => c == g
  | _ => false

/-- The only hierarchy facts of `xs` that mention the guard are its assertions. -/
def guardFactsOk (guard? : Option IRI) (xs : List Axiom) : Bool :=
  guard?.all fun g => xs.all fun a =>
    !a.isHierarchyFact || !SWRL.axiomHasClass g a || isGuardAssertion g a

/-- Written axioms: without the guard class and without anonymous individuals. -/
def swrlKeep (guard? : Option IRI) (ax : Axiom) : Bool :=
  guard?.all (fun g => !SWRL.axiomHasClass g ax) && (axiomAnonDocs ax).isEmpty

/-- The lowering keeps the classes, individuals and properties of `o`, and the guard is none of
    its classes. -/
def swrlSigCovered (o L : Ontology) (decls : List EntityDecl) (guard? : Option IRI) : Bool :=
  let cs : Std.HashSet IRI := Std.HashSet.ofList (CoupledMaterialize.matClasses L decls)
  let is : Std.HashSet IRI := Std.HashSet.ofList (Classification.collectNamedIndividuals L decls)
  let ps : Std.HashSet IRI := Std.HashSet.ofList (collectNamedObjectProperties L decls)
  let ds : Std.HashSet IRI := Std.HashSet.ofList (namedDataProperties L decls)
  (CoupledMaterialize.matClasses o decls).all (fun c => cs.contains c && guard?.all (· != c)) &&
  (Classification.collectNamedIndividuals o decls).all is.contains &&
  (collectNamedObjectProperties o decls).all ps.contains &&
  (namedDataProperties o decls).all ds.contains

/-- An axiom over the class or property of a rule atom, to read its names from. -/
def atomSignature : SWRL.SWRLAtom → Option Axiom
  | .classAtom c _ => some (.subClassOf c c)
  | .objectPropertyAtom r _ _ => some (.subObjectProperty r r)
  | .dataPropertyAtom p _ _ => some (.subDataProperty p p)
  | _ => none

/-- The names of the rules as declarations. A name that only a rule uses has entailed facts too, so
    the services declare it. -/
def ruleDecls (rules : List SWRLRule) : List EntityDecl :=
  let sig := rules.flatMap fun r => (r.body ++ r.head).filterMap atomSignature
  (Classification.dedupIRIs (sig.flatMap StrictTyping.axiomClasses)).map (⟨.cls, ·⟩) ++
  (Classification.dedupIRIs (sig.flatMap axiomNamedObjPropIRIs)).map (⟨.objectProperty, ·⟩) ++
  (Classification.dedupIRIs (sig.flatMap StrictTyping.axiomDataProps)).map (⟨.dataProperty, ·⟩) ++
  (rules.flatMap SWRLRule.namedIndividuals).map (⟨.namedIndividual, ·⟩)

/-- Sub-data-property pairs the lowering can miss: the sub-property is read by a rule with data
    variables (`concreteSourceProps`), and the lowering's pass did not find the pair. -/
def swrlSubDataCands (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (subData : List Axiom) : List (IRI × IRI) :=
  if !opts.includeSubDataProperties then [] else
  let P := SWRL.concreteSourceProps o rules
  let dps := namedDataProperties o decls
  (dps.filter P.contains).flatMap fun r =>
    (dps.filter fun s => s != r && !subData.contains (.subDataProperty r s)).map (r, ·)

/-- The entailed pairs among `swrlSubDataCands`, each decided by `SWRL.subDataRuleCheck` on `o`
    with the rules; `none` when one is undecided. -/
def swrlSubDataExtra (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (subData : List Axiom) : Option (List Axiom) :=
  let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  ((swrlSubDataCands o decls rules opts subData).mapM fun (r, s) =>
    (SWRL.subDataRuleCheck o rules N r s).map fun (b : Bool) =>
      cond b [Axiom.subDataProperty r s] []).map List.flatten

/-- Materialization of `o` with DL-safe `rules`, through the guarded lowering. -/
def materializeDLSafeSWRLPipeline (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions := {}) (w : Nat := 8) (strategy : Strategy := {}) :
    Option MaterializeResult :=
  if rules.isEmpty then none else
  match SWRL.lowerRulesGuarded o decls rules with
  | .error _ => none
  | .ok (L, _, guard?) =>
    if !(SWRL.concreteGroundingExact o rules && guard?.all (fun g => SWRL.guardFresh g o rules []) &&
        swrlSigCovered o L decls guard?) then none
    else
      (swrlEngine L decls opts w strategy guard? fun _ =>
          materializeRuleSummary o decls rules L guard? false false opts w strategy).bind fun res =>
        if !res.consistent then
          some { consistent := false, assertedAxioms := o, inferredAxioms := [],
                 materializedOntology := if opts.includeAsserted then o else [],
                 assertionsComplete := false }
        else if !guardFactsOk guard? (L ++ res.inferredAxioms) then none
        else
          (subDataStep L decls opts w strategy).bind fun subData =>
            let out := selectSubProperties opts o (filterFreshInferred o
              (res.inferredAxioms ++ subData ++ L.filter isNamedFact) (swrlKeep guard?))
            (swrlSubDataExtra o decls rules opts subData).map fun extra =>
              let out' := out ++ extra
              { consistent := true, assertedAxioms := o, inferredAxioms := out',
                materializedOntology := if opts.includeAsserted then o ++ out' else out',
                assertionsComplete := res.assertionsComplete }

/-- Why `materializeDLSafeSWRLPipeline` declined, for the response's `completeness_unproved`
    field. Diagnostic only: no theorem depends on it. It repeats the pipeline's cheap guards; when
    they all pass, the decline came from an engine or from a sub-property pair left undecided. -/
def swrlPipelineDeclineReason (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) :
    String :=
  match SWRL.lowerRulesGuarded o decls rules with
  | .error e => s!"the rule lowering failed: {e}"
  | .ok (L, _, guard?) =>
    if !SWRL.concreteGroundingExact o rules then "the concrete grounding of the rules is not exact"
    else if !guard?.all (fun g => SWRL.guardFresh g o rules []) then "the guard class is not fresh"
    else if !swrlSigCovered o L decls guard? then "the rule lowering does not keep the signature"
    else "a sub-property pair or an engine step was left undecided"

/-! ## 3. Specification -/

/-- Completeness of the class-level categories under the rules. -/
structure SWRLCoreComplete (N : List IRI) (opts : MaterializeOptions) (o : Ontology)
    (decls : List EntityDecl) (rules : List SWRLRule) (out : List Axiom) : Prop where
  subClasses :
    CoupledMaterialize.wantSub opts = true →
    ∀ a b, a ∈ CoupledMaterialize.matClasses o decls → b ∈ CoupledMaterialize.matClasses o decls →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out))
        [.subClassOf (.named a) (.named b)]
  classAssertions :
    CoupledMaterialize.wantTypes opts = true →
    ∀ a c, a ∈ Classification.collectNamedIndividuals o decls →
      c ∈ CoupledMaterialize.matClasses o decls →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out))
        [.classAssertion (.named c) (.named a)]
  sameIndividuals :
    opts.includeSameIndividuals = true →
    ∀ a b, a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls → a ≠ b →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out))
        [.sameIndividuals [.named a, .named b]]
  subObjectProperties :
    opts.includeSubObjectProperties = true →
    ∀ r s, r ∈ collectNamedObjectProperties o decls → s ∈ collectNamedObjectProperties o decls →
      r ≠ s →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out))
        [.subObjectProperty (.named r) (.named s)]
  subDataProperties :
    opts.includeSubDataProperties = true →
    ∀ r s, r ∈ namedDataProperties o decls → s ∈ namedDataProperties o decls → r ≠ s →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s] →
      Entails realDatatypeMap (hierarchyFacts (o ++ out)) [.subDataProperty r s] ∧
        (opts.includeAllSubDataProperties = true → Axiom.subDataProperty r s ∈ o ++ out)

/-- Completeness of the property assertions under the rules: each entailed one is written. -/
structure SWRLAssertionsComplete (N : List IRI) (opts : MaterializeOptions) (o : Ontology)
    (decls : List EntityDecl) (rules : List SWRLRule) (out : List Axiom) : Prop where
  objectPropertyAssertions :
    opts.includeObjectPropertyAssertions = true →
    ∀ r a b, r ∈ collectNamedObjectProperties o decls →
      a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.objectAssertion (.named r) (.named a) (.named b)] →
      Axiom.objectAssertion (.named r) (.named a) (.named b) ∈ o ++ out
  dataPropertyAssertions :
    opts.includeDataPropertyAssertions = true →
    ∀ dp a v x, dp ∈ namedDataProperties o decls →
      a ∈ Classification.collectNamedIndividuals o decls →
      realDatatypeMap.lexicalValue v = some x →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.dataAssertion dp (.named a) v] →
      ∃ l, realDatatypeMap.lexicalValue l = some x ∧ Axiom.dataAssertion dp (.named a) l ∈ o ++ out

end Sabrina.OWL2.Materialize
