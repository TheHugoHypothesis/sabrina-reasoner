import Lean.Data.Json
import Sabrina.CLI.Response
import Sabrina.Semantics.Rules.Profile
import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Services.Rules.SWRLTabExpand
import Sabrina.Services.Rules.SWRLReduction.DataAndCEGAR
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Strategy.Pipeline.Reference
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Procedures.Classification.ExactClassifier
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Semantics.Rules.RealTransfer
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer

/-!
# Applying the selected profiles in the CLI

The CLI reads `--dl-profile` / `--swrl-profile` (or `"dl_profile"` / `"swrl_profile"` in a
JSON options object), echoes both in the response `scope`, and calls `prepareSWRLProfile`
on the parsed closure before any reasoning:

* every profile rejects built-ins it gives no semantics to, naming the built-in, before
  grounding starts (so the reason is the built-in, not a later grounding failure);
* `swrltab` classifies the base ontology once, then replaces each rule with SWRLTab meta
  built-ins by its DL-safe expansion (`SWRLTab.expandRules`, proved equivalent by
  `SWRLTab.expandRule_iff`);
* `bounded-successor` is decided only by the bounded-successor reduction, which exists for
  classification.
-/

namespace Sabrina.CLI

open Lean Sabrina.OWL2

/-- Profile fields for a response `scope`. -/
def profileScopeFields (strict : Bool) (swrl : SWRLProfile) : List (String × Json) :=
  [("dl_profile", toJson (DLProfile.ofStrict strict).name), ("swrl_profile", toJson swrl.name)]

/-- `"dl_profile"` / `"swrl_profile"` from any object of a JSON request array. -/
def requestProfiles (j : Json) : Except String (Option DLProfile × Option SWRLProfile) := do
  let fields ← j.getArr?
  let mut dl : Option DLProfile := none
  let mut swrl : Option SWRLProfile := none
  for f in fields do
    if let .ok v := f.getObjVal? "dl_profile" then
      let s ← v.getStr?
      let some p := DLProfile.ofName? s
        | throw s!"unknown dl_profile '{s}' (expected one of {DLProfile.names})"
      dl := some p
    if let .ok v := f.getObjVal? "swrl_profile" then
      let s ← v.getStr?
      let some p := SWRLProfile.ofName? s
        | throw s!"unknown swrl_profile '{s}' (expected one of {SWRLProfile.names})"
      swrl := some p
  return (dl, swrl)

private def ruleBuiltins (r : SWRL.SWRLRule) : List IRI :=
  (r.body ++ r.head).filterMap fun | .builtinAtom b _ => some b | _ => none

/-- Why `b` has no semantics under `profile`, if it has none. -/
private def builtinRejection (profile : SWRLProfile) (b : IRI) : Option String :=
  if SWRL.isSupportedConcreteBuiltin b then none
  else if SWRL.SWRLTab.isMetaBuiltin b then
    some s!"SWRLTab built-in '{b}' needs the swrltab SWRL profile (--swrl-profile swrltab, or \"swrl_profile\": \"swrltab\"; selected: {profile.name})"
  else if SWRL.SWRLTab.isSWRLTabBuiltin b then
    some s!"SWRLTab built-in '{b}' has no semantics in any SWRL profile"
  else some s!"unsupported SWRL built-in '{b}'"

/-- The SWRLTab context: named classes of the base ontology and, when some rule uses
    `tbox:isSubClassOf`, its entailed subsumptions from one classification run. -/
private def swrltabContext (closure : FunctionalSyntax.ResolvedOFNClosure) (numWorkers : Nat) :
    Except String SWRL.SWRLTab.Context := do
  let classes := Classification.collectNamedClasses closure.ontology closure.declarations
  let usesSub := closure.rules.any fun r => (ruleBuiltins r).any SWRL.SWRLTab.isIsSubClassOf
  if !usesSub then
    return { classes, subsumes := fun _ _ => false }
  let some h := Classifiers.classifyOntologyFastRuntime closure.ontology closure.declarations numWorkers
    | throw "swrltab: the base ontology could not be classified, so tbox:isSubClassOf has no table"
  let subs : Std.HashSet (IRI × IRI) := h.subsumptions.foldl (·.insert ·) {}
  -- An inconsistent base entails every subsumption; `a ⊑ a` always holds.
  return { classes, subsumes := fun a b => !h.consistent || a == b || subs.contains (a, b) }

/-- The runtime check behind `realSemanticsKey`, run once per loaded document.
    For every rule-free OWL 2 DL ontology, `satisfiable_real_iff_all` and `entails_real_iff_all`
    establish unconditional agreement between `datatypeMap` and `realDatatypeMap`; with rules an
    exact grounding leaves no data variable, where `satisfiableWithRules_real_iff_ground` does. -/
def realSemanticsField (profile : SWRLProfile) (closure : FunctionalSyntax.ResolvedOFNClosure) :
    String × Json :=
  (realSemanticsKey, toJson (if closure.rules.isEmpty then true
    else profile == .dlSafe && SWRL.concreteGroundingExact closure.ontology closure.rules))

/-- Whether the concrete grounding of the rules is exact, for the document or for a query. -/
def dataClosedFields (closure : FunctionalSyntax.ResolvedOFNClosure) (extra : List Axiom := []) :
    List (String × Json) :=
  if closure.rules.isEmpty then []
  else [(dataClosedKey, toJson (SWRL.concreteGroundingExact closure.ontology closure.rules &&
      !extra.any (SWRL.queryDataOpen (SWRL.concreteSourceProps closure.ontology closure.rules))))]

/-- Whether `l` names a built-in OWL 2 datatype outside its lexical space (W3C §5.7). -/
private def isIllFormedBuiltinLiteral (l : Literal) : Bool :=
  Datatypes.supportedDatatype l.datatype && (Datatypes.decodeLiteral l).isNone

private def dataRangeIllFormedLiterals : DataRange → List Literal
  | .datatype _ => []
  | .complement d => dataRangeIllFormedLiterals d
  | .intersection a b | .union a b => dataRangeIllFormedLiterals a ++ dataRangeIllFormedLiterals b
  | .oneOf ls => ls.filter isIllFormedBuiltinLiteral
  | .restriction _ _ => []

private def classIllFormedLiterals : ClassExpr → List Literal
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => classIllFormedLiterals c
  | .intersection a b | .union a b => classIllFormedLiterals a ++ classIllFormedLiterals b
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d | .dataExact _ _ d =>
    dataRangeIllFormedLiterals d
  | .dataValue _ l => if isIllFormedBuiltinLiteral l then [l] else []
  | _ => []

private def axiomIllFormedLiterals : Axiom → List Literal
  | .subClassOf a b => classIllFormedLiterals a ++ classIllFormedLiterals b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap classIllFormedLiterals
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => classIllFormedLiterals c
  | .dataPropertyRange _ d | .datatypeDefinition _ d => dataRangeIllFormedLiterals d
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l =>
    if isIllFormedBuiltinLiteral l then [l] else []
  | _ => []

private def dargIllFormedLiterals : SWRL.DArg → List Literal
  | .var _ => []
  | .lit l => if isIllFormedBuiltinLiteral l then [l] else []

private def atomIllFormedLiterals : SWRL.SWRLAtom → List Literal
  | .classAtom c _ => classIllFormedLiterals c
  | .dataRangeAtom d arg => dataRangeIllFormedLiterals d ++ dargIllFormedLiterals arg
  | .dataPropertyAtom _ _ arg => dargIllFormedLiterals arg
  | .builtinAtom _ args => args.flatMap dargIllFormedLiterals
  | _ => []

/-- Built-in OWL 2 literals outside their lexical space in the logical axioms and rules. -/
def illFormedBuiltinLiterals (closure : FunctionalSyntax.ResolvedOFNClosure) : List Literal :=
  (closure.ontology.flatMap axiomIllFormedLiterals ++
    closure.rules.flatMap fun r =>
      r.body.flatMap atomIllFormedLiterals ++ r.head.flatMap atomIllFormedLiterals).eraseDups

/-- Verification withdrawal fields for RDF triples left unmapped or built-in OWL 2 literals
    outside their lexical space (W3C §5.7). -/
def documentValidityFields (closure : FunctionalSyntax.ResolvedOFNClosure) : List (String × Json) :=
  let unmapped : List (String × Json) := if closure.unmappedTriples == 0 then [] else
    [("unmapped_triples", toJson closure.unmappedTriples)]
  let badLits := illFormedBuiltinLiterals closure
  let illFormed : List (String × Json) := if badLits.isEmpty then [] else
    [("ill_formed_literals", toJson (badLits.map fun l => s!"\"{l.lexical}\"^^<{l.datatype}>"))]
  if unmapped.isEmpty && illFormed.isEmpty then []
  else unmapped ++ illFormed ++ [withdrawn, textWithdrawn]

/-- Apply `profile` to the parsed rules. Returns the closure to reason over and extra
    response fields. -/
def prepareSWRLProfile (profile : SWRLProfile) (closure : FunctionalSyntax.ResolvedOFNClosure)
    (numWorkers : Nat) :
    Except String (FunctionalSyntax.ResolvedOFNClosure × List (String × Json)) := do
  -- RDF triples the lenient mapping left out, or built-in OWL 2 literals outside their lexical
  -- space: the reasoner sees a permissive reading, so no answer is claimed verified for the
  -- document (`withdrawn` comes after the verdict).
  let validity := documentValidityFields closure
  if closure.rules.isEmpty then return (closure, realSemanticsField profile closure :: validity)
  let mut closure := closure
  let mut extra : List (String × Json) := []
  if profile == .swrltab && closure.rules.any SWRL.SWRLTab.hasMetaBuiltin then
    if let some err := SWRL.SWRLTab.diagnoseRules closure.rules then throw err
    let ctx ← swrltabContext closure numWorkers
    let metaRules := (closure.rules.filter SWRL.SWRLTab.hasMetaBuiltin).length
    let expanded := SWRL.SWRLTab.expandRules ctx closure.rules
    extra := [("swrltab_meta_rules", toJson metaRules),
      ("swrltab_expanded_rules", toJson (expanded.length - (closure.rules.length - metaRules)))]
    closure := { closure with rules := expanded }
  if let some err := closure.rules.findSome? fun r => (ruleBuiltins r).findSome? (builtinRejection profile) then
    throw err
  return (closure, realSemanticsField profile closure :: extra ++ dataClosedFields closure ++ validity)

end Sabrina.CLI
