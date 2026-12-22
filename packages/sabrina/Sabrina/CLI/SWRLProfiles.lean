import Lean.Data.Json
import Sabrina.Semantics.Rules.Profile
import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Services.Rules.SWRLTabExpand
import Sabrina.Services.Rules.SWRLReduction.DataAndCEGAR
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Strategy.Pipeline.RealSemantics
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

/-- Response key: the answer is exact under the official semantics, `realDatatypeMap` (the OWL 2
    datatype map) with the built-ins `realBuiltinSem`. The engines are proved under
    `datatypeMap`; `satisfiable_real_iff`, `entails_real_iff` and, with rules,
    `SWRL.satisfiableWithRules_real_iff_builtins` / `SWRL.entailsWithRules_real_iff_builtins`
    carry their answers over when the ontology is real-free (`Ontology.realFree`: no `owl:real`
    atom, `owl:topDataProperty` only as a superproperty, no datatype definition) and the rules
    are real-safe DL-safe rules (`SWRL.rulesRealSafeBuiltins`: built-ins only in bodies, every
    data variable bound by a body data property atom or as the output of a functional built-in
    or `swrlb:equal`). Without rules, datatype definitions are allowed when the ontology is
    real-free once they are unfolded (`Ontology.realFreeUnfolded`; `satisfiable_real_iff'`,
    `entails_real_iff'`). -/
def realSemanticsKey : String := "real_semantics_certified"

/-- The runtime check behind `realSemanticsKey`, run once per loaded document.
    For every rule-free OWL 2 DL ontology, `satisfiable_real_iff_all` and `entails_real_iff_all`
    establish unconditional agreement between `datatypeMap` and `realDatatypeMap`. -/
def realSemanticsField (profile : SWRLProfile) (closure : FunctionalSyntax.ResolvedOFNClosure) :
    String × Json :=
  (realSemanticsKey, toJson (if closure.rules.isEmpty then true
    else closure.ontology.realFree && profile == .dlSafe && SWRL.rulesRealSafeBuiltins closure.rules &&
      SWRL.concreteGroundingExact closure.ontology closure.rules))

/-- Response key: rules with data variables are grounded only on candidate literals, which is
    complete only when `SWRL.concreteDataClosed` holds, and temporal built-ins have no official
    semantics (`SWRL.concreteGroundingExact`). When it fails, answers are still returned but
    `lean_verified` is false. -/
def dataClosedKey : String := "swrl_grounding_exact"

/-- The input condition of every correctness theorem about answers with rules
    (`decideWithSWRLFast_sound`, `entailsFast_sound`, `decideWithSWRLDataCegar_sound`,
    `classifyWithRulesV_correct`): a real-free ontology and real-safe built-ins. -/
def rulesProvable (closure : FunctionalSyntax.ResolvedOFNClosure) : Bool :=
  closure.ontology.realFree && SWRL.rulesRealSafeBuiltins closure.rules

/-- Fields that withdraw verification when concrete grounding may be incomplete, or when the
    input is outside the theorems about rules (`rulesProvable`). Placed after the envelope, so
    its `lean_verified` overrides the envelope's (`Json.mkObj` keeps the last). -/
def dataClosedFields (closure : FunctionalSyntax.ResolvedOFNClosure) (extra : List Axiom := []) :
    List (String × Json) :=
  if closure.rules.isEmpty then []
  else if SWRL.concreteGroundingExact closure.ontology closure.rules &&
      !extra.any (SWRL.queryDataOpen (SWRL.concreteSourceProps closure.ontology closure.rules)) then
    (dataClosedKey, toJson true) ::
      (if rulesProvable closure then [] else [("lean_verified", toJson false)])
  else [(dataClosedKey, toJson false), ("lean_verified", toJson false)]

/-- A rule-free ontology whose normalized problem has a wider data encoding
    (`Ontology.realWider`): consistency, named subsumptions and named class assertions agree
    under both datatype maps even with `owl:real` atoms (`RealAgree.of_wider`), and the
    classification pipeline and the realizer are exact under the official semantics wherever
    they agree (`classifyOntologyFastWithModelRuntime_correct`,
    `realizeFromHierarchyWithModelRuntime_correct`, both under `RealAgree`). Materialization
    still needs a real-free ontology. -/
def widerRealCertified (closure : FunctionalSyntax.ResolvedOFNClosure) : Bool :=
  closure.rules.isEmpty && closure.ontology.realWider

/-- Upgrade `realSemanticsKey` for consistency, classification and realization answers, which
    the wider transfer covers. Runs the encoding only when the real-free check failed. -/
def withWiderRealSemantics (fields : List (String × Json))
    (closure : FunctionalSyntax.ResolvedOFNClosure) : List (String × Json) :=
  fields.map fun (k, v) =>
    if k == realSemanticsKey && v != toJson true && widerRealCertified closure then
      (k, toJson true)
    else (k, v)

/-- Mark answers of engines exact under the official semantics on every rule-free input
    (explanations: `Justification.explainInconsistencyRuntime_sound`,
    `explainEntailmentRuntime_sound`, through `fastConsistencyCheck_exact`). -/
def withExactRealSemantics (fields : List (String × Json))
    (closure : FunctionalSyntax.ResolvedOFNClosure) : List (String × Json) :=
  if !closure.rules.isEmpty then fields else
  fields.map fun (k, v) => if k == realSemanticsKey then (k, toJson true) else (k, v)

/-- An entailment query is unconditionally certified under `realDatatypeMap` on every rule-free
    OWL 2 DL ontology (`entails_real_iff_all`). With rules, the query must be real-free and keep
    the data sources closed (`dataClosedFields`). -/
def withQueryRealSemantics (fields : List (String × Json))
    (closure : FunctionalSyntax.ResolvedOFNClosure) (q : Axiom) : List (String × Json) :=
  let closedQ := dataClosedFields closure [q]
  let closedOk := !closedQ.contains (dataClosedKey, toJson false)
  (fields.map fun (k, v) =>
    if k == realSemanticsKey then
      let ok := closure.rules.isEmpty || (v == toJson true && closedOk && q.realFree)
      (k, toJson ok)
    else (k, v)) ++ closedQ

/-- Upgrade `swrl_grounding_exact` and, when real-free + real-safe (the hypotheses of the
    theorems), `lean_verified` and `real_semantics_certified` for an answer decided by `decideWithSWRLDataCegar?` or
    `entailsFastDataCegar?` (`decideWithSWRLDataCegar_sound`, `entailsFastDataCegar_sound`). -/
def withDataCegarExact (fields : List (String × Json))
    (closure : FunctionalSyntax.ResolvedOFNClosure) (extraRealFree : Bool := true) :
    List (String × Json) :=
  let realOk := rulesProvable closure && extraRealFree
  let base := fields.filter fun (k, _) =>
    k != dataClosedKey && k != "lean_verified" && k != realSemanticsKey
  (dataClosedKey, toJson true) :: (realSemanticsKey, toJson realOk) :: base ++
    (if realOk then [] else [("lean_verified", toJson false)])

/-- Apply `profile` to the parsed rules. Returns the closure to reason over and extra
    response fields. -/
def prepareSWRLProfile (profile : SWRLProfile) (closure : FunctionalSyntax.ResolvedOFNClosure)
    (numWorkers : Nat) :
    Except String (FunctionalSyntax.ResolvedOFNClosure × List (String × Json)) := do
  -- RDF triples the lenient mapping left out: the reasoner sees only part of the document, so
  -- no answer is claimed verified for the document (these fields come last and override
  -- `lean_verified`).
  let unmapped : List (String × Json) := if closure.unmappedTriples == 0 then [] else
    [("unmapped_triples", toJson closure.unmappedTriples), ("lean_verified", toJson false)]
  if closure.rules.isEmpty then return (closure, realSemanticsField profile closure :: unmapped)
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
  return (closure, realSemanticsField profile closure :: extra ++ dataClosedFields closure ++ unmapped)

end Sabrina.CLI
