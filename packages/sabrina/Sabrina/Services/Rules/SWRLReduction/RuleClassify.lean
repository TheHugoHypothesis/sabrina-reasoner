import Sabrina.Services.Rules.SWRLReduction.Between
import Sabrina.Services.Rules.SWRLBoundedAdmission
import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Semantics.Rules.Profile

/-!
# Rule-aware classification

`classifyWithRules` classifies an ontology with DL-safe rules: the inconsistent-base shortcut,
the bounded-successor reduction, lazy CEGAR classification (`classifyRulesCEGAR`) and guarded
eager grounding. The CLI's `classifyResolvedWithRules`, `decideResolvedWithRules` and
`entailsResolvedWithRules` call it.

For restricted classification (`out? = some NC`: named-subsumption queries and consistency) of
inputs with `real_semantics_certified` (`classifyCert`), the runtime additionally checks what
the proofs need: the guard class is fresh, and the rules the CEGAR loop keeps have no data variable
and no built-in (`rulesDataGround`), so that the two datatype maps agree on them with any ontology,
`owl:real` and datatype definitions included. `entailsWithRulesClassify` answers entailment queries from these
consistency checks. Proofs: `RuleClassifySound`.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.ALC (InclusionVerdict)

open Sabrina.OWL2
open Sabrina.OWL2.Classification (ClassHierarchy)
open Sabrina.OWL2.SROIQD

/-- The declared named individuals. -/
def declaredInds (decls : List FunctionalSyntax.EntityDecl) : List IRI :=
  decls.filterMap fun d => if d.kind == .namedIndividual then some d.iri else none

/-- The certified condition for rule-aware classification: exact concrete grounding, for any
    ontology. -/
def classifyCert (o : Ontology) (rules : List SWRLRule) : Bool :=
  concreteGroundingExact o rules

/-- A guard class the proofs can use: not `owl:Thing` or `owl:Nothing`, and absent from the
    ontology, the rules and `forbidden`. -/
def guardFresh (g : IRI) (o : Ontology) (rules : List SWRLRule) (forbidden : List IRI) : Bool :=
  g != thing && g != nothing && !ontologyHasClass g o && !rulesHaveClass g rules &&
    !forbidden.contains g

/-- The axiom stating `a ⋢ b`: some object is in `a` and not in `b`. -/
abbrev subWitness (a b : IRI) : Axiom :=
  Termination.ExactQuery.existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))

/-! ## Lazy CEGAR classification -/

/-- An individual name outside `names`, for the CEGAR probes. -/
def freshWitnessInd (names : List IRI) : IRI :=
  let rec go : Nat → Nat → IRI
    | 0, k => s!"urn:sabrina:cegar:witness#{k}"
    | fuel + 1, k =>
      let c := s!"urn:sabrina:cegar:witness#{k}"
      if names.contains c then go fuel (k + 1) else c
  go (names.length + 1) names.length

/-- Outcome of verifying a hierarchy against the lazy rules: every claim is witnessed by the
    collected models, a probe found violated rule instances, or a probe was undecided. -/
inductive CegarVerify where
  | ok (models : Array SROIQDModel)
  | violated (axs : List Axiom)
  | failed

/-- A class other than `owl:Thing` and `owl:Nothing`: model atoms witness only these. -/
def plainClass (c : IRI) : Bool := c != thing && c != nothing

/-- Witness `a ⋢ b` for every `b` of `bs` that is not a known subsumer, by a collected model or a
    probe with `a ⊓ ¬b` asserted of the fresh individual. -/
def cegarVerifyPairs (curOnt : Ontology) (names : List IRI) (lazy : List SWRLRule) (fresh : IRI)
    (subSet : Std.HashSet (IRI × IRI)) (a : IRI) :
    Array SROIQDModel → List IRI → CegarVerify
  | ms, [] => .ok ms
  | ms, b :: bs =>
    if a == b || subSet.contains (a, b) ||
        (plainClass a && plainClass b && ms.any (fun m => modelWitnessesNonSub m a b)) then
      cegarVerifyPairs curOnt names lazy fresh subSet a ms bs
    else
      match proposeAndVerifyModelForCEGAR (curOnt ++
          [.classAssertion (.intersection (.named a) (.complement (.named b))) (.named fresh)])
          names lazy with
      | .verifiedModel m => cegarVerifyPairs curOnt names lazy fresh subSet a (ms.push m) bs
      | .violated axs => .violated axs
      | _ => .failed

/-- Pre-indexed cache of class satisfiability and non-subsumption witnesses from verified
    `SROIQDModel`s, giving O(1) lookup instead of rescanning every collected model. -/
structure CegarWitnessCache where
  sat : Std.HashSet IRI := {}
  nonSub : Std.HashSet (IRI × IRI) := {}

/-- Update `cache` with all class-satisfiability and non-subsumption witnesses from `m` over the
    plain classes in `cls`, skipping pairs already in `subSet` or `cache.nonSub`. -/
def CegarWitnessCache.addModel (cls : List IRI) (subSet : Std.HashSet (IRI × IRI))
    (cache : CegarWitnessCache) (m : SROIQDModel) : CegarWitnessCache :=
  let idx := SROIQD.ModelIndex.build m
  let plainCls := cls.filter plainClass
  let sat := plainCls.foldl (fun s a =>
    if s.contains a || (idx.atomWorlds.getD a []).isEmpty then s else s.insert a) cache.sat
  let nonSub := plainCls.foldl (fun acc a =>
    let ws := idx.atomWorlds.getD a []
    if ws.isEmpty then acc
    else
      plainCls.foldl (fun acc' b =>
        if a == b || subSet.contains (a, b) || acc'.contains (a, b) then acc'
        else
          let hasAtom := idx.atomSet.lookup b
          if ws.any (fun w => !hasAtom w) then acc'.insert (a, b) else acc') acc) cache.nonSub
  { sat, nonSub }

/-- Evaluate `f` across `xs`, spawning one task per element when `numWorkers > 1`. -/
def parMapCEGAR {α β : Type} (numWorkers : Nat) (f : α → β) (xs : List α) : List β :=
  if numWorkers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let tasks := xs.map fun x => Task.spawn (fun () => f x)
    tasks.map Task.get

/-- Tail-recursively pull up to `rem` elements matching `keep` from the front of `xs`. -/
def takeMatching {α : Type} (keep : α → Bool) :
    Nat → List α → List α → List α × List α
  | 0, xs, acc => (acc.reverse, xs)
  | _, [], acc => (acc.reverse, [])
  | rem + 1, x :: xs, acc =>
    if keep x then takeMatching keep rem xs (x :: acc)
    else takeMatching keep (rem + 1) xs acc

/-- Outcome of verifying a hierarchy against the lazy rules using a witness cache. -/
inductive CegarCacheVerify where
  | ok (cache : CegarWitnessCache)
  | violated (axs : List Axiom)
  | failed

/-- Fold a batch of probe results into `cache`, stopping on the first violation or failure. -/
def mergeBatchResults (cls : List IRI) (subSet : Std.HashSet (IRI × IRI)) :
    CegarWitnessCache → List CEGARProbeResult → Except (Option (List Axiom)) CegarWitnessCache
  | cache, [] => .ok cache
  | cache, .verifiedModel m :: rs =>
    mergeBatchResults cls subSet (cache.addModel cls subSet m) rs
  | _, .violated axs :: _ => .error (some axs)
  | _, _ :: _ => .error none

/-- Probe un-witnessed satisfiable classes in parallel batches of `max 1 numWorkers`, folding each
    verified model into `cache` so subsequent class and pair probes hit the cache in O(1). -/
def cegarVerifySatBatched (curOnt : Ontology) (names : List IRI) (lazy : List SWRLRule)
    (fresh : IRI) (cls : List IRI) (subSet : Std.HashSet (IRI × IRI)) (numWorkers : Nat) :
    Nat → CegarWitnessCache → List IRI → Nat → CegarCacheVerify
  | 0, _, _, _ => .failed
  | _, cache, [], _ => .ok cache
  | fuel + 1, cache, xs, probes =>
    let keep := fun a => !(plainClass a && cache.sat.contains a)
    let (batch, rest) := takeMatching keep (max 1 numWorkers) xs []
    if batch.isEmpty then
      Observability.emit "cegar.verify_sat"
        (fun _ => [("probes", .nat probes), ("sat_cached", .nat cache.sat.size),
         ("nonsub_cached", .nat cache.nonSub.size), ("outcome", .str "ok")])
        (fun _ => .ok cache)
    else
      let results := parMapCEGAR numWorkers
        (fun a => proposeAndVerifyModelForCEGAR
          (curOnt ++ [.classAssertion (.named a) (.named fresh)]) names lazy)
        batch
      match mergeBatchResults cls subSet cache results with
      | .ok cache' =>
        cegarVerifySatBatched curOnt names lazy fresh cls subSet numWorkers fuel cache' rest
          (probes + batch.length)
      | .error (some axs) =>
        Observability.emit "cegar.verify_sat"
          (fun _ => [("probes", .nat (probes + batch.length)), ("sat_cached", .nat cache.sat.size),
           ("nonsub_cached", .nat cache.nonSub.size), ("outcome", .str "violated")])
          (fun _ => .violated axs)
      | .error none =>
        Observability.emit "cegar.verify_sat"
          (fun _ => [("probes", .nat (probes + batch.length)), ("sat_cached", .nat cache.sat.size),
           ("nonsub_cached", .nat cache.nonSub.size), ("outcome", .str "failed")])
          (fun _ => .failed)

/-- Probe un-witnessed non-subsumption pairs in parallel batches of `max 1 numWorkers`, skipping
    pairs already witnessed in `cache.nonSub` in O(1). -/
def cegarVerifyPairsBatched (curOnt : Ontology) (names : List IRI) (lazy : List SWRLRule)
    (fresh : IRI) (cls : List IRI) (subSet : Std.HashSet (IRI × IRI)) (numWorkers : Nat) :
    Nat → CegarWitnessCache → List (IRI × IRI) → Nat → CegarCacheVerify
  | 0, _, _, _ => .failed
  | _, cache, [], _ => .ok cache
  | fuel + 1, cache, xs, probes =>
    let keep := fun (p : IRI × IRI) =>
      p.1 != p.2 && !subSet.contains p && !(plainClass p.1 && plainClass p.2 && cache.nonSub.contains p)
    let (batch, rest) := takeMatching keep (max 1 numWorkers) xs []
    if batch.isEmpty then
      Observability.emit "cegar.verify_pairs"
        (fun _ => [("probes", .nat probes), ("sat_cached", .nat cache.sat.size),
         ("nonsub_cached", .nat cache.nonSub.size), ("outcome", .str "ok")])
        (fun _ => .ok cache)
    else
      let results := parMapCEGAR numWorkers
        (fun (p : IRI × IRI) => proposeAndVerifyModelForCEGAR
          (curOnt ++ [.classAssertion (.intersection (.named p.1) (.complement (.named p.2)))
            (.named fresh)])
          names lazy)
        batch
      match mergeBatchResults cls subSet cache results with
      | .ok cache' =>
        cegarVerifyPairsBatched curOnt names lazy fresh cls subSet numWorkers fuel cache' rest
          (probes + batch.length)
      | .error (some axs) =>
        Observability.emit "cegar.verify_pairs"
          (fun _ => [("probes", .nat (probes + batch.length)), ("sat_cached", .nat cache.sat.size),
           ("nonsub_cached", .nat cache.nonSub.size), ("outcome", .str "violated")])
          (fun _ => .violated axs)
      | .error none =>
        Observability.emit "cegar.verify_pairs"
          (fun _ => [("probes", .nat (probes + batch.length)), ("sat_cached", .nat cache.sat.size),
           ("nonsub_cached", .nat cache.nonSub.size), ("outcome", .str "failed")])
          (fun _ => .failed)

/-- Verify every satisfiable class and non-subsumption pair in two batched parallel phases using
    `CegarWitnessCache` so models from class probes also discharge pair probes in O(1). -/
def cegarVerifyClassesCached (curOnt : Ontology) (names : List IRI) (lazy : List SWRLRule)
    (fresh : IRI) (subSet : Std.HashSet (IRI × IRI)) (cls : List IRI) (numWorkers : Nat)
    (cache0 : CegarWitnessCache) (satClasses : List IRI) : CegarCacheVerify :=
  match cegarVerifySatBatched curOnt names lazy fresh cls subSet numWorkers
      (satClasses.length + 1) cache0 satClasses 0 with
  | .ok cache1 =>
    let pairs := satClasses.flatMap fun a => cls.map (a, ·)
    cegarVerifyPairsBatched curOnt names lazy fresh cls subSet numWorkers
      (pairs.length + 1) cache1 pairs 0
  | r => r

/-- The hierarchy of an inconsistent ontology over the classes of `h`. -/
def inconsistentHierarchy (h : ClassHierarchy) : ClassHierarchy :=
  { consistent := false, classes := h.classes, unsatisfiable := h.classes, pairs := [],
    equivalences := [], directParents := [] }

/-- One CEGAR round per step: classify `baseOnt ++ active`, then verify the consistency model,
    every satisfiable class and every non-subsumption against the lazy rules; violated rule
    instances are added to `active` and the round repeats. -/
def cegarClassifyLoop (baseOnt : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (names : List IRI) (lazy : List SWRLRule) (guard? : Option IRI) (fresh : IRI)
    (numWorkers : Nat) (profilePairs : Bool) (strategy : Strategy) (out? : Option (List IRI))
    (cert : Bool) : Nat → List Axiom → Option (ClassHierarchy × Option IRI)
  | 0, _ => none
  | n + 1, active =>
    let curOnt := baseOnt ++ active
    match Classifiers.classifyOntologyFastRuntime curOnt decls numWorkers guard? profilePairs
        strategy out? with
    | none => none
    | some h =>
      if !h.consistent then some (h, guard?) else
      match proposeAndVerifyModelForCEGAR curOnt names lazy with
      | .verifiedModel m0 =>
        let unsatSet : Std.HashSet IRI := h.unsatisfiable.foldl (fun s c => s.insert c) {}
        let subSet : Std.HashSet (IRI × IRI) := h.subsumptions.foldl (fun s p => s.insert p) {}
        let cls := out?.getD h.classes
        let satClasses := cls.filter fun c => !unsatSet.contains c
        let cache0 := CegarWitnessCache.addModel cls subSet {} m0
        match Observability.timed "cegar.verify" (fun _ =>
            cegarVerifyClassesCached curOnt names lazy fresh subSet cls numWorkers cache0
              satClasses) with
        | .ok _ => some (h, guard?)
        | .violated axs =>
          cegarClassifyLoop baseOnt decls names lazy guard? fresh numWorkers profilePairs strategy
            out? cert n (active ++ axs)
        | .failed => none
      | .violated axs =>
        cegarClassifyLoop baseOnt decls names lazy guard? fresh numWorkers profilePairs strategy
          out? cert n (active ++ axs)
      | .refuted => some (inconsistentHierarchy h, guard?)
      | .unknown => none

/-- Lazy CEGAR classification for OWL 2 DL + multi-variable DL-safe SWRL rules whose
    eager grounding exceeds the static budget:
    1. Partition rules into compact eager axioms + `lazyRules`.
    2. Repeatedly classify `baseOnt ++ activeAxs` using the exact OWL 2 classifier.
    3. If inconsistent, return immediately.
    4. If consistent, verify base consistency, each satisfiable class, and each non-subsumption
       pair via finite `SROIQDModel` witnesses checked against `lazyRules` on `namedInds`.
       Whenever any witness violates a rule grounding, instantiate only those violated
       groundings (`encodeGroundRuleSmart`) into `activeAxs` and repeat. -/
def classifyRulesCEGAR (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat := 8) (profilePairs : Bool := false)
    (maxRounds : Nat := 32) (eagerBudget : Nat := 512) (strategy : Strategy := {})
    (out? : Option (List IRI) := none) (cert : Bool := false) :
    Option (ClassHierarchy × Option IRI) :=
  let names := collectNamedIndividuals o rules (declaredInds decls)
  match partitionSWRLRulesForCEGAR o names rules (out?.getD []) eagerBudget with
  | .error _ => none
  | .ok (guard?, guardAxs, eagerAxs, lazy) =>
    let active := dropInertHeadObjPropRules o rules
    let gateOk := !cert || ((guard?.all fun g => guardFresh g o rules (out?.getD [])) &&
      concreteGroundingExact o active && rulesDataGround lazy)
    if !gateOk then none else
    let baseOnt := o ++ guardAxs ++ eagerAxs
    if lazy.isEmpty then
      (Classifiers.classifyOntologyFastRuntime baseOnt decls numWorkers guard? profilePairs strategy
        out?).map (·, guard?)
    else
      cegarClassifyLoop baseOnt decls names lazy guard? (freshWitnessInd names) numWorkers
        profilePairs strategy out? cert maxRounds []

/-! ## Rule-aware classification -/

/-- Guarded eager grounding of the rules: the ontology with the guard assertions and the lowered
    rules, the rule provenance, and the guard class. -/
def lowerRulesGuarded (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (extraInds : List IRI := []) (extraForbidden : List IRI := []) :
    Except String (Ontology × List (Axiom × SWRLRule) × Option IRI) := do
  if rules.isEmpty then
    return (o, [], none)
  let inds := collectNamedIndividuals o rules (declaredInds decls ++ extraInds)
  let (guardCls?, guardAxs, prov) ←
    lowerSWRLRulesGuardedWithProvenance o inds rules extraForbidden
  return (o ++ guardAxs ++ prov.map Prod.fst, prov, guardCls?)

/-- Named classes appearing in a class expression (for SWRL rule output signatures). -/
private def swrlClassExprIRIs : ClassExpr → List IRI
  | .named c => [c]
  | .complement c => swrlClassExprIRIs c
  | .intersection a b | .union a b => swrlClassExprIRIs a ++ swrlClassExprIRIs b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => swrlClassExprIRIs c
  | _ => []

private def swrlAtomNamedClasses : SWRLAtom → List IRI
  | .classAtom c _ => swrlClassExprIRIs c
  | _ => []

/-- Output class signature for unrestricted rule-aware classification: all named classes
    appearing in `o`, `decls`, or `rules` (excluding `owl:Thing` and `owl:Nothing`). -/
def ruleOutputClasses (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) : List IRI :=
  let fromOnt := Classifiers.collectOutputClasses o decls none
  let fromRules := (rules.flatMap fun r => (r.body ++ r.head).flatMap swrlAtomNamedClasses).filter fun c =>
    c != thing && c != nothing
  (fromOnt ++ fromRules).eraseDups

/-- Classify a lowered rule-free ontology `L`. By `RealAgree.universal L`, every rule-free
    ontology agrees between `datatypeMap` and `realDatatypeMap`, so the fast classifier `run`
    is always exact under the official semantics. -/
def classifyLowered (_cert : Bool) (_NC : List IRI) (_L : Ontology)
    (run : Unit → Option ClassHierarchy) : Option ClassHierarchy :=
  run ()

/-- The hierarchy of an inconsistent ontology over `cls`. -/
def inconsistentOver (cls : List IRI) : ClassHierarchy :=
  { consistent := false, classes := cls, unsatisfiable := cls, pairs := [],
    equivalences := [], directParents := [] }

/-- Guarded eager grounding, then the classifier; lazy CEGAR when the grounding fails. -/
def classifyEager (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat) (profilePairs : Bool) (strategy : Strategy)
    (out? : Option (List IRI)) (cert : Bool) (cegar : Unit → Option (ClassHierarchy × String)) :
    Except String (ClassHierarchy × String) :=
  let lowered : Except String (Ontology × List (Axiom × SWRLRule) × Option IRI) :=
    match lowerRulesGuarded o decls rules (extraForbidden := out?.getD []) with
    | .ok (ont, prov, g?) =>
      if !cert || g?.all (fun g => guardFresh g o rules (out?.getD [])) then .ok (ont, prov, g?)
      else .error "the guard class of the lowering is not fresh"
    | .error e => .error e
  match lowered with
  | .ok (ont, _, guardCls?) =>
    match classifyLowered cert (out?.getD []) ont fun _ =>
        Classifiers.classifyOntologyFastRuntime ont decls numWorkers guardCls? profilePairs strategy
          out? with
    | some h => .ok (h, "hybrid-fast")
    | none => .error "ontology outside exact classification fragment"
  | .error err =>
    -- Eager grounding exceeded its budget: try lazy CEGAR classification before failing.
    if !rules.isEmpty then
      match cegar () with
      | some r => .ok r
      | none => .error err
    else .error err

/-- Rule-aware classification, with the checks the proofs need when `cert`. Applies, in order:
    the inconsistent-base shortcut (`unsatisfiable_withRules_of_base`), the bounded-successor
    reduction (always under `bounded-successor`, for successor rules under `dl-safe`), lazy CEGAR
    for high-arity rules on larger ABoxes, guarded eager grounding, and lazy CEGAR again when
    eager grounding fails. `rules` must already have the SWRL profile applied
    (`prepareSWRLProfile`). `out?` restricts the classified signature; `some []` decides
    consistency only. Returns the hierarchy and the engine name. On restricted classification
    of a certified input (`classifyCert`) every branch is exact (`classifyWithRulesAt_correct`). -/
def classifyWithRulesAt (cert : Bool) (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat := 8) (profilePairs : Bool := false)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe)
    (out? : Option (List IRI) := none) : Except String (ClassHierarchy × String) :=
  let cegar := fun (_ : Unit) =>
    (classifyRulesCEGAR o decls rules numWorkers profilePairs (strategy := strategy)
      (out? := out?) (cert := cert)).map fun (h, _) => (h, "swrl-lazy-cegar")
  let eager := fun (_ : Unit) =>
    classifyEager o decls rules numWorkers profilePairs strategy out? cert cegar
  if rules.isEmpty then eager () else
  match diagnoseDLSafeRules rules with
  | some err => .error err
  | none =>
  -- By monotonicity, DL-safe rules cannot restore consistency of an inconsistent base.
  if Classifiers.isOntologyInconsistentBySat o then
    .ok (inconsistentOver (Classification.collectNamedClasses o decls), "base-saturation-fast")
  else
  let names := collectNamedIndividuals o rules (declaredInds decls)
  -- `dl-safe` uses the bounded-successor reduction automatically for successor rules;
  -- `bounded-successor` uses nothing else and rejects inputs outside its fragment.
  let boundedInput := if swrlProfile == .boundedSuccessor || rules.any (fun r =>
      (ValueBounds.successorAtoms r).any Option.isSome) then
    ValueBounds.lowerBounded o rules names
    else none
  match boundedInput with
  | some (_, lowered) =>
    match classifyLowered cert (out?.getD []) lowered fun _ =>
        Classifiers.classifyLoweredRulesRuntime lowered decls numWorkers profilePairs out? with
    | some h => .ok (h, "hybrid-fast")
    | none => .error "ontology outside exact classification fragment"
  | none =>
  if swrlProfile == .boundedSuccessor then
    let why := match ValueBounds.admitInput o rules names with
      | .error e => e
      | .ok _ => "its literal table could not be encoded"
    .error s!"outside the bounded-successor SWRL profile: {why}"
  else
  -- Prefer lazy CEGAR upfront when multi-variable rules would explode on a larger ABox.
  let hasHighArity := names.length > 12 && rules.any fun r =>
    r.dVars.isEmpty && r.iVars.length ≥ 3
  match (if hasHighArity then cegar () else none) with
  | some r => .ok r
  | none => eager ()

/-- Whether `o` has a model with `rules`, by the classification of the one class `NC` begins with. -/
def consistentWithRules (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat) (strategy : Strategy) (swrlProfile : SWRLProfile)
    (NC : List IRI) : Option Bool :=
  match classifyWithRulesAt true o decls rules numWorkers false strategy swrlProfile
      (some (NC.take 1)) with
  | .ok (h, _) => some h.consistent
  | .error _ => none

/-- `classifyBetween` with the checks the proofs need. `consistentWithRules` decides consistency. The
    pairs in question are first left to saturation, which is cheap; where it shows that they have no
    model together (`some false`), smaller questions are worth asking. Else a model found without a
    search will do, then `consistentWithRules`, and the fast check where that does not answer. -/
def classifyBetweenAt (o₀? : Option Ontology) (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl) (rules : List SWRLRule) (numWorkers : Nat)
    (profilePairs : Bool) (strategy : Strategy) (swrlProfile : SWRLProfile) (NC : List IRI) :
    Option ClassHierarchy :=
  let declInds := declaredInds decls
  -- A thunk: collecting the names is slow with many individuals, and few inputs need them here.
  let names := Thunk.mk fun _ => collectNamedIndividuals o rules declInds
  let consistent := fun (o : Ontology) =>
    consistentWithRules o decls rules numWorkers strategy swrlProfile NC
  classifyBetween o decls rules numWorkers profilePairs strategy (fun _ => consistent o)
    (fun search extra =>
      if Observability.timed "rules.open_pairs.refute"
        (fun _ => Classifiers.isOntologyInconsistentBySat (extra ++ o))
        (fun b => [("questions", .nat extra.length), ("refuted", .bool b)]) then some false else
      let active := dropInertHeadObjPropRules (extra ++ o) rules
      if Observability.timed "rules.open_pairs.model" (fun _ => quickModel names.get (extra ++ o) active)
        (fun b => [("questions", .nat extra.length), ("found", .bool b)]) then some true else
      if !search then none else
      match (if classifyCert (extra ++ o) rules then consistent (extra ++ o) else none) with
      | some b => if b then some true else none
      | none => (fastDecide o active declInds names.get true extra).filter id)
    (fun _ => names.get.head?) NC o₀?

/-- `classifyBetweenAt` for `o`, on its `knownForm` if it has one. The individuals of `o` are
    declared there: the rules range over them. -/
def classifyBetweenRuntime (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat) (profilePairs : Bool) (strategy : Strategy)
    (swrlProfile : SWRLProfile) (NC : List IRI) : Option ClassHierarchy :=
  match knownForm o rules with
  | none => classifyBetweenAt none o decls rules numWorkers profilePairs strategy swrlProfile NC
  | some (o', rules') =>
    if !classifyCert o' rules' then none else
    let inds := (collectNamedIndividuals o rules (declaredInds decls)).map
      (⟨.namedIndividual, ·⟩ : IRI → FunctionalSyntax.EntityDecl)
    classifyBetweenAt (some o) o' (inds ++ decls) rules' numWorkers profilePairs strategy
      swrlProfile NC

/-- Rule-aware classification with its verification status. Both restricted classification
    (`out? = some NC`: queries and consistency) and unrestricted classification (`out? = none`:
    `--classify` over `ruleOutputClasses o decls rules`) of a certified input (`classifyCert`)
    run with the checks the proofs need; their answers are `verified`
    (`classifyWithRulesV_correct`, `classifyWithRulesV_unrestricted_correct`). When a check fails,
    the same classification runs without them and the answer is not `verified`, so no input
    loses its answer. -/
def classifyWithRulesV (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat := 8) (profilePairs : Bool := false)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe)
    (out? : Option (List IRI) := none) : Except String (ClassHierarchy × String × Bool) :=
  let plain := fun (_ : Unit) =>
    (classifyWithRulesAt false o decls rules numWorkers profilePairs strategy swrlProfile
      out?).map fun (h, e) => (h, e, false)
  let targetNC := out?.getD (ruleOutputClasses o decls rules)
  if classifyCert o rules then
    match (if rules.isEmpty || targetNC.isEmpty then none else
        classifyBetweenRuntime o decls rules numWorkers profilePairs strategy swrlProfile targetNC) with
    | some h => .ok (h, "swrl-between", true)
    | none =>
    match classifyWithRulesAt true o decls rules numWorkers profilePairs strategy swrlProfile
        (some targetNC) with
    | .ok (h, e) => .ok (h, e, true)
    | .error _ => plain ()
  else plain ()

/-- Rule-aware classification shared by `--classify` and `sabrina-session`
    (`classifyWithRulesV` without the verification status). `rules` must already have the SWRL
    profile applied (`prepareSWRLProfile`). `out?` restricts the classified signature; `some []`
    decides consistency only. Returns the hierarchy and the engine name. -/
def classifyWithRules (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat := 8) (profilePairs : Bool := false)
    (strategy : Strategy := {}) (swrlProfile : SWRLProfile := .dlSafe)
    (out? : Option (List IRI) := none) : Except String (ClassHierarchy × String) :=
  (classifyWithRulesV o decls rules numWorkers profilePairs strategy swrlProfile out?).map
    fun (h, e, _) => (h, e)

/-! ## A lower bound for entailment -/

/-- ABox assertions. -/
def isAssertionAxiom : Axiom → Bool
  | .classAssertion .. | .objectAssertion .. | .negativeObjectAssertion .. | .dataAssertion ..
  | .negativeDataAssertion .. | .sameIndividuals _ | .differentIndividuals _ => true
  | _ => false

/-- The ontology without its ABox assertions. -/
def tboxOf (o : Ontology) : Ontology := o.filter fun ax => !isAssertionAxiom ax

/-- Consistency-based TBox entailment on a small ⊥-module: if `negAx :: m` is found
    inconsistent by `fastConsistencyCheck`, then `m` entails `qAx` under `realDatatypeMap`. -/
def tboxEntailsByConsistency (m : Ontology) (qAx : Axiom) : Bool :=
  if m.length ≤ 256 then
    match Termination.ExactQuery.negateQueryAxiom qAx with
    | some negAx => Classification.fastConsistencyCheck (negAx :: m) == some false
    | none => false
  else false

/-- A class-level query entailed by the TBox alone (its ⊥-module for the query, via fast
    classification for named subsumptions/equivalences or `fastConsistencyCheck` for
    disjointness and complex class expressions). Rules and assertions only remove models, so
    it is entailed with them too (`tboxEntails_sound`). Cheap where the consistency check
    with the negated query is slow: on an ontology with a large ABox and rules, refuting the
    witness explores the whole ABox. -/
def tboxEntails (o : Ontology) (qAx : Axiom) : Bool :=
  match qAx with
  | .subClassOf (.named a) (.named b) =>
    let m := (Profile.extractBotModule (tboxOf o) (Profile.axiomSig qAx)).1
    match Classifiers.classifyOntologyFastRuntime m [] 8 none false {} (some [a, b]) with
    | some h => h.consistent && h.subsumptions.contains (a, b)
    | none => tboxEntailsByConsistency m qAx
  | .equivalentClasses [.named a, .named b] =>
    let m := (Profile.extractBotModule (tboxOf o) (Profile.axiomSig qAx)).1
    match Classifiers.classifyOntologyFastRuntime m [] 8 none false {} (some [a, b]) with
    | some h => h.consistent && h.subsumptions.contains (a, b) && h.subsumptions.contains (b, a)
    | none => tboxEntailsByConsistency m qAx
  | .subClassOf .. | .equivalentClasses .. | .disjointClasses .. =>
    let m := (Profile.extractBotModule (tboxOf o) (Profile.axiomSig qAx)).1
    tboxEntailsByConsistency m qAx
  | _ => false

/-! ## Rule-aware entailment -/

/-- The query's individuals as declarations. -/
def queryDecls (qAx : Axiom) : List FunctionalSyntax.EntityDecl :=
  (axiomNamedInds qAx).map fun a => ({ kind := .namedIndividual, iri := a } : FunctionalSyntax.EntityDecl)

/-- Rule-aware consistency of `extra ++ o`: classification with an empty output signature.
    Returns the verdict, the engine and whether it is verified. -/
def decideWithRulesClassify (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat) (strategy : Strategy) (swrlProfile : SWRLProfile)
    (extra : List Axiom) : Except String (Bool × String × Bool) :=
  (classifyWithRulesV (extra ++ o) decls rules numWorkers false strategy swrlProfile
    (some [])).map fun (h, engine, v) => (h.consistent, engine, v)

/-- The verdict of `qAx` from the consistency of the ontology with the negated query and with the
    query; verified when every check it used is. -/
def verdictByConsistency (decide : List Axiom → Except String (Bool × String × Bool))
    (qAx negAx : Axiom) : Except String (InclusionVerdict × String × Bool) :=
  match decide [] with
  | .error e => .error e
  | .ok (false, e0, v0) => .ok (.inconsistent, e0, v0)
  | .ok (true, _, v0) =>
    match decide [negAx] with
    | .error e => .error e
    | .ok (false, e1, v1) => .ok (.entailed, e1, v0 && v1)
    | .ok (true, _, v1) =>
      match decide [qAx] with
      | .error e => .error e
      | .ok (withQuery, e2, v2) =>
        .ok (if withQuery then .independent else .refuted, e2, v0 && v1 && v2)

/-- Rule-aware entailment by consistency (`counterexample_satWithRules_iff`): the query is
    entailed exactly when the ontology with its negation has no model. The query's individuals
    are declared, so all checks use the same named-individual set. A subsumption between named
    classes is first decided by a classification restricted to the two classes, which the
    per-class engines do far faster than consistency with an `A ⊓ ¬B` witness added. Returns the
    verdict, the engine and whether it is verified (exact under the official semantics,
    `entailsWithRulesClassify_sound`). -/
def entailsWithRulesClassify (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (qAx : Axiom) (numWorkers : Nat := 8) (strategy : Strategy := {})
    (swrlProfile : SWRLProfile := .dlSafe) : Except String (InclusionVerdict × String × Bool) :=
  match Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom qAx with
  | none => .error "query axiom form is outside the supported exact query language"
  | some negAx =>
    let decls' := decls ++ queryDecls qAx
    let decide := decideWithRulesClassify o decls' rules numWorkers strategy swrlProfile
    -- A thunk: the negated query is the slow check, needed only off the named branch.
    let general := fun (_ : Unit) => verdictByConsistency decide qAx negAx
    match qAx with
    | .subClassOf (.named a) (.named b) =>
      if plainClass a && plainClass b then
        match classifyWithRulesV o decls' rules numWorkers false strategy swrlProfile
            (some [a, b].eraseDups) with
        | .ok (h, e, v) =>
          if !h.consistent then .ok (.inconsistent, e, v)
          else if a == b || h.subsumptions.contains (a, b) then .ok (.entailed, e, v)
          else
            match decide [qAx] with
            | .error err => .error err
            | .ok (withQuery, e2, v2) =>
              .ok (if withQuery then .independent else .refuted, e2, v && v2)
        | .error _ => general ()
      else general ()
    | _ => general ()

end Sabrina.OWL2.SWRL
