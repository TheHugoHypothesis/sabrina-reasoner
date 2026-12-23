import Sabrina.Services.ABox.MaterializeComplete
import Sabrina.Services.Rules.SWRLReduction.LoweringTransfer
import Sabrina.Services.Rules.SWRLBoundedAdmission

/-!
# ABox abstraction with DL-safe SWRL rules

Realization and materialization of an ontology `o` with DL-safe rules over a small summary of its
ABox. The rules are lowered twice: `L` from `o`, and `LS` from the summary `oS` of `o` (individuals
merged by `part.apply`). Lowering after abstraction keeps the nominals that grounding introduces
few. The summary's hierarchy, types and property facts bound those of `L` from above, and every
candidate is decided on `L`.

The bound goes through the rules, since `L` and `LS` are unrelated as ontologies:

* `L ⊨ q` gives `o + rules ⊨ q` (the lowering is exact, `LowerExact.sound`);
* `o + rules ⊨ q` gives `oS + rules ⊨ f(q)` (`entailsWithRules_abstract_of_entails`);
* `oS + rules ⊨ f(q)` gives `LS ⊨ f(q)` (`LowerExact.complete`).

`lowerForServices` picks the guarded eager grounding or the bounded-successor reduction;
`loweringExact` is the condition under which it is exact (`lowerForServices_exact`).
`realizeLowered_correct` and `materializeRuleSummary_sound` / `_complete` are the results.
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
open Sabrina.OWL2.ABoxAbstraction (abstractAxiom abstractInd SummaryValid SummaryPartition SummaryTransfer SummaryPropTransfer)

/-! ## 1. Exact lowerings -/

/-- Lower the rules of `o` to axioms: guarded eager grounding, or the bounded-successor reduction
    when `boundedOnly` asks for it or grounding fails on successor rules. Returns the lowered
    ontology, the rule provenance, the guard class, and whether the reduction was used. -/
def lowerForServices (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (boundedOnly : Bool := false) (extraInds : List IRI := []) (extraForbidden : List IRI := []) :
    Except String (Ontology × List (Axiom × SWRLRule) × Option IRI × Bool) :=
  let names := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls ++ extraInds)
  let bounded := fun (_ : Unit) => SWRL.ValueBounds.lowerBounded o rules names
  if !rules.isEmpty && boundedOnly then
    match bounded () with
    | some (_, out) => .ok (out, [], none, true)
    | none =>
      let why := match SWRL.ValueBounds.admitInput o rules names with
        | .error e => e
        | .ok _ => "its literal table could not be encoded"
      .error s!"outside the bounded-successor SWRL profile: {why}"
  else match SWRL.lowerRulesGuarded o decls rules extraInds extraForbidden with
    | .ok (L, prov, g) => .ok (L, prov, g, false)
    | .error err =>
      if rules.any (fun r => (SWRL.ValueBounds.successorAtoms r).any Option.isSome) then
        match bounded () with
        | some (_, out) => .ok (out, [], none, true)
        | none => .error err
      else .error err

/-- The checked condition under which a lowering is exact for `o` with the rules. The
    bounded-successor reduction always is; the eager one needs exact concrete grounding and a fresh
    guard class. -/
def loweringExact (o : Ontology) (rules : List SWRLRule) (guard? : Option IRI) (bounded : Bool) :
    Bool :=
  rules.isEmpty || bounded ||
    (SWRL.concreteGroundingExact o rules && guard?.all fun g => SWRL.guardFresh g o rules [])

/-- The named axioms the services ask about, over classes in `G`. -/
inductive NamedQ (G : IRI → Prop) : Axiom → Prop
  | sub {a b : IRI} : G a → G b → NamedQ G (.subClassOf (.named a) (.named b))
  | inst {c a : IRI} : G c → NamedQ G (.classAssertion (.named c) (.named a))
  | same {a b : IRI} : NamedQ G (.sameIndividuals [.named a, .named b])
  | subObj {r s : IRI} : NamedQ G (.subObjectProperty (.named r) (.named s))
  | obj {r a b : IRI} : NamedQ G (.objectAssertion (.named r) (.named a) (.named b))
  | dat {dp a : IRI} {l : Literal} : NamedQ G (.dataAssertion dp (.named a) l)

/-- `L` is satisfiable exactly when `o` is with the rules over `N`, entails every named axiom `o`
    with the rules entails, and no other among those over classes in `G` that satisfy `S`. -/
structure LowerExact (G : IRI → Prop) (S : Axiom → Prop) (N : List IRI) (o : Ontology)
    (rules : List SWRLRule) (L : Ontology) : Prop where
  base : ∀ ax ∈ o, ax ∈ L
  sat : Satisfiable realDatatypeMap L ↔
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules
  complete : ∀ q, NamedQ (fun _ => True) q →
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules [q] → Entails realDatatypeMap L [q]
  sound : ∀ q, NamedQ G q → S q → Entails realDatatypeMap L [q] →
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules [q]

/-- A class other than the guard. -/
def NotGuard (guard? : Option IRI) (c : IRI) : Prop := ∀ g, guard? = some g → c ≠ g

/-- Data assertions do not transfer back from the bounded-successor reduction. -/
def LowerScope (bounded : Bool) (q : Axiom) : Prop :=
  bounded = true → SWRL.ValueBounds.transferable q = true

/-- Axioms whose entailment by the bounded-successor reduction is that of the original with its
    rules. -/
def boundedTransfers (ax : Axiom) : Bool :=
  match ax with
  | .subObjectProperty .. => true
  | .equivalentClasses cs => cs.all fun | .named _ => true | _ => false
  | _ => SWRL.ValueBounds.transferable ax && (negateQueryAxiom ax).isSome

/-- Axioms a lowering's entailment of which carries over to the original with its rules: no guard
    class and no anonymous individual, or `boundedTransfers` for the bounded-successor reduction. -/
def loweredTransfers (guard? : Option IRI) (bounded : Bool) (ax : Axiom) : Bool :=
  if bounded then boundedTransfers ax
  else guard?.all (fun g => !SWRL.axiomHasClass g ax) && (axiomAnonDocs ax).isEmpty

/-! ## 3. The summary of an ontology with rules -/

/-- A consistent summary: the partition, the lowering of the summary ontology with its guard, and
    the summary's hierarchy and types. -/
structure RuleSummary where
  part : SummaryPartition
  ont : Ontology
  decls : List EntityDecl
  guard? : Option IRI
  bounded : Bool
  hier : ClassHierarchy
  real : RealizationResult

/-- The summary's rules range over the image of every individual the original's rules range over. -/
def summaryNamesCovered (part : SummaryPartition) (N NS : List IRI) : Bool :=
  let set : Std.HashSet IRI := NS.foldl (fun s a => s.insert a) {}
  N.all fun a => set.contains (part.apply a)

/-- Refine `part` until the lowered summary is consistent, then classify and realize it. `none`
    when the summary compresses too little, the refinement ends, or, with `needExact`, the
    summary's lowering is not exact; the caller then works on the whole ontology. -/
def solveRuleSummary (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (boundedOnly needExact enforceRatio : Bool) (namedClasses : List IRI) (w : Nat)
    (strategy : Strategy) : Nat → SummaryPartition → Option RuleSummary
  | 0, _ => none
  | n + 1, part =>
    if enforceRatio && part.summaryInds.length * 2 > part.namedInds.length then none
    else if !ABoxAbstraction.checkSummaryValid part.apply o rules then none
    else
      let oS := ABoxAbstraction.abstractOntologyDedup part.apply o
      let declsS := ABoxAbstraction.abstractDeclarations part decls
      if !summaryNamesCovered part (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls))
          (SWRL.collectNamedIndividuals oS rules (SWRL.declaredInds declsS)) then none
      else
      match lowerForServices oS declsS rules boundedOnly with
      | .error _ => none
      | .ok (LS, _, gS?, bS) =>
        if needExact && !loweringExact oS rules gS? bS then none
        else
        match Observability.timed "abox_abs.summary_classify"
            (fun _ => classifyOntologyFastWithModelRuntime LS declsS w none gS?
              (strategy := strategy) (outputClasses? := some namedClasses))
            (fun h => [("summary_inds", .nat part.summaryInds.length),
                       ("consistent", .bool (h.map (·.consistent) |>.getD false))]) with
        | none => none
        | some hierS =>
          if !hierS.consistent then
            match Observability.timed "abox_abs.refine"
                (fun _ => ABoxAbstraction.refineSummary o rules part)
                (fun r => [("refined", .bool (match r with | .refined _ => true | _ => false))]) with
            | .refined part' =>
              solveRuleSummary o decls rules boundedOnly needExact enforceRatio namedClasses w strategy n part'
            | .genuineInconsistent | .exhausted => none
          else
            match Observability.timed "abox_abs.summary_realize"
                (fun _ => realizeFromHierarchyWithModelRuntime LS declsS hierS w none gS? none)
                (fun r => [("answered", .bool r.isSome)]) with
            | none => none
            | some realS =>
              if realS.consistent then some ⟨part, LS, declsS, gS?, bS, hierS, realS⟩ else none

/-- The exact hierarchy and types of the lowering `L` of `o`, from a summary of `o`: the bounds
    come from the summary and from the TBox, and every pair between them is decided on `L`. -/
def ruleSandwich (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) (L : Ontology)
    (guard? : Option IRI) (boundedOnly bounded : Bool) (w : Nat) (strategy : Strategy)
    (minInds : Nat := 64) (maxRounds : Nat := 6) :
    Option (RuleSummary × ClassHierarchy × RealizationResult × ModuleExtraction.LocalityIndex ×
      Option ABoxEgoIndex) :=
  let part0 := Observability.timed "abox_abs.build"
    (fun _ => ABoxAbstraction.buildInitialSummary o decls rules)
    (fun p => [("named_inds", .nat p.namedInds.length), ("summary_inds", .nat p.summaryInds.length)])
  if part0.namedInds.length < minInds || part0.summaryInds.length * 2 > part0.namedInds.length then none
  else
    let part := Observability.timed "abox_abs.pre_refine_rl"
      (fun _ => ABoxAbstraction.preRefineRL o rules maxRounds part0)
      (fun p => [("summary_inds", .nat p.summaryInds.length)])
    let namedClasses := collectOutputClasses L decls guard?
    (solveRuleSummary o decls rules boundedOnly (loweringExact o rules guard? bounded) (minInds > 0)
      namedClasses w strategy maxRounds part).bind fun s =>
    (Observability.timed "abox_abs.tbox_classify"
      (fun _ => classifyOntologyFastWithModelRuntime (ABoxAbstraction.tboxOf o) decls w none guard?
        (strategy := strategy) (outputClasses? := some namedClasses))
      (fun r => [("answered", .bool r.isSome)])).bind fun tboxHier =>
    let idx := ModuleExtraction.LocalityIndex.build L
    (ABoxAbstraction.classifyFromSummary L namedClasses s.hier tboxHier idx w).bind fun hier =>
    let realSClasses : Std.HashSet IRI :=
      (collectOutputClasses s.ont s.decls s.guard?).foldl (fun s c => s.insert c) {}
    let egoIdx? : Option ABoxEgoIndex :=
      if (Classification.collectNamedIndividuals L decls).length ≥ 32 then some (ABoxEgoIndex.build L)
      else none
    (ABoxAbstraction.realizeFromSummary L decls s.part hier s.real realSClasses w guard? (some idx)
      egoIdx?).map fun real => (s, hier, real, idx, egoIdx?)

/-- `r` is the exact realization over the classes `NC` and individuals `inds`, for a theory that is
    satisfiable when `Sat` and whose types and subsumptions are `Inst` and `Sub`: a correct verdict,
    all types, and as direct types those with no strictly more specific type. -/
def RealizeExact (Sat : Prop) (Inst Sub : IRI → IRI → Prop) (NC inds : List IRI)
    (r : RealizationResult) : Prop :=
  (r.consistent = false → ¬ Sat) ∧
  (r.consistent = true → Sat ∧ r.individuals = inds ∧
    (∀ e ∈ r.entries, e.individual ∈ inds ∧
      (∀ c, c ∈ e.allTypes ↔ c ∈ NC ∧ Inst c e.individual) ∧
      (∀ c, c ∈ e.directTypes ↔ c ∈ e.allTypes ∧ ∀ d ∈ e.allTypes, Sub d c → Sub c d)) ∧
    ∀ a ∈ inds, ∃ e ∈ r.entries, e.individual = a)

/-- Realization of a rule-free ontology under the official semantics. -/
abbrev RealizeExactO (o : Ontology) (NC inds : List IRI) (r : RealizationResult) : Prop :=
  RealizeExact (Satisfiable realDatatypeMap o)
    (fun c a => Entails realDatatypeMap o [.classAssertion (.named c) (.named a)])
    (fun a b => Entails realDatatypeMap o [.subClassOf (.named a) (.named b)]) NC inds r

/-! ## 4. Realization -/

/-- Realize the lowering `L` of `o` with its rules: through a summary, or on `L` as a whole. -/
def realizeLowered (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) (L : Ontology)
    (guard? : Option IRI) (boundedOnly bounded : Bool) (w : Nat := 8) (strategy : Strategy := {})
    (minInds : Nat := 64) : Option RealizationResult :=
  let abs? := if rules.isEmpty then
      ABoxAbstraction.realizeWithAbstractionRuntime L decls w guard? strategy minInds
    else (ruleSandwich o decls rules L guard? boundedOnly bounded w strategy minInds).map (·.2.2.1)
  match abs? with
  | some r => some r
  | none => realizeOntologyFastRuntime L decls w guard?

/-- The equality axioms between two named individuals, turned around. -/
def swapSame (xs : List Axiom) : List Axiom :=
  xs.filterMap fun
    | .sameIndividuals [.named a, .named b] => some (.sameIndividuals [.named b, .named a])
    | _ => none

/-- The property and equality axioms of the summary by the runtime passes, for summaries the coupled
    engine declines. They bound the inclusions and equalities (`extraUpper_of_runtime`); property
    assertions can be missing. -/
def summaryExtraRuntime (L : Ontology) (decls : List EntityDecl) (s : RuleSummary)
    (opts : MaterializeOptions) (w : Nat) : Option (Option (List Axiom)) :=
  if !(opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions ||
      opts.includeSameIndividuals || opts.includeDataPropertyAssertions) then some none
  else if !ABoxAbstraction.checkPartitionAndSig L decls s.part s.ont s.decls then none
  else
    let props := if opts.includeSubObjectProperties || opts.includeObjectPropertyAssertions then
      collectNamedObjectProperties s.ont s.decls else []
    (Observability.timed "abox_abs.summary_extra_runtime"
      (fun _ => materializeExtraRuntime s.ont s.decls props s.real.individuals s.hier opts
        (proposeVerifiedModel s.ont) w)
      (fun r => [("answered", .bool r.isSome)])).map fun extra =>
        some (extra ++ swapSame extra ++ s.ont)

/-- Materialize the lowering `L` of `o` through a summary of `o`. The property and equality axioms
    are bounded by the coupled engine's answer on the summary, which covers property assertions
    too, or else by the runtime passes. -/
def materializeRuleSummary (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (L : Ontology) (guard? : Option IRI) (boundedOnly bounded : Bool)
    (opts : MaterializeOptions) (w : Nat := 8) (strategy : Strategy := {}) (minInds : Nat := 64) :
    Option MaterializeResult :=
  (ruleSandwich o decls rules L guard? boundedOnly bounded w strategy minInds).bind
    fun (s, hier, real, idx, ego?) =>
  let finish := fun (axs? : Option (Option (List Axiom))) (flag : Bool) => axs?.bind fun axs =>
    ABoxAbstraction.materializeFromSummary L decls s.part hier real axs opts w (some idx) ego? flag
  match finish (ABoxAbstraction.summaryExtraForAbs L decls s.part s.ont s.decls opts w strategy)
      true with
  | some r => some r
  | none => finish (summaryExtraRuntime L decls s opts w) false

end Sabrina.OWL2.Materialize
