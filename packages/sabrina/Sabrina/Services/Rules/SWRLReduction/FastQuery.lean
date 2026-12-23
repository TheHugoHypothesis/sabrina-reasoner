import Sabrina.Services.Rules.SWRLReduction.OpenDecide
import Sabrina.Semantics.Rules.QueryEntailment
import Sabrina.Logics.ALC.Query
import Sabrina.Observability.Trace

/-!
# Entailment queries through the fast SWRL check

`entailsFast?` decides an entailment query against an ontology with DL-safe rules by the
consistency reduction (`counterexample_satWithRules_iff`), deciding each consistency with
`decideWithSWRLFast?` or with the model the consistency check found (`FastWitness`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.ALC (InclusionVerdict)

/-- Whether the fast check must meet the conditions of its proofs: on an exact grounding, where its
    answers are exact under the official semantics, and on inputs the search over unasserted values
    (`decideOpenRules?`) decides instead. -/
def fastCert (o : Ontology) (rules : List SWRLRule) : Bool :=
  concreteGroundingExact o rules || (o.realFree && rulesRealSafeBuiltins rules)

/-- A consistency check of `extra ++ o` may be answered by `decideWithSWRLFast?`: when `cert`
    holds, `extra ++ o` must meet the fast check's certified condition and mention only
    individuals of `names`. -/
def fastDecideOk (cert : Bool) (o : Ontology) (rules : List SWRLRule) (names : List IRI)
    (extra : List Axiom) : Bool :=
  !cert || (concreteGroundingExact (extra ++ o) rules &&
    extra.all fun a => (axiomNamedInds a).all names.contains)

/-- A consistency check of `extra ++ o` may be answered by the consistency model: when `cert`
    holds, `extra` must leave the concrete grounding's source properties `P`
    alone (no forced value, no value, no inclusion into `P`). -/
def fastModelOk (cert : Bool) (P : List IRI) (extra : List Axiom) : Bool :=
  !cert || extra.all fun a => !axiomDataOpen P a &&
    !(axiomDataValues a).any (fun q => P.contains q.1) &&
    !(axiomDataEdges a).any (fun e => P.contains e.2)

/-- One consistency check of `extra ++ o` by `decideWithSWRLFast?` (`none` when undecided or
    outside `fastDecideOk`). -/
def fastDecideWithWitness (o : Ontology) (rules : List SWRLRule) (_decls names : List IRI)
    (cert : Bool) (extra : List Axiom) : Option Bool × Option FastWitness :=
  if !fastDecideOk cert o rules names extra then (none, none) else
  let o' := extra ++ o
  match decideWithSWRLFastWitness? o' names rules with
  | .ok (r, w?) =>
    let wKeep? := if concreteSourceProps o' rules == concreteSourceProps o rules then w? else none
    (r, wKeep?)
  | .error _ => (none, none)

def fastDecide (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (extra : List Axiom) : Option Bool :=
  (fastDecideWithWitness o rules decls names cert extra).1

/-- One consistency check of `extra ++ o`, first against a pool of earlier consistency models `ws`:
    when any model satisfies `extra` (`FastWitness.satisfies`), or, for one assertion, the model
    with that fact flipped does (`satisfiesPatched`), `extra` is consistent without a search. -/
def fastByModel (cert : Bool) (P : List IRI) (ws : List FastWitness) (extra : List Axiom) :
    Bool :=
  fastModelOk cert P extra && ws.any fun w =>
    w.satisfies extra || match extra with | [ax] => w.satisfiesPatched ax | _ => false

/-- A model is kept only with the consistent answer it proves. -/
def keepModel : Option Bool × Option FastWitness → Option Bool × Option FastWitness
  | (some true, w?) => (some true, w?)
  | (r, _) => (r, none)

def fastSatWithWitness (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (P : List IRI) (ws : List FastWitness) (extra : List Axiom) : Option Bool × Option FastWitness :=
  let byModel := Observability.timed "query.model_check"
    (fun _ => fastByModel cert P ws extra) (fun r => [("satisfied", .bool r)])
  if byModel then (some true, none) else keepModel (fastDecideWithWitness o rules decls names cert extra)

def fastSat (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (P : List IRI) (ws : List FastWitness) (extra : List Axiom) : Option Bool :=
  (fastSatWithWitness o rules decls names cert P ws extra).1

/-- The query after the negation is decided: refuted or independent by the query's consistency,
    also returning any new model discovered. -/
def fastQueryVerdictWithWitness (sat : List Axiom → Option Bool × Option FastWitness) (qAx : Axiom) :
    Option InclusionVerdict × List FastWitness :=
  let (r, w?) := sat [qAx]
  (r.map fun b => if b then .independent else .refuted, w?.toList)

/-- The query after the negation is decided: refuted or independent by the query's consistency. -/
def fastQueryVerdict (sat : List Axiom → Option Bool) (qAx : Axiom) : Option InclusionVerdict :=
  (sat [qAx]).map fun b => if b then .independent else .refuted

/-- The role of the witness assertion for class-level queries. -/
def queryWitnessRole : IRI := "urn:sabrina:query-witness"

/-- The witness role is fresh: neither the ontology, the rules nor the witnessed class mention
    it, and it is neither universal nor empty. -/
def witnessRoleFresh (r : IRI) (o : Ontology) (rules : List SWRLRule) (e : ClassExpr) : Bool :=
  r != topObjectProperty && r != bottomObjectProperty && !o.any (axiomHasObjProp r) &&
    !rules.any (ruleHasObjProp r) && !classExprHasObjProp r e

/-- Entailment, refutation or independence of `qAx` on a consistent ontology. A negation
    `existsWitnessAxiom e` (subclass, equivalence and disjointness queries) uses
    `owl:topObjectProperty`, which the fast check handles poorly. A model of the witness
    assertion on a named individual is also a model of the negation
    (`not_entailsWithRules_of_witnessAssertion`), so it shows non-entailment. When it has no model
    and the witness role is fresh, the negation has none either
    (`entailsWithRules_of_witnessAssertion_unsat`), so the query is entailed; otherwise nothing
    is concluded and the full pipeline decides. Other negations are decided directly. -/
def fastEntailsConsistentPool (o : Ontology) (rules : List SWRLRule) (decls names : List IRI)
    (cert : Bool) (P : List IRI) (ws : List FastWitness) (qAx negAx : Axiom) :
    Option InclusionVerdict × List FastWitness :=
  let satW := fastSatWithWitness o rules decls names cert P ws
  -- A thunk: the negated query is not needed on the witness branch.
  let general := fun (_ : Unit) =>
    let (rNeg, wNeg?) := satW [negAx]
    let ws1 := wNeg?.toList ++ ws
    match rNeg with
    | some false => (some .entailed, wNeg?.toList)
    | some true =>
      let (v?, wQ) := fastQueryVerdictWithWitness (fastSatWithWitness o rules decls names cert P ws1) qAx
      (v?, wNeg?.toList ++ wQ)
    | none => (none, wNeg?.toList)
  match negAx with
  | .subClassOf (.named t) (.objectSome (.named u) e) =>
    if t == thing && u == topObjectProperty then
      if fastByModel cert P ws [negAx] then
        fastQueryVerdictWithWitness satW qAx
      else
        match names.head? with
        | none => (none, [])
        | some a =>
          let wAx := witnessAssertion queryWitnessRole a e
          let rules' := dropInertHeadObjPropRules (wAx :: o) rules
          match fastDecide o rules' decls names cert [wAx] with
          | some true => fastQueryVerdictWithWitness satW qAx
          | some false =>
            -- With a fresh role the witness assertion is equisatisfiable with the negation
            -- (`entailsWithRules_of_witnessAssertion_unsat`).
            (if witnessRoleFresh queryWitnessRole o rules e then some .entailed else none, [])
          | none => (none, [])
    else general ()
  | _ => general ()

def fastEntailsConsistent (o : Ontology) (rules : List SWRLRule) (decls names : List IRI)
    (cert : Bool) (P : List IRI) (ws : List FastWitness) (qAx negAx : Axiom) :
    Option InclusionVerdict :=
  (fastEntailsConsistentPool o rules decls names cert P ws qAx negAx).1

/-- Pool-aware fast entailment: checks a pool of earlier verified `FastWitness`es and returns
    any newly discovered witnesses (for `o` extended by `negAx` or `qAx`) so a session can
    retain and reuse them on subsequent queries. -/
def entailsFastPool? (o : Ontology) (rules : List SWRLRule) (declInds : List IRI) (qAx : Axiom)
    (knownConsistent : Bool := false) (witnesses : List FastWitness := [])
    (lowerBound : Axiom → Bool := fun _ => false) :
    Option InclusionVerdict × List FastWitness :=
  match Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom qAx with
  | none => (none, [])
  | some negAx =>
    let decls := declInds ++ axiomNamedInds qAx
    let names := collectNamedIndividuals o rules decls
    if names.length ≤ 1 then (none, []) else
    let cert := fastCert o rules
    let P := if cert then concreteSourceProps o rules else []
    let start : Except String (Option Bool × List FastWitness) :=
      if knownConsistent then .ok (some true, witnesses.filter (·.namedInds == names))
      else (decideWithSWRLFastWitness? o names rules).map fun (r, w?) => (r, w?.toList)
    match start with
    | .ok (some false, _) => (some .inconsistent, [])
    | .ok (some true, ws) =>
      if lowerBound qAx then (some .entailed, if knownConsistent then [] else ws)
      else
        let (v?, newWs) := fastEntailsConsistentPool o rules decls names cert P ws qAx negAx
        (v?, (if knownConsistent then [] else ws) ++ newWs)
    | _ => (none, [])

def entailsFast? (o : Ontology) (rules : List SWRLRule) (declInds : List IRI) (qAx : Axiom)
    (knownConsistent : Bool := false) (witness? : Option FastWitness := none)
    (lowerBound : Axiom → Bool := fun _ => false) : Option InclusionVerdict :=
  (entailsFastPool? o rules declInds qAx knownConsistent witness?.toList lowerBound).1

/-- Exact rule-aware entailment via pure data-aware CEGAR (`decideOpenRules?`),
    covering open data sources (both small and large ABoxes) without requiring
    `concreteGroundingExact`. Proved exact under `realDatatypeMap`/`realBuiltinSem` by
    `entailsFastDataCegar_sound`. -/
def entailsFastDataCegar? (o : Ontology) (rules : List SWRLRule) (declInds : List IRI)
    (qAx : Axiom) : Option InclusionVerdict :=
  match Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom qAx with
  | none => none
  | some negAx =>
    if openForm o rules && openForm (qAx :: o) rules && !openForm (negAx :: o) rules then none else
    let names := collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)
    match decideOpenRules? o names rules with
    | .ok (some false, _) => some .inconsistent
    | .ok (some true, _) =>
      match decideOpenRules? (negAx :: o) names rules with
      | .ok (some false, _) => some .entailed
      | .ok (some true, _) =>
        match decideOpenRules? (qAx :: o) names rules with
        | .ok (some false, _) => some .refuted
        | .ok (some true, _) => some .independent
        | _ => none
      | _ => none
    | _ => none

section Decide

open Sabrina.OWL2.SROIQD.Termination.ExactQuery

/-- Semantic invariant of a cached `FastWitness` in a session witness pool for `(o, rules)` over
    named individuals `names`: any extension `extra` accepted by `fastModelOk` that is satisfiable
    with `w.ontology` and `w.lazyRules` under `datatypeMap` is satisfiable with `extra ++ o` and
    `rules` under the official real semantics. -/
def WitnessValid (o : Ontology) (rules : List SWRLRule) (names : List IRI) (w : FastWitness) : Prop :=
  w.namedInds = names ∧ ∀ extra : List Axiom,
    fastModelOk true (concreteSourceProps o rules) extra = true →
    SatisfiableWithRules datatypeMap stdBuiltinSem w.namedInds (w.ontology ++ extra) w.lazyRules →
    SatisfiableWithRules realDatatypeMap realBuiltinSem names (extra ++ o) rules

end Decide

section Main

open Sabrina.OWL2.SROIQD.Termination.ExactQuery

/-- What a verdict on query `qAx` states, under the official semantics with named individuals
    `N`: the ontology is inconsistent; consistent and entails the query; consistent and
    inconsistent with the query; or consistent with the query and not entailing it. -/
def FastVerdictSpec (N : List IRI) (o : Ontology) (rules : List SWRLRule) (qAx : Axiom) :
    InclusionVerdict → Prop
  | .inconsistent => ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules
  | .entailed => SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [qAx]
  | .refuted => SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
      ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N (qAx :: o) rules
  | .independent => SatisfiableWithRules realDatatypeMap realBuiltinSem N (qAx :: o) rules ∧
      ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [qAx]

end Main

end Sabrina.OWL2.SWRL
