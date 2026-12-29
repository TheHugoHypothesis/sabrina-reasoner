import Sabrina.CLI.Routes
import Sabrina.CLI.Response
import Sabrina.CLI.Reading
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.RDF.StreamingXML
import Proofs.CLI.Routes
import Proofs.Services.Explain.Justification

/-!
# Decisions shared by the one-shot commands and the session

Which routes run for a document with rules, and when their answer must give way to `UNKNOWN`.

Grounding a rule replaces its data variables by the literals the document mentions. A rule that
reads a data value nobody asserted then loses instances, so the grounded document is weaker than
the real one: what it entails (or refutes) holds, but what it does not entail proves nothing.
Where the grounding is inexact and the exact search is undecided, such a negative answer is
reported as `UNKNOWN`.
-/

namespace Sabrina.CLI

open Lean Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax (ResolvedOFNClosure renderAxiom renderSWRLRule)
open Sabrina.ALC (InclusionVerdict)

/-- A rule reads data values that need not be asserted. -/
def readsUnasserted (c : ResolvedOFNClosure) : Bool :=
  !(c.rules.isEmpty || SWRL.concreteGroundingExact c.ontology c.rules ||
    c.rules.any SWRL.SWRLRule.hasTemporalBuiltin)

/-- Negative answers over the grounding prove nothing. Temporal built-ins have no official
    semantics and the other profiles define their own reading of the rules, so their answers stand
    (unverified). -/
def inexactGrounding (c : ResolvedOFNClosure) (prof : SWRLProfile) : Bool :=
  prof == .dlSafe && readsUnasserted c

/-- The search over unasserted data values applies (`SWRL.decideOpenRules?`). -/
def openEligible (c : ResolvedOFNClosure) (prof : SWRLProfile) : Bool :=
  prof != .boundedSuccessor && readsUnasserted c &&
    (openProvable c || SWRL.rulesRealSafeBuiltins c.rules)

/-- Consistency by that search, where it applies. -/
def consUnasserted (c : ResolvedOFNClosure) (prof : SWRLProfile) : Option (ConsAnswer c) :=
  if openEligible c prof then
    Observability.timed "consistency.swrl_data_cegar" (fun _ => consOpen c)
      (fun r => [("decided", .bool r.isSome)])
  else none

/-- The services over unasserted data values apply (`OpenServices`). -/
def openServicesApply (c : ResolvedOFNClosure) (prof : SWRLProfile) : Bool :=
  openEligible c prof && openProvable c

def unprovedReason : String :=
  "a rule reads data values that are not asserted: its grounding is not exact, and the exact search did not decide this answer"

/-- An answer with the engine that gave it, or the reason there is none. -/
inductive Outcome (A : Type) where
  | answered (a : A) (engine : String)
  | unknown (reason : String := unprovedReason)
  | unsupported (reason : String)

/-- A consistent verdict over an inexact grounding is not an answer. -/
def settleConsistency {c : ResolvedOFNClosure} (prof : SWRLProfile) (a : ConsAnswer c)
    (engine : String) : Outcome (ConsAnswer c) :=
  if a.1 && !a.2.verified && inexactGrounding c prof then .unknown else .answered a engine

/-- Over an inexact grounding `SENTENCE_INDEPENDENT` is not an answer, and `REFUTED` is one only
    when the document is known to be consistent. -/
def settleQuery {c : ResolvedOFNClosure} {q : Axiom} (prof : SWRLProfile) (consistent : Bool)
    (a : QueryAnswer c q) (engine : String) : Outcome (QueryAnswer c q) :=
  if !a.2.verified && (a.1 == .independent || (a.1 == .refuted && !consistent)) &&
      inexactGrounding c prof then .unknown
  else .answered a engine

/-- Consistency of a document with rules, by the first route that proves its answer. The
    classification grounds the rules at once; the lazy search adds the instances a model violates
    one by one, which is slow when there is no model. -/
def decideRuled (w : Nat) (strategy : Strategy) (prof : SWRLProfile) (c : ResolvedOFNClosure) :
    Except String (ConsAnswer c × String) :=
  match consUnasserted c prof with
  | some a => .ok (a, "swrl-data-cegar")
  | none =>
    let r := consRules c w strategy prof
    let proved := match r with
      | .ok (a, _) => a.2.verified
      | .error _ => false
    if proved || prof == .boundedSuccessor then r else match consFast c with
      | .ok (some (a, _)) => .ok (a, "swrl-dl-safe-reduction")
      | _ => r

/-- A query on a document with rules by consistency checks alone. -/
def queryByRules (c : ResolvedOFNClosure) (q : Axiom) (w : Nat) (strategy : Strategy)
    (prof : SWRLProfile) (consistent : Bool) :
    Outcome (QueryAnswer c q) :=
  match (queryAnonymous c q (decideRuled w strategy prof)).getD
    (queryRules c q w strategy prof) with
  | .ok (a, engine) => settleQuery prof consistent a engine
  | .error err => .unsupported err

/-- Classification of a document with rules. -/
def classifyRuled (c : ResolvedOFNClosure) (hr : c.rules ≠ []) (w : Nat) (profilePairs : Bool)
    (strategy : Strategy) (prof : SWRLProfile) : Outcome (ClassesAnswer c) :=
  let open? := if !openServicesApply c prof then none else
    Observability.timed "classify.open_data" (fun _ => classesOpen c hr w strategy)
      (fun r => [("answered", .bool r.isSome)])
  match open? with
  | some a => .answered a "open-data-search"
  | none => match classesRules c hr w profilePairs strategy prof with
    | .error err => .unsupported err
    | .ok (a, engine) =>
      if !a.1.hier.consistent || a.2.verified then .answered a engine
      else match consUnasserted c prof with
        | some ⟨false, p⟩ => .answered (classesInconsistent c w p) "swrl-data-cegar"
        | _ => if inexactGrounding c prof then .unknown else .answered a engine

/-- Realization. The flag says that the bounded-successor reduction was used. -/
def realizeDoc (c : ResolvedOFNClosure) (w : Nat) (strategy : Strategy) (prof : SWRLProfile) :
    Outcome (RealizeAnswer c × Bool) :=
  match if c.rules.isEmpty then none else SWRL.diagnoseDLSafeRules c.rules with
  | some err => .unsupported err
  | none =>
  match if c.rules.isEmpty then none else baseInconsistent c with
  | some p => .answered (realizeInconsistent c p, false) "base-saturation"
  | none =>
  let open? := if !openServicesApply c prof then none else
    Observability.timed "realize.open_data" (fun _ => realizeOpen c w strategy)
      (fun r => [("answered", .bool r.isSome)])
  match open? with
  | some a => .answered (a, false) "open-data-search"
  | none =>
  match lower c (prof == .boundedSuccessor) with
  | .error err => .unsupported err
  | .ok L => match realizeLowered L w strategy with
    | none => .unsupported "ontology outside exact realization fragment"
    | some a =>
      if !a.1.consistent || a.2.verified then .answered (a, L.bounded) "realization"
      else match consUnasserted c prof with
        | some ⟨false, p⟩ => .answered (realizeInconsistent c p, false) "swrl-data-cegar"
        | _ => if inexactGrounding c prof then .unknown else .answered (a, L.bounded) "realization"

/-! ## Justifications -/

def renderJustificationWithRules (prov : List (Axiom × SWRL.SWRLRule))
    (guardCls? : Option IRI) (J : Ontology) (orig : Originals := {}) : List String :=
  (J.filterMap fun ax =>
    if let some g := guardCls? then
      if SWRL.axiomHasClass g ax then
        (prov.lookup ax).map (fun r => renderSWRLRule (orig.ruleOf r))
      else
        some (match prov.lookup ax with
          | some r => renderSWRLRule (orig.ruleOf r)
          | none => renderAxiom (orig.axiomOf ax))
    else
      some (match prov.lookup ax with
        | some r => renderSWRLRule (orig.ruleOf r)
        | none => renderAxiom (orig.axiomOf ax))).eraseDups

/-- Justifications made of source axioms and rules. -/
def encodeSourceJustifications (justs : List (List Justification.Source))
    (orig : Originals := {}) : Json :=
  toJson (justs.map fun J => toJson (J.map fun
    | .ax a => renderAxiom (orig.axiomOf a)
    | .rule r => renderSWRLRule (orig.ruleOf r)))

/-- One justification over the original axioms and rules: start from `seed` (or everything when
    the seed does not suffice) and delete each element whose removal keeps `holds`. Every
    `holds` call is a complete rule-aware decision, so the result is a minimal subset among
    those the SWRL profile admits: a subset the profile rejects keeps the element. -/
def shrinkJustification (closure : ResolvedOFNClosure) (seed : List Axiom)
    (holds : ResolvedOFNClosure → Except String Bool) :
    Except String (List Axiom × List SWRL.SWRLRule) := do
  let holdsOrKeep := fun c => match holds c with | .ok b => b | .error _ => false
  -- The full closure must hold; it is the one the verdict was decided on.
  unless ← holds closure do throw "justification search: the full closure does not hold"
  let mut axs := if holdsOrKeep { closure with ontology := seed } then seed else closure.ontology
  let mut rs := closure.rules
  for a in axs do
    let rest := axs.erase a
    if holdsOrKeep { closure with ontology := rest, rules := rs } then axs := rest
  for r in rs do
    let rest := rs.erase r
    if holdsOrKeep { closure with ontology := axs, rules := rest } then rs := rest
  return (axs, rs)

/-- An explanation as it is printed. `verified` answers list `minimal`; the others list what was
    found over the lowered rules, which need not be minimal in source rules. -/
structure Shown (A : Type) where
  answer : A
  count : Nat
  justifications : Json
  complete : Bool
  bounded : Bool := false

private def shownSources {A : Type} (orig : Originals) (a : A)
    (r : Justification.Explained Justification.Source) : Shown A :=
  ⟨a, r.minimal.length, encodeSourceJustifications r.minimal orig,
            r.complete, false⟩

private def shrunk (orig : Originals) (c : ResolvedOFNClosure) (justs : List Ontology)
    (holds : ResolvedOFNClosure → Except String Bool) : Except String Json :=
  let seed := (justs.head?.getD []).filter fun ax => c.ontology.contains ax
  (shrinkJustification c seed holds).map fun (axs, rs) =>
    toJson [toJson (axs.map (fun a => renderAxiom (orig.axiomOf a)) ++
      rs.map (fun r => renderSWRLRule (orig.ruleOf r)))]

private def loweredJustifications (orig : Originals) (prov : List (Axiom × SWRL.SWRLRule))
    (guard? : Option IRI) (justs : List Ontology) : Json :=
  toJson (justs.map fun J => toJson (renderJustificationWithRules prov guard? J orig))

/-- Why the document is inconsistent. With rules the search runs over the axioms and the source
    rules; where it is undecided, over the lowered rule instances, unverified. -/
def explainInconsistencyDoc (c : ResolvedOFNClosure) (limit : Option Nat) (w : Nat)
    (strategy : Strategy) (prof : SWRLProfile) (orig : Originals := {}) :
    Outcome (Shown (InconsistencyExplained c)) :=
  if hr : c.rules.isEmpty = true then
    match explainInconsistencyFree c (isEmpty_nil hr) limit w with
    | some a => .answered (shownSources orig a a.1) "axioms"
    | none => .unsupported "ontology outside exact justification fragment"
  else
  match Materialize.lowerForServices c.ontology c.declarations c.rules (prof == .boundedSuccessor) with
  | .error err => .unsupported err
  | .ok (ont, prov, guard?, bounded) =>
  match explainInconsistencyRules c limit w with
  | some a => .answered (shownSources orig a a.1) "source-rules"
  | none =>
  let unproved : Bool → InconsistencyExplained c := fun b => ⟨⟨b, [], !b⟩, .no⟩
  match Justification.explainInconsistencyRuntime ont limit with
  | none => .unsupported "ontology outside exact justification fragment"
  | some res =>
    if res.holds then
      let justs := if !bounded then
          .ok (res.minimal.length, loweredJustifications orig prov guard? res.minimal)
        else (shrunk orig c res.minimal fun c' => (SWRL.classifyWithRules c'.ontology c'.declarations
          c'.rules w false strategy prof (some [])).map fun (h, _) => !h.consistent).map (1, ·)
      match justs with
      | .ok (n, j) => .answered ⟨unproved true, n, j,
            false, bounded⟩ "lowered-rules"
      | .error err => .unsupported err
    else match consUnasserted c prof with
      | some ⟨true, p⟩ => .answered (shownSources orig ⟨⟨false, [], true⟩, p.imp fun h =>
          explain_consistent (h.mp rfl)⟩ ⟨false, [], true⟩) "swrl-data-cegar"
      | some ⟨false, _⟩ =>
        -- The lowering found no inconsistency, but the exact check does: shrink against it.
        match shrunk orig c [c.ontology] fun c' =>
            match SWRL.decideOpenRules? c'.ontology (ruleInds c') c'.rules with
            | .ok (r, _) => .ok (r == some false)
            | .error e => .error e with
        | .ok j => .answered ⟨unproved true, 1, j,
            false, false⟩ "swrl-data-cegar"
        | .error err => .unsupported err
      | none => if inexactGrounding c prof then .unknown else
          .answered ⟨unproved false, 0, toJson ([] : List Json),
            true, bounded⟩ "lowered-rules"

/-- Why the document entails `q`. -/
def explainEntailmentDoc (c : ResolvedOFNClosure) (q : Axiom) (limit : Option Nat) (w : Nat)
    (strategy : Strategy) (prof : SWRLProfile) (orig : Originals := {}) :
    Outcome (Shown (EntailmentExplained c q)) :=
  if hr : c.rules.isEmpty = true then
    match explainEntailmentFree c (isEmpty_nil hr) q limit w with
    | some a => .answered (shownSources orig a a.1) "axioms"
    | none => .unsupported "query/ontology outside exact justification fragment"
  else
  match Materialize.lowerForServices c.ontology c.declarations c.rules (prof == .boundedSuccessor)
      (SWRL.axiomNamedInds q) (StrictTyping.axiomClasses q) with
  | .error err => .unsupported err
  | .ok (ont, prov, guard?, bounded) =>
  match explainEntailmentRules c q limit w with
  | some a => .answered (shownSources orig a a.1) "source-rules"
  | none =>
  match Justification.explainEntailmentRuntime ont q limit with
  | none => .unsupported "query/ontology outside exact justification fragment"
  | some res =>
    let entailsQ := fun (c' : ResolvedOFNClosure) =>
      (SWRL.entailsWithRulesClassify c'.ontology c'.declarations c'.rules q w strategy prof).map
        fun (v, _) => v == .entailed
    -- After the bounded reduction, the verdict is the rule-aware one.
    match if bounded then entailsQ c else .ok res.holds with
    | .error err => .unsupported err
    | .ok false => if inexactGrounding c prof then .unknown else
        .answered ⟨⟨⟨false, [], true⟩, .no⟩, 0, toJson ([] : List Json),
            true, bounded⟩ "lowered-rules"
    | .ok true =>
      let justs := if !bounded then
          .ok (res.minimal.length, loweredJustifications orig prov guard? res.minimal)
        else (shrunk orig c res.minimal entailsQ).map (1, ·)
      match justs with
      | .ok (n, j) => .answered ⟨⟨⟨true, [], false⟩, .no⟩, n, j,
            false, bounded⟩ "lowered-rules"
      | .error err => .unsupported err

/-- A parsed closure together with an optional proof that it is the exact self-contained reading of
    `docText` under the independent W3C Functional-Style Syntax specification `Reads`. -/
structure ParsedClosure (docText : String) where
  closure : ResolvedOFNClosure
  textProof : Proved (ReadsText docText closure)

/-- Parse `docText` (with optional `lib`), returning a `ReadsText` proof whenever `docText` is a
    self-contained `.ofn` document with no `Import(...)` directives (via
    `FunctionalSyntaxFast.parseDocumentWithId_sound`). Never parses any input twice. -/
def parseClosureWithTextProof (docText : String) (lib : List (IRI × String))
    (strictRDF : Bool := true) (keepAnnotations : Bool := strictRDF) (numWorkers : Nat := 4) :
    Except String (ParsedClosure docText) :=
  match RDF.StreamingXML.detectSyntaxFast docText with
  | .fss =>
    match hp : FunctionalSyntaxFast.parseDocumentWithId "doc:0" docText numWorkers with
    | .error err => .error err
    | .ok doc =>
      if himp : doc.imports.isEmpty = true then
        .ok {
          closure := FunctionalSyntax.closureOfParsed doc
          textProof := .yes (readsText_of_parseDocumentWithId docText numWorkers doc hp
            (List.isEmpty_iff.mp himp))
        }
      else
        (RDF.StreamingXML.resolveImportClosureFromFSSRoot doc lib strictRDF keepAnnotations numWorkers).map
          fun c => { closure := c, textProof := .no }
  | .rdfxml | .turtle =>
    (RDF.StreamingXML.resolveImportClosureAutoFast docText lib strictRDF keepAnnotations numWorkers).map
      fun c => { closure := c, textProof := .no }

end Sabrina.CLI
