import Lean.Data.Json
import Sabrina.Calculi.Tableau.SROIQD.Search
import Sabrina.Frontend.IO.FunctionalSyntaxSpec
import Sabrina.Kernel.Data.DataCertificates
import Sabrina.Services.ABox.MaterializeComplete
import Sabrina.Services.ABox.SWRLMaterialize
import Sabrina.Services.Explain.RuleExplain
import Sabrina.Strategy.Pipeline.CompactEL

/-!
# What a verdict claims

`lean_verified: true` and `text_verified: true` are printed only by `verdictFields`, and only
from a `Proved` value: a flag together with a proof, when the flag is set, of what the verdict
says. The verdict string and the proposition both come from one `Claim`, so an answer cannot be
printed under a verdict its proof does not support.

Claims about a document are stated for the ontology and rules the parser returned, under the
official semantics (`realDatatypeMap`, `realBuiltinSem`), with the rules applied to the named
individuals of the document. When the input is a self-contained `.ofn` document (no `Import(...)`,
no rewritten restrictions, no dropped SQWRL queries, no SWRLTab expansion), `Claim.ofText` wraps
the claim so `lean_verified: true` and `text_verified: true` speak about the raw `.ofn` text
itself, linked to the parsed document via `FunctionalSyntaxSpec.Reads` and
`FunctionalSyntaxFast.parseDocumentWithId_sound`.

`scripts/check_trust.py` rejects any other CLI module that writes these three JSON fields.
-/

namespace Sabrina.CLI

open Lean
open Sabrina.OWL2 Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax (ResolvedOFNClosure)
open Sabrina.ALC (InclusionVerdict)

/-! ## Statements about a document -/

/-- The individuals the rules apply to: those of the document and `extra`. -/
def ruleInds (c : ResolvedOFNClosure) (extra : List IRI := []) : List IRI :=
  SWRL.collectNamedIndividuals c.ontology c.rules (SWRL.declaredInds c.declarations ++ extra)

/-- The document with the axioms `add` has a model that satisfies its rules. -/
def SatC (c : ResolvedOFNClosure) (extra : List IRI := []) (add : Ontology := []) : Prop :=
  SWRL.SatisfiableWithRules realDatatypeMap SWRL.realBuiltinSem (ruleInds c extra)
    (add ++ c.ontology) c.rules

/-- `i` is a model of the document and satisfies its rules. -/
def ModelC (c : ResolvedOFNClosure) (extra : List IRI) (i : Interpretation realDatatypeMap) : Prop :=
  SWRL.modelsWithRules SWRL.realBuiltinSem (ruleInds c extra) i c.ontology c.rules

/-- Every model of the document that satisfies its rules satisfies `q`. -/
def EntC (c : ResolvedOFNClosure) (extra : List IRI) (q : Ontology) : Prop :=
  SWRL.EntailsWithRules realDatatypeMap SWRL.realBuiltinSem (ruleInds c extra)
    c.ontology c.rules q

/-- The classes an answer ranges over: those of the ontology, its declarations and its rules. -/
def classifiedClasses (c : ResolvedOFNClosure) : List IRI :=
  if c.rules.isEmpty then Classifiers.collectOutputClasses c.ontology c.declarations none
  else SWRL.ruleOutputClasses c.ontology c.declarations c.rules

/-- The declarations of the document and the names of its rules: the names a materialization ranges
    over, with those of the axioms. -/
def allDecls (c : ResolvedOFNClosure) : List FunctionalSyntax.EntityDecl :=
  c.declarations ++ Materialize.ruleDecls c.rules

/-- What the verdict of a query says. -/
def QuerySpec (c : ResolvedOFNClosure) (q : Axiom) (v : InclusionVerdict) : Prop :=
  SWRL.FastVerdictSpec (ruleInds c (SWRL.axiomNamedInds q)) c.ontology c.rules q v

/-- The verdict on a conclusion ontology. -/
inductive ConclusionVerdict where
  | entailed | refuted | independent | notEntailed | inconsistent

/-- The raw `.ofn` text `text` reads (under the independent W3C Functional-Style Syntax
    specification `FunctionalSyntaxSpec.Reads`) to a self-contained document with no `Import(...)`
    whose axioms, rules and declarations are those of `c`. -/
def ReadsText (text : String) (c : ResolvedOFNClosure) : Prop :=
  ∃ doc, FunctionalSyntaxSpec.Reads "doc:0" text doc ∧ doc.imports = [] ∧
    doc.ontology = c.ontology ∧ doc.rules = c.rules ∧ doc.declarations = c.declarations

/-! ## Claims -/

/-- An answer, as its verdict states it. -/
inductive Claim where
  /-- The document is consistent (`sat`) or inconsistent. -/
  | consistency (c : ResolvedOFNClosure) (sat : Bool)
  | query (c : ResolvedOFNClosure) (q : Axiom) (v : InclusionVerdict)
  /-- `q` is entailed; the consistency of the document was not decided. -/
  | entailment (c : ResolvedOFNClosure) (q : Axiom)
  /-- A conclusion ontology; the rules apply to its individuals too. -/
  | conclusion (c : ResolvedOFNClosure) (q : Ontology) (v : ConclusionVerdict)
  /-- The class hierarchy, everything that is printed for it. -/
  | classification (c : ResolvedOFNClosure) (a : Classification.ClassAnswer)
  /-- The counts of the compact classification of a rule-free document. -/
  | compact (c : ResolvedOFNClosure) (h : ParallelEL.CompactELHierarchy)
  /-- The types of the individuals. -/
  | realization (c : ResolvedOFNClosure) (r : Classification.RealizationResult)
  /-- Inferred axioms. `core`: all sub-classes, types, equal individuals and sub-properties are
      there; `assertions`: all property assertions too. -/
  | materialization (c : ResolvedOFNClosure) (opts : Materialize.MaterializeOptions)
      (axs : List Axiom) (core assertions : Bool)
  /-- Justifications of the inconsistency of a document. -/
  | explainInconsistency (c : ResolvedOFNClosure)
      (r : Justification.Explained Justification.Source)
  /-- Justifications of an entailment. -/
  | explainEntailment (c : ResolvedOFNClosure) (q : Axiom)
      (r : Justification.Explained Justification.Source)
  /-- A document claim tied to the raw `.ofn` text `text` via `FunctionalSyntaxSpec.Reads`. -/
  | ofText (text : String) (cl : Claim)
  /-- Consistency of a problem given in the JSON syntax. -/
  | problem (p : SROIQD.Problem) (sat : Bool)
  | inclusion (p : SROIQD.Problem) (q : SROIQD.Inclusion) (v : InclusionVerdict)
  /-- A certificate for a ground data ontology. -/
  | data (o : Ontology) (cert : DataCertificates.Certificate)

/-- The document closure a claim speaks about, when it is a document claim. -/
def Claim.closure? : Claim → Option ResolvedOFNClosure
  | .consistency c _ | .query c _ _ | .entailment c _ | .conclusion c _ _
  | .classification c _ | .compact c _ | .realization c _ | .materialization c _ _ _ _
  | .explainInconsistency c _ | .explainEntailment c _ _ => some c
  | .ofText _ cl => cl.closure?
  | .problem .. | .inclusion .. | .data .. => none

/-- Whether a claim is wrapped in `ofText`, speaking about the raw input text itself. -/
def Claim.isTextClaim : Claim → Bool
  | .ofText .. => true
  | _ => false

/-- The raw `.ofn` text `text` reads to a self-contained document whose closure is the one `cl`
    is about. -/
def Claim.FromText (text : String) (cl : Claim) : Prop :=
  ∃ c, cl.closure? = some c ∧ ReadsText text c

def satVerdict (sat : Bool) : String := if sat then "SATISFIABLE" else "INCONSISTENT_ONTOLOGY"

def verdictName : InclusionVerdict → String
  | .entailed => "ENTAILED"
  | .refuted => "REFUTED"
  | .independent => "SENTENCE_INDEPENDENT"
  | .inconsistent => "INCONSISTENT_ONTOLOGY"

/-- The verdict string printed for a claim. -/
def Claim.verdict : Claim → String
  | .consistency _ sat | .problem _ sat => satVerdict sat
  | .query _ _ v | .inclusion _ _ v => verdictName v
  | .entailment .. => "ENTAILED"
  | .conclusion _ _ v => match v with
    | .entailed => "ENTAILED"
    | .refuted => "REFUTED"
    | .independent => "SENTENCE_INDEPENDENT"
    | .notEntailed => "NOT_ENTAILED"
    | .inconsistent => "INCONSISTENT_ONTOLOGY"
  | .classification _ a => if a.hier.consistent then "CLASSIFIED" else "INCONSISTENT_ONTOLOGY"
  | .compact _ h => if h.consistent then "CLASSIFIED" else "INCONSISTENT_ONTOLOGY"
  | .realization _ r => if r.consistent then "REALIZED" else "INCONSISTENT_ONTOLOGY"
  | .materialization .. => "MATERIALIZED"
  | .explainInconsistency _ r => if r.holds then "EXPLAINED" else "SATISFIABLE"
  | .explainEntailment _ _ r => if r.holds then "EXPLAINED" else "NOT_ENTAILED"
  | .ofText _ cl => cl.verdict
  | .data _ cert => match cert with
    | .model _ _ => "SATISFIABLE"
    | _ => "INCONSISTENT_ONTOLOGY"

/-- The justifications listed are minimal, distinct and, when `complete`, all there are. -/
def JustSpec (c : ResolvedOFNClosure) (P : List Justification.Source → Prop)
    (r : Justification.Explained Justification.Source) : Prop :=
  (∀ J ∈ r.minimal, Justification.MinimalSet P (Justification.sourcesOf c.ontology c.rules) J) ∧
  r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
  (r.complete = true → ∀ J,
    Justification.MinimalSet P (Justification.sourcesOf c.ontology c.rules) J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J)

/-- What a claim says. -/
def Claim.Holds : Claim → Prop
  | .consistency c sat => sat = true ↔ SatC c
  | .query c q v => QuerySpec c q v
  | .entailment c q => EntC c (SWRL.axiomNamedInds q) [q]
  | .conclusion c q v =>
    let N := q.flatMap SWRL.axiomNamedInds
    match v with
    | .entailed => SatC c N ∧ EntC c N q
    | .refuted => SatC c N ∧ ¬ ∃ i, ModelC c N i ∧ models i q
    | .independent => (∃ i, ModelC c N i ∧ models i q) ∧ ¬ EntC c N q
    | .notEntailed => ¬ EntC c N q
    | .inconsistent => ¬ SatC c N
  | .classification c a =>
    Classification.AnswerCorrect (SatC c) (classifiedClasses c)
      (fun a => EntC c [] [.subClassOf (.named a) (.named nothing)])
      (fun a b => EntC c [] [.subClassOf (.named a) (.named b)]) a
  | .compact c h => c.rules = [] ∧
      Classifiers.CompactAnswer realDatatypeMap c.ontology c.declarations h
  | .realization c r => ∃ NC inds : List IRI,
    (∀ x ∈ classifiedClasses c, x ∈ NC) ∧ (∀ a ∈ ruleInds c, a ∈ inds) ∧ Materialize.RealizeExact (SatC c)
      (fun x a => EntC c [] [.classAssertion (.named x) (.named a)])
      (fun a b => EntC c [] [.subClassOf (.named a) (.named b)]) NC inds r
  | .materialization c opts axs core assertions =>
    SatC c ∧ (∀ ax ∈ axs, EntC c [] [ax]) ∧
      (core = true → Materialize.SWRLCoreComplete (ruleInds c) opts c.ontology (allDecls c)
        c.rules axs) ∧
      (assertions = true → Materialize.SWRLAssertionsComplete (ruleInds c) opts c.ontology
        (allDecls c) c.rules axs)
  | .explainInconsistency c r => (r.holds = true ↔ ¬ SatC c) ∧
      JustSpec c (Justification.InconsistentR (ruleInds c)) r
  | .explainEntailment c q r =>
    let N := SWRL.axiomNamedInds q
    (r.holds = true ↔ EntC c N [q]) ∧ JustSpec c (Justification.EntailsR (ruleInds c N) q) r
  | .ofText text cl => cl.FromText text ∧ cl.Holds
  | .problem p sat => sat = true ↔ Satisfiable datatypeMap p.toOntology
  | .inclusion p q v => SROIQD.verdictClaim p q v
  | .data o cert => DataCertificates.Claim o cert

/-! ## Answers with proofs -/

/-- A flag that is set only together with a proof of `P`. -/
structure Proved (P : Prop) where
  verified : Bool
  proof : verified = true → P

namespace Proved

/-- An answer without a proof. -/
def no {P : Prop} : Proved P := ⟨false, fun h => nomatch h⟩

def yes {P : Prop} (h : P) : Proved P := ⟨true, fun _ => h⟩

/-- Proved when the check `b` passes. -/
def when {P : Prop} (b : Bool) (h : b = true → P) : Proved P := ⟨b, h⟩

def imp {P Q : Prop} (p : Proved P) (h : P → Q) : Proved Q := ⟨p.verified, fun hv => h (p.proof hv)⟩

def and {P Q : Prop} (p : Proved P) (q : Proved Q) : Proved (P ∧ Q) :=
  ⟨p.verified && q.verified, fun h =>
    have h := Bool.and_eq_true_iff.mp h
    ⟨p.proof h.1, q.proof h.2⟩⟩

end Proved

/-- A field that withdraws verification, for instance when part of the document was not read. -/
def withdrawn : String × Json := ("lean_verified", toJson false)

/-- A field that withdraws text-level verification. -/
def textWithdrawn : String × Json := ("text_verified", toJson false)

/-- `lean_verified` as an answer prints it. -/
def verifiedField {cl : Claim} (p : Proved cl.Holds) : String × Json :=
  ("lean_verified", toJson p.verified)

/-- The verdict of a claim and whether it is proved. Document claims also carry `text_verified`,
    which is `true` only when the claim is `Claim.ofText` and proved. -/
def verdictFields (cl : Claim) (p : Proved cl.Holds) : List (String × Json) :=
  [("verdict", toJson cl.verdict), verifiedField p] ++
    if cl.closure?.isSome then [("text_verified", toJson (cl.isTextClaim && p.verified))] else []

/-- The fields of a response that answers nothing: `UNKNOWN`, `UNSUPPORTED` and the like. -/
def declinedFields (reason : String) : List (String × Json) :=
  [("verdict", toJson reason), withdrawn]

/-- `fields` can withdraw verification but not grant it. -/
def onlyWithdraw (fields : List (String × Json)) : List (String × Json) :=
  fields.filter fun (k, v) =>
    k != "verdict" && (k != "lean_verified" || v == toJson false) &&
      (k != "text_verified" || v == toJson false)

end Sabrina.CLI
