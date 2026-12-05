import Sabrina.Semantics.OWL2.StrictTyping
import Sabrina.Procedures.Validation.StrictOWL2DL

/-! # Strict W3C OWL 2 DL validation: entity typing plus global restrictions

    Combines the §5.8.1–§5.8.2 typing check (`Semantics/OWL2/StrictTyping`) with the
    §11.1–§11.2 global restrictions (`StrictOWL2DL`), with equivalence theorems
    (`checkStrictTypedOWL2DL_iff`, `decideStrictTypedOWL2DLReal_iff`). -/

namespace Sabrina.OWL2.StrictTyping

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.StrictOWL2DL

/-! ### Combined Strict W3C OWL 2 DL (Typing + §11.1–§11.2) -/

/-- Full W3C OWL 2 DL conformance predicate combining §5.8.1–§5.8.2 entity typing &
punning with §11.1–§11.2 global axiom-closure restrictions. -/
def StrictTypedOWL2DL (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) : Prop :=
  TypingValid decls annots ont ∧ StrictOWL2DLOntology ont

def checkStrictTypedOWL2DL (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) : Bool :=
  checkTyping decls annots ont && checkStrictOWL2DL ont

theorem checkStrictTypedOWL2DL_iff (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) :
    checkStrictTypedOWL2DL decls annots ont = true ↔ StrictTypedOWL2DL decls annots ont := by
  unfold checkStrictTypedOWL2DL StrictTypedOWL2DL
  rw [Bool.and_eq_true, checkTyping_iff, checkStrictOWL2DL_iff]

def diagnoseStrictTypedOWL2DL (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) : Option String :=
  match diagnoseTyping decls annots ont with
  | some err => some err
  | none => diagnoseStrictOWL2DL ont

private def ruleLiteralTypingAxioms (arg : SWRL.DArg) : List Axiom :=
  match arg with
  | .var _ => []
  | .lit l => [.dataAssertion topDataProperty (.named "") l]

private def ruleAtomTypingAxioms : SWRL.SWRLAtom → List Axiom
  | .classAtom c _ => [.subClassOf c c]
  | .objectPropertyAtom r _ _ => [.subObjectProperty r r]
  | .dataPropertyAtom p _ d => .subDataProperty p p :: ruleLiteralTypingAxioms d
  | .dataRangeAtom d a => .dataPropertyRange topDataProperty d :: ruleLiteralTypingAxioms a
  | .builtinAtom _ args => args.flatMap fun
    | .lit l => if SWRL.isBuiltinTemporalDatatype l.datatype then [] else ruleLiteralTypingAxioms (.lit l)
    | .var _ => []
  | .sameIndividualAtom .. | .differentIndividualsAtom .. => []

/-- Check the kinds and declarations of IRIs used by rules against the full
    import closure. Rule variables are local and named-individual declarations
    are optional under the same typing rules as OWL 2 axioms. -/
def diagnoseRuleTyping (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (o : Ontology) (rules : List SWRL.SWRLRule) : Option String :=
  if rules.isEmpty then none
  else if rules.any (fun r => r.namedIndividuals.any isReservedPrefix) then
    some "SWRL typing violation: named individual uses reserved vocabulary"
  else
    let uses := rules.flatMap fun r => (r.body ++ r.head).flatMap ruleAtomTypingAxioms
    (diagnoseTyping decls annots (o ++ uses)).map fun err => s!"SWRL rule typing: {err}"

def diagnoseStrictTypedOWL2DLWithRules (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (o : Ontology) (rules : List SWRL.SWRLRule) : Option String :=
  diagnoseStrictTypedOWL2DL decls annots o <|> diagnoseRuleTyping decls annots o rules

theorem diagnoseStrictTypedOWL2DL_isNone_iff (decls : List EntityDecl)
    (annots : List AnnotationAxiom) (ont : Ontology) :
    (diagnoseStrictTypedOWL2DL decls annots ont).isNone = true ↔
      StrictTypedOWL2DL decls annots ont := by
  unfold diagnoseStrictTypedOWL2DL StrictTypedOWL2DL
  cases h : diagnoseTyping decls annots ont with
  | some err =>
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff, not_and]
    intro ht
    have hnone := (diagnoseTyping_isNone_iff decls annots ont).mpr ht
    rw [h] at hnone
    cases hnone
  | none =>
    have ht : TypingValid decls annots ont :=
      (diagnoseTyping_isNone_iff decls annots ont).mp (by rw [h]; rfl)
    simp only [diagnoseStrictOWL2DL_isNone_iff]
    exact ⟨fun hs => ⟨ht, hs⟩, fun ⟨_, hs⟩ => hs⟩

/-- Strict typed query validation: checks closure typing + §11.2, and ensures
entities occurring in `qAx` are declared and free of punning conflicts against
the closure declarations. -/
def diagnoseStrictTypedOWL2DLQuery (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) (qAx : Axiom) : Option String :=
  match diagnoseTyping decls annots (qAx :: ont) with
  | some err => some err
  | none => diagnoseStrictOWL2DLQuery ont qAx

/-- Total fuel-free decision procedure for every strictly typed, §11.2-conformant
W3C OWL 2 DL ontology over Dedekind-cut `realDatatypeMap`. -/
def decideStrictTypedOWL2DLReal (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) (h : StrictTypedOWL2DL decls annots ont) : Bool :=
  decideStrictOWL2DLReal ont h.2

theorem decideStrictTypedOWL2DLReal_iff {decls : List EntityDecl}
    {annots : List AnnotationAxiom} {ont : Ontology}
    (h : StrictTypedOWL2DL decls annots ont) :
    decideStrictTypedOWL2DLReal decls annots ont h = true ↔
      Satisfiable realDatatypeMap ont :=
  decideStrictOWL2DLReal_iff h.2

#print axioms checkTyping_iff
#print axioms diagnoseTyping_isNone_iff
#print axioms checkStrictTypedOWL2DL_iff
#print axioms diagnoseStrictTypedOWL2DL_isNone_iff
#print axioms decideStrictTypedOWL2DLReal_iff

end Sabrina.OWL2.StrictTyping
