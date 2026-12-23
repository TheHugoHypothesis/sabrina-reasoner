import Sabrina.Procedures.Validation.StrictTypedOWL2DL
import Proofs.Semantics.OWL2.StrictTyping
import Proofs.Procedures.Validation.StrictOWL2DL

/-! Proofs about `Sabrina.Procedures.Validation.StrictTypedOWL2DL`. -/

namespace Sabrina.OWL2.StrictTyping

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.StrictOWL2DL

theorem checkStrictTypedOWL2DL_iff (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) :
    checkStrictTypedOWL2DL decls annots ont = true ↔ StrictTypedOWL2DL decls annots ont := by
  unfold checkStrictTypedOWL2DL StrictTypedOWL2DL
  rw [Bool.and_eq_true, checkTyping_iff, checkStrictOWL2DL_iff]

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
