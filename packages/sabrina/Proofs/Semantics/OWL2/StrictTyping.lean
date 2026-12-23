import Sabrina.Semantics.OWL2.StrictTyping
import Proofs.Semantics.OWL2.WellFormed
import Proofs.Semantics.Rules.SWRLBuiltins

/-! Proofs about `Sabrina.Semantics.OWL2.StrictTyping`. -/

namespace Sabrina.OWL2.StrictTyping

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.WellFormed

theorem listsDisjointFast_eq (xs ys : List IRI) :
    listsDisjointFast xs ys = listsDisjoint xs ys := by
  unfold listsDisjointFast listsDisjoint
  cases ys with
  | nil => simp
  | cons y ys => simp [Std.HashSet.contains_ofList]

theorem checkTyping_iff (decls : List EntityDecl) (annots : List AnnotationAxiom) (ont : Ontology) :
    checkTyping decls annots ont = true ↔ TypingValid decls annots ont := by
  unfold checkTyping TypingValid
  simp only [listsDisjointFast_eq, Std.HashSet.contains_ofList, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, and_assoc]

theorem ite_not_isNone (b : Bool) (msg : String) (k : Option String) :
    (if !b then some msg else k).isNone = (b && k.isNone) := by
  cases b <;> rfl

theorem diagnoseTyping_isNone_iff (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (ont : Ontology) :
    (diagnoseTyping decls annots ont).isNone = true ↔ TypingValid decls annots ont := by
  rw [← checkTyping_iff]
  unfold diagnoseTyping checkTyping
  simp only [ite_not_isNone, Option.isNone_none, Bool.and_true, Bool.and_assoc]

end Sabrina.OWL2.StrictTyping
