import Sabrina.OWL2.Tableau.SROIQD.ConceptHash
import Std.Data.HashSet.Lemmas

namespace Sabrina.OWL2.SROIQD

private local instance : Hashable Concept := ⟨hashConcept⟩
private local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

private def eraseConceptDupsLoop : List Concept → Std.HashSet Concept → List Concept → List Concept
  | [], _, kept => kept.reverse
  | c :: rest, seen, kept =>
    if seen.contains c then eraseConceptDupsLoop rest seen kept
    else eraseConceptDupsLoop rest (seen.insert c) (c :: kept)

private theorem eraseConceptDupsLoop_eq (xs kept : List Concept) (seen : Std.HashSet Concept)
    (hseen : ∀ c, seen.contains c = kept.contains c) :
    eraseConceptDupsLoop xs seen kept = List.eraseDupsBy.loop (· == ·) xs kept := by
  induction xs generalizing seen kept with
  | nil => rfl
  | cons c rest ih =>
    simp only [eraseConceptDupsLoop, List.eraseDupsBy.loop, ← List.contains_eq_any_beq, ← hseen c]
    cases hx : seen.contains c with
    | true => exact ih _ _ hseen
    | false =>
      apply ih
      intro d
      simp only [Std.HashSet.contains_insert, List.contains_cons, hseen d]
      rw [Bool.beq_comm (a := c) (b := d)]

/-- Remove duplicate concepts, keeping the first occurrence and the list order. -/
def eraseConceptDups (xs : List Concept) : List Concept := xs.eraseDups

private def eraseConceptDupsIndexed (xs : List Concept) : List Concept :=
  eraseConceptDupsLoop xs {} []

@[csimp] private theorem eraseConceptDups_eq_indexed : eraseConceptDups = eraseConceptDupsIndexed := by
  funext xs
  exact (eraseConceptDupsLoop_eq xs [] {} (by simp)).symm

#print axioms eraseConceptDups_eq_indexed

end Sabrina.OWL2.SROIQD
