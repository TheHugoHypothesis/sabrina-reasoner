import Sabrina.Calculi.Tableau.SROIQD.Termination.StringFacets
import Proofs.Calculi.Tableau.SROIQD.Termination.TaggedStringSampling

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.StringFacets`. -/

namespace Sabrina.OWL2.SROIQD.Termination.StringFacets

open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.StringLanguage
open Sabrina.OWL2.SROIQD.Termination.TaggedStringSampling

/-- Small results enumerate the whole language. A full result exhibits
the requested number of distinct witnesses. -/
theorem Query.sample_exact {q : Query} {K : Nat} {xs : List TaggedWord}
    (h : q.sample? K = some xs) :
    xs.Nodup ∧ xs.length ≤ K ∧ (∀ w ∈ xs, q.Holds w) ∧
      (xs.length < K → ∀ w, q.Holds w → w ∈ xs) := by
  obtain ⟨f, _, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hnd, hcap, hsound, hfull⟩ := f.val.sample_exact K
  exact ⟨hnd, hcap, fun w hw => (f.property w).mp (hsound w hw),
    fun hs w hw => hfull hs w ((f.property w).mpr hw)⟩

#print axioms Query.sample_exact

open Sabrina.OWL2 (Facet IRI)

theorem compileLiteralFacet_iff {f : Facet} {out}
    (_h : compileLiteralFacet f = some out) (t : IRI) (text tag : String)
    (ht : checkValue t (.plainLiteral text tag) = true) :
    out.val.Holds (text.toList, tag.toList) ↔ checkLiteralFacet t f text tag = true :=
  out.property t text tag ht

#print axioms compileLiteralFacet_iff

end Sabrina.OWL2.SROIQD.Termination.StringFacets
