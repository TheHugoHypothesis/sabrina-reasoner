import Sabrina.Services.Explain.Justification
import Sabrina.Procedures.Classification.FastConsistencySound

/-! # The runtime explainers on real-free inputs

`explainInconsistencyRuntime` and `explainEntailmentRuntime` call `fastConsistencyCheck` on
sub-ontologies of the input, with the negation branches of the query added for entailments.
`Ontology.realFree` is a per-axiom condition, so it holds on every such sub-ontology when it
holds on the input, and negating a real-free query keeps it (`negateQueryBranches_realFree`).
There `fastConsistencyCheck_sound` applies, and the generic `_on` theorems give the explanations
under the official semantics, `realDatatypeMap`. -/

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Materialize
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery (negateQueryBranches_realFree)

theorem realFree_of_subset {o x : Ontology} (ho : o.realFree = true) (hx : ∀ a ∈ x, a ∈ o) :
    x.realFree = true :=
  List.all_eq_true.mpr fun a ha => List.all_eq_true.mp ho a (hx a ha)

theorem realFreeUnfolded_of_realFree {o : Ontology} (ho : o.realFree = true) :
    o.realFreeUnfolded = true := by
  simp [Ontology.realFreeUnfolded, ho]

/-- `fastConsistencyCheck` is exact on every sub-ontology of a real-free ontology. -/
theorem fastConsistencyCheck_sound_sub {o x : Ontology} (ho : o.realFree = true)
    (hx : ∀ a ∈ x, a ∈ o) {b : Bool} (h : fastConsistencyCheck x = some b) :
    b = true ↔ Satisfiable realDatatypeMap x :=
  fastConsistencyCheck_sound (realFreeUnfolded_of_realFree (realFree_of_subset ho hx)) h

/-- The entailment check `decidesAxiomEntails fastConsistencyCheck` is exact on every
    sub-ontology of a real-free ontology, for a real-free query. -/
theorem decidesAxiomEntails_fast_sub {o x : Ontology} {q : Axiom} (ho : o.realFree = true)
    (hq : q.realFree = true) (hx : ∀ a ∈ x, a ∈ o) {b : Bool}
    (h : decidesAxiomEntails fastConsistencyCheck x q = some b) :
    b = true ↔ Entails realDatatypeMap x [q] :=
  decidesAxiomEntails_iff_on (fun hbs br hbr _ hs =>
    fastConsistencyCheck_sound (realFreeUnfolded_of_realFree (by
      simp only [Ontology.realFree, List.all_append, Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr (negateQueryBranches_realFree hq hbs br hbr),
        realFree_of_subset ho hx⟩)) hs) h

/-- **Inconsistency explanations at runtime**: on a real-free ontology, the verdict and every
    justification are exact under the official semantics. -/
theorem explainInconsistencyRuntime_sound {o : Ontology} (ho : o.realFree = true)
    {maxJusts numWorkers : Nat} {res : UnsatExplanation}
    (h : explainInconsistencyRuntime o maxJusts numWorkers = some res) :
    (res.inconsistent = false → Satisfiable realDatatypeMap o) ∧
    (res.inconsistent = true →
      ¬ Satisfiable realDatatypeMap o ∧
      ∀ J ∈ res.justifications, IsMinimalUnsatJustification realDatatypeMap o J) := by
  unfold explainInconsistencyRuntime at h
  split at h
  · obtain ⟨h1, h2⟩ := findOneUnsatJustificationWith_sound_on
      (fun hx hb => fastConsistencyCheck_sound_sub ho hx hb) h
    exact ⟨h1, fun hi => ⟨(h2 hi).1, (h2 hi).2.2⟩⟩
  · exact findAllUnsatJustificationsParWith_sound_on
      (fun hx hb => fastConsistencyCheck_sound_sub ho hx hb) h

/-- **Entailment explanations at runtime**: on a real-free ontology and query, the verdict and
    every justification are exact under the official semantics. -/
theorem explainEntailmentRuntime_sound {o : Ontology} {qAx : Axiom} (ho : o.realFree = true)
    (hq : qAx.realFree = true) {maxJusts numWorkers : Nat} {res : EntailmentExplanation}
    (h : explainEntailmentRuntime o qAx maxJusts numWorkers = some res) :
    (res.entailed = false → ¬ Entails realDatatypeMap o [qAx]) ∧
    (res.entailed = true →
      Entails realDatatypeMap o [qAx] ∧
      ∀ J ∈ res.justifications, IsMinimalJustification realDatatypeMap o qAx J) := by
  unfold explainEntailmentRuntime at h
  split at h
  · obtain ⟨h1, h2⟩ := findOneJustificationWith_sound_on
      (fun hx hb => decidesAxiomEntails_fast_sub ho hq hx hb) h
    exact ⟨h1, fun hi => ⟨(h2 hi).1, (h2 hi).2.2⟩⟩
  · exact findAllJustificationsParWith_sound_on
      (fun hx hb => decidesAxiomEntails_fast_sub ho hq hx hb) h

#print axioms explainInconsistencyRuntime_sound
#print axioms explainEntailmentRuntime_sound

end Sabrina.OWL2.Justification
