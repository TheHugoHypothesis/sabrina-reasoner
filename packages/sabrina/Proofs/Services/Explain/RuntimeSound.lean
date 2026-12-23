import Sabrina.Services.Explain.Justification
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold
import Proofs.Services.Explain.Justification
import Proofs.Procedures.Classification.FastConsistencySound

/-! # The runtime explainers under the official semantics

`explainInconsistencyRuntime` and `explainEntailmentRuntime` call `explainCheck` on
sub-ontologies of the input, with the negation branches of the query added for entailments. It is
`fastConsistencyCheck`, with datatypes that lost their definition decided by `freeSolve`.
`fastConsistencyCheck` is exact under `realDatatypeMap` on every input
(`fastConsistencyCheck_exact`), so the generic `_on` theorems give the explanations under the
official semantics for every ontology and query, with or without `owl:real`. -/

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
    ontology and query. -/
theorem decidesAxiomEntails_fast {x : Ontology} {q : Axiom} {b : Bool}
    (h : decidesAxiomEntails fastConsistencyCheck x q = some b) :
    b = true ↔ Entails realDatatypeMap x [q] :=
  decidesAxiomEntails_iff_on (fun _ _ _ _ hs => fastConsistencyCheck_exact hs) h

/-- The same, in the form the materializer's proofs use. -/
theorem decidesAxiomEntails_fast_sub {o x : Ontology} {q : Axiom} (ho : o.realFree = true)
    (hq : q.realFree = true) (hx : ∀ a ∈ x, a ∈ o) {b : Bool}
    (h : decidesAxiomEntails fastConsistencyCheck x q = some b) :
    b = true ↔ Entails realDatatypeMap x [q] :=
  decidesAxiomEntails_iff_on (fun hbs br hbr _ hs =>
    fastConsistencyCheck_sound (realFreeUnfolded_of_realFree (by
      simp only [Ontology.realFree, List.all_append, Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr (negateQueryBranches_realFree hq hbs br hbr),
        realFree_of_subset ho hx⟩)) hs) h

/-- **The check of the explainers is exact** on every ontology, also where a datatype has no
    definition. -/
theorem explainCheck_exact {o : Ontology} {b : Bool} (h : explainCheck o = some b) :
    b = true ↔ Satisfiable realDatatypeMap o :=
  (freeSolve_exact (N := []) (fun _ _ hs => (fastConsistencyCheck_exact hs).trans
    (SWRL.satisfiableWithRules_nil_iff _ _ _).symm) h).trans (SWRL.satisfiableWithRules_nil_iff _ _ _)

theorem decidesAxiomEntails_explain {x : Ontology} {q : Axiom} {b : Bool}
    (h : decidesAxiomEntails explainCheck x q = some b) :
    b = true ↔ Entails realDatatypeMap x [q] :=
  decidesAxiomEntails_iff_on (fun _ _ _ _ hs => explainCheck_exact hs) h

/-- **Inconsistency explanations at runtime**, on every ontology and under the official semantics:
    the verdict is exact, every listed set is a justification, none is listed twice, an answer with
    `complete = true` lists every justification, and so does every answer without a limit. -/
theorem explainInconsistencyRuntime_correct {o : Ontology} {limit : Option Nat} {numWorkers : Nat}
    {r : Explained Axiom} (h : explainInconsistencyRuntime o limit numWorkers = some r) :
    (r.holds = true ↔ ¬ Satisfiable realDatatypeMap o) ∧
    (∀ J ∈ r.minimal, IsMinimalUnsatJustification realDatatypeMap o J) ∧
    r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
    (r.complete = true → ∀ J, IsMinimalUnsatJustification realDatatypeMap o J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J) ∧
    (limit = none → r.complete = true) :=
  explainInconsistencyWith_correct (fun hb => explainCheck_exact hb) h

/-- **Entailment explanations at runtime**, on every ontology and query and under the official
    semantics: as `explainInconsistencyRuntime_correct`. -/
theorem explainEntailmentRuntime_correct {o : Ontology} {qAx : Axiom} {limit : Option Nat}
    {numWorkers : Nat} {r : Explained Axiom}
    (h : explainEntailmentRuntime o qAx limit numWorkers = some r) :
    (r.holds = true ↔ Entails realDatatypeMap o [qAx]) ∧
    (∀ J ∈ r.minimal, IsMinimalJustification realDatatypeMap o qAx J) ∧
    r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
    (r.complete = true → ∀ J, IsMinimalJustification realDatatypeMap o qAx J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J) ∧
    (limit = none → r.complete = true) :=
  explainEntailmentWith_correct (fun hb => decidesAxiomEntails_explain hb) h

end Sabrina.OWL2.Justification
