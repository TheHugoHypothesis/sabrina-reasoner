import Sabrina.Calculi.Tableau.SROIQD.Termination.Acyclic
import Proofs.Calculi.Tableau.DecisionProcedure
import Proofs.Calculi.Tableau.SROIQD.Termination.Closure

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.Acyclic`. -/

namespace Sabrina.OWL2.SROIQD.Termination.Acyclic

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.OWL2.DecisionProcedure
open Sabrina.OWL2.Normalize (DatatypeDefs normalizeWithDefs)

theorem problem_ordinary (input : Input) : input.problem.isOrdinary = true := by
  simp only [Problem.isOrdinary, Input.problem, Concept.isOrdinary, List.all_nil,
    Bool.and_eq_true, List.all_eq_true, true_and, and_true]
  refine ⟨?_,?_⟩
  · intro q hq
    exact ⟨core_ordinary (local_core (input.localTBox q hq).1),
      core_ordinary (local_core (input.localTBox q hq).2)⟩
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact core_ordinary (input.coreAnchor a (by simpa using ha))

/-- Every selected leaf stores `⊤` at each of its supported nodes. -/
theorem terminal_top (input : Input) (s : Branch)
    (h : (terminatingRules input).step s = none) :
    ∀ x ∈ s.support, (x,.top) ∈ s.labels := by
  unfold terminatingRules at h
  split at h
  · rename_i row hp
    have he : s = materialize input row := by
      unfold openRules at h
      dsimp only at h
      split at h <;> first | assumption | contradiction
    subst s
    intro x hx
    obtain ⟨r,hr⟩ := table_of_support hx
    exact table_top (pick_mem hp).1 hr
  · contradiction

theorem decide_ontology_iff {o : Ontology} {defs : DatatypeDefs} {input : Input} {s : Branch}
    (hnorm : normalizeWithDefs o = some (defs,input.problem))
    (hinit : initial input.problem = some s) :
    ((∃ openB, decideBranch (terminatingRules input) s = .sat openB) ↔ Satisfiable datatypeMap o) ∧
    ((∃ d, decideBranch (terminatingRules input) s = .unsat d) ↔ ¬ Satisfiable datatypeMap o) :=
  decideBranch_ontology_iff (terminatingRules input) hnorm rfl (problem_ordinary input) hinit

private theorem initial_start (input : Input) : initial input.problem = some (start input) :=
  (Option.some_get (initial_isSome input)).symm

theorem run_ontology_iff {o : Ontology} {defs : DatatypeDefs} {input : Input}
    (hnorm : normalizeWithDefs o = some (defs,input.problem)) :
    ((∃ openB, run input = .sat openB) ↔ Satisfiable datatypeMap o) ∧
    ((∃ d, run input = .unsat d) ↔ ¬ Satisfiable datatypeMap o) :=
  decide_ontology_iff hnorm (initial_start input)

section Regression

private theorem top_conjunction_pick : (pick topConjunction).isSome = true := by decide +kernel

private theorem inverse_contradiction_decides :
    (match run inverseContradiction with | .sat _ => false | .unsat _ => true) = true := by decide +kernel

theorem top_conjunction_satisfiable : Satisfiable datatypeMap topConjunctionOntology := by
  have hp := top_conjunction_pick
  cases h : pick topConjunction with
  | none => simp [h] at hp
  | some row =>
    obtain ⟨hm,hg⟩ := pick_mem h
    apply (Normalize.normalizeWithDefs_sat_iff (o := topConjunctionOntology) (defs := [])
      (p := topConjunction.problem) rfl).mpr
    apply (satisfiable_iff_sat topConjunction.problem rfl).mpr
    exact sroiqd_saturated_sat (problem_ordinary topConjunction)
      (open_clash_free hm) (open_saturated hm hg)

theorem inverse_contradiction_unsatisfiable :
    ¬ Satisfiable datatypeMap inverseContradictionOntology := by
  apply (run_ontology_iff (o := inverseContradictionOntology) (input := inverseContradiction) rfl).2.mp
  have h := inverse_contradiction_decides
  cases e : run inverseContradiction <;> simp_all

end Regression

end Sabrina.OWL2.SROIQD.Termination.Acyclic

namespace Sabrina.OWL2.SROIQD

theorem Problem.boundedDepth_hasRuleSet {p : Problem} (h : p.isBoundedDepth) :
    Nonempty (Sabrina.OWL2.DecisionProcedure.TerminatingRuleSet p) := by
  obtain ⟨input,rfl⟩ := h
  exact ⟨Termination.Acyclic.terminatingRules input⟩

#print axioms Termination.Acyclic.terminatingRules

#print axioms Termination.Acyclic.terminal_top

#print axioms Termination.Acyclic.decide_ontology_iff

#print axioms Termination.Acyclic.run_ontology_iff

#print axioms Termination.Acyclic.top_conjunction_satisfiable

#print axioms Termination.Acyclic.inverse_contradiction_unsatisfiable

#print axioms Problem.boundedDepth_hasRuleSet

end Sabrina.OWL2.SROIQD
