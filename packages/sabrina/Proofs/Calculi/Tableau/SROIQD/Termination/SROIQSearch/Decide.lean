import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Decide
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Decide`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (PathRegex Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

attribute [local instance] instHashableConcept_Decide

attribute [local instance] instLawfulHashableConcept_Decide

attribute [local instance] instHashableGuard_Decide

attribute [local instance] instLawfulHashableGuard_Decide

theorem SROIQFollows.strictStep {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {next s : SROIQState rank p} (h : SROIQFollows hsroiqd next s) :
    SROIQStrictStep rank p s.forest next.forest := by
  cases h with
  | child _ hmem => exact ‹SROIQCheckedStep rank p s›.strict next hmem

theorem decideSROIQDAccessible_sat_iff {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p)) :
    (∃ leaf, decideSROIQDAccessible hsroiqd a = .sat leaf) ↔ p.Sat := by
  cases h : decideSROIQDAccessible hsroiqd a with
  | sat leaf =>
    exact ⟨fun _ => sroiqd_blocked_saturated_sat hsroiqd leaf.clashFree leaf.saturated, fun _ => ⟨leaf, rfl⟩⟩
  | unsat ref =>
    exact ⟨by rintro ⟨_, h⟩; contradiction,
      fun hp => (ref.sound ((SROIQState.initial_sat_iff rank p).mpr hp)).elim⟩

theorem decideSROIQDAccessible_unsat_iff {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p)) :
    (∃ ref, decideSROIQDAccessible hsroiqd a = .unsat ref) ↔ ¬ p.Sat := by
  cases h : decideSROIQDAccessible hsroiqd a with
  | sat leaf =>
    exact ⟨by rintro ⟨_, h⟩; contradiction,
      fun h => (h (sroiqd_blocked_saturated_sat hsroiqd leaf.clashFree leaf.saturated)).elim⟩
  | unsat ref =>
    exact ⟨fun _ hp => ref.sound ((SROIQState.initial_sat_iff rank p).mpr hp), fun _ => ⟨ref, rfl⟩⟩

theorem decideSROIQDAccessible_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p))
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQDAccessible hsroiqd a = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQDAccessible hsroiqd a = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) := by
  have spec := (Normalize.normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)
  exact ⟨(decideSROIQDAccessible_sat_iff a).trans spec.symm,
    (decideSROIQDAccessible_unsat_iff a).trans (not_congr spec.symm)⟩

theorem decideSROIQAccessible_sat_iff {rank : Rank} {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p)) :
    (∃ leaf, decideSROIQAccessible hsroiq a = .sat leaf) ↔ p.Sat :=
  decideSROIQDAccessible_sat_iff a

theorem decideSROIQAccessible_unsat_iff {rank : Rank} {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p)) :
    (∃ ref, decideSROIQAccessible hsroiq a = .unsat ref) ↔ ¬ p.Sat :=
  decideSROIQDAccessible_unsat_iff a

theorem decideSROIQAccessible_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p))
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQAccessible hsroiq a = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQAccessible hsroiq a = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) :=
  decideSROIQDAccessible_ontology_iff a hnorm hroot

theorem CachedFollows.strictStep {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {skip : Nat → List Concept → OrientedRole → Concept → Bool} {next s : SROIQState rank p} (h : CachedFollows hsroiqd skip next s) :
    SROIQStrictStep rank p s.forest next.forest := by
  obtain ⟨t, _, hm⟩ := h
  exact t.strict next hm

#print axioms refreshLookups_eq_indexed

#print axioms inspectList_eq_shared

#print axioms sroiqStep_fair

#print axioms SROIQFollows.strictStep

#print axioms decideSROIQDAccessible_sat_iff

#print axioms decideSROIQDAccessible_unsat_iff

#print axioms decideSROIQDAccessible_ontology_iff

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
