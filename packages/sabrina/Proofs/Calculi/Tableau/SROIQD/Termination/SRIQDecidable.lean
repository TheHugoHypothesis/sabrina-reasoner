import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQDecidable
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Rules
import Proofs.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Measures

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQDecidable`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)

namespace BlockedBranch

theorem decideSRIQ_sat_iff {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    (∃ leaf, decideSRIQ hs = .sat leaf) ↔ p.Sat :=
  decideAccessible_sat_iff (initial_accessible hs)

theorem decideSRIQ_unsat_iff {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    (∃ ref, decideSRIQ hs = .unsat ref) ↔ ¬ p.Sat :=
  decideAccessible_unsat_iff (initial_accessible hs)

theorem decideSRIQ_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hs : p.isSRIQ rank = true)
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSRIQ hs = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSRIQ hs = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) :=
  decideAccessible_ontology_iff (initial_accessible hs) hnorm hroot

theorem decideSRIQBool_true_iff {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    decideSRIQBool hs = true ↔ p.Sat := by
  rw [← decideSRIQ_sat_iff hs]
  unfold decideSRIQBool
  cases decideSRIQ hs with
  | sat leaf => exact ⟨fun _ => ⟨leaf, rfl⟩, fun _ => rfl⟩
  | unsat _ => exact ⟨by intro h; contradiction, by rintro ⟨_, h⟩; contradiction⟩

theorem decideSRIQBool_false_iff {rank : Rank} {p : Problem} (hs : p.isSRIQ rank = true) :
    decideSRIQBool hs = false ↔ ¬ p.Sat := by
  rw [← decideSRIQ_unsat_iff hs]
  unfold decideSRIQBool
  cases decideSRIQ hs with
  | sat _ => exact ⟨by intro h; contradiction, by rintro ⟨_, h⟩; contradiction⟩
  | unsat ref => exact ⟨fun _ => ⟨ref, rfl⟩, fun _ => rfl⟩

theorem decideSRIQBool_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hs : p.isSRIQ rank = true)
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    decideSRIQBool hs = true ↔ Satisfiable datatypeMap o := by
  have h := (decideSRIQ_ontology_iff hs hnorm hroot).1
  exact (decideSRIQBool_true_iff hs).trans ((decideSRIQ_sat_iff hs).symm.trans h)

/-! ### Live unconditional regressions (zero traces, zero fuel) -/

theorem infiniteChain_decideSRIQ_sat :
    ∃ leaf, decideSRIQ infiniteChainFragment = .sat leaf :=
  (decideSRIQ_sat_iff infiniteChainFragment).mpr infiniteChain_via_search_trace

theorem collision_decideSRIQ_unsat :
    ∃ ref, decideSRIQ collisionFragment = .unsat ref :=
  (decideSRIQ_unsat_iff collisionFragment).mpr collision_via_search_trace

theorem collisionSourceFragment' : collisionSourceProblem'.isSRIQ (fun _ => 0) = true := by
  decide

theorem collisionSource_decideSRIQ_unsat :
    ∃ ref, decideSRIQ collisionSourceFragment' = .unsat ref := by
  have hnorm : Normalize.normalizeWithDefs collisionSource = some ([], collisionSourceProblem') := rfl
  exact (decideSRIQ_ontology_iff collisionSourceFragment' hnorm rfl).2.mpr collision_source_via_search_trace

#print axioms initial_accessible

#print axioms decideSRIQ

#print axioms decideSRIQBool

#print axioms decideSRIQ_sat_iff

#print axioms decideSRIQ_unsat_iff

#print axioms decideSRIQ_ontology_iff

#print axioms decideSRIQBool_true_iff

#print axioms decideSRIQBool_false_iff

#print axioms decideSRIQBool_ontology_iff

#print axioms infiniteChain_decideSRIQ_sat

#print axioms collision_decideSRIQ_unsat

#print axioms collisionSource_decideSRIQ_unsat

end BlockedBranch

end Sabrina.OWL2.SROIQD.Termination
