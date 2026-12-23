import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQDecidable
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Decide
import Proofs.Calculi.Tableau.SROIQD.Termination.BottomProperties
import Proofs.Frontend.IO.FunctionalSyntax

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQDecidable`. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)

namespace BlockedForest

/-- A cached refutation proves the problem unsatisfiable. -/
theorem decideCached_unsat {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {skip : Nat → List Concept → OrientedRole → Concept → Bool} {fuel : Nat} {ref : SROIQRefutation (SROIQState.initial rank p)}
    (_h : decideCached hsroiqd skip fuel = .unsat ref) : ¬ p.Sat :=
  fun hp => ref.sound ((SROIQState.initial_sat_iff rank p).mpr hp)

theorem decideSROIQD_sat_iff {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true) :
    (∃ leaf, decideSROIQD hsroiqd = .sat leaf) ↔ p.Sat :=
  decideSROIQDAccessible_sat_iff (sroiqd_initial_accessible hsroiqd)

theorem decideSROIQD_unsat_iff {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true) :
    (∃ ref, decideSROIQD hsroiqd = .unsat ref) ↔ ¬ p.Sat :=
  decideSROIQDAccessible_unsat_iff (sroiqd_initial_accessible hsroiqd)

theorem decideSROIQDBool_iff {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true) :
    decideSROIQDBool hsroiqd = true ↔ p.Sat := by
  unfold decideSROIQDBool
  cases h : decideSROIQD hsroiqd with
  | sat leaf => exact ⟨fun _ => (decideSROIQD_sat_iff hsroiqd).mp ⟨leaf, h⟩, fun _ => rfl⟩
  | unsat ref =>
    exact ⟨fun hc => Bool.noConfusion hc, fun hp => ((decideSROIQD_unsat_iff hsroiqd).mp ⟨ref, h⟩ hp).elim⟩

theorem decideSROIQD_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQD hsroiqd = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQD hsroiqd = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) :=
  decideSROIQDAccessible_ontology_iff (sroiqd_initial_accessible hsroiqd) hnorm hroot

theorem decideSROIQDBool_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    decideSROIQDBool hsroiqd = true ↔ Satisfiable datatypeMap o :=
  (decideSROIQDBool_iff hsroiqd).trans
    ((Normalize.normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)).symm

theorem decideAdmittedOntology_iff {o : Ontology} {b : Bool}
    (h : decideAdmittedOntology? o = some b) :
    b = true ↔ Satisfiable datatypeMap o := by
  simp only [decideAdmittedOntology?, Option.bind_eq_some_iff] at h
  obtain ⟨⟨defs, p⟩, hnorm, rank, _, hb⟩ := h
  split at hb
  · next hroot =>
    split at hb
    · next hadmit =>
      cases hb
      exact (decideSROIQDBool_iff hadmit).trans
        (p.lowerBottom_sat_iff.trans
          ((Normalize.normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot.1)).symm)
    · contradiction
  · contradiction

theorem decideAdmittedOntology_unsat_iff {o : Ontology} {b : Bool}
    (h : decideAdmittedOntology? o = some b) :
    b = false ↔ ¬ Satisfiable datatypeMap o := by
  rw [← decideAdmittedOntology_iff h]
  cases b <;> simp

theorem decideAdmittedOntology_isSome_iff {o : Ontology} :
    (decideAdmittedOntology? o).isSome = true ↔
      ∃ defs p rank, Normalize.normalizeWithDefs o = some (defs, p) ∧
        p.root = .top ∧ p.checkSimple = true ∧
        Sabrina.RoleChains.checkRegular rank p.rules p.chains = true ∧
        p.lowerBottom.isSROIQD rank = true := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    simp only [decideAdmittedOntology?, Option.bind_eq_some_iff] at hb
    obtain ⟨⟨defs, p⟩, hnorm, rank, hfound, hb⟩ := hb
    split at hb
    · next hroot =>
      split at hb
      · next hadmit =>
        exact ⟨defs, p, rank, hnorm, hroot.1, hroot.2,
          Sabrina.RoleChains.checkRegular_iff.mpr (Sabrina.RoleChains.findRank_sound hfound), hadmit⟩
      · contradiction
    · contradiction
  · rintro ⟨defs, p, rank, hnorm, hroot, hsimple, hregular, hadmit⟩
    have hrank := Sabrina.RoleChains.checkRegular_sound hregular
    obtain ⟨rank', hfound⟩ := Option.isSome_iff_exists.mp (Sabrina.RoleChains.findRank_complete hrank)
    have hchecked := Sabrina.RoleChains.checkRegular_iff.mpr
      (Sabrina.RoleChains.findRank_sound hfound)
    have hadmit' : p.lowerBottom.isSROIQD rank' = true := by
      simp only [Problem.isSROIQD, Bool.and_eq_true] at hadmit ⊢
      exact ⟨hadmit.1, p.checkRegular_lowerBottom hchecked⟩
    simp [decideAdmittedOntology?, hnorm, hfound, hroot, hsimple, hadmit']

/-! ### Object-only `SROIQ` specializations -/

theorem sroiq_follows_wf {rank : Rank} {p : Problem} (hsroiq : p.isSROIQ rank = true) :
    WellFounded (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) :=
  sroiqd_follows_wf (p.isSROIQ_implies_isSROIQD hsroiq)

theorem sroiq_initial_accessible {rank : Rank} {p : Problem} (hsroiq : p.isSROIQ rank = true) :
    Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p) :=
  sroiqd_initial_accessible (p.isSROIQ_implies_isSROIQD hsroiq)

theorem decideSROIQ_sat_iff {rank : Rank} {p : Problem} (hsroiq : p.isSROIQ rank = true) :
    (∃ leaf, decideSROIQ hsroiq = .sat leaf) ↔ p.Sat :=
  decideSROIQD_sat_iff (p.isSROIQ_implies_isSROIQD hsroiq)

theorem decideSROIQ_unsat_iff {rank : Rank} {p : Problem} (hsroiq : p.isSROIQ rank = true) :
    (∃ ref, decideSROIQ hsroiq = .unsat ref) ↔ ¬ p.Sat :=
  decideSROIQD_unsat_iff (p.isSROIQ_implies_isSROIQD hsroiq)

theorem decideSROIQBool_iff {rank : Rank} {p : Problem} (hsroiq : p.isSROIQ rank = true) :
    decideSROIQBool hsroiq = true ↔ p.Sat :=
  decideSROIQDBool_iff (p.isSROIQ_implies_isSROIQD hsroiq)

theorem decideSROIQ_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hsroiq : p.isSROIQ rank = true)
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQ hsroiq = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQ hsroiq = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) :=
  decideSROIQD_ontology_iff (p.isSROIQ_implies_isSROIQD hsroiq) hnorm hroot

theorem decideSROIQBool_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hsroiq : p.isSROIQ rank = true)
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    decideSROIQBool hsroiq = true ↔ Satisfiable datatypeMap o :=
  decideSROIQDBool_ontology_iff (p.isSROIQ_implies_isSROIQD hsroiq) hnorm hroot

#print axioms sroiqd_follows_wf

#print axioms sroiqd_initial_accessible

#print axioms decideSROIQD_sat_iff

#print axioms decideSROIQD_unsat_iff

#print axioms decideSROIQDBool_iff

#print axioms decideSROIQD_ontology_iff

#print axioms decideSROIQDBool_ontology_iff

#print axioms decideAdmittedOntology_iff

#print axioms decideAdmittedOntology_unsat_iff

#print axioms decideAdmittedOntology_isSome_iff

#print axioms sroiq_follows_wf

#print axioms sroiq_initial_accessible

#print axioms decideSROIQ_sat_iff

#print axioms decideSROIQ_unsat_iff

#print axioms decideSROIQBool_iff

#print axioms decideSROIQ_ontology_iff

#print axioms decideSROIQBool_ontology_iff

section Regressions

end Regressions

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
