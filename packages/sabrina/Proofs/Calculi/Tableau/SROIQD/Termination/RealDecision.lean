import Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.RealNormalization
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Forward

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision`. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Datatypes
open Sabrina.RoleChains (findRank)
open Sabrina.OWL2.SROIQD.Termination.BlockedForest

/-- Exact abstraction for the normalized wider fragment, with keys and
qualified cardinalities preserved in both directions. -/
theorem encodeWiderData_real_sat_iff {p p' : Problem} (h : encodeWiderData p = some p') :
    p'.Sat ↔ p.SatWith realDatatypeMap := by
  rw [encodeWiderData_eq_spec] at h
  obtain ⟨enc, henc, rfl⟩ := Option.map_eq_some_iff.mp h
  constructor
  · exact enc.decode_with_target henc (realTarget henc)
  · rintro ⟨i, hm, x, hx⟩
    exact enc.encode_of_source henc i (realSource henc i) hm hx

theorem encodeWiderData_symbolic_real_iff {p p' : Problem} (h : encodeWiderData p = some p') :
    p.Sat ↔ p.SatWith realDatatypeMap :=
  (encodeWiderData_sat_iff h).symm.trans (encodeWiderData_real_sat_iff h)

theorem decideRealProblem_iff {p : Problem} {answer : Bool}
    (h : decideRealProblem? p = some answer) :
    answer = true ↔ p.SatWith realDatatypeMap := by
  simp only [decideRealProblem?, Option.bind_eq_some_iff] at h
  obtain ⟨p1, hp1, q, hq, rank, _, hanswer⟩ := h
  split at hanswer
  · rename_i hadmitted
    cases hanswer
    exact (decideSROIQDWithTopBool_iff hadmitted).trans
      (q.lowerAllTopRoleAxioms_sat_iff.trans
        ((encodeWiderData_real_sat_iff hq).trans
          ((lowerTopData_real_sat_iff hp1).trans p.lowerBottom_satWith_iff)))
  · contradiction

theorem satisfiable_real_iff_satWith (p : Problem) (hroot : p.root = .top) :
    Satisfiable realDatatypeMap p.toOntology ↔ p.SatWith realDatatypeMap := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    let j := i.withAnonymous assign
    obtain ⟨x⟩ := j.objectNonempty
    exact ⟨j, (satisfies_toOntology_iff j p).mp hsat, x, by rw [hroot]; trivial⟩
  · rintro ⟨i, hm, _⟩
    exact ⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm)⟩

theorem decideRealProblem_ontology_iff {p : Problem} {answer : Bool}
    (hroot : p.root = .top) (h : decideRealProblem? p = some answer) :
    answer = true ↔ Satisfiable realDatatypeMap p.toOntology :=
  (decideRealProblem_iff h).trans (satisfiable_real_iff_satWith p hroot).symm

theorem decideRealOntology_iff {o : Ontology} {answer : Bool}
    (h : decideRealOntology? o = some answer) :
    answer = true ↔ Satisfiable realDatatypeMap o := by
  simp only [decideRealOntology?, Option.bind_eq_some_iff] at h
  obtain ⟨⟨defs, p⟩, hn, hanswer⟩ := h
  split at hanswer
  · rename_i hroot
    exact (decideRealProblem_ontology_iff hroot.1 hanswer).trans
      (Normalize.normalizeWithDefs_sat_iff_with (dm := realDatatypeMap)
        (fun _ ht => ht) lowerSmallRanges_real_iff hn).symm
  · contradiction

#print axioms encodeWiderData_real_sat_iff

#print axioms encodeWiderData_symbolic_real_iff

#print axioms decideRealProblem_ontology_iff

#print axioms decideRealOntology_iff

end Sabrina.OWL2.SROIQD.Termination.WiderData
