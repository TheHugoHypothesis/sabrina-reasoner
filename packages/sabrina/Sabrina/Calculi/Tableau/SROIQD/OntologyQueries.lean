import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Calculi.Tableau.SROIQD.Search
import Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness

/-! # Tableau decisions over source ontologies

    Composes the verified normalization (`normalizeWithDefs`) with the `SROIQ(D)` tableau:
    certified consistency (`checkOntologyConsistency_sound`), query and equivalence verdicts
    (`checkOntologyQuery_sound`, `checkOntologyEquivQuery_sound`), and refutation completeness
    for any normalized ontology (`ontology_unsat_iff_sroiqdRefutation`). -/

namespace Sabrina.OWL2.Normalize

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (datatypeMap supportedDatatype)
open Sabrina.OWL2.DataRanges (lowerSmallRanges)
open Sabrina.ALC (OrientedRole InclusionVerdict)

/-- Certified consistency of a normalized OWL 2 DL `Ontology` (including acyclic
    `DatatypeDefinition` unfolding). -/
theorem checkOntologyConsistency_sound {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    {maxNodes : Nat} {e : Evidence}
    (hnorm : normalizeWithDefs o = some (defs, p)) (hchk : checkConsistency p maxNodes e = true) :
    (∀ r ∈ p.simpleRoles, RoleChains.SimpleRoles.Simple p.rules p.chains r) ∧
      if e.isModel then Satisfiable datatypeMap o else ¬ Satisfiable datatypeMap o := by
  have ⟨hsim, hsat⟩ := checkConsistency_sound hchk
  refine ⟨hsim, ?_⟩
  rw [normalizeWithDefs_sat_iff hnorm]
  exact hsat

/-- Soundness theorem for single-inclusion OWL 2 DL queries (`SubClassOf`,
    binary `DisjointClasses`, `ClassAssertion`, `ObjectPropertyAssertion`,
    `NegativeObjectPropertyAssertion`, `DataPropertyAssertion`,
    `NegativeDataPropertyAssertion`, binary `SameIndividual`, and binary
    `DifferentIndividuals`) over a normalized ontology. -/
theorem checkOntologyQuery_sound {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    {qAx : Axiom} {q : Inclusion} {maxNodes : Nat} {e : InclusionEvidence}
    (hnorm : normalizeWithDefs o = some (defs, p))
    (hq : queryToInclusions defs qAx = some [q])
    (hchk : checkInclusion p q maxNodes e = true) :
    queryVerdictClaim o qAx e.verdict := by
  have hvc := checkInclusion_sound hchk
  have hchk' := hchk
  simp only [checkInclusion, Bool.and_eq_true] at hchk'
  have hsubNo : q.sub.hasNoAnon = true := hchk'.1.1.1.1
  have hsupNo : q.sup.hasNoAnon = true := hchk'.1.1.1.2
  have ⟨hentIff, hsatIff⟩ := query_entails_iff_inclusions hnorm hq
    (fun q' hq' => (List.mem_singleton.mp hq') ▸ ⟨hsubNo, hsupNo⟩)
  have hsatO : Satisfiable datatypeMap o ↔ Satisfiable datatypeMap p.toOntology :=
    normalizeWithDefs_sat_iff hnorm
  have hincSat : Satisfiable datatypeMap (inclusionProblem p q).toOntology ↔
      (∃ i : Interpretation datatypeMap, p.Models i ∧ ∀ q' ∈ [q], ∀ x, SROIQD.holds i x q'.sub → SROIQD.holds i x q'.sup) := by
    rw [satisfiable_iff_sat (inclusionProblem p q) rfl]
    constructor
    · rintro ⟨i, hm, _⟩
      refine ⟨i, ⟨fun ax hax => hm.tbox ax (List.mem_cons_of_mem _ hax),
        hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩, fun q' hq' => (List.mem_singleton.mp hq') ▸ hm.tbox q (List.mem_cons_self ..)⟩
    · rintro ⟨i, hm, hq1⟩
      obtain ⟨x0⟩ := i.objectNonempty
      refine ⟨i, ⟨fun ax hax => (List.mem_cons.mp hax).elim
          (fun e => e ▸ hq1 q (List.mem_singleton_self _)) (hm.tbox ax),
        hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩, x0, trivial⟩
  cases hv : e.verdict <;> simp only [hv, verdictClaim] at hvc <;> simp only [queryVerdictClaim]
  · exact ⟨hsatO.mpr hvc.1, hentIff.mpr fun q' hq' => (List.mem_singleton.mp hq') ▸ hvc.2⟩
  · exact ⟨hsatO.mpr hvc.1, fun hs => hvc.2 (hincSat.mpr (hsatIff.mp hs))⟩
  · exact ⟨fun he => hvc.1 (hentIff.mp he q (List.mem_singleton_self _)),
           hsatIff.mpr (hincSat.mp hvc.2)⟩
  · exact fun hs => hvc (hsatO.mp hs)

/-- Combined verdict for binary `EquivalentClasses` queries (`[q1, q2]`). -/
def equivVerdict (e1 e2 : InclusionEvidence) : InclusionVerdict :=
  if e1.verdict == .inconsistent || e2.verdict == .inconsistent then .inconsistent
  else if e1.verdict == .entailed && e2.verdict == .entailed then .entailed
  else if e1.verdict == .refuted || e2.verdict == .refuted then .refuted
  else .independent

/-- Semantic claim for a binary `EquivalentClasses` query verdict. -/
def equivQueryVerdictClaim (o : Ontology) (qAx : Axiom) : InclusionVerdict → Prop
  | .entailed => Satisfiable datatypeMap o ∧ Entails datatypeMap o [qAx]
  | .refuted => Satisfiable datatypeMap o ∧ ¬ Satisfiable datatypeMap (qAx :: o)
  | .independent => ¬ Entails datatypeMap o [qAx]
  | .inconsistent => ¬ Satisfiable datatypeMap o

/-- Soundness theorem for binary `EquivalentClasses` queries (`[q1, q2]`). -/
theorem checkOntologyEquivQuery_sound {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    {qAx : Axiom} {q1 q2 : Inclusion} {maxNodes : Nat} {e1 e2 : InclusionEvidence}
    (hnorm : normalizeWithDefs o = some (defs, p))
    (hq : queryToInclusions defs qAx = some [q1, q2])
    (hchk1 : checkInclusion p q1 maxNodes e1 = true)
    (hchk2 : checkInclusion p q2 maxNodes e2 = true) :
    equivQueryVerdictClaim o qAx (equivVerdict e1 e2) := by
  have hvc1 := checkInclusion_sound hchk1
  have hvc2 := checkInclusion_sound hchk2
  have hc1 := hchk1; simp only [checkInclusion, Bool.and_eq_true] at hc1
  have hc2 := hchk2; simp only [checkInclusion, Bool.and_eq_true] at hc2
  have ⟨hentIff, hsatIff⟩ := query_entails_iff_inclusions hnorm hq (fun q hq' => by
    rcases List.mem_cons.mp hq' with rfl | hq2
    · exact ⟨hc1.1.1.1.1, hc1.1.1.1.2⟩
    · rcases List.mem_singleton.mp hq2 with rfl
      exact ⟨hc2.1.1.1.1, hc2.1.1.1.2⟩)
  have hsatO : Satisfiable datatypeMap o ↔ Satisfiable datatypeMap p.toOntology :=
    normalizeWithDefs_sat_iff hnorm
  have hinc1 : (∃ i : Interpretation datatypeMap, p.Models i ∧ ∀ x, SROIQD.holds i x q1.sub → SROIQD.holds i x q1.sup) →
      Satisfiable datatypeMap (inclusionProblem p q1).toOntology := by
    rintro ⟨i, hm, hq1⟩
    rw [satisfiable_iff_sat (inclusionProblem p q1) rfl]
    obtain ⟨x0⟩ := i.objectNonempty
    exact ⟨i, ⟨fun ax hax => (List.mem_cons.mp hax).elim (fun e => e ▸ hq1) (hm.tbox ax),
      hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩, x0, trivial⟩
  have hinc2 : (∃ i : Interpretation datatypeMap, p.Models i ∧ ∀ x, SROIQD.holds i x q2.sub → SROIQD.holds i x q2.sup) →
      Satisfiable datatypeMap (inclusionProblem p q2).toOntology := by
    rintro ⟨i, hm, hq2⟩
    rw [satisfiable_iff_sat (inclusionProblem p q2) rfl]
    obtain ⟨x0⟩ := i.objectNonempty
    exact ⟨i, ⟨fun ax hax => (List.mem_cons.mp hax).elim (fun e => e ▸ hq2) (hm.tbox ax),
      hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩, x0, trivial⟩
  cases hv1 : e1.verdict <;> cases hv2 : e2.verdict <;>
    simp only [hv1, hv2, verdictClaim] at hvc1 hvc2 <;>
    simp only [equivVerdict, hv1, hv2, equivQueryVerdictClaim]
  all_goals try exact fun hs => hvc1 (hsatO.mp hs)
  all_goals try exact fun hs => hvc2 (hsatO.mp hs)
  all_goals try exact ⟨hsatO.mpr hvc1.1, fun hs => by
    obtain ⟨i, hm, hall⟩ := hsatIff.mp hs
    exact hvc1.2 (hinc1 ⟨i, hm, hall q1 (by simp)⟩)⟩
  all_goals try exact ⟨hsatO.mpr hvc2.1, fun hs => by
    obtain ⟨i, hm, hall⟩ := hsatIff.mp hs
    exact hvc2.2 (hinc2 ⟨i, hm, hall q2 (by simp)⟩)⟩
  all_goals try exact fun he => hvc1.1 (hentIff.mp he q1 (by simp))
  all_goals try exact fun he => hvc2.1 (hentIff.mp he q2 (by simp))
  · refine ⟨hsatO.mpr hvc1.1, hentIff.mpr fun q hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq2
    · exact hvc1.2
    · rcases List.mem_singleton.mp hq2 with rfl
      exact hvc2.2

/-! ### End-to-End Composition: Source Ontology Normalization + Full `SROIQ(D)` Refutation Completeness -/

/-- End-to-end theorem composing source `Ontology` normalization
    (`normalizeWithDefs_sat_iff`), canonical `SROIQ(D)` model construction
    (`sroiqd_saturated_sat`), and tableau refutation soundness/completeness
    (`sroiqdDerivation_unsat_iff_refutation`): an OWL 2 DL `Ontology` `o` is
    unsatisfiable under Direct Semantics if and only if its normalized
    `SROIQ(D)` problem has a closed tableau refutation `CoreRefutation p s0`. -/
theorem ontology_unsat_iff_sroiqdRefutation {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} {s0 : Branch}
    (hnorm : normalizeWithDefs o = some (defs, p))
    (hroot : p.root = .top)
    (hord : p.isOrdinary = true)
    (hinit : initial p = some s0)
    (hd : SROIQDDerivation p s0) :
    ¬ Satisfiable datatypeMap o ↔ CoreRefutation p s0 := by
  have hsatIff : Satisfiable datatypeMap o ↔ p.Sat :=
    (normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)
  exact (not_congr hsatIff).trans (sroiqdDerivation_unsat_iff_refutation hord hinit hd)

/-- End-to-end dichotomy for any normalized OWL 2 DL `Ontology` `o`:
    either `o` is satisfiable under OWL 2 Direct Semantics (`Satisfiable datatypeMap o`)
    or its initial tableau branch has a closed finite refutation (`CoreRefutation p s0`). -/
theorem ontology_sat_or_refutation {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} {s0 : Branch}
    (hnorm : normalizeWithDefs o = some (defs, p))
    (hroot : p.root = .top)
    (hord : p.isOrdinary = true)
    (hd : SROIQDDerivation p s0) :
    Satisfiable datatypeMap o ∨ CoreRefutation p s0 := by
  have hsatIff : Satisfiable datatypeMap o ↔ p.Sat :=
    (normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)
  rcases sroiqdDerivation_dichotomy hord hd with hsat | href
  · exact Or.inl (hsatIff.mpr hsat)
  · exact Or.inr href

end Sabrina.OWL2.Normalize
