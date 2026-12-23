import Sabrina.Calculi.Tableau.SROIQD.Termination.RegularOWL2DLDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.WeakRegularity
import Proofs.Calculi.Tableau.SROIQD.Termination.RegularObjectDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.RealDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.ExactQueryDecision

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.RegularOWL2DLDecision`. -/

namespace Sabrina.OWL2.RoleHierarchy.Unified

open Sabrina.OWL2
open Sabrina.ALC (OrientedRole RoleTheory roleClosure converse)
open Sabrina.RoleChains (Chain Rank Ranked findRank checkRegular HasAcyclicDependencies)
open Sabrina.RoleChains.SimpleRoles (Reachable Composite Simple builtinRoles)
open Sabrina.OWL2.Datatypes (datatypeMap realDatatypeMap decodeLiteral)
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.RoleHierarchy.Stefanoni

theorem checkAcyclicOWL2DLInput_iff (p : Problem) :
    checkAcyclicOWL2DLInput p = true ↔ AcyclicOWL2DLInput p := by
  unfold checkAcyclicOWL2DLInput
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Sabrina.RoleChains.findRank_iff_acyclicDependencies]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, ⟨h5, h6⟩⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.coreClasses, h.literals⟩, h.dataRanges⟩, h.simple⟩, h.acyclic.1⟩, h.acyclic.2⟩

private theorem concept_isSROIQ_facts {c : Concept} (h : c.isSROIQ = true) :
    c.coreClasses = true ∧ c.dataLiteralsOf = [] ∧ c.dataRangesOf = [] := by
  induction c with
  | top | bottom | nom _ _ | self _ _ =>
    simp [Concept.coreClasses, Concept.dataLiteralsOf, Concept.dataRangesOf]
  | lit a _ =>
    simp [Concept.isSROIQ] at h
    simp [Concept.coreClasses, Concept.dataLiteralsOf, Concept.dataRangesOf, h]
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.isSROIQ, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := iha h.1
    obtain ⟨h4, h5, h6⟩ := ihb h.2
    simp [Concept.coreClasses, Concept.dataLiteralsOf, Concept.dataRangesOf, h1, h2, h3, h4, h5, h6]
  | some _ _ ih | all _ _ ih | min _ _ _ ih | max _ _ _ ih =>
    simp only [Concept.isSROIQ, Bool.and_eq_true] at h
    exact ih h.2
  | dataSome _ _ | dataAll _ _ | dataValue _ _ _ | dataMin _ _ _ | dataMax _ _ _ =>
    simp [Concept.isSROIQ] at h

/-- Strict generalization of `RegularObjectInput`: every admitted regular object
problem is automatically a `RegularOWL2DLInput`. -/
theorem RegularObjectInput.toRegularOWL2DLInput {p : Problem} (h : RegularObjectInput p) :
    RegularOWL2DLInput p := by
  have hi := ({p with chains := []} : Problem).sroiqInput h.objects
  have hallC : ∀ c ∈ p.allConcepts, c.isSROIQ = true := by
    intro c hc
    simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ((ht | hk) | hca)
    · exact hi.root
    · obtain ⟨q, hq, rfl | rfl⟩ := ht
      · exact (hi.tbox q hq).1
      · exact (hi.tbox q hq).2
    · obtain ⟨k, hk, rfl⟩ := hk
      exact (hi.keys k hk).1
    · obtain ⟨ac, hac, rfl⟩ := hca
      exact hi.classAssertions ac hac
  have hordR : ordinaryRules p.rules = p.rules := by
    apply List.filter_eq_self.mpr
    intro rs hrs
    have hm : (⟨[rs.1], rs.2⟩ : PropertyChain) ∈ compiledBox p.rules p.chains :=
      List.mem_append_left _ (List.mem_map.mpr ⟨rs, hrs, rfl⟩)
    obtain ⟨h2, h1⟩ := h.ordinary _ hm
    have h1' := h1 rs.1 (List.mem_cons_self ..)
    simp [isCoreObjPropIRI, h1'.1, h1'.2, h2.1, h2.2]
  have hordC : ordinaryChains p.chains = p.chains := by
    apply List.filter_eq_self.mpr
    intro c hc
    have hm : (⟨c.body, (c.head, false)⟩ : PropertyChain) ∈ compiledBox p.rules p.chains :=
      List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    obtain ⟨hh, hb⟩ := h.ordinary _ hm
    simp only [Bool.and_eq_true, List.all_eq_true, isCoreObjPropIRI, bne_iff_ne]
    refine ⟨hh, fun n hn => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    exact hb r hr
  refine ⟨fun c hc => (concept_isSROIQ_facts (hallC c hc)).1, ?_, ?_,
    checkSimple_implies_checkSimpleWithTop h.simple, h.lengths, ?_⟩
  · intro l hl
    have hda : p.dataAssertions = [] := hi.dataAssertions
    have hnda : p.negDataAssertions = [] := hi.negDataAssertions
    simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_map, hda, hnda, List.not_mem_nil, false_and, exists_false, or_false] at hl
    obtain ⟨c, hc, hlC⟩ := hl
    rw [(concept_isSROIQ_facts (hallC c hc)).2.1] at hlC
    cases hlC
  · intro d hd
    have hdr : p.dataRanges = [] := hi.dataRanges
    simp only [Problem.allDataRanges, List.mem_append, List.mem_flatMap, List.mem_map,
      hdr, List.not_mem_nil, false_and, exists_false, or_false] at hd
    obtain ⟨c, hc, hdC⟩ := hd
    rw [(concept_isSROIQ_facts (hallC c hc)).2.2] at hdC
    cases hdC
  · rw [hordR, hordC]
    exact h.regular

theorem decideRealProblem_isSome_of_regular {p : Problem} (h : RegularOWL2DLInput p) :
    (decideRealProblem? p).isSome = true :=
  decideRealProblem_isSome_of_acyclic h.toAcyclic

theorem decideAcyclicOWL2DLReal_iff {p : Problem} (h : AcyclicOWL2DLInput p) :
    decideAcyclicOWL2DLReal p h = true ↔ p.SatWith realDatatypeMap :=
  decideRealProblem_iff (Option.some_get (decideRealProblem_isSome_of_acyclic h)).symm

theorem decideRegularOWL2DLReal_iff {p : Problem} (h : RegularOWL2DLInput p) :
    decideRegularOWL2DLReal p h = true ↔ p.SatWith realDatatypeMap :=
  decideAcyclicOWL2DLReal_iff h.toAcyclic

theorem decideRealOntology_isSome_of_regular {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top)
    (h : RegularOWL2DLInput p) :
    (decideRealOntology? o).isSome = true :=
  decideRealOntology_isSome_of_acyclic hnorm hroot h.toAcyclic

theorem decideRegularOWL2DLReal_ontology_iff {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top)
    (h : RegularOWL2DLInput p) :
    decideRegularOWL2DLReal p h = true ↔ Satisfiable realDatatypeMap o := by
  have hget := decideRealOntology_iff (Option.some_get (decideRealOntology_isSome_of_regular hnorm hroot h)).symm
  have heq : (decideRealOntology? o).get (decideRealOntology_isSome_of_regular hnorm hroot h) =
      decideRegularOWL2DLReal p h := by
    simp only [decideRegularOWL2DLReal, decideAcyclicOWL2DLReal, decideRealOntology?, hnorm,
      Option.bind_some, hroot, h.simple, and_self, ↓reduceIte]
  exact heq ▸ hget

theorem decideRegularOWL2DL_iff {p : Problem} (h : RegularOWL2DLInput p) :
    decideRegularOWL2DL p h = true ↔ p.Sat := by
  have hlbA := lowerBottom_acyclic h.toAcyclic
  have hlbNbO := lowerBottom_noBottomObj p
  have hlbNbD := lowerBottom_noBottomData p
  obtain ⟨p1, hp1, hp1A, hp1NbO, hp1CoreDP⟩ := lowerTopData_exists_of_acyclic hlbA hlbNbO hlbNbD
  obtain ⟨q, hq, _⟩ := encodeWiderData_exists_of_core hp1A hp1NbO hp1CoreDP
  have hreal := decideRegularOWL2DLReal_iff h
  have heqSat : p.SatWith realDatatypeMap ↔ p.Sat :=
    (p.lowerBottom_satWith_iff.symm.trans
      ((lowerTopData_real_sat_iff hp1).symm.trans
        ((encodeWiderData_symbolic_real_iff hq).symm.trans
          ((lowerTopData_sat_iff hp1).trans p.lowerBottom_sat_iff))))
  exact hreal.trans heqSat

theorem decideRegularOWL2DL_ontology_iff {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem}
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top)
    (h : RegularOWL2DLInput p) :
    decideRegularOWL2DL p h = true ↔ Satisfiable datatypeMap o :=
  (decideRegularOWL2DL_iff h).trans
    ((Normalize.normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)).symm

/-- Every regular OWL 2 DL ontology is also guaranteed to be decided by the live
`decideWithWiderDataRanges?` adapter (never returning `none`). -/
theorem decideWithWiderDataRanges_isSome_of_acyclic {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top)
    (h : AcyclicOWL2DLInput p) :
    (decideWithWiderDataRanges? o).isSome = true := by
  have hreal : (decideWiderProblem? p).isSome = true := decideRealProblem_isSome_of_acyclic h
  have hranked : (decideRankedWithWiderDataRanges? o).isSome = true := by
    unfold decideRankedWithWiderDataRanges?
    simp only [hnorm, Option.bind_some, hroot, h.simple, and_self, ↓reduceIte]
    cases hfast : (findRank p.lowerAllTopRoleAxioms.rules p.lowerAllTopRoleAxioms.chains).bind (fun rank =>
      if h : p.lowerAllTopRoleAxioms.isSROIQDWithTop rank = true then
        Option.some (decideSROIQDWithTopBool h)
      else none) with
    | some b => simp
    | none => simpa using hreal
  cases hr : decideRankedWithWiderDataRanges? o with
  | none => rw [hr] at hranked; cases hranked
  | some b => simp [decideWithWiderDataRanges?, hr]

theorem decideWithWiderDataRanges_isSome_of_regular {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top)
    (h : RegularOWL2DLInput p) :
    (decideWithWiderDataRanges? o).isSome = true :=
  decideWithWiderDataRanges_isSome_of_acyclic hnorm hroot h.toAcyclic

theorem decideRegularOWL2DLQuery_sound {o : Ontology} {qAx negAx : Axiom}
    (hneg : negateQueryAxiom qAx = some negAx)
    {defs0 defs1 defs2 : Normalize.DatatypeDefs} {p0 p1 p2 : Problem}
    (hn0 : Normalize.normalizeWithDefs o = some (defs0, p0)) (hr0 : p0.root = .top) (ha0 : RegularOWL2DLInput p0)
    (hn1 : Normalize.normalizeWithDefs (qAx :: o) = some (defs1, p1)) (hr1 : p1.root = .top) (ha1 : RegularOWL2DLInput p1)
    (hn2 : Normalize.normalizeWithDefs (negAx :: o) = some (defs2, p2)) (hr2 : p2.root = .top) (ha2 : RegularOWL2DLInput p2) :
    queryVerdictClaimWith realDatatypeMap o qAx
      (decideRegularOWL2DLQuery hneg hn0 hr0 ha0 hn1 hr1 ha1 hn2 hr2 ha2) :=
  decideRealQuery_sound (Option.some_get (decideRealQuery_isSome_of_regular hneg hn0 hr0 ha0 hn1 hr1 ha1 hn2 hr2 ha2)).symm

#print axioms RegularOWL2DLHierarchy.toAcyclic

#print axioms RegularObjectInput.toRegularOWL2DLInput

#print axioms checkAcyclicOWL2DLInput_iff

#print axioms decideRealProblem_isSome_of_acyclic

#print axioms decideRealProblem_isSome_of_regular

#print axioms decideAcyclicOWL2DLReal_iff

#print axioms decideRegularOWL2DLReal_iff

#print axioms decideRegularOWL2DLReal_ontology_iff

#print axioms decideRegularOWL2DL_iff

#print axioms decideRegularOWL2DL_ontology_iff

#print axioms decideWithWiderDataRanges_isSome_of_acyclic

#print axioms decideWithWiderDataRanges_isSome_of_regular

#print axioms decideRealQuery_isSome_of_regular

#print axioms decideRegularOWL2DLQuery_sound

end Sabrina.OWL2.RoleHierarchy.Unified
