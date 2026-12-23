import Sabrina.Calculi.Tableau.SROIQD.Search.Propose
import Proofs.Calculi.Tableau.SROIQD.Search.Transitions

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Search.Propose`. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole InclusionVerdict)
open Sabrina.RoleChains (Graph)
open Sabrina.OWL2.Datatypes (Value FloatVal DateTimeVal datatypeMap decodeLiteral samplePattern)
open Sabrina.OWL2.DataRanges (compile compileSolvedRange SolvedRange)

attribute [local instance] instHashableDataRange_Propose

attribute [local instance] instHashableConcept_Propose

attribute [local instance] instLawfulHashableDataRange_Propose

attribute [local instance] instLawfulHashableConcept_Propose

theorem checkClosed_sound {p : Problem} {maxNodes depth : Nat} {s : Branch}
    (h : checkClosed p maxNodes depth s = true) : ¬ s.Sat p := by
  induction depth generalizing s with
  | zero => cases h
  | succ n ih =>
    intro hs
    simp only [checkClosed] at h
    split at h
    · contradiction
    · rename_i t _
      obtain ⟨u, hu, hmodel⟩ := t.preserves hs
      exact ih (List.all_eq_true.mp h u hu) hmodel

theorem checkEvidence_sound {p : Problem} {maxNodes : Nat} {e : Evidence}
    (h : checkEvidence p maxNodes e = true) : evidenceClaim p e := by
  cases e with
  | model m => exact checkModel_sound h
  | refutation depth succFirst =>
    simp only [checkEvidence] at h
    cases hi : initial p with
    | none => simp [hi] at h
    | some s =>
      simp only [hi] at h
      split at h
      · exact fun hp => ‹¬ s.Sat p› (initial_sat hi hp)
      · exact fun hp => checkClosed_sound h (initial_sat hi hp)

theorem checkConsistency_sound {p : Problem} {maxNodes : Nat} {e : Evidence}
    (h : checkConsistency p maxNodes e = true) :
    (∀ r ∈ p.simpleRoles, RoleChains.SimpleRoles.Simple p.rules p.chains r) ∧
      if e.isModel then Satisfiable datatypeMap p.toOntology
      else ¬ Satisfiable datatypeMap p.toOntology := by
  simp only [checkConsistency, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hsim, hroot⟩, hev⟩
  refine ⟨Problem.checkSimple_iff.mp hsim, ?_⟩
  have hc := checkEvidence_sound hev
  rw [satisfiable_iff_sat p hroot]
  exact hc

private theorem models_withRoot {i : Interpretation datatypeMap} {p : Problem} {r : Concept}
    (h : p.Models i) : ({ p with root := r } : Problem).Models i :=
  ⟨h.tbox, h.rules, h.chains, h.reflexive, h.irreflexive, h.asymmetric, h.disjoint,
   h.subData, h.disjointData, h.funcData, h.dataRanges, h.keys, h.classAssertions,
   h.objAssertions, h.negObjAssertions, h.sameInds, h.diffInds, h.dataAssertions,
   h.negDataAssertions⟩

private theorem models_of_withRoot {i : Interpretation datatypeMap} {p : Problem} {r : Concept}
    (h : ({ p with root := r } : Problem).Models i) : p.Models i :=
  ⟨h.tbox, h.rules, h.chains, h.reflexive, h.irreflexive, h.asymmetric, h.disjoint,
   h.subData, h.disjointData, h.funcData, h.dataRanges, h.keys, h.classAssertions,
   h.objAssertions, h.negObjAssertions, h.sameInds, h.diffInds, h.dataAssertions,
   h.negDataAssertions⟩

theorem entails_subClass_iff (p : Problem) (q : Inclusion)
    (hsubNo : q.sub.hasNoAnon = true) (hsupNo : q.sup.hasNoAnon = true) :
    Entails datatypeMap p.toOntology [.subClassOf q.sub.toClassExpr q.sup.toClassExpr] ↔
      ¬ (counterProblem p q).Sat := by
  constructor
  · rintro h ⟨i, hm, x, hsub, hnd⟩
    have hi : models i p.toOntology :=
      satisfies_models ((satisfies_toOntology_iff i p).mpr (models_of_withRoot hm))
    obtain ⟨assign, ha⟩ := h i hi
    have hax := ha _ (List.mem_singleton_self _)
    have hax' : axiomHolds i (.subClassOf q.sub.toClassExpr q.sup.toClassExpr) := by
      intro y hy
      rw [toClassExpr_iff] at hy ⊢
      exact (holds_withAnonymous_of_noAnon i assign y q.sup hsupNo).mp
        ((toClassExpr_iff (i.withAnonymous assign) y q.sup).mp
          (hax y ((toClassExpr_iff (i.withAnonymous assign) y q.sub).mpr
            ((holds_withAnonymous_of_noAnon i assign y q.sub hsubNo).mpr hy))))
    have hsup := (toClassExpr_iff i x q.sup).mp (hax' x ((toClassExpr_iff i x q.sub).mpr hsub))
    exact (holds_dual i x q.sup).mp hnd hsup
  · intro hno i ⟨assign, hsat⟩
    let j := i.withAnonymous assign
    have hm : p.Models j := (satisfies_toOntology_iff j p).mp hsat
    refine ⟨assign, fun a ha => ?_⟩
    rw [List.mem_singleton.mp ha]
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact hno ⟨j, models_withRoot hm, x, (toClassExpr_iff j x q.sub).mp hx,
      (holds_dual j x q.sup).mpr fun hs => hn ((toClassExpr_iff j x q.sup).mpr hs)⟩

theorem checkInclusion_sound {p : Problem} {q : Inclusion} {maxNodes : Nat} {e : InclusionEvidence}
    (h : checkInclusion p q maxNodes e = true) :
    verdictClaim p q e.verdict := by
  rcases e with ⟨a, b⟩
  simp only [checkInclusion, Bool.and_eq_true] at h
  have hsubNo := h.1.1.1.1
  have hsupNo := h.1.1.1.2
  have ha := checkEvidence_sound h.1.2
  have hb := checkEvidence_sound h.2
  have he := entails_subClass_iff p q hsubNo hsupNo
  have hqsat : Satisfiable datatypeMap (inclusionProblem p q).toOntology ↔ (inclusionProblem p q).Sat :=
    satisfiable_iff_sat (inclusionProblem p q) rfl
  cases hca : a.isModel <;> cases hcb : b.isModel <;>
    simp only [evidenceClaim, hca, hcb, Bool.false_eq_true, ↓reduceIte] at ha hb <;>
    simp only [InclusionEvidence.verdict, hca, hcb, verdictClaim]
  · intro ⟨i, assign, hsat⟩
    let j := i.withAnonymous assign
    have hm := (satisfies_toOntology_iff j p).mp hsat
    obtain ⟨x⟩ := j.objectNonempty
    apply hb
    refine ⟨j, ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩, x, trivial⟩
    intro ax hax y hy
    rcases List.mem_cons.mp hax with hEq | hax
    · rw [hEq] at hy ⊢
      apply Classical.byContradiction
      intro hneg
      exact ha ⟨j, models_withRoot hm, y, hy, (holds_dual j y q.sup).mpr hneg⟩
    · exact hm.tbox ax hax y hy
  · obtain ⟨i, hm, _, _⟩ := hb
    have hm' : p.Models i := ⟨fun ax hax => hm.tbox ax (List.mem_cons_of_mem _ hax),
      hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩
    exact ⟨⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm')⟩, he.mpr ha⟩
  · obtain ⟨i, hm, _⟩ := ha
    exact ⟨⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr (models_of_withRoot hm))⟩,
      fun hp => hb (hqsat.mp hp)⟩
  · exact ⟨fun hent => he.mp hent ha, hqsat.mpr hb⟩

end Sabrina.OWL2.SROIQD
