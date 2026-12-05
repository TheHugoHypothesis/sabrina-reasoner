import Sabrina.Calculi.Tableau.SROIQD.Termination.HierarchyExamples
import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQABoxExamples

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

/-!
ABox examples for the reference SRIQ decision: a converse-recursive role hierarchy that the
ranked path rejects and the universal path decides, a hand-proved contradiction the
decision confirms, and the polarity rules that decide when the universal path applies.
-/

/-- The reference regularity check admits this hierarchy. The universal
decision path checks its models directly. -/
def converseRecursionABox : KnowledgeBase where
  tboxRBox := { hierarchy := converseRecursion }
  abox := [.concept .top "a"]

theorem converseRecursionABox_wellFormed : converseRecursionABox.WellFormed := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact converseRecursion_regular
  · simp [converseRecursionABox]
  · simp [converseRecursionABox]
  · intro a ha
    have heq := List.mem_singleton.mp ha
    subst a
    trivial

theorem converseRecursionABox_admitted : converseRecursionABox.Admitted :=
  Or.inr (by decide)

-- The ranked path rejects the hierarchy; the universal path decides it. Both are evaluated
-- (`decideRanked?` and `decide?` do not reduce definitionally, so `decide` cannot prove them).
#guard converseRecursionABox.decideRanked? == none
#guard converseRecursionABox.decide? == some true

private def reciprocalEdges : KnowledgeBase :=
  { converseRecursionABox with
    abox := [.role (.named "r") "b" "a", .role (.named "r") "b" "b", .different "a" "b"] }

/-- The two asserted edges force `r(a, b)` under the converse chain. -/
private def forbiddenReciprocalEdge : KnowledgeBase :=
  { reciprocalEdges with abox := .concept (.all (.named "r") .bottom) "a" :: reciprocalEdges.abox }

theorem forbiddenReciprocalEdge_unsat : ¬ forbiddenReciprocalEdge.Sat := by
  rintro ⟨m, hm⟩
  have hba := hm.2 (.role (.named "r") "b" "a") (by simp [forbiddenReciprocalEdge, reciprocalEdges])
  have hbb := hm.2 (.role (.named "r") "b" "b") (by simp [forbiddenReciprocalEdge, reciprocalEdges])
  have hnone := hm.2 (.concept (.all (.named "r") .bottom) "a") (by simp [forbiddenReciprocalEdge])
  let rule : Inclusion := ⟨.inverse "r", [.inverse "r"], "r"⟩
  have hchain : m.toModel.path rule.body (m.individuals "a") (m.individuals "b") :=
    .cons hba (.cons hbb (.nil _))
  exact hnone (m.individuals "b")
    (hm.1.2.1 rule (by simp [forbiddenReciprocalEdge, reciprocalEdges, converseRecursionABox,
      converseRecursion, rule]) _ _ hchain)

theorem forbiddenReciprocalEdge_decides_unsat : forbiddenReciprocalEdge.decide? = some false :=
  (kb_decide_unsat_iff (Or.inr (by decide))).mpr forbiddenReciprocalEdge_unsat

-- A rank failure is distinguishable from a checked contradiction.
#guard reciprocalEdges.decideRanked? == none
#guard reciprocalEdges.decide? == some true
#guard forbiddenReciprocalEdge.decide? == some false

-- An existential in a GCI antecedent occurs at negative polarity.
private def forcedOutgoingClass : KnowledgeBase where
  tboxRBox := { reciprocalEdges.tboxRBox with
    tbox := [(.some (.named "r") .top, .atom "Outgoing")] }
  abox := .concept (.neg (.atom "Outgoing")) "a" :: reciprocalEdges.abox

#guard forcedOutgoingClass.isUniversal
#guard forcedOutgoingClass.decide? == some false

-- An existential in a positive ABox assertion may need an extra witness.
private def needsExistential : KnowledgeBase :=
  { reciprocalEdges with abox := .concept (.some (.named "r") .top) "a" :: reciprocalEdges.abox }

#guard !needsExistential.isUniversal
#guard needsExistential.decide? == none

#print axioms converseRecursionABox_wellFormed
#print axioms converseRecursionABox_admitted
#print axioms forbiddenReciprocalEdge_decides_unsat

end Sabrina.OWL2.SROIQD.TextbookSRIQ
