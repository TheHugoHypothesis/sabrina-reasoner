import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.OWL2.QueryEntailment

/-! Entailment under DL-safe SWRL rules reduces to consistency: a query axiom
    is entailed exactly when adding its negation leaves no model of the
    ontology and the rules. The named-individual set is a parameter, so the
    query's individuals must already be among the names. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.ExactQuery

theorem counterexample_satWithRules_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (names : List IRI) (o : Ontology) (rules : List SWRLRule) {qAx negAx : Axiom}
    (h : negateQueryAxiom qAx = some negAx) :
    SatisfiableWithRules dm bSem names (negAx :: o) rules ↔
      ¬ EntailsWithRules dm bSem names o rules [qAx] := by
  classical
  have hModSingle (i : Interpretation dm) : models i [qAx] ↔ axiomHolds i qAx := by
    have hno := (negateQueryAxiom_spec i h).2.1
    constructor
    · rintro ⟨assign, hsat⟩
      exact (hno assign).mp (hsat qAx (List.mem_cons_self ..))
    · intro hax
      obtain ⟨x₀⟩ := i.objectNonempty
      refine ⟨fun _ _ => x₀, fun a ha => ?_⟩
      simp only [List.mem_singleton] at ha
      subst ha
      exact (hno _).mpr hax
  have hSatCons (i : Interpretation dm) :
      modelsWithRules bSem names i (negAx :: o) rules ↔
        modelsWithRules bSem names i o rules ∧ ¬ axiomHolds i qAx := by
    have ⟨hneg, _, hnoNeg⟩ := negateQueryAxiom_spec i h
    constructor
    · rintro ⟨assign, hsat, hr⟩
      exact ⟨⟨assign, (fun a ha => hsat a (List.mem_cons_of_mem _ ha)), hr⟩,
        hneg.mp ((hnoNeg assign).mp (hsat negAx (List.mem_cons_self ..)))⟩
    · rintro ⟨⟨assign, hsat, hr⟩, hnotQ⟩
      refine ⟨assign, fun a ha => ?_, hr⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (hnoNeg assign).mpr (hneg.mpr hnotQ)
      · exact hsat a ha'
  constructor
  · rintro ⟨i, hm⟩ hent
    obtain ⟨hmo, hnotQ⟩ := (hSatCons i).mp hm
    exact hnotQ ((hModSingle i).mp (hent i hmo))
  · intro hnotEnt
    apply Classical.byContradiction
    intro hno
    apply hnotEnt
    intro i hmo
    exact (hModSingle i).mpr (Classical.byContradiction fun hnotQ =>
      hno ⟨i, (hSatCons i).mpr ⟨hmo, hnotQ⟩⟩)

#print axioms counterexample_satWithRules_iff

end Sabrina.OWL2.SWRL
