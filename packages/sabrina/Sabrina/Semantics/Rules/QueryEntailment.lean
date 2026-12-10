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

/-- A witness of `∃ x, x ∈ e` attached to one named individual through an object property:
    `ClassAssertion(ObjectSomeValuesFrom(r e) a)`. Unlike `existsWitnessAxiom e`, it does not use
    `owl:topObjectProperty`, which the fast consistency checks handle far better. -/
def witnessAssertion (r a : IRI) (e : ClassExpr) : Axiom :=
  .classAssertion (.objectSome (.named r) e) (.named a)

/-- Any model of the witness assertion is a model of `existsWitnessAxiom e`: the `r`-successor of
    `a` is the witness. So a model found for the witness assertion shows that the negated query
    has a model, whatever `r` and `a` are. -/
theorem satWithRules_existsWitness_of_witnessAssertion {dm : DatatypeMap}
    (bSem : BuiltinSemantics dm) (names : List IRI) (o : Ontology) (rules : List SWRLRule)
    (r a : IRI) (e : ClassExpr)
    (h : SatisfiableWithRules dm bSem names (witnessAssertion r a e :: o) rules) :
    SatisfiableWithRules dm bSem names (existsWitnessAxiom e :: o) rules := by
  obtain ⟨i, assign, hsat, hrules⟩ := h
  refine ⟨i, assign, ?_, hrules⟩
  intro ax hax
  rcases List.mem_cons.mp hax with rfl | hmem
  · have hw := hsat _ (List.mem_cons_self ..)
    simp only [witnessAssertion, axiomHolds, classHolds] at hw
    obtain ⟨y, _, hy⟩ := hw
    simp only [existsWitnessAxiom, axiomHolds, classHolds, objectHolds]
    intro _ _
    exact ⟨y, (i.withAnonymous assign).topObjectExt _ _, hy⟩
  · exact hsat ax (List.mem_cons_of_mem _ hmem)

/-- Fast-path soundness for non-entailment: if the witness assertion for a query's negation
    `existsWitnessAxiom e` has a model, the query is not entailed. -/
theorem not_entailsWithRules_of_witnessAssertion {dm : DatatypeMap}
    (bSem : BuiltinSemantics dm) (names : List IRI) (o : Ontology) (rules : List SWRLRule)
    {qAx : Axiom} {e : ClassExpr} (hneg : negateQueryAxiom qAx = some (existsWitnessAxiom e))
    (r a : IRI) (h : SatisfiableWithRules dm bSem names (witnessAssertion r a e :: o) rules) :
    ¬ EntailsWithRules dm bSem names o rules [qAx] :=
  (counterexample_satWithRules_iff bSem names o rules hneg).mp
    (satWithRules_existsWitness_of_witnessAssertion bSem names o rules r a e h)

#print axioms not_entailsWithRules_of_witnessAssertion

end Sabrina.OWL2.SWRL
