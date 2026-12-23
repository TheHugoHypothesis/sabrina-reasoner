import Sabrina.Semantics.OWL2.HierarchyFacts
import Proofs.Semantics.OWL2.DirectSemantics

/-! Proofs about `Sabrina.Semantics.OWL2.HierarchyFacts`. -/

namespace Sabrina.OWL2

theorem hierarchyFacts_append (a b : Ontology) :
    hierarchyFacts (a ++ b) = hierarchyFacts a ++ hierarchyFacts b := by
  simp [hierarchyFacts, List.filter_append]

variable {d : DatatypeMap}

/-- A hierarchy fact of `o` holds wherever the hierarchy facts of `o` hold. -/
theorem holds_of_hierarchyFacts {i : Interpretation d} {o : Ontology} {ax : Axiom}
    (h : satisfies i (hierarchyFacts o)) (hax : ax ∈ o) (hf : ax.isHierarchyFact = true) :
    axiomHolds i ax :=
  h ax (mem_hierarchyFacts.mpr ⟨hax, hf⟩)

/-- Entailment from the hierarchy facts of `o`, from an argument about one interpretation. -/
theorem entails_hierarchyFacts_of_holds {o : Ontology} {q : Axiom}
    (h : ∀ J : Interpretation d, satisfies J (hierarchyFacts o) → axiomHolds J q) :
    Entails d (hierarchyFacts o) [q] := by
  rintro i ⟨assign, hs⟩
  exact ⟨assign, fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact h _ hs⟩

/-- A hierarchy fact of `o` is entailed by the hierarchy facts of `o`. -/
theorem entails_hierarchyFacts_of_mem {o : Ontology} {ax : Axiom} (hax : ax ∈ o)
    (hf : ax.isHierarchyFact = true) : Entails d (hierarchyFacts o) [ax] :=
  entails_hierarchyFacts_of_holds fun _ hJ => holds_of_hierarchyFacts hJ hax hf

/-- Entailment from fewer hierarchy facts gives entailment from more. -/
theorem entails_hierarchyFacts_mono {o o' : Ontology} {q : Ontology}
    (hsub : ∀ ax ∈ o, ax.isHierarchyFact = true → ax ∈ o') (h : Entails d (hierarchyFacts o) q) :
    Entails d (hierarchyFacts o') q := by
  rintro i ⟨assign, hs⟩
  exact h i ⟨assign, fun ax hax => by
    obtain ⟨hm, hf⟩ := mem_hierarchyFacts.mp hax
    exact hs ax (mem_hierarchyFacts.mpr ⟨hsub ax hm hf, hf⟩)⟩

theorem vacuityWitness_entails (A B C r : IRI) :
    Entails d (vacuityWitness A B C r) [.subClassOf (.named A) (.named C)] := by
  rintro i ⟨assign, hs⟩
  refine ⟨assign, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  have h1 := hs (.subClassOf (.named A) (.objectSome (.named r) (.named B)))
    (by simp [vacuityWitness])
  have h2 := hs (.subClassOf (.objectSome (.named r) (.named B)) (.named C))
    (by simp [vacuityWitness])
  exact fun x hx => h2 x (h1 x hx)

/-- **Non-vacuity.** The hierarchy facts of the witness ontology plus an empty output do not entail
    `A ⊑ C`, although the ontology does (`vacuityWitness_entails`). -/
theorem vacuityWitness_not_entails_hierarchyFacts (v0 : d.Value) {A B C r : IRI}
    (hAN : A ≠ nothing) (hCT : C ≠ thing) (hAC : A ≠ C) :
    ¬ Entails d (hierarchyFacts (vacuityWitness A B C r ++ [])) [.subClassOf (.named A) (.named C)] := by
  intro h
  let i := oneElementInterpretation d v0 (fun c => c = thing ∨ c = A) (Or.inl rfl)
    (fun h => h.elim (fun e => by simp [thing, nothing] at e) fun e => hAN e.symm)
  have hnil : hierarchyFacts (vacuityWitness A B C r ++ []) = [] := by
    simp [hierarchyFacts, vacuityWitness, Axiom.isHierarchyFact]
  obtain ⟨assign, hq⟩ := h i ⟨fun _ _ => (), by rw [hnil]; intro _ h; cases h⟩
  have := hq _ (List.mem_singleton_self _) () (Or.inr rfl)
  rcases this with e | e
  · exact hCT e
  · exact hAC e.symm

end Sabrina.OWL2
