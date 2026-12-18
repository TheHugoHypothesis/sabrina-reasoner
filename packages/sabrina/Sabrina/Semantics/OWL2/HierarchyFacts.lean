import Sabrina.Semantics.OWL2.DirectSemantics

/-!
# Hierarchy facts

The named atomic axioms of the class, individual and property hierarchies: `SubClassOf` and
`EquivalentClasses` between named classes, `ClassAssertion` of a named class to a named individual,
`SameIndividual` of named individuals, and `SubObjectPropertyOf`, `EquivalentObjectProperties`,
`SubDataPropertyOf` and `EquivalentDataProperties` between named properties.

The completeness specifications of `--materialize` state that every entailed hierarchy axiom
follows from the hierarchy facts of the input and the output alone (`hierarchyFacts (o ++ out)`).
Those facts carry no class constructors, so the consequence is a matter of chaining written
links: a missing link breaks it. Entailment from the whole input `o ++ out` would hold for every
output, since `o` alone entails the axiom.
-/

namespace Sabrina.OWL2

/-- A named class, other than a class expression. -/
def ClassExpr.isNamed : ClassExpr → Bool
  | .named _ => true
  | _ => false

/-- A named individual. -/
def Individual.isNamed : Individual → Bool
  | .named _ => true
  | _ => false

/-- A named object property, other than an inverse. -/
def ObjectProperty.isNamed : ObjectProperty → Bool
  | .named _ => true
  | _ => false

/-- A named atomic axiom of the class, individual or property hierarchy. -/
def Axiom.isHierarchyFact : Axiom → Bool
  | .subClassOf (.named _) (.named _) => true
  | .equivalentClasses cs => cs.all ClassExpr.isNamed
  | .classAssertion (.named _) (.named _) => true
  | .sameIndividuals as => as.all Individual.isNamed
  | .subObjectProperty (.named _) (.named _) => true
  | .equivalentObjectProperties rs => rs.all ObjectProperty.isNamed
  | .subDataProperty _ _ => true
  | .equivalentDataProperties _ => true
  | _ => false

/-- The hierarchy facts of an ontology. -/
def hierarchyFacts (o : Ontology) : Ontology := o.filter Axiom.isHierarchyFact

@[simp] theorem mem_hierarchyFacts {o : Ontology} {ax : Axiom} :
    ax ∈ hierarchyFacts o ↔ ax ∈ o ∧ ax.isHierarchyFact = true := by
  simp [hierarchyFacts]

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

/-! ## The specification is not vacuous

`o = [A ⊑ ∃r.B, ∃r.B ⊑ C]` entails `A ⊑ C`, but its hierarchy facts (none) do not: an output that
writes nothing fails the completeness statement for this subsumption. -/

/-- A one-element interpretation whose classes are `cls`. -/
def oneElementInterpretation (d : DatatypeMap) (v0 : d.Value) (cls : IRI → Prop)
    (hT : cls thing) (hN : ¬ cls nothing) : Interpretation d where
  Object := Unit
  objectNonempty := ⟨()⟩
  Data := d.Value
  dataNonempty := ⟨v0⟩
  embedValue := id
  embedValue_injective := id
  classes c _ := cls c
  objectProperties r _ _ := r = topObjectProperty
  dataProperties p _ _ := p = topDataProperty
  individuals _ := ()
  datatypes r y := r = literalDatatype ∨ d.valueSpace r y
  literalValue l := (d.lexicalValue l).getD v0
  lexicalAgreement l v h := by simp [h]
  named _ := True
  namedIndividual _ := trivial
  thingExt _ := hT
  nothingExt _ := hN
  topObjectExt _ _ := rfl
  bottomObjectExt _ _ h := by simp [bottomObjectProperty, topObjectProperty] at h
  topDataExt _ _ := rfl
  bottomDataExt _ _ h := by simp [bottomDataProperty, topDataProperty] at h
  literalDatatypeExt _ := Or.inl rfl
  datatypeAgreement r hr y :=
    ⟨fun h => h.elim (fun e => absurd (e ▸ hr) d.literal_not_builtin) fun h => ⟨y, h, rfl⟩,
     fun ⟨_, hv, e⟩ => Or.inr (e ▸ hv)⟩

/-- The witness ontology: `A ⊑ ∃r.B` and `∃r.B ⊑ C`. -/
def vacuityWitness (A B C r : IRI) : Ontology :=
  [.subClassOf (.named A) (.objectSome (.named r) (.named B)),
   .subClassOf (.objectSome (.named r) (.named B)) (.named C)]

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
