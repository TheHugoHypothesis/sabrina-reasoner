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

variable {d : DatatypeMap}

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

end Sabrina.OWL2
